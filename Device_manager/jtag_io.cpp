// jtag_io.cpp
#include "jtag_io.h"

#include <errno.h>
#include <netdb.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sstream>

#include "sysfs_util.h"
#include "usb_sysfs.h"

namespace hwio {

using namespace sysfs;

// ---------------------------------------------------------------- OpenOcdRpc

IoStatus OpenOcdRpc::connect(const std::string& host, int port, unsigned timeoutMs, std::string& err) {
    close();
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    std::string ps = std::to_string(port);
    if (getaddrinfo(host.c_str(), ps.c_str(), &hints, &res) != 0 || !res) {
        err = "cannot resolve " + host;
        return IoStatus::NO_DEVICE;
    }
    for (struct addrinfo* a = res; a; a = a->ai_next) {
        int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
        if (fd < 0) continue;
        if (::connect(fd, a->ai_addr, a->ai_addrlen) == 0) { fd_ = fd; break; }
        ::close(fd);
    }
    freeaddrinfo(res);
    if (fd_ < 0) {
        err = "cannot connect to OpenOCD at " + host + ":" + ps + " (" + strerror(errno) +
              "); start openocd with your adapter/target config first";
        return IoStatus::NO_DEVICE;
    }
    struct timeval tv;
    tv.tv_sec = timeoutMs / 1000;
    tv.tv_usec = (timeoutMs % 1000) * 1000;
    setsockopt(fd_, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    setsockopt(fd_, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
    return IoStatus::OK;
}

void OpenOcdRpc::close() {
    if (fd_ >= 0) ::close(fd_);
    fd_ = -1;
}

IoStatus OpenOcdRpc::run(const std::string& cmd, std::string& result, std::string& err) {
    if (fd_ < 0) { err = "not connected"; return IoStatus::NOT_OPEN; }
    // Wrap so TCL errors come back as "ERR <msg>" instead of being ambiguous.
    std::string wire = "if {[catch {" + cmd + "} _r]} {set _r \"ERR $_r\"} else {set _r}";
    wire.push_back('\x1a');
    size_t sent = 0;
    while (sent < wire.size()) {
        ssize_t n = send(fd_, wire.data() + sent, wire.size() - sent, MSG_NOSIGNAL);
        if (n <= 0) { err = std::string("send: ") + strerror(errno); return IoStatus::IO_ERROR; }
        sent += (size_t)n;
    }
    result.clear();
    char buf[4096];
    for (;;) {
        ssize_t n = recv(fd_, buf, sizeof(buf), 0);
        if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) { err = "OpenOCD timeout"; return IoStatus::TIMEOUT; }
        if (n <= 0) { err = "OpenOCD closed connection"; return IoStatus::IO_ERROR; }
        void* end = memchr(buf, '\x1a', (size_t)n);
        if (end) { result.append(buf, (const char*)end - buf); break; }
        result.append(buf, (size_t)n);
    }
    result = trim(result);
    if (startsWith(result, "ERR ")) { err = result.substr(4); return IoStatus::IO_ERROR; }
    return IoStatus::OK;
}

// -------------------------------------------------------------- JtagIoDevice

IoStatus JtagIoDevice::open(const IoOptions& opts) {
    std::string ep = optStr(opts, "openocd", "127.0.0.1:6666");
    std::string host = ep;
    int port = 6666;
    size_t c = ep.rfind(':');
    if (c != std::string::npos) { host = ep.substr(0, c); port = atoi(ep.c_str() + c + 1); }

    IoStatus st = rpc_.connect(host, port, (unsigned)optNum(opts, "timeout_ms", 5000), err_);
    if (st != IoStatus::OK) return st;

    std::string r;
    if ((st = rpc_.run("version", r, err_)) != IoStatus::OK) { rpc_.close(); return st; }
    std::string tgt = optStr(opts, "target");
    if (!tgt.empty() && (st = rpc_.run("targets " + tgt, r, err_)) != IoStatus::OK) {
        rpc_.close();
        return st;
    }
    return IoStatus::OK;
}

IoStatus JtagIoDevice::readMem(uint64_t addr, unsigned bits, size_t count, std::vector<uint64_t>& vals) {
    char cmd[96];
    snprintf(cmd, sizeof(cmd), "read_memory 0x%llx %u %zu", (unsigned long long)addr, bits, count);
    std::string r;
    IoStatus st = rpc_.run(cmd, r, err_);
    if (st != IoStatus::OK) return st;
    vals.clear();
    std::istringstream is(r);
    std::string tok;
    while (is >> tok) vals.push_back(strtoull(tok.c_str(), NULL, 0));
    if (vals.size() != count) return fail(IoStatus::PROTOCOL_ERROR, "unexpected read_memory reply: " + r);
    return IoStatus::OK;
}

IoStatus JtagIoDevice::writeMem(uint64_t addr, unsigned bits, const std::vector<uint64_t>& vals) {
    std::ostringstream cmd;
    cmd << "write_memory 0x" << std::hex << addr << std::dec << " " << bits << " {";
    for (size_t i = 0; i < vals.size(); ++i) cmd << (i ? " " : "") << "0x" << std::hex << vals[i];
    cmd << "}";
    std::string r;
    return rpc_.run(cmd.str(), r, err_);
}

IoStatus JtagIoDevice::read(uint64_t addr, uint64_t& value, Width w) {
    if (!isOpen()) return fail(IoStatus::NOT_OPEN, "not connected");
    std::vector<uint64_t> v;
    IoStatus st = readMem(addr, (unsigned)widthBytes(w) * 8, 1, v);
    if (st == IoStatus::OK) value = v[0];
    return st;
}

IoStatus JtagIoDevice::write(uint64_t addr, uint64_t value, Width w) {
    if (!isOpen()) return fail(IoStatus::NOT_OPEN, "not connected");
    return writeMem(addr, (unsigned)widthBytes(w) * 8, std::vector<uint64_t>(1, value));
}

// Aligned blocks go as 32-bit words (fast on most debug APs), else bytes.
IoStatus JtagIoDevice::buf_read(uint64_t addr, void* buf, size_t len) {
    if (!isOpen()) return fail(IoStatus::NOT_OPEN, "not connected");
    uint8_t* d = static_cast<uint8_t*>(buf);
    bool words = (addr % 4 == 0) && (len % 4 == 0);
    unsigned unit = words ? 4 : 1;
    const size_t chunk = 4096;
    for (size_t off = 0; off < len; off += chunk) {
        size_t n = std::min(chunk, len - off);
        std::vector<uint64_t> v;
        IoStatus st = readMem(addr + off, unit * 8, n / unit, v);
        if (st != IoStatus::OK) return st;
        for (size_t i = 0; i < v.size(); ++i)
            for (unsigned b = 0; b < unit; ++b) d[off + i * unit + b] = (uint8_t)(v[i] >> (8 * b));
    }
    return IoStatus::OK;
}

IoStatus JtagIoDevice::buf_write(uint64_t addr, const void* buf, size_t len) {
    if (!isOpen()) return fail(IoStatus::NOT_OPEN, "not connected");
    const uint8_t* s = static_cast<const uint8_t*>(buf);
    bool words = (addr % 4 == 0) && (len % 4 == 0);
    unsigned unit = words ? 4 : 1;
    const size_t chunk = 1024;
    for (size_t off = 0; off < len; off += chunk) {
        size_t n = std::min(chunk, len - off);
        std::vector<uint64_t> v(n / unit, 0);
        for (size_t i = 0; i < v.size(); ++i)
            for (unsigned b = 0; b < unit; ++b) v[i] |= (uint64_t)s[off + i * unit + b] << (8 * b);
        IoStatus st = writeMem(addr + off, unit * 8, v);
        if (st != IoStatus::OK) return st;
    }
    return IoStatus::OK;
}

// --------------------------------------------------------------- JtagBackend

std::vector<DeviceInfo> JtagBackend::enumerate() {
    std::vector<DeviceInfo> out;
    std::vector<UsbSysfsDevice> usb = scanUsb(false);
    for (size_t i = 0; i < usb.size(); ++i) {
        const UsbSysfsDevice& u = usb[i];
        if (!u.probe.detected) continue;
        DeviceInfo d;
        d.transport = Transport::JTAG;
        d.id = "jtag:" + u.name;
        d.name = u.probe.kind.empty() ? u.displayName() : u.probe.kind + " - " + u.displayName();
        d.vendorId = (uint16_t)u.vid;
        d.productId = (uint16_t)u.pid;
        d.serial = u.serial;
        d.location = u.path;
        d.props["confidence"] = u.probe.confidence;
        d.props["usb_id"] = "usb:" + u.name;

        Capability c;
        c.name = "Probe";       c.detail = (u.probe.kind.empty() ? "-" : u.probe.kind); d.caps.push_back(c);
        c.name = "Transports";  c.detail = u.probe.transports;                          d.caps.push_back(c);
        c.name = "Detection";   c.detail = u.probe.confidence;                          d.caps.push_back(c);
        for (size_t e = 0; e < u.probe.evidence.size(); ++e) {
            c.name = "Evidence"; c.detail = u.probe.evidence[e]; d.caps.push_back(c);
        }
        c.name = "USB link"; c.detail = usbSpeedName(u.speed) + ", " + u.devNode + " [" + u.access + "]";
        d.caps.push_back(c);
        if (!u.serial.empty()) {
            c.name = "OpenOCD select"; c.detail = "adapter serial " + u.serial; d.caps.push_back(c);
        }
        c.name = "IO path"; c.detail = "OpenOCD TCL RPC (read_memory/write_memory)"; d.caps.push_back(c);
        out.push_back(d);
    }

    // Native kernel JTAG masters (e.g. BMC SoCs) - listed for completeness;
    // IO still goes through OpenOCD configured for that controller.
    std::string cls = root() + "/class/jtag";
    std::vector<std::string> j = listDir(cls);
    for (size_t i = 0; i < j.size(); ++i) {
        DeviceInfo d;
        d.transport = Transport::JTAG;
        d.id = "jtag:native:" + j[i];
        d.name = "Native JTAG controller /dev/" + j[i];
        d.location = cls + "/" + j[i];
        Capability c;
        c.name = "Driver"; c.detail = linkBase(d.location + "/device/driver"); d.caps.push_back(c);
        c.name = "Device node"; c.detail = "/dev/" + j[i]; d.caps.push_back(c);
        out.push_back(d);
    }
    return out;
}

std::unique_ptr<IoDevice> JtagBackend::create(const DeviceInfo& info) {
    return std::unique_ptr<IoDevice>(new JtagIoDevice(info));
}

}  // namespace hwio
