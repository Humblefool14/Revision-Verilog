// usb_io.cpp
#include "usb_io.h"

#include <errno.h>
#include <fcntl.h>
#include <linux/usbdevice_fs.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <time.h>
#include <unistd.h>

#include <algorithm>
#include <cstring>
#include <deque>
#include <sstream>

#include "ara_protocol.h"
#include "sysfs_util.h"
#include "usb_sysfs.h"

namespace hwio {

// Bulk-stream support in usbdevfs arrived together with ALLOC_STREAMS (3.16).
#ifdef USBDEVFS_ALLOC_STREAMS
#define HWIO_HAVE_STREAMS 1
#else
#define HWIO_HAVE_STREAMS 0
#endif

static uint64_t nowMs() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

// --------------------------------------------------------- SimpleRegProtocol

static void putLE(std::vector<uint8_t>& v, uint64_t x, int n) {
    for (int i = 0; i < n; ++i) v.push_back((uint8_t)(x >> (8 * i)));
}

IoStatus SimpleRegProtocol::transact(UsbPipe& pipe, UsbOp op, Width w, uint64_t addr,
                                     uint8_t* data, uint32_t len, std::string& err) {
    std::vector<uint8_t> out;
    putLE(out, 0x5748, 2);
    out.push_back((uint8_t)op);
    out.push_back((uint8_t)w);
    putLE(out, len, 4);
    putLE(out, addr, 8);
    bool isWrite = (op == USB_OP_WRITE || op == USB_OP_BUF_WRITE);
    if (isWrite) out.insert(out.end(), data, data + len);

    size_t done = 0;
    IoStatus st = pipe.bulk(epOut_, out.data(), out.size(), done);
    if (st != IoStatus::OK) return st;
    if (done != out.size()) { err = "short bulk OUT"; return IoStatus::IO_ERROR; }

    std::vector<uint8_t> in(4 + (isWrite ? 0 : len));
    st = pipe.bulk(epIn_, in.data(), in.size(), done);
    if (st != IoStatus::OK) return st;
    if (done < 4) { err = "short response"; return IoStatus::PROTOCOL_ERROR; }
    uint32_t s = in[0] | (in[1] << 8) | (in[2] << 16) | ((uint32_t)in[3] << 24);
    if (s != 0) { std::ostringstream o; o << "device status " << s; err = o.str(); return IoStatus::IO_ERROR; }
    if (!isWrite) {
        if (done < 4 + (size_t)len) { err = "short read payload"; return IoStatus::PROTOCOL_ERROR; }
        memcpy(data, in.data() + 4, len);
    }
    return IoStatus::OK;
}

// --------------------------------------------------------------- UsbIoDevice

UsbIoDevice::UsbIoDevice(const DeviceInfo& info) : IoDevice(info) {}

UsbIoDevice::~UsbIoDevice() { close(); }

IoStatus UsbIoDevice::open(const IoOptions& opts) {
    if (fd_ >= 0) return IoStatus::OK;
    std::string node = optStr(info_.props, "devnode");
    if (node.empty()) return fail(IoStatus::NO_DEVICE, "no /dev/bus/usb node");

    timeoutMs_ = (unsigned)optNum(opts, "timeout_ms", 1000);
    ifno_ = (unsigned)optNum(opts, "interface", optNum(info_.props, "io_interface", 0));

    std::string proto = optStr(opts, "protocol", "simple");
    std::vector<unsigned> defStreamEps;
    if (proto == "ara") {
        AraCmdProtocol::Config c = AraCmdProtocol::fromOptions(opts);
        defStreamEps.push_back(c.dataIn);
        defStreamEps.push_back(c.dataOut);
        if (optNum(opts, "streams", 0) > 0 && !opts.count("stream")) c.stream = 1;
        proto_.reset(new AraCmdProtocol(c));
    } else if (proto == "simple") {
        unsigned in  = (unsigned)optNum(opts, "ep_in", optNum(info_.props, "io_ep_in", 0));
        unsigned out = (unsigned)optNum(opts, "ep_out", optNum(info_.props, "io_ep_out", 0));
        if (!in || !out) return fail(IoStatus::INVALID_ARG, "no bulk IN/OUT pair; pass ep_in= / ep_out=");
        proto_.reset(new SimpleRegProtocol(in, out));
    } else {
        return fail(IoStatus::INVALID_ARG, "unknown protocol '" + proto + "' (simple|ara)");
    }

    fd_ = ::open(node.c_str(), O_RDWR | O_CLOEXEC);
    if (fd_ < 0)
        return fail(errno == EACCES ? IoStatus::ACCESS_DENIED : IoStatus::NO_DEVICE,
                    node + ": " + strerror(errno));

    if (optNum(opts, "detach", 0)) {
        struct usbdevfs_ioctl cmd;
        cmd.ifno = (int)ifno_;
        cmd.ioctl_code = USBDEVFS_DISCONNECT;
        cmd.data = NULL;
        if (ioctl(fd_, USBDEVFS_IOCTL, &cmd) == 0) detached_ = true;
    }
    unsigned int i = ifno_;
    if (ioctl(fd_, USBDEVFS_CLAIMINTERFACE, &i) < 0) {
        std::string e = std::string("claim interface: ") + strerror(errno) +
                        (errno == EBUSY ? " (kernel driver bound; use detach=1)" : "");
        close();
        return fail(IoStatus::ACCESS_DENIED, e);
    }
    claimed_ = true;

    unsigned want = (unsigned)optNum(opts, "streams", 0);
    if (want) {
        std::vector<unsigned> eps;
        std::string list = optStr(opts, "streams_eps");
        if (list.empty()) eps = defStreamEps;
        std::stringstream ss(list);
        std::string tok;
        while (std::getline(ss, tok, ',')) if (!tok.empty()) eps.push_back((unsigned)strtoul(tok.c_str(), NULL, 0));
        unsigned got = 0;
        IoStatus st = allocStreams(eps, want, got);
        if (st != IoStatus::OK) { std::string e = err_; close(); return fail(st, e); }
        if (got < want) {
            std::ostringstream o;
            o << "host gave " << got << " streams, asked " << want << " (check SS companion MaxStreams)";
            close();
            return fail(IoStatus::NOT_SUPPORTED, o.str());
        }
    }
    return IoStatus::OK;
}

void UsbIoDevice::close() {
    if (fd_ < 0) return;
    if (streams_) freeStreams();
    if (claimed_) { unsigned int i = ifno_; ioctl(fd_, USBDEVFS_RELEASEINTERFACE, &i); }
    if (detached_) {
        struct usbdevfs_ioctl cmd;
        cmd.ifno = (int)ifno_;
        cmd.ioctl_code = USBDEVFS_CONNECT;
        cmd.data = NULL;
        ioctl(fd_, USBDEVFS_IOCTL, &cmd);
    }
    ::close(fd_);
    fd_ = -1;
    claimed_ = detached_ = false;
    parked_.clear();
}

// ------------------------------------------------------------------ streams

IoStatus UsbIoDevice::allocStreams(const std::vector<unsigned>& eps, unsigned n, unsigned& got) {
    got = 0;
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    if (eps.empty()) return fail(IoStatus::INVALID_ARG, "no endpoints given for streams");
#if HWIO_HAVE_STREAMS
    std::vector<uint8_t> raw(sizeof(struct usbdevfs_streams) + eps.size());
    struct usbdevfs_streams* s = reinterpret_cast<struct usbdevfs_streams*>(raw.data());
    s->num_streams = n;
    s->num_eps = (unsigned)eps.size();
    for (size_t i = 0; i < eps.size(); ++i) s->eps[i] = (unsigned char)eps[i];
    int r = ioctl(fd_, USBDEVFS_ALLOC_STREAMS, s);
    if (r < 0)
        return fail(errno == ENOSYS || errno == EINVAL ? IoStatus::NOT_SUPPORTED : IoStatus::IO_ERROR,
                    std::string("ALLOC_STREAMS: ") + strerror(errno) +
                    " (needs xHCI host + SS companion MaxStreams > 0)");
    got = (unsigned)r;
    streams_ = got;
    streamEps_ = eps;
    return IoStatus::OK;
#else
    (void)n;
    return fail(IoStatus::NOT_SUPPORTED, "kernel headers too old for bulk streams (< 3.16)");
#endif
}

IoStatus UsbIoDevice::freeStreams() {
#if HWIO_HAVE_STREAMS
    if (fd_ < 0 || !streams_) return IoStatus::OK;
    std::vector<uint8_t> raw(sizeof(struct usbdevfs_streams) + streamEps_.size());
    struct usbdevfs_streams* s = reinterpret_cast<struct usbdevfs_streams*>(raw.data());
    s->num_streams = 0;
    s->num_eps = (unsigned)streamEps_.size();
    for (size_t i = 0; i < streamEps_.size(); ++i) s->eps[i] = (unsigned char)streamEps_[i];
    ioctl(fd_, USBDEVFS_FREE_STREAMS, s);
#endif
    streams_ = 0;
    streamEps_.clear();
    return IoStatus::OK;
}

// -------------------------------------------------------------------- async

IoStatus UsbIoDevice::submit(UsbRequest& r) {
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    if (r.stream && r.stream > streams_) {
        std::ostringstream o;
        o << "stream " << r.stream << " not allocated (have " << streams_ << ")";
        return fail(IoStatus::INVALID_ARG, o.str());
    }
    r.urb = std::make_shared<usbdevfs_urb>();
    usbdevfs_urb* u = r.urb.get();
    memset(u, 0, sizeof(*u));
    u->type = USBDEVFS_URB_TYPE_BULK;
    u->endpoint = (unsigned char)r.ep;
    u->buffer = r.buf;
    u->buffer_length = (int)r.len;
    u->usercontext = &r;
#if HWIO_HAVE_STREAMS
    u->stream_id = r.stream;
#endif
    r.actual = 0;
    r.status = 0;
    if (ioctl(fd_, USBDEVFS_SUBMITURB, u) < 0)
        return fail(IoStatus::IO_ERROR, std::string("SUBMITURB ep 0x") + sysfs::hex(r.ep, 2) +
                                         " stream " + std::to_string(r.stream) + ": " + strerror(errno));
    return IoStatus::OK;
}

IoStatus UsbIoDevice::reap(UsbRequest*& done, unsigned timeoutMs) {
    done = NULL;
    if (!parked_.empty()) { done = parked_.front(); parked_.pop_front(); return IoStatus::OK; }
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");

    uint64_t deadline = nowMs() + timeoutMs;
    for (;;) {
        usbdevfs_urb* u = NULL;
        if (ioctl(fd_, USBDEVFS_REAPURBNDELAY, &u) == 0 && u) {
            done = static_cast<UsbRequest*>(u->usercontext);
            done->actual = (size_t)u->actual_length;
            done->status = u->status;
            return IoStatus::OK;
        }
        if (errno != EAGAIN) return fail(IoStatus::IO_ERROR, std::string("REAPURB: ") + strerror(errno));
        uint64_t now = nowMs();
        if (now >= deadline) return fail(IoStatus::TIMEOUT, "no URB completed in time");
        struct pollfd p;
        p.fd = fd_;
        p.events = POLLOUT;
        p.revents = 0;
        poll(&p, 1, (int)(deadline - now));
        if (p.revents & (POLLERR | POLLHUP)) return fail(IoStatus::NO_DEVICE, "device disconnected");
    }
}

IoStatus UsbIoDevice::discard(UsbRequest& r) {
    if (fd_ < 0 || !r.urb) return IoStatus::OK;
    ioctl(fd_, USBDEVFS_DISCARDURB, r.urb.get());
    return IoStatus::OK;
}

static std::string urbErr(const UsbRequest& r) {
    std::ostringstream o;
    o << "ep 0x" << sysfs::hex(r.ep, 2) << " stream " << r.stream << ": "
      << (r.status == -EPIPE ? "STALL" : r.status == -EPROTO ? "protocol error"
          : r.status == -EOVERFLOW ? "babble/overflow" : r.status == -ENOENT ? "cancelled"
          : strerror(-r.status));
    return o.str();
}

// Blocking bulk = submit + reap ours (park anything else that completes).
IoStatus UsbIoDevice::bulk(unsigned ep, void* buf, size_t len, size_t& done, unsigned stream) {
    done = 0;
    UsbRequest r;
    r.ep = ep;
    r.stream = stream;
    r.buf = static_cast<uint8_t*>(buf);
    r.len = len;
    IoStatus st = submit(r);
    if (st != IoStatus::OK) return st;

    uint64_t deadline = nowMs() + timeoutMs_;
    for (;;) {
        uint64_t now = nowMs();
        UsbRequest* got = NULL;
        // Only take our own completion; parked ones belong to async callers.
        usbdevfs_urb* u = NULL;
        if (ioctl(fd_, USBDEVFS_REAPURBNDELAY, &u) == 0 && u) {
            got = static_cast<UsbRequest*>(u->usercontext);
            got->actual = (size_t)u->actual_length;
            got->status = u->status;
            if (got != &r) { parked_.push_back(got); continue; }
            break;
        }
        if (errno != EAGAIN) return fail(IoStatus::IO_ERROR, std::string("REAPURB: ") + strerror(errno));
        if (now >= deadline) {
            discard(r);
            // The discarded URB must still be reaped before 'r' goes out of scope.
            for (int i = 0; i < 100; ++i) {
                u = NULL;
                if (ioctl(fd_, USBDEVFS_REAPURB, &u) != 0 || !u) break;
                UsbRequest* x = static_cast<UsbRequest*>(u->usercontext);
                if (x == &r) break;
                x->actual = (size_t)u->actual_length;
                x->status = u->status;
                parked_.push_back(x);
            }
            return fail(IoStatus::TIMEOUT, "timeout on ep 0x" + sysfs::hex(ep, 2) +
                                           " stream " + std::to_string(stream));
        }
        struct pollfd p;
        p.fd = fd_;
        p.events = POLLOUT;
        p.revents = 0;
        poll(&p, 1, (int)(deadline - now));
        if (p.revents & (POLLERR | POLLHUP)) return fail(IoStatus::NO_DEVICE, "device disconnected");
    }
    done = r.actual;
    if (r.status != 0)
        return fail(r.status == -ETIMEDOUT ? IoStatus::TIMEOUT : IoStatus::IO_ERROR, urbErr(r));
    return IoStatus::OK;
}

// -------------------------------------------------- common API -> protocol

IoStatus UsbIoDevice::read(uint64_t addr, uint64_t& value, Width w) {
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    uint8_t b[8] = {0};
    IoStatus st = proto_->transact(*this, USB_OP_READ, w, addr, b, (uint32_t)widthBytes(w), err_);
    value = 0;
    for (size_t i = 0; i < widthBytes(w); ++i) value |= (uint64_t)b[i] << (8 * i);
    return st;
}

IoStatus UsbIoDevice::write(uint64_t addr, uint64_t value, Width w) {
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    uint8_t b[8];
    for (size_t i = 0; i < 8; ++i) b[i] = (uint8_t)(value >> (8 * i));
    return proto_->transact(*this, USB_OP_WRITE, w, addr, b, (uint32_t)widthBytes(w), err_);
}

IoStatus UsbIoDevice::buf_read(uint64_t addr, void* buf, size_t len) {
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    uint8_t* p = static_cast<uint8_t*>(buf);
    size_t chunk = proto_->maxChunk();
    for (size_t off = 0; off < len; off += chunk) {
        uint32_t n = (uint32_t)std::min(chunk, len - off);
        IoStatus st = proto_->transact(*this, USB_OP_BUF_READ, Width::W8, addr + off, p + off, n, err_);
        if (st != IoStatus::OK) return st;
    }
    return IoStatus::OK;
}

IoStatus UsbIoDevice::buf_write(uint64_t addr, const void* buf, size_t len) {
    if (fd_ < 0) return fail(IoStatus::NOT_OPEN, "device not open");
    const uint8_t* p = static_cast<const uint8_t*>(buf);
    size_t chunk = proto_->maxChunk();
    for (size_t off = 0; off < len; off += chunk) {
        uint32_t n = (uint32_t)std::min(chunk, len - off);
        IoStatus st = proto_->transact(*this, USB_OP_BUF_WRITE, Width::W8, addr + off,
                                       const_cast<uint8_t*>(p + off), n, err_);
        if (st != IoStatus::OK) return st;
    }
    return IoStatus::OK;
}

// ---------------------------------------------------------------- UsbBackend

std::vector<DeviceInfo> UsbBackend::enumerate() {
    std::vector<DeviceInfo> out;
    std::vector<UsbSysfsDevice> usb = scanUsb(false);
    for (size_t i = 0; i < usb.size(); ++i) {
        const UsbSysfsDevice& u = usb[i];
        if (u.cls == 0x09) continue;   // hubs: nothing to do IO with
        DeviceInfo d;
        d.transport = Transport::USB;
        d.id = "usb:" + u.name;
        d.name = u.displayName();
        d.vendorId = (uint16_t)u.vid;
        d.productId = (uint16_t)u.pid;
        d.serial = u.serial;
        d.location = u.path;
        d.caps = usbCapabilities(u);
        d.props["devnode"] = u.devNode;
        d.props["busdev"] = std::to_string(u.busnum) + ":" + std::to_string(u.devnum);
        if (u.probe.detected) d.props["also_jtag"] = "jtag:" + u.name;

        // Default IO pipe: first vendor-specific interface with bulk IN + OUT.
        for (size_t f = 0; f < u.interfaces.size() && !d.props.count("io_interface"); ++f) {
            const UsbInterface& itf = u.interfaces[f];
            if (itf.cls != 0xff) continue;
            unsigned in = 0, outEp = 0;
            for (size_t e = 0; e < itf.endpoints.size(); ++e) {
                if (itf.endpoints[e].type != "Bulk") continue;
                if (itf.endpoints[e].direction == "in") { if (!in) in = itf.endpoints[e].address; }
                else if (!outEp) outEp = itf.endpoints[e].address;
            }
            if (in && outEp) {
                d.props["io_interface"] = std::to_string(itf.number);
                d.props["io_ep_in"] = "0x" + sysfs::hex(in, 2);
                d.props["io_ep_out"] = "0x" + sysfs::hex(outEp, 2);
                Capability c;
                c.name = "IO pipe (default)";
                c.detail = "if " + d.props["io_interface"] + ", IN " + d.props["io_ep_in"] +
                           ", OUT " + d.props["io_ep_out"];
                d.caps.push_back(c);
            }
        }
        // Bulk endpoints per interface, so the ep1/ep2 layout is visible in "list".
        for (size_t f = 0; f < u.interfaces.size(); ++f) {
            const UsbInterface& itf = u.interfaces[f];
            std::string eps;
            for (size_t e = 0; e < itf.endpoints.size(); ++e)
                if (itf.endpoints[e].type == "Bulk")
                    eps += (eps.empty() ? "" : " ") + std::string("0x") + sysfs::hex(itf.endpoints[e].address, 2) +
                           "/" + std::to_string(itf.endpoints[e].maxPacket);
            if (!eps.empty()) {
                Capability c;
                c.name = "Bulk eps if" + std::to_string(itf.number);
                c.detail = eps + "  (addr/maxpkt)";
                d.caps.push_back(c);
            }
        }
        out.push_back(d);
    }
    return out;
}

std::unique_ptr<IoDevice> UsbBackend::create(const DeviceInfo& info) {
    return std::unique_ptr<IoDevice>(new UsbIoDevice(info));
}

}  // namespace hwio
