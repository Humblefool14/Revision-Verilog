// main.cpp - hwio_tool: list devices and do IO through the common IoManager API.
//
//   hwio_tool list  [--transport usb|pcie|jtag] [--vid XXXX] [--brief]
//   hwio_tool read  <dev> <addr> [--width 8|16|32|64] [-o key=val ...]
//   hwio_tool write <dev> <addr> <value> [--width ...] [-o key=val ...]
//   hwio_tool dump  <dev> <addr> <len> [-o key=val ...]
//   hwio_tool fill  <dev> <addr> <len> <byte> [-o key=val ...]
//   hwio_tool usbstream <dev> [--streams N] [--size N] [--addr A] [--stride S]
//                       [--iters K] [--no-mixed] [-o key=val ...]
//       Ara zero-stream (N=0) / multi-stream validation, see usb_stream_test.h
//
//   <dev>  = index from "list" or a device id (usb:1-2, pcie:0000:01:00.0, jtag:1-3)
//   common : --root PATH (sysfs root, for testing)  --trace
//   -o examples: bar=2  wc=1  openocd=127.0.0.1:6666  target=cpu0  detach=1  ep_in=0x81
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include "ara_protocol.h"
#include "io_manager.h"
#include "sysfs_util.h"
#include "usb_io.h"
#include "usb_stream_test.h"

using namespace hwio;

static void usage() {
    fprintf(stderr,
        "usage: hwio_tool list  [--transport usb|pcie|jtag] [--vid XXXX] [--brief]\n"
        "       hwio_tool read  <dev> <addr> [--width 8|16|32|64] [-o key=val]...\n"
        "       hwio_tool write <dev> <addr> <value> [--width N] [-o key=val]...\n"
        "       hwio_tool dump  <dev> <addr> <len> [-o key=val]...\n"
        "       hwio_tool fill  <dev> <addr> <len> <byte> [-o key=val]...\n"
        "       hwio_tool usbstream <dev> [--streams N] [--size N] [--addr A] [--stride S]\n"
        "                           [--iters K] [--no-mixed] [-o key=val]...\n"
        "common: --root PATH  --trace\n");
}

static uint64_t num(const std::string& s) { return strtoull(s.c_str(), NULL, 0); }

static void printList(const std::vector<DeviceInfo>& devs, bool brief) {
    printf("\n%-3s %-5s %-9s %-26s %s\n", "#", "Type", "VID:PID", "Id", "Name");
    printf("%s\n", std::string(96, '-').c_str());
    for (size_t i = 0; i < devs.size(); ++i) {
        const DeviceInfo& d = devs[i];
        printf("%-3zu %-5s %s:%s %-26s %s\n", i, transportName(d.transport),
               sysfs::hex(d.vendorId, 4).c_str(), sysfs::hex(d.productId, 4).c_str(),
               d.id.c_str(), d.name.c_str());
    }
    if (brief) return;
    for (size_t i = 0; i < devs.size(); ++i) {
        const DeviceInfo& d = devs[i];
        printf("\n=== [%zu] %s  %s\n", i, transportName(d.transport), d.name.c_str());
        printf("    id       : %s\n", d.id.c_str());
        printf("    location : %s\n", d.location.c_str());
        if (!d.serial.empty()) printf("    serial   : %s\n", d.serial.c_str());
        for (size_t c = 0; c < d.caps.size(); ++c)
            printf("    + %-26s %s\n", d.caps[c].name.c_str(), d.caps[c].detail.c_str());
    }
}

static void hexdump(uint64_t addr, const uint8_t* p, size_t n) {
    for (size_t i = 0; i < n; i += 16) {
        printf("%08llx: ", (unsigned long long)(addr + i));
        for (size_t j = 0; j < 16; ++j)
            if (i + j < n) printf("%02x ", p[i + j]); else printf("   ");
        printf(" |");
        for (size_t j = 0; j < 16 && i + j < n; ++j)
            putchar(p[i + j] >= 32 && p[i + j] < 127 ? p[i + j] : '.');
        printf("|\n");
    }
}

int main(int argc, char** argv) {
    if (argc < 2) { usage(); return 1; }
    std::string cmd = argv[1];

    std::vector<std::string> pos;
    IoOptions opts;
    std::string transport;
    long vid = -1;
    unsigned width = 32;
    bool brief = false, trace = false;
    StreamTestConfig stc;

    for (int i = 2; i < argc; ++i) {
        std::string a = argv[i];
        bool hasNext = i + 1 < argc;
        if (a == "--root" && hasNext)            sysfs::setRoot(argv[++i]);
        else if (a == "--transport" && hasNext)  transport = argv[++i];
        else if (a == "--vid" && hasNext)        vid = (long)strtoul(argv[++i], NULL, 16);
        else if (a == "--width" && hasNext)      width = (unsigned)atoi(argv[++i]);
        else if (a == "-o" && hasNext) {
            std::string kv = argv[++i];
            size_t eq = kv.find('=');
            if (eq == std::string::npos) { usage(); return 1; }
            opts[kv.substr(0, eq)] = kv.substr(eq + 1);
        }
        else if (a == "--streams" && hasNext)    stc.streams = (unsigned)num(argv[++i]);
        else if (a == "--size" && hasNext)       stc.size = (uint32_t)num(argv[++i]);
        else if (a == "--addr" && hasNext)       stc.addr = num(argv[++i]);
        else if (a == "--stride" && hasNext)     stc.stride = num(argv[++i]);
        else if (a == "--iters" && hasNext)      stc.iters = (unsigned)num(argv[++i]);
        else if (a == "--seed" && hasNext)       stc.seed = (uint32_t)num(argv[++i]);
        else if (a == "--no-mixed")              stc.mixed = false;
        else if (a == "--keep-going")            stc.stopOnError = false;
        else if (a == "--brief") brief = true;
        else if (a == "--trace") trace = true;
        else if (!a.empty() && a[0] == '-' && a.size() > 1 && !isdigit((unsigned char)a[1])) { usage(); return 1; }
        else pos.push_back(a);
    }

    IoManager io;
    io.setTrace(trace);
    io.registerDefaultBackends();
    if (transport == "usb")       io.enumerate(Transport::USB);
    else if (transport == "pcie") io.enumerate(Transport::PCIE);
    else if (transport == "jtag") io.enumerate(Transport::JTAG);
    else                          io.enumerate();

    if (cmd == "list") {
        std::vector<DeviceInfo> devs;
        for (size_t i = 0; i < io.devices().size(); ++i)
            if (vid < 0 || io.devices()[i].vendorId == (uint16_t)vid) devs.push_back(io.devices()[i]);
        printList(devs, brief);
        size_t n[3] = {0, 0, 0};
        for (size_t i = 0; i < devs.size(); ++i) n[(int)devs[i].transport]++;
        printf("\nTotal: %zu  (USB %zu, PCIe %zu, JTAG %zu)\n", devs.size(), n[0], n[1], n[2]);
        return 0;
    }

    if (cmd == "usbstream") {
        if (pos.empty()) { usage(); return 1; }
        opts["protocol"] = "ara";
        if (stc.streams) { if (!opts.count("streams")) opts["streams"] = std::to_string(stc.streams); }
        else opts.erase("streams");
        const std::string& dev = pos[0];
        Handle h = dev.find(':') != std::string::npos ? io.open(dev, opts) : io.open((size_t)atoi(dev.c_str()), opts);
        if (h < 0) { fprintf(stderr, "cannot open device '%s'\n", dev.c_str()); return 2; }
        UsbIoDevice* u = dynamic_cast<UsbIoDevice*>(io.device(h));
        AraCmdProtocol* p = u ? dynamic_cast<AraCmdProtocol*>(u->protocol()) : NULL;
        if (!u || !p) { fprintf(stderr, "usbstream needs a USB device\n"); io.close(h); return 1; }
        StreamTestResult r = runStreamTest(*u, *p, stc, stdout);
        io.close(h);
        return r.pass() ? 0 : 3;
    }

    if (pos.size() < 2) { usage(); return 1; }
    Width w = width == 8 ? Width::W8 : width == 16 ? Width::W16 : width == 64 ? Width::W64 : Width::W32;

    // <dev> is an index or an id
    Handle h = -1;
    const std::string& dev = pos[0];
    if (dev.find(':') != std::string::npos) h = io.open(dev, opts);
    else                                    h = io.open((size_t)atoi(dev.c_str()), opts);
    if (h < 0) { fprintf(stderr, "cannot open device '%s'\n", dev.c_str()); return 2; }

    uint64_t addr = num(pos[1]);
    IoStatus st = IoStatus::INVALID_ARG;

    if (cmd == "read") {
        uint64_t v = 0;
        st = io.read(h, addr, v, w);
        if (st == IoStatus::OK) printf("0x%llx: 0x%0*llx\n", (unsigned long long)addr,
                                       (int)widthBytes(w) * 2, (unsigned long long)v);
    } else if (cmd == "write" && pos.size() >= 3) {
        st = io.write(h, addr, num(pos[2]), w);
    } else if (cmd == "dump" && pos.size() >= 3) {
        std::vector<uint8_t> buf((size_t)num(pos[2]));
        st = io.buf_read(h, addr, buf.data(), buf.size());
        if (st == IoStatus::OK) hexdump(addr, buf.data(), buf.size());
    } else if (cmd == "fill" && pos.size() >= 4) {
        std::vector<uint8_t> buf((size_t)num(pos[2]), (uint8_t)num(pos[3]));
        st = io.buf_write(h, addr, buf.data(), buf.size());
    } else {
        usage();
        io.close(h);
        return 1;
    }

    if (st != IoStatus::OK)
        fprintf(stderr, "%s failed: %s (%s)\n", cmd.c_str(), statusName(st), io.lastError(h).c_str());
    io.close(h);
    return st == IoStatus::OK ? 0 : 3;
}
