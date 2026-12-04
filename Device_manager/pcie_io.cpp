// pcie_io.cpp
#include "pcie_io.h"

#include <errno.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sstream>

#include "sysfs_util.h"

namespace hwio {

using namespace sysfs;

// Linux IORESOURCE_* flags as printed in the sysfs "resource" file.
static const uint64_t kResIo = 0x100, kResMem = 0x200, kResPrefetch = 0x2000, kResMem64 = 0x100000;

std::vector<PciBar> readPciBars(const std::string& devPath) {
    std::vector<PciBar> bars;
    std::vector<std::string> lines = readLines(devPath + "/resource");
    for (size_t i = 0; i < lines.size() && i < 6; ++i) {   // 0..5 = BARs
        unsigned long long s = 0, e = 0, f = 0;
        if (sscanf(lines[i].c_str(), "%llx %llx %llx", &s, &e, &f) != 3) continue;
        if (s == 0 && e == 0) continue;
        PciBar b;
        b.index = (int)i;
        b.start = s;
        b.size = e - s + 1;
        b.io = (f & kResIo) != 0;
        b.mem = (f & kResMem) != 0;
        b.prefetch = (f & kResPrefetch) != 0;
        b.is64 = (f & kResMem64) != 0;
        bars.push_back(b);
    }
    return bars;
}

static std::string pciClassName(uint32_t cls) {
    unsigned base = (cls >> 16) & 0xff, sub = (cls >> 8) & 0xff;
    switch (base) {
        case 0x01: return sub == 0x08 ? "NVMe/Non-volatile memory" : "Mass storage controller";
        case 0x02: return "Network controller";
        case 0x03: return "Display controller";
        case 0x04: return "Multimedia controller";
        case 0x05: return "Memory controller";
        case 0x06: return "Bridge";
        case 0x07: return "Communication controller";
        case 0x08: return "System peripheral";
        case 0x09: return "Input device";
        case 0x0b: return "Processor";
        case 0x0c: return sub == 0x03 ? "USB controller" : "Serial bus controller";
        case 0x0d: return "Wireless controller";
        case 0x0e: return "Intelligent controller";
        case 0x10: return "Encryption controller";
        case 0x11: return "Signal processing controller";
        case 0x12: return "Processing accelerator";
        case 0x13: return "Non-essential instrumentation";
        case 0xff: return "Unassigned (vendor)";
        default:   return "Unclassified";
    }
}

// ------------------------------------------------------------- PcieIoDevice

IoStatus PcieIoDevice::open(const IoOptions& opts) {
    if (base_) return IoStatus::OK;
    std::vector<PciBar> bars = readPciBars(info_.location);
    long want = opts.count("bar") ? (long)optNum(opts, "bar", 0) : -1;

    const PciBar* bar = NULL;
    for (size_t i = 0; i < bars.size(); ++i) {
        if (want >= 0 ? bars[i].index == want : bars[i].mem) { bar = &bars[i]; break; }
    }
    if (!bar) return fail(IoStatus::INVALID_ARG, "requested BAR not present / no memory BAR");
    if (bar->io) return fail(IoStatus::NOT_SUPPORTED, "I/O-port BAR; only memory BARs are mappable");

    std::string file = info_.location + "/resource" + std::to_string(bar->index);
    if (optNum(opts, "wc", 0) && exists(file + "_wc")) file += "_wc";

    fd_ = ::open(file.c_str(), O_RDWR | O_SYNC | O_CLOEXEC);
    if (fd_ < 0)
        return fail(errno == EACCES || errno == EPERM ? IoStatus::ACCESS_DENIED : IoStatus::NO_DEVICE,
                    file + ": " + strerror(errno));
    void* p = mmap(NULL, bar->size, PROT_READ | PROT_WRITE, MAP_SHARED, fd_, 0);
    if (p == MAP_FAILED) {
        std::string e = std::string("mmap ") + file + ": " + strerror(errno);
        ::close(fd_);
        fd_ = -1;
        return fail(IoStatus::IO_ERROR, e);
    }
    base_ = static_cast<volatile uint8_t*>(p);
    size_ = bar->size;
    return IoStatus::OK;
}

void PcieIoDevice::close() {
    if (base_) munmap(const_cast<uint8_t*>(base_), size_);
    if (fd_ >= 0) ::close(fd_);
    base_ = NULL;
    fd_ = -1;
    size_ = 0;
}

IoStatus PcieIoDevice::check(uint64_t addr, size_t len) {
    if (!base_) return fail(IoStatus::NOT_OPEN, "device not open");
    if (addr >= size_ || len > size_ - addr) {
        std::ostringstream o;
        o << "offset 0x" << std::hex << addr << "+0x" << len << " outside BAR (0x" << size_ << ")";
        return fail(IoStatus::OUT_OF_RANGE, o.str());
    }
    return IoStatus::OK;
}

IoStatus PcieIoDevice::read(uint64_t addr, uint64_t& v, Width w) {
    IoStatus st = check(addr, widthBytes(w));
    if (st != IoStatus::OK) return st;
    volatile uint8_t* p = base_ + addr;
    switch (w) {
        case Width::W8:  v = *reinterpret_cast<volatile uint8_t*>(p);  break;
        case Width::W16: v = *reinterpret_cast<volatile uint16_t*>(p); break;
        case Width::W32: v = *reinterpret_cast<volatile uint32_t*>(p); break;
        case Width::W64: v = *reinterpret_cast<volatile uint64_t*>(p); break;
    }
    return IoStatus::OK;
}

IoStatus PcieIoDevice::write(uint64_t addr, uint64_t v, Width w) {
    IoStatus st = check(addr, widthBytes(w));
    if (st != IoStatus::OK) return st;
    volatile uint8_t* p = base_ + addr;
    switch (w) {
        case Width::W8:  *reinterpret_cast<volatile uint8_t*>(p)  = (uint8_t)v;  break;
        case Width::W16: *reinterpret_cast<volatile uint16_t*>(p) = (uint16_t)v; break;
        case Width::W32: *reinterpret_cast<volatile uint32_t*>(p) = (uint32_t)v; break;
        case Width::W64: *reinterpret_cast<volatile uint64_t*>(p) = v;           break;
    }
    return IoStatus::OK;
}

// Block copies use 32-bit accesses on the aligned body (MMIO often rejects
// byte access), with byte accesses only for unaligned head/tail.
IoStatus PcieIoDevice::buf_read(uint64_t addr, void* buf, size_t len) {
    IoStatus st = check(addr, len);
    if (st != IoStatus::OK) return st;
    uint8_t* d = static_cast<uint8_t*>(buf);
    size_t i = 0;
    for (; i < len && ((addr + i) & 3); ++i) d[i] = base_[addr + i];
    for (; i + 4 <= len; i += 4) {
        uint32_t v = *reinterpret_cast<volatile uint32_t*>(base_ + addr + i);
        memcpy(d + i, &v, 4);
    }
    for (; i < len; ++i) d[i] = base_[addr + i];
    return IoStatus::OK;
}

IoStatus PcieIoDevice::buf_write(uint64_t addr, const void* buf, size_t len) {
    IoStatus st = check(addr, len);
    if (st != IoStatus::OK) return st;
    const uint8_t* s = static_cast<const uint8_t*>(buf);
    size_t i = 0;
    for (; i < len && ((addr + i) & 3); ++i) base_[addr + i] = s[i];
    for (; i + 4 <= len; i += 4) {
        uint32_t v;
        memcpy(&v, s + i, 4);
        *reinterpret_cast<volatile uint32_t*>(base_ + addr + i) = v;
    }
    for (; i < len; ++i) base_[addr + i] = s[i];
    return IoStatus::OK;
}

// --------------------------------------------------------------- PcieBackend

std::vector<DeviceInfo> PcieBackend::enumerate() {
    std::vector<DeviceInfo> out;
    std::string base = root() + "/bus/pci/devices";
    std::vector<std::string> bdfs = listDir(base);
    for (size_t i = 0; i < bdfs.size(); ++i) {
        std::string p = base + "/" + bdfs[i];
        std::string vid = readAttr(p + "/vendor");
        if (vid.empty()) continue;
        uint32_t cls = (uint32_t)hexVal(readAttr(p + "/class"));

        DeviceInfo d;
        d.transport = Transport::PCIE;
        d.id = "pcie:" + bdfs[i];
        d.vendorId = (uint16_t)hexVal(vid);
        d.productId = (uint16_t)hexVal(readAttr(p + "/device"));
        d.name = pciClassName(cls) + " [" + hex(d.vendorId, 4) + ":" + hex(d.productId, 4) + "]";
        d.location = p;
        d.props["bdf"] = bdfs[i];
        d.props["class"] = "0x" + hex(cls, 6);

        Capability c;
        #define CAP(n, det) do { c.name = (n); c.detail = (det); d.caps.push_back(c); } while (0)
        CAP("Class", pciClassName(cls) + " (0x" + hex(cls, 6) + ")");
        std::string sv = readAttr(p + "/subsystem_vendor"), sd = readAttr(p + "/subsystem_device");
        if (!sv.empty()) CAP("Subsystem", hex(hexVal(sv), 4) + ":" + hex(hexVal(sd), 4));
        std::string drv = linkBase(p + "/driver");
        CAP("Driver", drv.empty() ? "(none bound)" : drv);
        d.props["driver"] = drv;

        std::string cs = readAttr(p + "/current_link_speed"), cw = readAttr(p + "/current_link_width");
        std::string ms = readAttr(p + "/max_link_speed"),     mw = readAttr(p + "/max_link_width");
        if (!cs.empty()) CAP("Link", cs + " x" + cw + "  (max " + ms + " x" + mw + ")");

        std::vector<PciBar> bars = readPciBars(p);
        int firstMem = -1;
        for (size_t b = 0; b < bars.size(); ++b) {
            const PciBar& r = bars[b];
            if (r.mem && firstMem < 0) firstMem = r.index;
            std::string t = r.io ? "I/O" : std::string(r.is64 ? "MEM64" : "MEM32") +
                                           (r.prefetch ? " prefetchable" : "");
            CAP("BAR" + std::to_string(r.index), t + ", " + sizeStr(r.size) + " @ 0x" + hex(r.start, 0));
        }
        if (firstMem >= 0) d.props["default_bar"] = std::to_string(firstMem);

        size_t msi = listDir(p + "/msi_irqs").size();
        if (msi) CAP("MSI/MSI-X vectors", std::to_string(msi));
        std::string vfs = readAttr(p + "/sriov_totalvfs");
        if (!vfs.empty() && vfs != "0") CAP("SR-IOV", vfs + " VFs (" + readAttr(p + "/sriov_numvfs") + " enabled)");
        std::string numa = readAttr(p + "/numa_node");
        if (!numa.empty() && numa != "-1") CAP("NUMA node", numa);
        std::string grp = linkBase(p + "/iommu_group");
        if (!grp.empty()) CAP("IOMMU group", grp);
        std::string en = readAttr(p + "/enable");
        if (!en.empty()) CAP("Enabled", en == "0" ? "no (MMIO may not decode)" : "yes");
        CAP("Access", access((p + "/resource0").c_str(), R_OK | W_OK) == 0
                          ? "BAR mmap OK" : "BAR mmap needs root");
        #undef CAP
        out.push_back(d);
    }
    return out;
}

std::unique_ptr<IoDevice> PcieBackend::create(const DeviceInfo& info) {
    return std::unique_ptr<IoDevice>(new PcieIoDevice(info));
}

}  // namespace hwio
