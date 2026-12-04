// usb_sysfs.cpp
#include "usb_sysfs.h"

#include <unistd.h>

#include <algorithm>
#include <cstdio>
#include <set>
#include <sstream>

#include "sysfs_util.h"

namespace hwio {

using namespace sysfs;

std::string UsbSysfsDevice::displayName() const {
    std::string n = product.empty() ? "(no product string)" : product;
    if (!manufacturer.empty()) n = manufacturer + " " + n;
    return n;
}

std::string usbClassName(unsigned cls, unsigned sub) {
    switch (cls) {
        case 0x00: return "Per-interface";
        case 0x01: return "Audio";
        case 0x02: return "CDC Communications";
        case 0x03: return "HID";
        case 0x06: return "Image";
        case 0x07: return "Printer";
        case 0x08: return "Mass Storage";
        case 0x09: return "Hub";
        case 0x0a: return "CDC Data";
        case 0x0b: return "Smart Card";
        case 0x0e: return "Video";
        case 0x10: return "Audio/Video";
        case 0x11: return "Billboard";
        case 0xdc: return "Diagnostic";
        case 0xe0: return "Wireless Controller";
        case 0xef: return "Miscellaneous";
        case 0xfe: return sub == 0x01 ? "Application (DFU)"
                        : sub == 0x03 ? "Application (USBTMC)" : "Application Specific";
        case 0xff: return "Vendor Specific";
        default:   return "Unknown";
    }
}

std::string usbSpeedName(const std::string& mbps) {
    if (mbps == "1.5")   return "Low Speed (1.5 Mb/s)";
    if (mbps == "12")    return "Full Speed (12 Mb/s)";
    if (mbps == "480")   return "High Speed (480 Mb/s)";
    if (mbps == "5000")  return "SuperSpeed (5 Gb/s)";
    if (mbps == "10000") return "SuperSpeed+ (10 Gb/s)";
    if (mbps == "20000") return "SuperSpeed+ 2x2 (20 Gb/s)";
    return mbps.empty() ? "-" : mbps + " Mb/s";
}

// ---------------------------------------------------------------- probes

struct ProbeId { unsigned vid, pid; const char* kind; const char* transports; };

// pid 0xffff = any PID of that vendor.  Extend as needed.
static const ProbeId kKnownProbes[] = {
    {0x1366, 0xffff, "SEGGER J-Link",                "JTAG, SWD"},
    {0x03fd, 0xffff, "Xilinx/AMD Platform Cable",    "JTAG"},
    {0x09fb, 0x6001, "Intel/Altera USB-Blaster",     "JTAG"},
    {0x09fb, 0x6010, "Intel/Altera USB-Blaster II",  "JTAG"},
    {0x09fb, 0x6810, "Intel/Altera USB-Blaster II",  "JTAG"},
    {0x0483, 0x3744, "ST-LINK/V1",                   "SWD, JTAG, SWIM"},
    {0x0483, 0x3748, "ST-LINK/V2",                   "SWD, JTAG, SWIM"},
    {0x0483, 0x374b, "ST-LINK/V2-1",                 "SWD, JTAG, SWIM"},
    {0x0483, 0x374e, "ST-LINK/V3",                   "SWD, JTAG"},
    {0x0483, 0x374f, "ST-LINK/V3",                   "SWD, JTAG"},
    {0x0483, 0x3752, "ST-LINK/V2-1",                 "SWD, JTAG"},
    {0x0483, 0x3753, "ST-LINK/V3",                   "SWD, JTAG"},
    {0x0483, 0x3754, "ST-LINK/V3",                   "SWD, JTAG"},
    {0x0451, 0xbef3, "TI XDS110",                    "JTAG, SWD, cJTAG"},
    {0x0403, 0xa6d0, "TI XDS100v2 (FTDI based)",     "JTAG"},
    {0x1cbe, 0x00fd, "TI Stellaris ICDI",            "JTAG, SWD"},
    {0x15ba, 0xffff, "Olimex ARM-USB-OCD/TINY",      "JTAG"},
    {0x1d50, 0x6018, "Black Magic Probe",            "SWD, JTAG"},
    {0x0d28, 0x0204, "ARM DAPLink / mbed CMSIS-DAP", "SWD, JTAG"},
    {0xc251, 0xffff, "Keil ULINK",                   "JTAG, SWD"},
    {0x1fc9, 0x0090, "NXP LPC-Link2 (CMSIS-DAP)",    "SWD, JTAG"},
    {0x1fc9, 0x0143, "NXP MCU-Link (CMSIS-DAP)",     "SWD, JTAG"},
    {0x1357, 0xffff, "P&E Micro Multilink/OpenSDA",  "JTAG, SWD"},
    {0x2e8a, 0x000c, "Raspberry Pi Debug Probe",     "SWD"},
    {0x03eb, 0x2141, "Microchip Atmel-ICE",          "JTAG, SWD, PDI, UPDI"},
    {0x03eb, 0x2111, "Microchip EDBG",               "SWD, JTAG"},
};

static const char* kDebugKeywords[] = {
    "CMSIS-DAP", "JTAG", "SWD", "J-LINK", "ST-LINK", "BLASTER",
    "DEBUG PROBE", "DEBUGGER", "XDS1", "DAPLINK", "OPENOCD",
};

static bool isFtdiMpsse(unsigned vid, unsigned pid) {
    return vid == 0x0403 && (pid == 0x6010 || pid == 0x6011 || pid == 0x6014 || pid == 0x6048);
}

static void detectProbe(UsbSysfsDevice& d) {
    DebugProbe& g = d.probe;

    for (size_t i = 0; i < sizeof(kKnownProbes) / sizeof(kKnownProbes[0]); ++i) {
        const ProbeId& p = kKnownProbes[i];
        if (p.vid == d.vid && (p.pid == 0xffff || p.pid == d.pid)) {
            g.detected = true;
            g.confidence = "KNOWN";
            g.kind = p.kind;
            g.transports = p.transports;
            g.evidence.push_back("VID:PID " + hex(d.vid, 4) + ":" + hex(d.pid, 4) + " in known-probe table");
            break;
        }
    }

    std::vector<std::pair<std::string, std::string> > strs;
    strs.push_back(std::make_pair(std::string("product"), d.product));
    strs.push_back(std::make_pair(std::string("manufacturer"), d.manufacturer));
    for (size_t i = 0; i < d.interfaces.size(); ++i)
        strs.push_back(std::make_pair("interface " + d.interfaces[i].name, d.interfaces[i].label));

    for (size_t s = 0; s < strs.size(); ++s) {
        if (strs[s].second.empty()) continue;
        for (size_t k = 0; k < sizeof(kDebugKeywords) / sizeof(kDebugKeywords[0]); ++k) {
            if (containsCI(strs[s].second, kDebugKeywords[k])) {
                if (!g.detected) { g.detected = true; g.confidence = "STRONG"; }
                g.evidence.push_back(strs[s].first + " \"" + strs[s].second + "\" contains \"" +
                                     kDebugKeywords[k] + "\"");
                break;
            }
        }
    }

    for (size_t i = 0; i < d.interfaces.size(); ++i) {
        const UsbInterface& f = d.interfaces[i];
        if (!containsCI(f.label, "CMSIS-DAP")) continue;
        std::string ver = f.cls == 0xff ? "CMSIS-DAP v2 (bulk)"
                        : f.cls == 0x03 ? "CMSIS-DAP v1 (HID)" : "CMSIS-DAP";
        if (g.kind.empty()) g.kind = ver;
        else if (!containsCI(g.kind, "CMSIS-DAP")) g.kind += " / " + ver;
        if (g.transports.empty()) g.transports = "SWD, JTAG";
    }

    if (isFtdiMpsse(d.vid, d.pid)) {
        if (!g.detected) {
            g.detected = true;
            g.confidence = "POSSIBLE";
            g.kind = "FTDI MPSSE bridge (generic JTAG/SPI/I2C)";
            g.transports = "JTAG (MPSSE), SPI, I2C, UART";
        }
        std::string chans;
        for (size_t i = 0; i < d.interfaces.size(); ++i) {
            const UsbInterface& f = d.interfaces[i];
            if (f.number > 1) continue;   // only channels A/B have MPSSE
            chans += std::string(chans.empty() ? "" : ", ") + (char)('A' + f.number) + "=" +
                     (f.driver.empty() ? "free" : "bound to " + f.driver);
        }
        g.evidence.push_back("FTDI MPSSE chip; channels: " + (chans.empty() ? "-" : chans));
        if (containsCI(d.manufacturer, "Digilent"))
            g.evidence.push_back("manufacturer Digilent (FPGA board JTAG)");
    }
    if (g.detected && g.transports.empty()) g.transports = "unknown";
}

// ----------------------------------------------------------------- scan

static void findNodes(const std::string& dir, const std::string& parent, int depth,
                      std::set<std::string>& out) {
    if (depth > 6) return;
    std::vector<std::string> kids = listDir(dir);
    for (size_t i = 0; i < kids.size(); ++i) {
        const std::string& k = kids[i];
        std::string p = dir + "/" + k;
        if (!isRealDir(p) || startsWith(k, "ep_") || k == "power") continue;
        if (startsWith(k, "ttyUSB") || startsWith(k, "ttyACM")) out.insert("/dev/" + k);
        else if (parent == "tty" || parent == "hidraw" || parent == "video4linux" ||
                 parent == "block" || parent == "usbmisc") out.insert("/dev/" + k);
        else if (parent == "net") out.insert("net:" + k);
        findNodes(p, k, depth + 1, out);
    }
}

static UsbInterface readInterface(const std::string& path, const std::string& name) {
    UsbInterface f;
    f.name   = name;
    f.number = (unsigned)hexVal(readAttr(path + "/bInterfaceNumber"));
    f.alt    = (unsigned)hexVal(readAttr(path + "/bAlternateSetting"));
    f.cls    = (unsigned)hexVal(readAttr(path + "/bInterfaceClass"));
    f.sub    = (unsigned)hexVal(readAttr(path + "/bInterfaceSubClass"));
    f.proto  = (unsigned)hexVal(readAttr(path + "/bInterfaceProtocol"));
    f.label  = readAttr(path + "/interface");
    f.driver = linkBase(path + "/driver");
    std::vector<std::string> kids = listDir(path);
    for (size_t i = 0; i < kids.size(); ++i) {
        if (!startsWith(kids[i], "ep_")) continue;
        std::string ep = path + "/" + kids[i];
        UsbEndpoint e;
        e.address   = (unsigned)hexVal(readAttr(ep + "/bEndpointAddress"), hexVal(kids[i].substr(3)));
        e.type      = readAttr(ep + "/type");
        e.direction = readAttr(ep + "/direction");
        e.maxPacket = (unsigned)hexVal(readAttr(ep + "/wMaxPacketSize"));
        f.endpoints.push_back(e);
    }
    std::set<std::string> nodes;
    findNodes(path, name, 0, nodes);
    f.nodes.assign(nodes.begin(), nodes.end());
    return f;
}

static bool readDevice(const std::string& base, const std::string& name, UsbSysfsDevice& d) {
    std::string p = base + "/" + name;
    std::string vid = readAttr(p + "/idVendor");
    if (vid.empty()) return false;
    d.name = name;
    d.path = p;
    d.vid = (unsigned)hexVal(vid);
    d.pid = (unsigned)hexVal(readAttr(p + "/idProduct"));
    d.manufacturer = readAttr(p + "/manufacturer");
    d.product      = readAttr(p + "/product");
    d.serial       = readAttr(p + "/serial");
    d.speed        = readAttr(p + "/speed");
    d.version      = readAttr(p + "/version");
    d.bcdDevice    = readAttr(p + "/bcdDevice");
    d.cls   = (unsigned)hexVal(readAttr(p + "/bDeviceClass"));
    d.sub   = (unsigned)hexVal(readAttr(p + "/bDeviceSubClass"));
    d.proto = (unsigned)hexVal(readAttr(p + "/bDeviceProtocol"));
    d.busnum = decVal(readAttr(p + "/busnum"));
    d.devnum = decVal(readAttr(p + "/devnum"));
    d.maxPower = readAttr(p + "/bMaxPower");
    d.bmAttributes = (unsigned)hexVal(readAttr(p + "/bmAttributes"));
    d.maxChild = decVal(readAttr(p + "/maxchild"), 0);
    d.isRootHub = startsWith(name, "usb");

    if (d.busnum >= 0 && d.devnum >= 0) {
        char b[64];
        snprintf(b, sizeof(b), "/dev/bus/usb/%03ld/%03ld", d.busnum, d.devnum);
        d.devNode = b;
        if (!exists(b))                           d.access = "node not present";
        else if (access(b, R_OK | W_OK) == 0)     d.access = "read/write OK";
        else if (access(b, R_OK) == 0)            d.access = "read-only (needs udev rule)";
        else                                      d.access = "no access (udev rule or root)";
    }

    std::vector<std::string> kids = listDir(p);
    for (size_t i = 0; i < kids.size(); ++i)
        if (startsWith(kids[i], name + ":") && isRealDir(p + "/" + kids[i]))
            d.interfaces.push_back(readInterface(p + "/" + kids[i], kids[i]));

    detectProbe(d);
    return true;
}

static bool usbLess(const UsbSysfsDevice& a, const UsbSysfsDevice& b) {
    if (a.busnum != b.busnum) return a.busnum < b.busnum;
    if (a.isRootHub != b.isRootHub) return a.isRootHub;
    return a.name < b.name;
}

std::vector<UsbSysfsDevice> scanUsb(bool includeRootHubs) {
    std::vector<UsbSysfsDevice> out;
    std::string base = root() + "/bus/usb/devices";
    std::vector<std::string> entries = listDir(base);
    for (size_t i = 0; i < entries.size(); ++i) {
        if (entries[i].find(':') != std::string::npos) continue;   // interface entry
        UsbSysfsDevice d;
        if (!readDevice(base, entries[i], d)) continue;
        if (d.isRootHub && !includeRootHubs) continue;
        out.push_back(d);
    }
    std::sort(out.begin(), out.end(), usbLess);
    return out;
}

std::vector<Capability> usbCapabilities(const UsbSysfsDevice& d) {
    std::vector<Capability> caps;
    std::set<std::string> seen;
    #define CAP(n, det) do { if (seen.insert(n).second) { Capability c; c.name = n; c.detail = det; caps.push_back(c); } } while (0)

    CAP("Speed", usbSpeedName(d.speed) + (d.version.empty() ? "" : ", USB " + d.version));
    CAP("Device class", usbClassName(d.cls, d.sub));
    if (d.cls == 0x09 || d.maxChild > 0) {
        std::ostringstream o; o << d.maxChild << " downstream ports";
        CAP("Hub", o.str());
    }
    for (size_t i = 0; i < d.interfaces.size(); ++i) {
        const UsbInterface& f = d.interfaces[i];
        bool bulkIn = false, bulkOut = false;
        for (size_t e = 0; e < f.endpoints.size(); ++e) {
            if (f.endpoints[e].type != "Bulk") continue;
            if (f.endpoints[e].direction == "in") bulkIn = true; else bulkOut = true;
        }
        switch (f.cls) {
            case 0x01: CAP("Audio", ""); break;
            case 0x02:
                if (f.sub == 0x02) CAP("Virtual serial (CDC-ACM)", "");
                else CAP("CDC communications", "");
                break;
            case 0x03: CAP("HID", f.proto == 1 ? "keyboard" : f.proto == 2 ? "mouse" : "generic"); break;
            case 0x08: CAP("Mass storage", ""); break;
            case 0x0e: CAP("Video (UVC)", ""); break;
            case 0xe0: CAP("Wireless", ""); break;
            case 0xfe:
                if (f.sub == 0x01) CAP("Firmware update (DFU)", "");
                else if (f.sub == 0x03) CAP("Test & measurement (USBTMC)", "");
                break;
            case 0xff:
                if (bulkIn && bulkOut) CAP("Vendor bulk IO pipe", "interface " + f.name);
                else CAP("Vendor-specific interface", f.name);
                break;
            default: break;
        }
        if (f.driver == "ftdi_sio" || f.driver == "cp210x" || f.driver == "ch341" ||
            f.driver == "pl2303" || f.driver == "cdc_acm")
            CAP("USB-UART bridge", f.driver);
        for (size_t n = 0; n < f.nodes.size(); ++n) CAP("Node " + f.nodes[n], f.name);
    }
    std::string pw = (d.bmAttributes & 0x40) ? "self-powered" : "bus-powered";
    if (!d.maxPower.empty()) pw += ", max " + d.maxPower;
    if (d.bmAttributes & 0x20) pw += ", remote wakeup";
    CAP("Power", pw);
    CAP("Access", d.devNode + " [" + d.access + "]");
    if (d.probe.detected) CAP("Debug probe", d.probe.kind + " (" + d.probe.transports + ")");
    #undef CAP
    return caps;
}

}  // namespace hwio
