// usb_jtag_enum.cpp
//
// Vendor-agnostic USB / JTAG device enumerator for Linux (reads sysfs only,
// no libusb needed).  Builds a device list, then prints each device's
// capabilities one after another: descriptors, speed, power, interfaces,
// endpoints, bound kernel drivers, /dev nodes, user access, and whether it
// looks like a JTAG/SWD debug probe (and why).
//
// Build : g++ -std=c++11 -O2 -Wall -o usb_jtag_enum usb_jtag_enum.cpp
// Usage : ./usb_jtag_enum [options] [VID]
//   VID              same as --vid VID (kept for compatibility with old tool)
//   --vid XXXX       only devices with this vendor ID (hex, e.g. 0403)
//   --pid XXXX       only devices with this product ID
//   --jtag           only devices detected as JTAG/SWD/debug probes
//   --hubs           include root hubs (hidden by default)
//   --brief          summary table only
//   --root PATH      sysfs root (default /sys), handy for testing on a copy
//
// Plain C++11 + POSIX on purpose (no std::filesystem) so it builds on older
// toolchains.  ASCII only so it survives copy/paste.

#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
#include <limits.h>

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {

std::string g_root = "/sys";

// ------------------------------------------------------------------ helpers

std::string trim(const std::string& s) {
    size_t b = s.find_first_not_of(" \t\r\n");
    if (b == std::string::npos) return "";
    size_t e = s.find_last_not_of(" \t\r\n");
    return s.substr(b, e - b + 1);
}

std::string readAttr(const std::string& path) {
    std::ifstream f(path.c_str());
    if (!f.is_open()) return "";
    std::string line;
    std::getline(f, line);
    return trim(line);
}

bool exists(const std::string& path) {
    struct stat st;
    return stat(path.c_str(), &st) == 0;
}

// Real directory, NOT following symlinks (sysfs has symlink loops).
bool isRealDir(const std::string& path) {
    struct stat st;
    return lstat(path.c_str(), &st) == 0 && S_ISDIR(st.st_mode);
}

std::vector<std::string> listDir(const std::string& path) {
    std::vector<std::string> out;
    DIR* d = opendir(path.c_str());
    if (!d) return out;
    struct dirent* e;
    while ((e = readdir(d)) != NULL) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
        out.push_back(e->d_name);
    }
    closedir(d);
    std::sort(out.begin(), out.end());
    return out;
}

std::string linkBase(const std::string& path) {
    char buf[PATH_MAX];
    ssize_t n = readlink(path.c_str(), buf, sizeof(buf) - 1);
    if (n <= 0) return "";
    buf[n] = '\0';
    std::string s(buf);
    size_t p = s.find_last_of('/');
    return p == std::string::npos ? s : s.substr(p + 1);
}

std::string upper(std::string s) {
    for (size_t i = 0; i < s.size(); ++i) s[i] = (char)toupper((unsigned char)s[i]);
    return s;
}

bool containsCI(const std::string& hay, const std::string& needle) {
    return upper(hay).find(upper(needle)) != std::string::npos;
}

bool startsWith(const std::string& s, const std::string& p) {
    return s.compare(0, p.size(), p) == 0;
}

unsigned long hexVal(const std::string& s, unsigned long def = 0) {
    if (s.empty()) return def;
    char* end = NULL;
    unsigned long v = strtoul(s.c_str(), &end, 16);
    return (end == s.c_str()) ? def : v;
}

long decVal(const std::string& s, long def = -1) {
    if (s.empty()) return def;
    char* end = NULL;
    long v = strtol(s.c_str(), &end, 10);
    return (end == s.c_str()) ? def : v;
}

std::string hex4(unsigned v) { char b[8]; snprintf(b, sizeof(b), "%04x", v & 0xffff); return b; }
std::string hex2(unsigned v) { char b[8]; snprintf(b, sizeof(b), "%02x", v & 0xff); return b; }

std::string orDash(const std::string& s) { return s.empty() ? "-" : s; }

// ------------------------------------------------------------- data model

struct Endpoint {
    std::string address, type, direction, maxPacket, interval;
};

struct Interface {
    std::string name;          // e.g. 1-1.2:1.0
    unsigned number = 0, alt = 0;
    unsigned cls = 0, sub = 0, proto = 0;
    std::string label;         // iInterface string
    std::string driver;        // bound kernel driver
    std::vector<Endpoint> endpoints;
    std::vector<std::string> nodes;  // /dev nodes, net ifaces, ...
};

struct DebugInfo {
    bool isDebug = false;
    std::string confidence;    // KNOWN / STRONG / POSSIBLE
    std::string kind;
    std::string transports;
    std::vector<std::string> reasons;
};

struct UsbDevice {
    std::string name, path;
    unsigned vid = 0, pid = 0;
    std::string manufacturer, product, serial;
    std::string speed, version, bcdDevice;
    unsigned cls = 0, sub = 0, proto = 0;
    long busnum = -1, devnum = -1;
    std::string maxPower;
    unsigned bmAttributes = 0;
    std::string numConfigs, configValue;
    long maxChild = 0;
    std::string removable, powerControl;
    std::string devNode, access;
    bool isRootHub = false;
    std::vector<Interface> interfaces;
    DebugInfo dbg;
};

// -------------------------------------------------------------- lookups

std::string className(unsigned cls, unsigned sub = 0) {
    switch (cls) {
        case 0x00: return "Per-interface";
        case 0x01: return "Audio";
        case 0x02: return "CDC Communications";
        case 0x03: return "HID";
        case 0x05: return "Physical";
        case 0x06: return "Image";
        case 0x07: return "Printer";
        case 0x08: return "Mass Storage";
        case 0x09: return "Hub";
        case 0x0a: return "CDC Data";
        case 0x0b: return "Smart Card";
        case 0x0d: return "Content Security";
        case 0x0e: return "Video";
        case 0x0f: return "Personal Healthcare";
        case 0x10: return "Audio/Video";
        case 0x11: return "Billboard";
        case 0x12: return "USB-C Bridge";
        case 0xdc: return "Diagnostic";
        case 0xe0: return "Wireless Controller";
        case 0xef: return "Miscellaneous";
        case 0xfe:
            if (sub == 0x01) return "Application (DFU)";
            if (sub == 0x02) return "Application (IrDA)";
            if (sub == 0x03) return "Application (USBTMC)";
            return "Application Specific";
        case 0xff: return "Vendor Specific";
        default:   return "Unknown";
    }
}

std::string speedName(const std::string& mbps) {
    if (mbps == "1.5")   return "Low Speed (1.5 Mb/s)";
    if (mbps == "12")    return "Full Speed (12 Mb/s)";
    if (mbps == "480")   return "High Speed (480 Mb/s)";
    if (mbps == "5000")  return "SuperSpeed (5 Gb/s)";
    if (mbps == "10000") return "SuperSpeed+ (10 Gb/s)";
    if (mbps == "20000") return "SuperSpeed+ 2x2 (20 Gb/s)";
    return mbps.empty() ? "-" : mbps + " Mb/s";
}

// Known debug-probe VID/PID table.  pid 0xffff = any PID of that vendor.
// Extend freely; detection does NOT depend on this table alone.
struct ProbeId { unsigned vid, pid; const char* kind; const char* transports; };

const ProbeId kKnownProbes[] = {
    {0x1366, 0xffff, "SEGGER J-Link",                  "JTAG, SWD"},
    {0x03fd, 0xffff, "Xilinx/AMD Platform Cable",      "JTAG"},
    {0x09fb, 0x6001, "Intel/Altera USB-Blaster",       "JTAG"},
    {0x09fb, 0x6010, "Intel/Altera USB-Blaster II",    "JTAG"},
    {0x09fb, 0x6810, "Intel/Altera USB-Blaster II",    "JTAG"},
    {0x0483, 0x3744, "ST-LINK/V1",                     "SWD, JTAG, SWIM"},
    {0x0483, 0x3748, "ST-LINK/V2",                     "SWD, JTAG, SWIM"},
    {0x0483, 0x374b, "ST-LINK/V2-1",                   "SWD, JTAG, SWIM"},
    {0x0483, 0x374e, "ST-LINK/V3",                     "SWD, JTAG"},
    {0x0483, 0x374f, "ST-LINK/V3",                     "SWD, JTAG"},
    {0x0483, 0x3752, "ST-LINK/V2-1",                   "SWD, JTAG"},
    {0x0483, 0x3753, "ST-LINK/V3",                     "SWD, JTAG"},
    {0x0483, 0x3754, "ST-LINK/V3",                     "SWD, JTAG"},
    {0x0451, 0xbef3, "TI XDS110",                      "JTAG, SWD, cJTAG"},
    {0x0403, 0xa6d0, "TI XDS100v2 (FTDI based)",       "JTAG"},
    {0x1cbe, 0x00fd, "TI Stellaris ICDI",              "JTAG, SWD"},
    {0x15ba, 0xffff, "Olimex ARM-USB-OCD/TINY",        "JTAG"},
    {0x1d50, 0x6018, "Black Magic Probe",              "SWD, JTAG"},
    {0x0d28, 0x0204, "ARM DAPLink / mbed CMSIS-DAP",   "SWD, JTAG"},
    {0xc251, 0xffff, "Keil ULINK",                     "JTAG, SWD"},
    {0x1fc9, 0x0090, "NXP LPC-Link2 (CMSIS-DAP)",      "SWD, JTAG"},
    {0x1fc9, 0x0143, "NXP MCU-Link (CMSIS-DAP)",       "SWD, JTAG"},
    {0x1357, 0xffff, "P&E Micro Multilink/OpenSDA",    "JTAG, SWD"},
    {0x2e8a, 0x000c, "Raspberry Pi Debug Probe",       "SWD"},
    {0x03eb, 0x2141, "Microchip Atmel-ICE",            "JTAG, SWD, PDI, UPDI"},
    {0x03eb, 0x2111, "Microchip EDBG",                 "SWD, JTAG"},
};

// Strings that strongly suggest a debug interface, wherever they appear.
const char* kDebugKeywords[] = {
    "CMSIS-DAP", "JTAG", "SWD", "J-LINK", "ST-LINK", "BLASTER",
    "DEBUG PROBE", "DEBUGGER", "XDS1", "DAPLINK", "OPENOCD",
};

// FTDI chips with MPSSE (can bit-bang JTAG via OpenOCD's ftdi driver).
bool isFtdiMpsse(unsigned vid, unsigned pid) {
    return vid == 0x0403 && (pid == 0x6010 || pid == 0x6011 || pid == 0x6014 ||
                             pid == 0x6048);
}

// ------------------------------------------------------------- discovery

// Collect /dev nodes and network interfaces below an interface directory.
void findNodes(const std::string& dir, const std::string& parentName, int depth,
               std::set<std::string>& out) {
    if (depth > 6) return;
    std::vector<std::string> kids = listDir(dir);
    for (size_t i = 0; i < kids.size(); ++i) {
        const std::string& k = kids[i];
        std::string p = dir + "/" + k;
        if (!isRealDir(p) || startsWith(k, "ep_") || k == "power") continue;

        if (startsWith(k, "ttyUSB") || startsWith(k, "ttyACM") || startsWith(k, "ttyGS"))
            out.insert("/dev/" + k);
        else if (parentName == "tty" || parentName == "hidraw" ||
                 parentName == "video4linux" || parentName == "block" ||
                 parentName == "usbmisc")
            out.insert("/dev/" + k);
        else if (parentName == "net")
            out.insert("net:" + k);
        else if (parentName == "sound" && startsWith(k, "card"))
            out.insert("sound:" + k);

        findNodes(p, k, depth + 1, out);
    }
}

Interface readInterface(const std::string& path, const std::string& name) {
    Interface itf;
    itf.name   = name;
    itf.number = (unsigned)hexVal(readAttr(path + "/bInterfaceNumber"));
    itf.alt    = (unsigned)hexVal(readAttr(path + "/bAlternateSetting"));
    itf.cls    = (unsigned)hexVal(readAttr(path + "/bInterfaceClass"));
    itf.sub    = (unsigned)hexVal(readAttr(path + "/bInterfaceSubClass"));
    itf.proto  = (unsigned)hexVal(readAttr(path + "/bInterfaceProtocol"));
    itf.label  = readAttr(path + "/interface");
    itf.driver = linkBase(path + "/driver");

    std::vector<std::string> kids = listDir(path);
    for (size_t i = 0; i < kids.size(); ++i) {
        if (!startsWith(kids[i], "ep_")) continue;
        std::string ep = path + "/" + kids[i];
        Endpoint e;
        e.address   = readAttr(ep + "/bEndpointAddress");
        e.type      = readAttr(ep + "/type");
        e.direction = readAttr(ep + "/direction");
        e.maxPacket = readAttr(ep + "/wMaxPacketSize");
        e.interval  = readAttr(ep + "/interval");
        itf.endpoints.push_back(e);
    }

    std::set<std::string> nodes;
    findNodes(path, name, 0, nodes);
    itf.nodes.assign(nodes.begin(), nodes.end());
    return itf;
}

void detectDebugProbe(UsbDevice& d) {
    DebugInfo& g = d.dbg;

    // 1) Known VID/PID
    for (size_t i = 0; i < sizeof(kKnownProbes) / sizeof(kKnownProbes[0]); ++i) {
        const ProbeId& p = kKnownProbes[i];
        if (p.vid == d.vid && (p.pid == 0xffff || p.pid == d.pid)) {
            g.isDebug = true;
            g.confidence = "KNOWN";
            g.kind = p.kind;
            g.transports = p.transports;
            g.reasons.push_back("VID:PID " + hex4(d.vid) + ":" + hex4(d.pid) +
                                " is in the known-probe table");
            break;
        }
    }

    // 2) Keyword match on any descriptor string (vendor agnostic)
    std::vector<std::pair<std::string, std::string> > strs;
    strs.push_back(std::make_pair(std::string("product"), d.product));
    strs.push_back(std::make_pair(std::string("manufacturer"), d.manufacturer));
    for (size_t i = 0; i < d.interfaces.size(); ++i)
        strs.push_back(std::make_pair("interface " + d.interfaces[i].name,
                                      d.interfaces[i].label));

    for (size_t s = 0; s < strs.size(); ++s) {
        if (strs[s].second.empty()) continue;
        for (size_t k = 0; k < sizeof(kDebugKeywords) / sizeof(kDebugKeywords[0]); ++k) {
            if (containsCI(strs[s].second, kDebugKeywords[k])) {
                if (!g.isDebug) { g.isDebug = true; g.confidence = "STRONG"; }
                g.reasons.push_back(strs[s].first + " string \"" + strs[s].second +
                                    "\" contains \"" + kDebugKeywords[k] + "\"");
                break;
            }
        }
    }

    // CMSIS-DAP flavour: v2 = vendor-class bulk interface, v1 = HID
    for (size_t i = 0; i < d.interfaces.size(); ++i) {
        const Interface& itf = d.interfaces[i];
        if (!containsCI(itf.label, "CMSIS-DAP")) continue;
        std::string ver = (itf.cls == 0xff) ? "CMSIS-DAP v2 (bulk, WinUSB-style)"
                        : (itf.cls == 0x03) ? "CMSIS-DAP v1 (HID)"
                        : "CMSIS-DAP";
        if (g.kind.empty()) g.kind = ver;
        else if (!containsCI(g.kind, "CMSIS-DAP")) g.kind += " / " + ver;
        else g.reasons.push_back("interface " + itf.name + " is " + ver);
        if (g.transports.empty()) g.transports = "SWD, JTAG";
    }

    // 3) MPSSE-capable FTDI chip: possible JTAG adapter
    if (isFtdiMpsse(d.vid, d.pid)) {
        if (!g.isDebug) {
            g.isDebug = true;
            g.confidence = "POSSIBLE";
            g.kind = "FTDI MPSSE bridge (generic JTAG/SPI/I2C capable)";
            g.transports = "JTAG (via MPSSE), SPI, I2C, UART";
        }
        std::string chans;
        for (size_t i = 0; i < d.interfaces.size(); ++i) {
            const Interface& itf = d.interfaces[i];
            if (itf.number <= 1) {   // channels A/B have MPSSE
                chans += std::string(chans.empty() ? "" : ", ") +
                         (char)('A' + itf.number) + "=" +
                         (itf.driver.empty() ? "unbound (free for OpenOCD)"
                                             : "bound to " + itf.driver);
            }
        }
        g.reasons.push_back("FTDI MPSSE chip; MPSSE channels: " + orDash(chans));
        if (containsCI(d.manufacturer, "Digilent"))
            g.reasons.push_back("manufacturer is Digilent (FPGA board JTAG)");
    }

    if (g.isDebug && g.transports.empty()) g.transports = "unknown (check vendor docs)";
}

bool readDevice(const std::string& base, const std::string& name, UsbDevice& d) {
    std::string path = base + "/" + name;
    std::string vid = readAttr(path + "/idVendor");
    if (vid.empty()) return false;   // not a device node

    d.name = name;
    d.path = path;
    d.vid  = (unsigned)hexVal(vid);
    d.pid  = (unsigned)hexVal(readAttr(path + "/idProduct"));
    d.manufacturer = readAttr(path + "/manufacturer");
    d.product      = readAttr(path + "/product");
    d.serial       = readAttr(path + "/serial");
    d.speed        = readAttr(path + "/speed");
    d.version      = readAttr(path + "/version");
    d.bcdDevice    = readAttr(path + "/bcdDevice");
    d.cls   = (unsigned)hexVal(readAttr(path + "/bDeviceClass"));
    d.sub   = (unsigned)hexVal(readAttr(path + "/bDeviceSubClass"));
    d.proto = (unsigned)hexVal(readAttr(path + "/bDeviceProtocol"));
    d.busnum = decVal(readAttr(path + "/busnum"));
    d.devnum = decVal(readAttr(path + "/devnum"));
    d.maxPower     = readAttr(path + "/bMaxPower");
    d.bmAttributes = (unsigned)hexVal(readAttr(path + "/bmAttributes"));
    d.numConfigs   = readAttr(path + "/bNumConfigurations");
    d.configValue  = readAttr(path + "/bConfigurationValue");
    d.maxChild     = decVal(readAttr(path + "/maxchild"), 0);
    d.removable    = readAttr(path + "/removable");
    d.powerControl = readAttr(path + "/power/control");
    d.isRootHub    = startsWith(name, "usb");

    if (d.busnum >= 0 && d.devnum >= 0) {
        char b[64];
        snprintf(b, sizeof(b), "/dev/bus/usb/%03ld/%03ld", d.busnum, d.devnum);
        d.devNode = b;
        if (!exists(d.devNode))                        d.access = "node not present";
        else if (access(b, R_OK | W_OK) == 0)          d.access = "read/write OK";
        else if (access(b, R_OK) == 0)                 d.access = "read-only (needs udev rule for rw)";
        else                                           d.access = "no access (needs udev rule or root)";
    }

    std::vector<std::string> kids = listDir(path);
    for (size_t i = 0; i < kids.size(); ++i) {
        if (startsWith(kids[i], name + ":") && isRealDir(path + "/" + kids[i]))
            d.interfaces.push_back(readInterface(path + "/" + kids[i], kids[i]));
    }

    detectDebugProbe(d);
    return true;
}

bool deviceLess(const UsbDevice& a, const UsbDevice& b) {
    if (a.busnum != b.busnum) return a.busnum < b.busnum;
    if (a.isRootHub != b.isRootHub) return a.isRootHub;
    return a.name < b.name;
}

// --------------------------------------------------------- capabilities

std::vector<std::string> capabilities(const UsbDevice& d) {
    std::vector<std::string> caps;
    std::set<std::string> seen;
    #define ADD(x) do { std::string _s = (x); if (seen.insert(_s).second) caps.push_back(_s); } while (0)

    if (d.cls == 0x09 || d.maxChild > 0) {
        std::ostringstream o; o << "USB hub, " << d.maxChild << " downstream port(s)";
        ADD(o.str());
    }
    for (size_t i = 0; i < d.interfaces.size(); ++i) {
        const Interface& f = d.interfaces[i];
        bool bulk = false;
        for (size_t e = 0; e < f.endpoints.size(); ++e)
            if (f.endpoints[e].type == "Bulk") bulk = true;

        switch (f.cls) {
            case 0x01: ADD("Audio"); break;
            case 0x02:
                if (f.sub == 0x02) ADD("Virtual serial port (CDC-ACM)");
                else if (f.sub == 0x06 || f.sub == 0x0d) ADD("USB network adapter (CDC-ECM/NCM)");
                else ADD("CDC communications");
                break;
            case 0x03: ADD(f.proto == 1 ? "HID keyboard" : f.proto == 2 ? "HID mouse"
                                                         : "Human Interface Device (HID)"); break;
            case 0x06: ADD("Still image / PTP"); break;
            case 0x07: ADD("Printer"); break;
            case 0x08: ADD("Mass storage"); break;
            case 0x0b: ADD("Smart card reader"); break;
            case 0x0e: ADD("Video (UVC)"); break;
            case 0xe0: ADD(f.sub == 0x01 && f.proto == 0x01 ? "Bluetooth" : "Wireless controller"); break;
            case 0xfe:
                if (f.sub == 0x01) ADD("Firmware update (DFU)");
                else if (f.sub == 0x03) ADD("Test & measurement (USBTMC)");
                else ADD("Application-specific");
                break;
            case 0xff:
                if (bulk) ADD("Vendor-specific bulk data pipe");
                else ADD("Vendor-specific interface");
                break;
            default: break;
        }
        if (f.driver == "ftdi_sio" || f.driver == "cp210x" || f.driver == "ch341" ||
            f.driver == "pl2303"   || f.driver == "cdc_acm")
            ADD("USB-UART bridge (" + f.driver + ")");
        for (size_t n = 0; n < f.nodes.size(); ++n)
            if (startsWith(f.nodes[n], "net:")) ADD("Network interface " + f.nodes[n].substr(4));
    }

    std::string pw = (d.bmAttributes & 0x40) ? "Self-powered" : "Bus-powered";
    if (!d.maxPower.empty()) pw += ", max " + d.maxPower;
    ADD(pw);
    if (d.bmAttributes & 0x20) ADD("Remote wakeup supported");
    if (d.dbg.isDebug) ADD("Debug probe: " + d.dbg.transports);
    #undef ADD
    return caps;
}

// ------------------------------------------------------------- printing

std::string displayName(const UsbDevice& d) {
    std::string n = d.product.empty() ? "(no product string)" : d.product;
    if (!d.manufacturer.empty()) n = d.manufacturer + " " + n;
    return n;
}

void printSummary(const std::vector<UsbDevice>& devs) {
    printf("\n%-3s %-7s %-9s %-10s %-8s %s\n", "#", "Bus:Dev", "VID:PID", "Speed", "Type", "Name");
    printf("%s\n", std::string(78, '-').c_str());
    for (size_t i = 0; i < devs.size(); ++i) {
        const UsbDevice& d = devs[i];
        std::string type = d.dbg.isDebug ? "JTAG/DBG" : (d.cls == 0x09 ? "HUB" : "USB");
        std::string spd = d.speed.empty() ? "-" : d.speed + "M";
        char bd[16];
        snprintf(bd, sizeof(bd), "%03ld:%03ld", d.busnum, d.devnum);
        printf("%-3zu %-7s %s:%s %-10s %-8s %s\n", i + 1, bd, hex4(d.vid).c_str(),
               hex4(d.pid).c_str(), spd.c_str(), type.c_str(), displayName(d).c_str());
    }
}

void printDevice(const UsbDevice& d, size_t idx, size_t total) {
    printf("\n==============================================================================\n");
    printf(" Device %zu of %zu : %s\n", idx, total, displayName(d).c_str());
    printf("==============================================================================\n");
    printf("  sysfs path       : %s\n", d.path.c_str());
    printf("  VID:PID          : %s:%s   (bcdDevice %s)\n", hex4(d.vid).c_str(),
           hex4(d.pid).c_str(), orDash(d.bcdDevice).c_str());
    printf("  Manufacturer     : %s\n", orDash(d.manufacturer).c_str());
    printf("  Product          : %s\n", orDash(d.product).c_str());
    printf("  Serial           : %s\n", orDash(d.serial).c_str());
    printf("  USB version      : %s\n", orDash(d.version).c_str());
    printf("  Speed            : %s\n", speedName(d.speed).c_str());
    printf("  Device class     : %s (%s/%s/%s)\n", className(d.cls, d.sub).c_str(),
           hex2(d.cls).c_str(), hex2(d.sub).c_str(), hex2(d.proto).c_str());
    printf("  Configurations   : %s (active: %s)\n", orDash(d.numConfigs).c_str(),
           orDash(d.configValue).c_str());
    printf("  Removable        : %s\n", orDash(d.removable).c_str());
    printf("  Power control    : %s\n", orDash(d.powerControl).c_str());
    printf("  Device node      : %s  [%s]\n", orDash(d.devNode).c_str(), orDash(d.access).c_str());

    std::vector<std::string> caps = capabilities(d);
    printf("\n  Capabilities:\n");
    for (size_t i = 0; i < caps.size(); ++i) printf("    + %s\n", caps[i].c_str());

    if (d.dbg.isDebug) {
        printf("\n  JTAG / debug probe detection: %s\n", d.dbg.confidence.c_str());
        printf("    Kind           : %s\n", orDash(d.dbg.kind).c_str());
        printf("    Transports     : %s\n", d.dbg.transports.c_str());
        for (size_t i = 0; i < d.dbg.reasons.size(); ++i)
            printf("    Evidence       : %s\n", d.dbg.reasons[i].c_str());
    }

    if (!d.interfaces.empty()) printf("\n  Interfaces (%zu):\n", d.interfaces.size());
    for (size_t i = 0; i < d.interfaces.size(); ++i) {
        const Interface& f = d.interfaces[i];
        printf("    [%u.%u] %-12s class %s (%s/%s/%s)\n", f.number, f.alt, f.name.c_str(),
               className(f.cls, f.sub).c_str(), hex2(f.cls).c_str(),
               hex2(f.sub).c_str(), hex2(f.proto).c_str());
        if (!f.label.empty()) printf("          label   : %s\n", f.label.c_str());
        printf("          driver  : %s\n", f.driver.empty() ? "(none bound)" : f.driver.c_str());
        for (size_t n = 0; n < f.nodes.size(); ++n)
            printf("          node    : %s\n", f.nodes[n].c_str());
        for (size_t e = 0; e < f.endpoints.size(); ++e) {
            const Endpoint& ep = f.endpoints[e];
            printf("          ep 0x%-3s %-9s %-4s maxpkt %-6s interval %s\n",
                   ep.address.c_str(), ep.type.c_str(), ep.direction.c_str(),
                   ep.maxPacket.c_str(), orDash(ep.interval).c_str());
        }
    }
}

// Non-USB JTAG controllers exposed by the kernel (e.g. Aspeed BMC jtag driver).
void printNativeJtag() {
    std::string cls = g_root + "/class/jtag";
    std::vector<std::string> j = listDir(cls);
    if (j.empty()) return;
    printf("\nNative (non-USB) JTAG controllers in %s:\n", cls.c_str());
    for (size_t i = 0; i < j.size(); ++i)
        printf("  /dev/%s  (driver: %s)\n", j[i].c_str(),
               orDash(linkBase(cls + "/" + j[i] + "/device/driver")).c_str());
}

void usage(const char* prog) {
    fprintf(stderr,
        "Usage: %s [--vid XXXX] [--pid XXXX] [--jtag] [--hubs] [--brief] [--root PATH] [VID]\n",
        prog);
}

}  // namespace

int main(int argc, char* argv[]) {
    long wantVid = -1, wantPid = -1;
    bool jtagOnly = false, showHubs = false, brief = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if ((a == "--vid" || a == "--pid" || a == "--root") && i + 1 >= argc) {
            usage(argv[0]); return 1;
        }
        if (a == "--vid")        wantVid = (long)hexVal(argv[++i]);
        else if (a == "--pid")   wantPid = (long)hexVal(argv[++i]);
        else if (a == "--root")  g_root = argv[++i];
        else if (a == "--jtag")  jtagOnly = true;
        else if (a == "--hubs")  showHubs = true;
        else if (a == "--brief") brief = true;
        else if (a == "-h" || a == "--help") { usage(argv[0]); return 0; }
        else if (!a.empty() && a[0] != '-') wantVid = (long)hexVal(a);
        else { usage(argv[0]); return 1; }
    }

    std::string base = g_root + "/bus/usb/devices";
    std::vector<std::string> entries = listDir(base);
    if (entries.empty()) {
        fprintf(stderr, "No USB devices found under %s (is usbcore loaded / sysfs mounted?)\n",
                base.c_str());
    }

    std::vector<UsbDevice> devices;
    for (size_t i = 0; i < entries.size(); ++i) {
        if (entries[i].find(':') != std::string::npos) continue;  // interface, not device
        UsbDevice d;
        if (!readDevice(base, entries[i], d)) continue;
        if (d.isRootHub && !showHubs) continue;
        if (wantVid >= 0 && d.vid != (unsigned)wantVid) continue;
        if (wantPid >= 0 && d.pid != (unsigned)wantPid) continue;
        if (jtagOnly && !d.dbg.isDebug) continue;
        devices.push_back(d);
    }
    std::sort(devices.begin(), devices.end(), deviceLess);

    size_t nDbg = 0;
    for (size_t i = 0; i < devices.size(); ++i) if (devices[i].dbg.isDebug) ++nDbg;

    printf("USB / JTAG device enumeration  (sysfs: %s)\n", base.c_str());
    printSummary(devices);

    if (!brief)
        for (size_t i = 0; i < devices.size(); ++i)
            printDevice(devices[i], i + 1, devices.size());

    printNativeJtag();

    printf("\nTotal devices listed: %zu   (JTAG/debug probes: %zu)\n", devices.size(), nDbg);
    return 0;
}
