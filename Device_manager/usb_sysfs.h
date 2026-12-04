// usb_sysfs.h - USB discovery from /sys/bus/usb/devices.
// Shared by the USB backend (raw device IO) and the JTAG backend (probe detection).
#pragma once

#include <string>
#include <vector>

#include "io_types.h"

namespace hwio {

struct UsbEndpoint {
    unsigned address = 0;
    std::string type;        // Bulk / Interrupt / Isoc / Control
    std::string direction;   // in / out
    unsigned maxPacket = 0;
};

struct UsbInterface {
    std::string name;        // 1-1.2:1.0
    unsigned number = 0, alt = 0;
    unsigned cls = 0, sub = 0, proto = 0;
    std::string label;
    std::string driver;
    std::vector<UsbEndpoint> endpoints;
    std::vector<std::string> nodes;   // /dev/ttyUSB0, net:eth1, ...
};

struct DebugProbe {
    bool detected = false;
    std::string confidence;  // KNOWN / STRONG / POSSIBLE
    std::string kind;
    std::string transports;
    std::vector<std::string> evidence;
};

struct UsbSysfsDevice {
    std::string name, path;
    unsigned vid = 0, pid = 0;
    std::string manufacturer, product, serial;
    std::string speed, version, bcdDevice;
    unsigned cls = 0, sub = 0, proto = 0;
    long busnum = -1, devnum = -1;
    std::string maxPower;
    unsigned bmAttributes = 0;
    long maxChild = 0;
    std::string devNode, access;
    bool isRootHub = false;
    std::vector<UsbInterface> interfaces;
    DebugProbe probe;

    std::string displayName() const;
};

std::vector<UsbSysfsDevice> scanUsb(bool includeRootHubs);
std::string usbClassName(unsigned cls, unsigned sub);
std::string usbSpeedName(const std::string& mbps);
std::vector<Capability> usbCapabilities(const UsbSysfsDevice& d);

}  // namespace hwio
