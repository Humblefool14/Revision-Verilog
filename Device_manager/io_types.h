// io_types.h - common types shared by the IO manager and every transport.
#pragma once

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>

namespace hwio {

enum class Transport { USB, PCIE, JTAG };

enum class IoStatus {
    OK = 0,
    NOT_OPEN,
    NOT_SUPPORTED,
    INVALID_ARG,
    OUT_OF_RANGE,
    ACCESS_DENIED,
    TIMEOUT,
    IO_ERROR,
    NO_DEVICE,
    PROTOCOL_ERROR,
};

// Access width for single register read/write.
enum class Width : uint8_t { W8 = 1, W16 = 2, W32 = 4, W64 = 8 };

inline size_t widthBytes(Width w) { return static_cast<size_t>(w); }

inline const char* transportName(Transport t) {
    switch (t) {
        case Transport::USB:  return "USB";
        case Transport::PCIE: return "PCIe";
        case Transport::JTAG: return "JTAG";
    }
    return "?";
}

inline const char* statusName(IoStatus s) {
    switch (s) {
        case IoStatus::OK:             return "OK";
        case IoStatus::NOT_OPEN:       return "NOT_OPEN";
        case IoStatus::NOT_SUPPORTED:  return "NOT_SUPPORTED";
        case IoStatus::INVALID_ARG:    return "INVALID_ARG";
        case IoStatus::OUT_OF_RANGE:   return "OUT_OF_RANGE";
        case IoStatus::ACCESS_DENIED:  return "ACCESS_DENIED";
        case IoStatus::TIMEOUT:        return "TIMEOUT";
        case IoStatus::IO_ERROR:       return "IO_ERROR";
        case IoStatus::NO_DEVICE:      return "NO_DEVICE";
        case IoStatus::PROTOCOL_ERROR: return "PROTOCOL_ERROR";
    }
    return "?";
}

// One line of "what this device can do", shown in the device list.
struct Capability {
    std::string name;
    std::string detail;
};

// Transport-neutral description of a discovered device.
struct DeviceInfo {
    Transport transport = Transport::USB;
    std::string id;          // unique: "usb:1-1.2", "pcie:0000:01:00.0", "jtag:1-3"
    std::string name;        // human readable
    uint16_t vendorId = 0;
    uint16_t productId = 0;
    std::string serial;
    std::string location;    // sysfs path
    std::vector<Capability> caps;
    std::map<std::string, std::string> props;  // backend-specific key/values
};

// Open-time options, e.g. {"bar","2"} for PCIe, {"openocd","127.0.0.1:6666"} for JTAG.
typedef std::map<std::string, std::string> IoOptions;

inline std::string optStr(const IoOptions& o, const std::string& k, const std::string& def = "") {
    IoOptions::const_iterator it = o.find(k);
    return it == o.end() ? def : it->second;
}

inline uint64_t optNum(const IoOptions& o, const std::string& k, uint64_t def) {
    IoOptions::const_iterator it = o.find(k);
    if (it == o.end() || it->second.empty()) return def;
    return strtoull(it->second.c_str(), NULL, 0);   // accepts 0x.., decimal
}

}  // namespace hwio
