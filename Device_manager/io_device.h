// io_device.h - the one interface every transport implements.
//
// The IoManager only ever talks to IoDevice / IoBackend.  Adding a new
// transport (I2C, SPI, Ethernet, ...) = implement these two classes and
// register the backend; no change to callers.
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "io_types.h"

namespace hwio {

class IoDevice {
public:
    explicit IoDevice(const DeviceInfo& info) : info_(info) {}
    virtual ~IoDevice() {}

    virtual IoStatus open(const IoOptions& opts) = 0;
    virtual void close() = 0;
    virtual bool isOpen() const = 0;

    // Single register access.  Value is little-endian, right-aligned.
    virtual IoStatus read(uint64_t addr, uint64_t& value, Width w) = 0;
    virtual IoStatus write(uint64_t addr, uint64_t value, Width w) = 0;

    // Block access.  Backends chunk internally as needed.
    virtual IoStatus buf_read(uint64_t addr, void* buf, size_t len) = 0;
    virtual IoStatus buf_write(uint64_t addr, const void* buf, size_t len) = 0;

    const DeviceInfo& info() const { return info_; }
    const std::string& lastError() const { return err_; }

protected:
    IoStatus fail(IoStatus s, const std::string& msg) { err_ = msg; return s; }

    DeviceInfo info_;
    std::string err_;
};

class IoBackend {
public:
    virtual ~IoBackend() {}
    virtual Transport transport() const = 0;
    virtual std::vector<DeviceInfo> enumerate() = 0;
    virtual std::unique_ptr<IoDevice> create(const DeviceInfo& info) = 0;
};

}  // namespace hwio
