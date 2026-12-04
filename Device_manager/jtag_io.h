// jtag_io.h - JTAG/SWD transport.
//
// Discovery: USB debug probes (known VID/PID, descriptor keywords, FTDI MPSSE)
// plus native controllers in /sys/class/jtag.
//
// IO: through OpenOCD's TCL RPC server (default 127.0.0.1:6666).  OpenOCD
// already drives every common adapter (J-Link, ST-LINK, CMSIS-DAP, FTDI,
// XDS110, USB-Blaster, ...), so this backend stays adapter-agnostic.
// Address = target memory address through the selected target's debug AP.
// Needs OpenOCD >= 0.12 (read_memory / write_memory commands).
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "io_device.h"

namespace hwio {

class OpenOcdRpc {
public:
    ~OpenOcdRpc() { close(); }
    IoStatus connect(const std::string& host, int port, unsigned timeoutMs, std::string& err);
    void close();
    bool connected() const { return fd_ >= 0; }
    // Runs a TCL command; returns ERR status if the command raised an error.
    IoStatus run(const std::string& cmd, std::string& result, std::string& err);

private:
    int fd_ = -1;
};

class JtagIoDevice : public IoDevice {
public:
    explicit JtagIoDevice(const DeviceInfo& info) : IoDevice(info) {}
    ~JtagIoDevice() override { close(); }

    // Options: openocd=host:port (default 127.0.0.1:6666)  target=<name>  timeout_ms=5000
    IoStatus open(const IoOptions& opts) override;
    void close() override { rpc_.close(); }
    bool isOpen() const override { return rpc_.connected(); }

    IoStatus read(uint64_t addr, uint64_t& value, Width w) override;
    IoStatus write(uint64_t addr, uint64_t value, Width w) override;
    IoStatus buf_read(uint64_t addr, void* buf, size_t len) override;
    IoStatus buf_write(uint64_t addr, const void* buf, size_t len) override;

private:
    IoStatus readMem(uint64_t addr, unsigned bits, size_t count, std::vector<uint64_t>& vals);
    IoStatus writeMem(uint64_t addr, unsigned bits, const std::vector<uint64_t>& vals);

    OpenOcdRpc rpc_;
};

class JtagBackend : public IoBackend {
public:
    Transport transport() const override { return Transport::JTAG; }
    std::vector<DeviceInfo> enumerate() override;
    std::unique_ptr<IoDevice> create(const DeviceInfo& info) override;
};

}  // namespace hwio
