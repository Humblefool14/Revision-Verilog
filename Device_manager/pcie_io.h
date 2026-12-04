// pcie_io.h - PCIe transport: MMIO via mmap of /sys/bus/pci/devices/<bdf>/resourceN.
// Address = byte offset inside the selected BAR.  Needs root (or CAP_SYS_ADMIN)
// and the device memory decode enabled (driver bound or "enable" set to 1).
#pragma once

#include <memory>
#include <vector>

#include "io_device.h"

namespace hwio {

struct PciBar {
    int index = -1;
    uint64_t start = 0, size = 0;
    bool io = false, mem = false, prefetch = false, is64 = false;
};

class PcieIoDevice : public IoDevice {
public:
    explicit PcieIoDevice(const DeviceInfo& info) : IoDevice(info) {}
    ~PcieIoDevice() override { close(); }

    // Options: bar=<n> (default: first memory BAR)   wc=1 (use resourceN_wc)
    IoStatus open(const IoOptions& opts) override;
    void close() override;
    bool isOpen() const override { return base_ != NULL; }

    IoStatus read(uint64_t addr, uint64_t& value, Width w) override;
    IoStatus write(uint64_t addr, uint64_t value, Width w) override;
    IoStatus buf_read(uint64_t addr, void* buf, size_t len) override;
    IoStatus buf_write(uint64_t addr, const void* buf, size_t len) override;

private:
    IoStatus check(uint64_t addr, size_t len);

    int fd_ = -1;
    volatile uint8_t* base_ = NULL;
    size_t size_ = 0;
};

class PcieBackend : public IoBackend {
public:
    Transport transport() const override { return Transport::PCIE; }
    std::vector<DeviceInfo> enumerate() override;
    std::unique_ptr<IoDevice> create(const DeviceInfo& info) override;
};

std::vector<PciBar> readPciBars(const std::string& devPath);

}  // namespace hwio
