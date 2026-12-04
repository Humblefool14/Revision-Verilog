// io_manager.h - common IO API.  All reads/writes go through here and are
// dispatched to the USB / PCIe / JTAG implementation behind the handle.
//
//   hwio::IoManager io;
//   io.registerDefaultBackends();
//   io.enumerate();
//   int h = io.open("pcie:0000:01:00.0", {{"bar", "0"}});
//   uint64_t v;
//   io.read(h, 0x10, v);                  // 32-bit by default
//   io.write(h, 0x10, 0x1);
//   io.buf_read(h, 0x1000, buf, sizeof(buf));
//   io.close(h);
#pragma once

#include <memory>
#include <mutex>
#include <string>
#include <vector>
#include <map>

#include "io_device.h"

namespace hwio {

typedef int Handle;   // < 0 means invalid

struct IoStats {
    uint64_t reads = 0, writes = 0;
    uint64_t bytesRead = 0, bytesWritten = 0;
    uint64_t errors = 0;
};

class IoManager {
public:
    IoManager() {}
    ~IoManager();

    // ---- backends
    void registerBackend(std::unique_ptr<IoBackend> backend);
    void registerDefaultBackends();          // USB + PCIe + JTAG

    // ---- discovery
    size_t enumerate();                      // repopulates device list
    size_t enumerate(Transport only);
    const std::vector<DeviceInfo>& devices() const { return devices_; }
    const DeviceInfo* find(const std::string& id) const;

    // ---- session
    Handle open(size_t index, const IoOptions& opts = IoOptions());
    Handle open(const std::string& id, const IoOptions& opts = IoOptions());
    IoStatus close(Handle h);
    void closeAll();

    // ---- common IO API
    IoStatus read(Handle h, uint64_t addr, uint64_t& value, Width w = Width::W32);
    IoStatus write(Handle h, uint64_t addr, uint64_t value, Width w = Width::W32);
    IoStatus buf_read(Handle h, uint64_t addr, void* buf, size_t len);
    IoStatus buf_write(Handle h, uint64_t addr, const void* buf, size_t len);

    // convenience
    IoStatus read32(Handle h, uint64_t addr, uint32_t& v);
    IoStatus write32(Handle h, uint64_t addr, uint32_t v);

    // ---- diagnostics
    std::string lastError(Handle h) const;
    IoStats stats(Handle h) const;
    const DeviceInfo* info(Handle h) const;
    // Transport-specific extensions (e.g. USB streams): dynamic_cast the result.
    // Not locked - do not mix with common-API calls on the same handle from other threads.
    IoDevice* device(Handle h);
    void setTrace(bool on) { trace_ = on; }

private:
    struct Session {
        std::unique_ptr<IoDevice> dev;
        std::unique_ptr<std::mutex> lock;
        IoStats stats;
        std::string err;
    };

    Session* session(Handle h);
    const Session* session(Handle h) const;
    IoStatus finish(Session* s, const char* op, uint64_t addr, size_t len, IoStatus st,
                    const char* reject = NULL);

    std::vector<std::unique_ptr<IoBackend> > backends_;
    std::vector<DeviceInfo> devices_;
    std::map<Handle, Session> sessions_;
    mutable std::mutex mtx_;
    Handle next_ = 1;
    bool trace_ = false;
};

}  // namespace hwio
