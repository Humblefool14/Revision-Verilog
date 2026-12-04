// io_manager.cpp - transport-neutral dispatch, validation, locking, tracing.
#include "io_manager.h"

#include <cstdio>

#include "jtag_io.h"
#include "pcie_io.h"
#include "usb_io.h"

namespace hwio {

IoManager::~IoManager() { closeAll(); }

void IoManager::registerBackend(std::unique_ptr<IoBackend> backend) {
    std::lock_guard<std::mutex> g(mtx_);
    backends_.push_back(std::move(backend));
}

void IoManager::registerDefaultBackends() {
    registerBackend(std::unique_ptr<IoBackend>(new UsbBackend()));
    registerBackend(std::unique_ptr<IoBackend>(new PcieBackend()));
    registerBackend(std::unique_ptr<IoBackend>(new JtagBackend()));
}

size_t IoManager::enumerate() {
    std::lock_guard<std::mutex> g(mtx_);
    devices_.clear();
    for (size_t i = 0; i < backends_.size(); ++i) {
        std::vector<DeviceInfo> d = backends_[i]->enumerate();
        devices_.insert(devices_.end(), d.begin(), d.end());
    }
    return devices_.size();
}

size_t IoManager::enumerate(Transport only) {
    std::lock_guard<std::mutex> g(mtx_);
    devices_.clear();
    for (size_t i = 0; i < backends_.size(); ++i) {
        if (backends_[i]->transport() != only) continue;
        std::vector<DeviceInfo> d = backends_[i]->enumerate();
        devices_.insert(devices_.end(), d.begin(), d.end());
    }
    return devices_.size();
}

const DeviceInfo* IoManager::find(const std::string& id) const {
    for (size_t i = 0; i < devices_.size(); ++i)
        if (devices_[i].id == id) return &devices_[i];
    return NULL;
}

Handle IoManager::open(size_t index, const IoOptions& opts) {
    if (index >= devices_.size()) return -1;
    return open(devices_[index].id, opts);
}

Handle IoManager::open(const std::string& id, const IoOptions& opts) {
    std::lock_guard<std::mutex> g(mtx_);
    const DeviceInfo* di = NULL;
    for (size_t i = 0; i < devices_.size(); ++i)
        if (devices_[i].id == id) di = &devices_[i];
    if (!di) return -1;

    for (size_t i = 0; i < backends_.size(); ++i) {
        if (backends_[i]->transport() != di->transport) continue;
        std::unique_ptr<IoDevice> dev = backends_[i]->create(*di);
        if (!dev) return -1;
        IoStatus st = dev->open(opts);
        if (st != IoStatus::OK) {
            fprintf(stderr, "hwio: open %s failed: %s (%s)\n", id.c_str(),
                    statusName(st), dev->lastError().c_str());
            return -1;
        }
        Handle h = next_++;
        Session& s = sessions_[h];
        s.dev = std::move(dev);
        s.lock.reset(new std::mutex());
        if (trace_) fprintf(stderr, "hwio: [%d] open %s\n", h, id.c_str());
        return h;
    }
    return -1;
}

IoStatus IoManager::close(Handle h) {
    std::lock_guard<std::mutex> g(mtx_);
    std::map<Handle, Session>::iterator it = sessions_.find(h);
    if (it == sessions_.end()) return IoStatus::NOT_OPEN;
    {
        std::lock_guard<std::mutex> dg(*it->second.lock);
        it->second.dev->close();
    }
    sessions_.erase(it);
    if (trace_) fprintf(stderr, "hwio: [%d] close\n", h);
    return IoStatus::OK;
}

void IoManager::closeAll() {
    std::lock_guard<std::mutex> g(mtx_);
    for (std::map<Handle, Session>::iterator it = sessions_.begin(); it != sessions_.end(); ++it)
        it->second.dev->close();
    sessions_.clear();
}

IoManager::Session* IoManager::session(Handle h) {
    std::lock_guard<std::mutex> g(mtx_);
    std::map<Handle, Session>::iterator it = sessions_.find(h);
    return it == sessions_.end() ? NULL : &it->second;
}

const IoManager::Session* IoManager::session(Handle h) const {
    std::lock_guard<std::mutex> g(mtx_);
    std::map<Handle, Session>::const_iterator it = sessions_.find(h);
    return it == sessions_.end() ? NULL : &it->second;
}

IoStatus IoManager::finish(Session* s, const char* op, uint64_t addr, size_t len, IoStatus st,
                           const char* reject) {
    if (st != IoStatus::OK) {
        s->stats.errors++;
        s->err = reject ? reject : s->dev->lastError();
    }
    if (trace_)
        fprintf(stderr, "hwio: %-9s %-22s addr=0x%llx len=%zu -> %s%s%s\n", op,
                s->dev->info().id.c_str(), (unsigned long long)addr, len, statusName(st),
                st == IoStatus::OK ? "" : " : ", st == IoStatus::OK ? "" : s->err.c_str());
    return st;
}

static bool aligned(uint64_t addr, Width w) { return (addr % widthBytes(w)) == 0; }

IoStatus IoManager::read(Handle h, uint64_t addr, uint64_t& value, Width w) {
    Session* s = session(h);
    if (!s) return IoStatus::NOT_OPEN;
    std::lock_guard<std::mutex> g(*s->lock);
    if (!aligned(addr, w)) return finish(s, "read", addr, widthBytes(w), IoStatus::INVALID_ARG, "unaligned read");
    value = 0;
    IoStatus st = s->dev->read(addr, value, w);
    if (st == IoStatus::OK) { s->stats.reads++; s->stats.bytesRead += widthBytes(w); }
    return finish(s, "read", addr, widthBytes(w), st);
}

IoStatus IoManager::write(Handle h, uint64_t addr, uint64_t value, Width w) {
    Session* s = session(h);
    if (!s) return IoStatus::NOT_OPEN;
    std::lock_guard<std::mutex> g(*s->lock);
    if (!aligned(addr, w)) return finish(s, "write", addr, widthBytes(w), IoStatus::INVALID_ARG, "unaligned write");
    IoStatus st = s->dev->write(addr, value, w);
    if (st == IoStatus::OK) { s->stats.writes++; s->stats.bytesWritten += widthBytes(w); }
    return finish(s, "write", addr, widthBytes(w), st);
}

IoStatus IoManager::buf_read(Handle h, uint64_t addr, void* buf, size_t len) {
    Session* s = session(h);
    if (!s) return IoStatus::NOT_OPEN;
    std::lock_guard<std::mutex> g(*s->lock);
    if (!buf || len == 0) return finish(s, "buf_read", addr, len, IoStatus::INVALID_ARG, "null buffer or zero length");
    IoStatus st = s->dev->buf_read(addr, buf, len);
    if (st == IoStatus::OK) { s->stats.reads++; s->stats.bytesRead += len; }
    return finish(s, "buf_read", addr, len, st);
}

IoStatus IoManager::buf_write(Handle h, uint64_t addr, const void* buf, size_t len) {
    Session* s = session(h);
    if (!s) return IoStatus::NOT_OPEN;
    std::lock_guard<std::mutex> g(*s->lock);
    if (!buf || len == 0) return finish(s, "buf_write", addr, len, IoStatus::INVALID_ARG, "null buffer or zero length");
    IoStatus st = s->dev->buf_write(addr, buf, len);
    if (st == IoStatus::OK) { s->stats.writes++; s->stats.bytesWritten += len; }
    return finish(s, "buf_write", addr, len, st);
}

IoStatus IoManager::read32(Handle h, uint64_t addr, uint32_t& v) {
    uint64_t t = 0;
    IoStatus st = read(h, addr, t, Width::W32);
    v = static_cast<uint32_t>(t);
    return st;
}

IoStatus IoManager::write32(Handle h, uint64_t addr, uint32_t v) {
    return write(h, addr, v, Width::W32);
}

std::string IoManager::lastError(Handle h) const {
    const Session* s = session(h);
    return s ? s->err : "invalid handle";
}

IoStats IoManager::stats(Handle h) const {
    const Session* s = session(h);
    return s ? s->stats : IoStats();
}

const DeviceInfo* IoManager::info(Handle h) const {
    const Session* s = session(h);
    return s ? &s->dev->info() : NULL;
}

IoDevice* IoManager::device(Handle h) {
    Session* s = session(h);
    return s ? s->dev.get() : NULL;
}

}  // namespace hwio
