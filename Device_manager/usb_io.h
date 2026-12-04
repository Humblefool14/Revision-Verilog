// usb_io.h - USB transport: bulk IO through Linux usbdevfs (no libusb).
//
// Layers:
//   UsbIoDevice    : owns the fd, claims the interface, bulk-stream alloc/free,
//                    async URB submit/reap (needed for concurrent streams).
//   UsbPipe        : what a protocol sees - "do a bulk transfer on ep X, stream S".
//   UsbRegProtocol : turns read/write/buf_read/buf_write into bulk traffic.
//                    SimpleRegProtocol = reference framing,
//                    AraCmdProtocol    = Ara mcp.c UsbCmd flow (ara_protocol.h).
//
// Streams: stream 0 = no streams.  Stream IDs 1..N need USBDEVFS_ALLOC_STREAMS
// (Linux >= 3.16, xHCI host, SS endpoint companion MaxStreams > 0).
#pragma once

#include <deque>
#include <memory>
#include <string>
#include <vector>

#include "io_device.h"

struct usbdevfs_urb;   // <linux/usbdevice_fs.h>

namespace hwio {

enum UsbOp : uint8_t { USB_OP_READ = 1, USB_OP_WRITE = 2, USB_OP_BUF_READ = 3, USB_OP_BUF_WRITE = 4 };

class UsbPipe {
public:
    virtual ~UsbPipe() {}
    // Blocking bulk transfer.  ep bit7 = IN.  'done' = bytes actually moved.
    virtual IoStatus bulk(unsigned ep, void* buf, size_t len, size_t& done, unsigned stream = 0) = 0;
};

class UsbRegProtocol {
public:
    virtual ~UsbRegProtocol() {}
    virtual const char* name() const = 0;
    virtual size_t maxChunk() const { return 4096; }
    virtual IoStatus transact(UsbPipe& pipe, UsbOp op, Width w, uint64_t addr,
                              uint8_t* data, uint32_t len, std::string& err) = 0;
};

// Reference framing (little-endian), one OUT then one IN on the same pipe pair:
//   request : u16 magic 0x5748 | u8 op | u8 width | u32 len | u64 addr | payload(write)
//   response: u32 status (0 = OK) | payload(read)
class SimpleRegProtocol : public UsbRegProtocol {
public:
    SimpleRegProtocol(unsigned epIn, unsigned epOut) : epIn_(epIn), epOut_(epOut) {}
    const char* name() const override { return "simple"; }
    IoStatus transact(UsbPipe& pipe, UsbOp op, Width w, uint64_t addr,
                      uint8_t* data, uint32_t len, std::string& err) override;
private:
    unsigned epIn_, epOut_;
};

// One asynchronous bulk request.
struct UsbRequest {
    unsigned ep = 0;
    unsigned stream = 0;
    uint8_t* buf = nullptr;
    size_t len = 0;
    size_t actual = 0;
    int status = 0;           // 0 or -errno from the kernel
    void* user = nullptr;     // caller tag
    std::shared_ptr<usbdevfs_urb> urb;
};

class UsbIoDevice : public IoDevice, public UsbPipe {
public:
    explicit UsbIoDevice(const DeviceInfo& info);
    ~UsbIoDevice() override;

    // Options:
    //   protocol=simple|ara       (default simple)
    //   interface=<n>  timeout_ms=<ms>  detach=1
    //   simple : ep_in=0x81 ep_out=0x01
    //   ara    : see ara_protocol.h (cmd_in, cmd_out, data_in, data_out, stream, ...)
    //   streams=<n> streams_eps=0x82,0x02   allocate bulk streams at open
    IoStatus open(const IoOptions& opts) override;
    void close() override;
    bool isOpen() const override { return fd_ >= 0; }

    IoStatus read(uint64_t addr, uint64_t& value, Width w) override;
    IoStatus write(uint64_t addr, uint64_t value, Width w) override;
    IoStatus buf_read(uint64_t addr, void* buf, size_t len) override;
    IoStatus buf_write(uint64_t addr, const void* buf, size_t len) override;

    // ---- UsbPipe (blocking; stream 0 or an allocated stream)
    IoStatus bulk(unsigned ep, void* buf, size_t len, size_t& done, unsigned stream = 0) override;

    // ---- streams
    IoStatus allocStreams(const std::vector<unsigned>& eps, unsigned n, unsigned& got);
    IoStatus freeStreams();
    unsigned streamsAllocated() const { return streams_; }

    // ---- async (for concurrent streams / queue depth > 1)
    IoStatus submit(UsbRequest& r);
    IoStatus reap(UsbRequest*& done, unsigned timeoutMs);   // one completion
    IoStatus discard(UsbRequest& r);

    void setProtocol(std::unique_ptr<UsbRegProtocol> p) { proto_ = std::move(p); }
    UsbRegProtocol* protocol() { return proto_.get(); }
    unsigned timeoutMs() const { return timeoutMs_; }

private:
    int fd_ = -1;
    unsigned ifno_ = 0, timeoutMs_ = 1000, streams_ = 0;
    std::vector<unsigned> streamEps_;
    std::deque<UsbRequest*> parked_;   // completions reaped while waiting for another URB
    bool claimed_ = false, detached_ = false;
    std::unique_ptr<UsbRegProtocol> proto_;
};

class UsbBackend : public IoBackend {
public:
    Transport transport() const override { return Transport::USB; }
    std::vector<DeviceInfo> enumerate() override;
    std::unique_ptr<IoDevice> create(const DeviceInfo& info) override;
};

}  // namespace hwio
