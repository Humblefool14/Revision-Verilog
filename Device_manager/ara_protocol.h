// ara_protocol.h - host side of the Ara mcp.c USB command flow.
//
// Device (mcp.c) behaviour this matches:
//   1. On CONFIGURED, and again after every command, enqueue_cmd() sends a
//      12-byte notify on the cmd IN endpoint (ep1 IN).
//   2. Host answers with a UsbCmd on the cmd OUT endpoint (ep1 OUT).
//   3. trfr_event_handler decodes it and calls
//        trfr_bytes(cfg, addr, size, data_pei = dir ? 4 : 5, strm_id)
//      i.e. dir=1 -> ep2 OUT (host writes device memory),
//           dir=0 -> ep2 IN  (host reads device memory).
//   4. Host runs the data phase on ep2 with the same stream ID.
//
// UsbCmd wire layout (little-endian, 12 bytes by default):
//   word0 bit 0      dir
//   word0 bits 1..15 rsvd : bits 1..7  (rsvd[6:0])  = stream ID   <- NEW, see fw/
//                           bits 8..15 (rsvd[14:7]) = size[23:16]
//   word0 bits 16..31 size[15:0]
//   bytes 4..11      addr (u64)
// Max transfer per command = 16 MB - 1.
//
// If the firmware header has addr 8-byte aligned (16-byte struct), open with
//   -o cmd_len=16 -o addr_off=8
#pragma once

#include <string>
#include <vector>

#include "usb_io.h"

namespace hwio {

struct AraCmdLayout {
    size_t cmdLen = 12;
    size_t addrOffset = 4;
};

static const uint32_t kAraMaxXfer = 0xFFFFFF;
static const unsigned kAraMaxStream = 0x7F;

// Returns false if len or stream do not fit the encoding.
bool encodeAraCmd(bool dir, uint32_t len, uint64_t addr, unsigned stream,
                  const AraCmdLayout& lay, std::vector<uint8_t>& out);
bool decodeAraCmd(const uint8_t* in, const AraCmdLayout& lay,
                  bool& dir, uint32_t& len, uint64_t& addr, unsigned& stream);

class AraCmdProtocol : public UsbRegProtocol {
public:
    struct Config {
        unsigned cmdIn = 0x81, cmdOut = 0x01;     // ep1
        unsigned dataIn = 0x82, dataOut = 0x02;   // ep2
        unsigned stream = 0;                      // stream for read/write/buf_*
        bool waitNotify = true;                   // read ep1 notify before each cmd
        size_t notifyLen = 12;
        unsigned dirOut = 1;                      // value of 'dir' meaning host->device
        size_t chunk = 1u << 20;                  // bytes per command
        AraCmdLayout layout;
    };

    // Options: cmd_in cmd_out data_in data_out stream notify=0|1 notify_len
    //          dir_out=0|1 chunk cmd_len addr_off
    static Config fromOptions(const IoOptions& o);

    explicit AraCmdProtocol(const Config& c) : cfg_(c) {}
    const char* name() const override { return "ara"; }
    size_t maxChunk() const override { return cfg_.chunk; }

    IoStatus transact(UsbPipe& pipe, UsbOp op, Width w, uint64_t addr,
                      uint8_t* data, uint32_t len, std::string& err) override;

    // Building blocks for the stream tests (notify + cmd, no data phase).
    IoStatus waitNotify(UsbPipe& pipe, std::string& err);
    IoStatus sendCmd(UsbPipe& pipe, bool hostToDevice, uint32_t len, uint64_t addr,
                     unsigned stream, std::string& err);

    const Config& cfg() const { return cfg_; }

private:
    Config cfg_;
};

}  // namespace hwio
