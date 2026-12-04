// ara_protocol.cpp
#include "ara_protocol.h"

#include <algorithm>
#include <cstring>
#include <sstream>

namespace hwio {

bool encodeAraCmd(bool dir, uint32_t len, uint64_t addr, unsigned stream,
                  const AraCmdLayout& lay, std::vector<uint8_t>& out) {
    if (len > kAraMaxXfer || stream > kAraMaxStream) return false;
    if (lay.cmdLen < lay.addrOffset + 8 || lay.addrOffset < 4) return false;
    uint32_t rsvd = ((len >> 16) & 0xff) << 7 | (stream & 0x7f);
    uint32_t w0 = (dir ? 1u : 0u) | (rsvd << 1) | ((len & 0xffff) << 16);
    out.assign(lay.cmdLen, 0);
    for (int i = 0; i < 4; ++i) out[i] = (uint8_t)(w0 >> (8 * i));
    for (int i = 0; i < 8; ++i) out[lay.addrOffset + i] = (uint8_t)(addr >> (8 * i));
    return true;
}

bool decodeAraCmd(const uint8_t* in, const AraCmdLayout& lay,
                  bool& dir, uint32_t& len, uint64_t& addr, unsigned& stream) {
    uint32_t w0 = in[0] | (in[1] << 8) | (in[2] << 16) | ((uint32_t)in[3] << 24);
    uint32_t rsvd = (w0 >> 1) & 0x7fff;
    dir = (w0 & 1) != 0;
    len = (w0 >> 16) | (((rsvd >> 7) & 0xff) << 16);
    stream = rsvd & 0x7f;
    addr = 0;
    for (int i = 0; i < 8; ++i) addr |= (uint64_t)in[lay.addrOffset + i] << (8 * i);
    return true;
}

AraCmdProtocol::Config AraCmdProtocol::fromOptions(const IoOptions& o) {
    Config c;
    c.cmdIn      = (unsigned)optNum(o, "cmd_in", c.cmdIn);
    c.cmdOut     = (unsigned)optNum(o, "cmd_out", c.cmdOut);
    c.dataIn     = (unsigned)optNum(o, "data_in", c.dataIn);
    c.dataOut    = (unsigned)optNum(o, "data_out", c.dataOut);
    c.stream     = (unsigned)optNum(o, "stream", 0);
    c.waitNotify = optNum(o, "notify", 1) != 0;
    c.notifyLen  = (size_t)optNum(o, "notify_len", c.notifyLen);
    c.dirOut     = (unsigned)optNum(o, "dir_out", 1) ? 1 : 0;
    c.chunk      = std::min<size_t>((size_t)optNum(o, "chunk", c.chunk), kAraMaxXfer);
    c.layout.cmdLen     = (size_t)optNum(o, "cmd_len", 12);
    c.layout.addrOffset = (size_t)optNum(o, "addr_off", 4);
    return c;
}

IoStatus AraCmdProtocol::waitNotify(UsbPipe& pipe, std::string& err) {
    if (!cfg_.waitNotify) return IoStatus::OK;
    // Read a full max-packet so a longer notify cannot overflow (babble).
    std::vector<uint8_t> buf(std::max<size_t>(cfg_.notifyLen, 1024));
    size_t got = 0;
    IoStatus st = pipe.bulk(cfg_.cmdIn, buf.data(), buf.size(), got, 0);
    if (st != IoStatus::OK) { err = "waiting for device notify on cmd IN: " + err; return st; }
    if (got < cfg_.notifyLen) {
        std::ostringstream o;
        o << "short notify: " << got << " bytes, expected " << cfg_.notifyLen;
        err = o.str();
        return IoStatus::PROTOCOL_ERROR;
    }
    return IoStatus::OK;
}

IoStatus AraCmdProtocol::sendCmd(UsbPipe& pipe, bool hostToDevice, uint32_t len, uint64_t addr,
                                 unsigned stream, std::string& err) {
    std::vector<uint8_t> cmd;
    bool dir = hostToDevice ? (cfg_.dirOut == 1) : (cfg_.dirOut == 0);
    if (!encodeAraCmd(dir, len, addr, stream, cfg_.layout, cmd)) {
        err = "length > 16MB-1, stream > 127, or bad cmd_len/addr_off";
        return IoStatus::INVALID_ARG;
    }
    IoStatus st = waitNotify(pipe, err);
    if (st != IoStatus::OK) return st;
    size_t done = 0;
    st = pipe.bulk(cfg_.cmdOut, cmd.data(), cmd.size(), done, 0);
    if (st != IoStatus::OK) return st;
    if (done != cmd.size()) { err = "short cmd OUT"; return IoStatus::IO_ERROR; }
    return IoStatus::OK;
}

IoStatus AraCmdProtocol::transact(UsbPipe& pipe, UsbOp op, Width, uint64_t addr,
                                  uint8_t* data, uint32_t len, std::string& err) {
    bool toDev = (op == USB_OP_WRITE || op == USB_OP_BUF_WRITE);
    IoStatus st = sendCmd(pipe, toDev, len, addr, cfg_.stream, err);
    if (st != IoStatus::OK) return st;
    size_t done = 0;
    st = pipe.bulk(toDev ? cfg_.dataOut : cfg_.dataIn, data, len, done, cfg_.stream);
    if (st != IoStatus::OK) return st;
    if (done != len) {
        std::ostringstream o;
        o << "data phase moved " << done << " of " << len << " bytes";
        err = o.str();
        return IoStatus::IO_ERROR;
    }
    return IoStatus::OK;
}

}  // namespace hwio
