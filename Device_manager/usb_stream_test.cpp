// usb_stream_test.cpp
#include "usb_stream_test.h"

#include <time.h>

#include <cstring>
#include <sstream>
#include <vector>

namespace hwio {

static double nowMsF() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec / 1e6;
}

// Deterministic pattern: unique per (seed, iteration, stream, word).
static void fillPattern(std::vector<uint8_t>& b, uint32_t seed, unsigned iter, unsigned stream) {
    uint32_t x = seed ^ (iter * 0x9E3779B1u) ^ (stream * 0x85EBCA77u) ^ 0xA5A5A5A5u;
    if (!x) x = 1;
    for (size_t i = 0; i < b.size(); i += 4) {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;      // xorshift32
        uint32_t w = x;
        for (size_t k = 0; k < 4 && i + k < b.size(); ++k) b[i + k] = (uint8_t)(w >> (8 * k));
    }
    // First word tags the owner, so a cross-stream mix-up is obvious in a dump.
    if (b.size() >= 4) { b[0] = 0xA7; b[1] = (uint8_t)stream; b[2] = (uint8_t)iter; b[3] = (uint8_t)(iter >> 8); }
}

static unsigned compare(const std::vector<uint8_t>& exp, const std::vector<uint8_t>& got,
                        uint64_t base, const char* what, unsigned stream, FILE* log) {
    for (size_t i = 0; i < exp.size(); ++i) {
        if (exp[i] == got[i]) continue;
        size_t bad = 0;
        for (size_t j = i; j < exp.size(); ++j) if (exp[j] != got[j]) ++bad;
        fprintf(log, "    MISMATCH %s stream %u: first at 0x%llx (+0x%zx) exp %02x got %02x, %zu bytes differ",
                what, stream, (unsigned long long)(base + i), i, exp[i], got[i], bad);
        if (got.size() >= 4 && got[0] == 0xA7 && got[1] != (uint8_t)stream)
            fprintf(log, "  <- data tagged for stream %u", got[1]);
        fprintf(log, "\n");
        return 1;
    }
    return 0;
}

static std::string fmtRate(uint64_t bytes, double ms) {
    char b[64];
    snprintf(b, sizeof(b), "%llu B in %.2f ms (%.1f MB/s)", (unsigned long long)bytes, ms,
             ms > 0 ? bytes / 1e3 / ms : 0.0);
    return b;
}

// ------------------------------------------------------------- zero-stream

static unsigned zeroStreamIter(UsbIoDevice& dev, AraCmdProtocol& p, const StreamTestConfig& c,
                               unsigned it, StreamTestResult& r, FILE* log) {
    std::vector<uint8_t> tx(c.size), rx(c.size, 0);
    fillPattern(tx, c.seed, it, 0);
    std::string err;
    size_t done = 0;

    double t0 = nowMsF();
    IoStatus st = p.sendCmd(dev, true, c.size, c.addr, 0, err);
    if (st == IoStatus::OK) st = dev.bulk(p.cfg().dataOut, tx.data(), tx.size(), done, 0);
    double t1 = nowMsF();
    if (st != IoStatus::OK || done != c.size) {
        fprintf(log, "    W  FAIL %s: %s (moved %zu/%u)\n", statusName(st), dev.lastError().c_str(), done, c.size);
        return 1;
    }
    r.bytesOut += c.size; r.msOut += t1 - t0;
    fprintf(log, "    W  stream 0  %s\n", fmtRate(c.size, t1 - t0).c_str());

    t0 = nowMsF();
    st = p.sendCmd(dev, false, c.size, c.addr, 0, err);
    if (st == IoStatus::OK) st = dev.bulk(p.cfg().dataIn, rx.data(), rx.size(), done, 0);
    t1 = nowMsF();
    if (st != IoStatus::OK || done != c.size) {
        fprintf(log, "    R  FAIL %s: %s (moved %zu/%u)\n", statusName(st), dev.lastError().c_str(), done, c.size);
        return 1;
    }
    r.bytesIn += c.size; r.msIn += t1 - t0;
    fprintf(log, "    R  stream 0  %s\n", fmtRate(c.size, t1 - t0).c_str());
    return compare(tx, rx, c.addr, "R", 0, log);
}

// ------------------------------------------------------------ multi-stream

struct Lane {
    unsigned stream = 0;
    bool out = false;
    uint64_t addr = 0;
    std::vector<uint8_t> buf, expect;
    UsbRequest req;
};

// Send every command first (device arms all streams), then put all data URBs
// in flight together and reap them in whatever order the device completes.
static unsigned runLanes(UsbIoDevice& dev, AraCmdProtocol& p, std::vector<Lane>& lanes,
                         const char* phase, StreamTestResult& r, FILE* log) {
    std::string err;
    for (size_t i = 0; i < lanes.size(); ++i) {
        Lane& L = lanes[i];
        IoStatus st = p.sendCmd(dev, L.out, (uint32_t)L.buf.size(), L.addr, L.stream, err);
        if (st != IoStatus::OK) {
            fprintf(log, "    %s FAIL cmd stream %u: %s: %s\n", phase, L.stream, statusName(st), dev.lastError().c_str());
            return 1;
        }
    }
    double t0 = nowMsF();
    size_t inFlight = 0;
    for (size_t i = 0; i < lanes.size(); ++i) {
        Lane& L = lanes[i];
        L.req = UsbRequest();
        L.req.ep = L.out ? p.cfg().dataOut : p.cfg().dataIn;
        L.req.stream = L.stream;
        L.req.buf = L.buf.data();
        L.req.len = L.buf.size();
        L.req.user = &L;
        IoStatus st = dev.submit(L.req);
        if (st != IoStatus::OK) {
            fprintf(log, "    %s FAIL submit stream %u: %s\n", phase, L.stream, dev.lastError().c_str());
            for (size_t k = 0; k < i; ++k) dev.discard(lanes[k].req);
            for (size_t k = 0; k < inFlight; ++k) { UsbRequest* d; dev.reap(d, 1000); }
            return 1;
        }
        ++inFlight;
    }

    unsigned errors = 0;
    std::string order;
    uint64_t bOut = 0, bIn = 0;
    while (inFlight) {
        UsbRequest* d = NULL;
        IoStatus st = dev.reap(d, dev.timeoutMs());
        if (st != IoStatus::OK) {
            fprintf(log, "    %s FAIL waiting, %zu URB(s) pending: %s\n", phase, inFlight, dev.lastError().c_str());
            for (size_t k = 0; k < lanes.size(); ++k) dev.discard(lanes[k].req);
            while (inFlight) { if (dev.reap(d, 1000) != IoStatus::OK) break; --inFlight; }
            return errors + 1;
        }
        --inFlight;
        Lane& L = *static_cast<Lane*>(d->user);
        order += (order.empty() ? "" : " ") + std::string(L.out ? "W" : "R") + std::to_string(L.stream);
        if (d->status != 0 || d->actual != d->len) {
            fprintf(log, "    %s FAIL stream %u %s: status %d, moved %zu/%zu\n", phase, L.stream,
                    L.out ? "OUT" : "IN", d->status, d->actual, d->len);
            ++errors;
            continue;
        }
        (L.out ? bOut : bIn) += d->actual;
    }
    double ms = nowMsF() - t0;
    r.bytesOut += bOut; r.bytesIn += bIn;
    if (bOut) r.msOut += ms;
    if (bIn) r.msIn += ms;
    fprintf(log, "    %s  %zu streams  %s  completion order: %s\n", phase, lanes.size(),
            fmtRate(bOut + bIn, ms).c_str(), order.c_str());

    for (size_t i = 0; i < lanes.size(); ++i)
        if (!lanes[i].out && !lanes[i].expect.empty())
            errors += compare(lanes[i].expect, lanes[i].buf, lanes[i].addr, phase, lanes[i].stream, log);
    return errors;
}

static unsigned multiStreamIter(UsbIoDevice& dev, AraCmdProtocol& p, const StreamTestConfig& c,
                                uint64_t stride, unsigned it, StreamTestResult& r, FILE* log) {
    unsigned n = c.streams;
    std::vector<std::vector<uint8_t> > written(n + 1);
    unsigned errors = 0;

    // W: all streams write
    std::vector<Lane> lanes(n);
    for (unsigned s = 1; s <= n; ++s) {
        Lane& L = lanes[s - 1];
        L.stream = s; L.out = true; L.addr = c.addr + (s - 1) * stride;
        L.buf.resize(c.size);
        fillPattern(L.buf, c.seed, it, s);
        written[s] = L.buf;
    }
    errors += runLanes(dev, p, lanes, "W ", r, log);
    if (errors && c.stopOnError) return errors;

    // R: all streams read back
    lanes.assign(n, Lane());
    for (unsigned s = 1; s <= n; ++s) {
        Lane& L = lanes[s - 1];
        L.stream = s; L.out = false; L.addr = c.addr + (s - 1) * stride;
        L.buf.assign(c.size, 0);
        L.expect = written[s];
    }
    errors += runLanes(dev, p, lanes, "R ", r, log);
    if (!c.mixed || n < 2 || (errors && c.stopOnError)) return errors;

    // M: odd streams write a new pattern while even streams read
    lanes.assign(n, Lane());
    for (unsigned s = 1; s <= n; ++s) {
        Lane& L = lanes[s - 1];
        L.stream = s; L.addr = c.addr + (s - 1) * stride;
        L.out = (s % 2) == 1;
        if (L.out) {
            L.buf.resize(c.size);
            fillPattern(L.buf, c.seed ^ 0xFFFF, it, s);
            written[s] = L.buf;
        } else {
            L.buf.assign(c.size, 0);
            L.expect = written[s];
        }
    }
    errors += runLanes(dev, p, lanes, "M ", r, log);
    if (errors && c.stopOnError) return errors;

    // M': read the odd regions back
    std::vector<Lane> back;
    for (unsigned s = 1; s <= n; s += 2) {
        Lane L;
        L.stream = s; L.out = false; L.addr = c.addr + (s - 1) * stride;
        L.buf.assign(c.size, 0);
        L.expect = written[s];
        back.push_back(L);
    }
    errors += runLanes(dev, p, back, "M'", r, log);
    return errors;
}

// --------------------------------------------------------------------- run

StreamTestResult runStreamTest(UsbIoDevice& dev, AraCmdProtocol& p, const StreamTestConfig& c, FILE* log) {
    StreamTestResult r;
    if (c.size == 0 || c.size > kAraMaxXfer) {
        fprintf(log, "size must be 1..%u\n", kAraMaxXfer);
        r.errors = 1;
        return r;
    }
    if (c.streams == 0 && dev.streamsAllocated()) {
        fprintf(log, "zero-stream test: open WITHOUT -o streams=N (stream 0 is invalid on a stream-enabled ep)\n");
        r.errors = 1;
        return r;
    }
    if (c.streams > 0 && dev.streamsAllocated() < c.streams) {
        fprintf(log, "multi-stream test needs %u streams but %u allocated: open with -o streams=%u\n",
                c.streams, dev.streamsAllocated(), c.streams);
        r.errors = 1;
        return r;
    }
    uint64_t stride = c.stride ? c.stride : ((uint64_t)c.size + 0xFFF) & ~0xFFFull;
    if (c.streams > 0 && stride < c.size) {
        fprintf(log, "stride 0x%llx < size %u: stream regions would overlap\n", (unsigned long long)stride, c.size);
        r.errors = 1;
        return r;
    }
    if ((uint64_t)c.size * (c.streams ? c.streams : 1) > (16u << 20))
        fprintf(log, "note: >16 MB in flight; raise /sys/module/usbcore/parameters/usbfs_memory_mb if submits fail\n");

    fprintf(log, "%s test: %u stream(s), %u bytes/stream, base 0x%llx, stride 0x%llx, %u iteration(s)\n",
            c.streams ? "Multi-stream" : "Zero-stream", c.streams, c.size,
            (unsigned long long)c.addr, (unsigned long long)stride, c.iters);
    fprintf(log, "  eps: cmd IN 0x%02x OUT 0x%02x, data IN 0x%02x OUT 0x%02x, notify %s\n",
            p.cfg().cmdIn, p.cfg().cmdOut, p.cfg().dataIn, p.cfg().dataOut, p.cfg().waitNotify ? "on" : "off");

    for (unsigned it = 0; it < c.iters; ++it) {
        fprintf(log, "  iter %u\n", it);
        unsigned e = c.streams ? multiStreamIter(dev, p, c, stride, it, r, log)
                               : zeroStreamIter(dev, p, c, it, r, log);
        r.errors += e;
        r.iterationsRun++;
        if (e && c.stopOnError) break;
    }

    fprintf(log, "\nResult: %s   iterations %u, errors %u\n", r.pass() ? "PASS" : "FAIL", r.iterationsRun, r.errors);
    fprintf(log, "  OUT %s\n  IN  %s\n", fmtRate(r.bytesOut, r.msOut).c_str(), fmtRate(r.bytesIn, r.msIn).c_str());
    return r;
}

}  // namespace hwio
