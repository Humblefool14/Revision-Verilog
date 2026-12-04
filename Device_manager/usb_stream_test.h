// usb_stream_test.h - zero-stream and multi-stream validation over the Ara
// UsbCmd protocol (notify -> cmd on ep1 -> data on ep2).
//
// Zero-stream (streams = 0), each iteration:
//   W : cmd(dir=OUT, stream 0) + bulk OUT ep2         write pattern to device
//   R : cmd(dir=IN,  stream 0) + bulk IN  ep2         read back, compare
//
// Multi-stream (streams = N, IDs 1..N), each iteration:
//   W : N cmds first (each arms stream s on the device), then N OUT URBs in
//       flight together; completion order is logged
//   R : same with IN URBs; every region compared
//   M : mixed - odd streams write a new pattern while even streams read,
//       all in flight together; then odd regions read back and compared
// Each stream owns its own region: addr + (s-1) * stride.
#pragma once

#include <cstdio>
#include <string>

#include "ara_protocol.h"
#include "usb_io.h"

namespace hwio {

struct StreamTestConfig {
    unsigned streams = 0;          // 0 = zero-stream mode
    uint32_t size = 64 * 1024;     // bytes per stream per phase
    uint64_t addr = 0;             // device memory base for the test
    uint64_t stride = 0;           // region spacing; 0 = size rounded up to 4 KB
    unsigned iters = 1;
    bool mixed = true;             // run phase M in multi-stream mode
    uint32_t seed = 0x5eed;
    bool stopOnError = true;
};

struct StreamTestResult {
    unsigned iterationsRun = 0;
    unsigned errors = 0;
    uint64_t bytesOut = 0, bytesIn = 0;
    double msOut = 0, msIn = 0;
    bool pass() const { return errors == 0 && iterationsRun > 0; }
};

// Device must already be open with protocol=ara (and streams=N for N > 0).
StreamTestResult runStreamTest(UsbIoDevice& dev, AraCmdProtocol& proto,
                               const StreamTestConfig& cfg, FILE* log);

}  // namespace hwio
