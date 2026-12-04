/* ara_stream_cfg.h - build-time switch between the zero-stream and the
 * multi-stream firmware for the ep2 bulk data endpoints.
 *
 *   make ... CFLAGS+=-DARA_DATA_STREAMS=0   -> zero-stream build (today's behaviour)
 *   make ... CFLAGS+=-DARA_DATA_STREAMS=4   -> 4-stream build
 *
 * Must be a power of two (the SS companion descriptor carries log2).
 */
#ifndef ARA_STREAM_CFG_H
#define ARA_STREAM_CFG_H

#ifndef ARA_DATA_STREAMS
#define ARA_DATA_STREAMS 0
#endif

#if ARA_DATA_STREAMS == 0
#define ARA_DATA_MAXSTREAMS_LOG2 0
#elif ARA_DATA_STREAMS == 2
#define ARA_DATA_MAXSTREAMS_LOG2 1
#elif ARA_DATA_STREAMS == 4
#define ARA_DATA_MAXSTREAMS_LOG2 2
#elif ARA_DATA_STREAMS == 8
#define ARA_DATA_MAXSTREAMS_LOG2 3
#elif ARA_DATA_STREAMS == 16
#define ARA_DATA_MAXSTREAMS_LOG2 4
#else
#error "ARA_DATA_STREAMS must be 0, 2, 4, 8 or 16"
#endif

/* Physical endpoint indexes used by mcp.c (xHCI-style DCI = 2*ep + IN). */
#define ARA_PEI_CMD_OUT   2   /* ep1 OUT : UsbCmd from host      */
#define ARA_PEI_CMD_IN    3   /* ep1 IN  : 12-byte notify        */
#define ARA_PEI_DATA_OUT  4   /* ep2 OUT : cmd->dir == 1         */
#define ARA_PEI_DATA_IN   5   /* ep2 IN  : cmd->dir == 0         */

/* UsbCmd.rsvd layout (15 bits):
 *   [6:0]  stream ID (0 = no streams; 1..ARA_DATA_STREAMS)   <- new
 *   [14:7] size[23:16]                                       <- existing
 */
#define ARA_CMD_STRM(rsvd)     ((rsvd) & 0x7f)
#define ARA_CMD_SIZE_HI(rsvd)  (((rsvd) >> 7) & 0xff)

#endif /* ARA_STREAM_CFG_H */
