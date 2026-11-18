#!/usr/bin/env python3
"""
stbp_tdo_decode.py - Decode JTAG TDO read data from an STBP pattern.

Each pattern row carries several pin states. Only one column (default: the
4th character, index 3) is TDO; columns 0-2 are ignored.

TDO state mapping:
    L -> 0      H -> 1      X / 1 (and anything else) -> ignored

Valid TDO bits are collected in the order they appear. JTAG shifts LSB first,
so the first valid bit is bit 0 of the register. Every WIDTH bits (default 32)
form one register read, which is written to the output text file as soon as
it completes. The file is flushed after every word, so you can `tail -f` it.

Usage examples
--------------
  # decode a finished pattern
  python3 stbp_tdo_decode.py pattern.stbp -o tdo_reads.txt

  # follow a pattern that is still being generated (like tail -f)
  python3 stbp_tdo_decode.py pattern.stbp -o tdo_reads.txt --follow

  # 16-bit reads, start a new word whenever TDO goes back to X/1
  python3 stbp_tdo_decode.py pattern.stbp -w 16 --split-on-ignore

  # TDO in a different column, MSB-first shifting
  python3 stbp_tdo_decode.py pattern.stbp --col 5 --msb-first
"""

import argparse
import re
import sys
import time

# Characters that can appear as pin states in a vector row.
PIN_CHARS = set("01LHXZlhxzNnPpDdUuMmVv-.")
COMMENT_RE = re.compile(r"(//|#|;).*$")


def extract_vector(line):
    """
    Return the pin-state string for a row, or None if the row is not a vector.

    Handles both compact rows ("011H ...") and spaced rows ("0 1 1 H ...").
    Comments starting with //, # or ; are stripped first.
    """
    line = COMMENT_RE.sub("", line).strip()
    if not line:
        return None
    tokens = line.split()

    # Case 1: one token made only of pin chars and at least 4 long -> the vector.
    for tok in tokens:
        if len(tok) >= 4 and all(c in PIN_CHARS for c in tok):
            return tok

    # Case 2: pins written one per token ("0 1 1 H").
    singles = [t for t in tokens if len(t) == 1 and t in PIN_CHARS]
    if len(singles) >= 4 and len(singles) == len(tokens):
        return "".join(singles)

    return None


class TdoDecoder:
    def __init__(self, out, width=32, col=3, msb_first=False,
                 split_on_ignore=False):
        self.out = out
        self.width = width
        self.col = col
        self.msb_first = msb_first
        self.split_on_ignore = split_on_ignore

        self.bits = []          # current word's bits, in shift order
        self.start_line = None  # line where the current word's first bit was
        self.start_vec = None
        self.vec_index = 0      # count of vector rows seen
        self.word_count = 0

        self._header()

    # ------------------------------------------------------------------ output
    def _header(self):
        self.out.write(
            f"# TDO decode | col={self.col} width={self.width} "
            f"order={'MSB' if self.msb_first else 'LSB'}-first\n"
            f"# {'idx':>5}  {'hex':>{self.width // 4 + 2}}  "
            f"{'start_line':>10} {'end_line':>9} "
            f"{'start_vec':>9} {'end_vec':>8}  binary(msb..lsb)\n"
        )
        self.out.flush()

    def _value(self, bits):
        if self.msb_first:
            seq = bits
        else:
            seq = list(reversed(bits))      # first bit shifted = LSB
        v = 0
        for b in seq:
            v = (v << 1) | b
        return v

    def _emit(self, end_line, end_vec, partial=False):
        n = len(self.bits)
        val = self._value(self.bits)
        hex_w = (n + 3) // 4
        binstr = format(val, f"0{n}b")
        tag = f"  PARTIAL({n} bits)" if partial else ""
        self.out.write(
            f"  {self.word_count:>5}  0x{val:0{hex_w}X}"
            f"{' ' * (self.width // 4 - hex_w)}  "
            f"{self.start_line:>10} {end_line:>9} "
            f"{self.start_vec:>9} {end_vec:>8}  {binstr}{tag}\n"
        )
        self.out.flush()
        self.word_count += 1
        self.bits = []
        self.start_line = self.start_vec = None

    # ------------------------------------------------------------------- input
    def feed_line(self, line, line_no):
        vec = extract_vector(line)
        if vec is None:
            return
        vec_i = self.vec_index
        self.vec_index += 1

        if len(vec) <= self.col:
            return
        tdo = vec[self.col].upper()

        if tdo == "L" or tdo == "H":
            if not self.bits:
                self.start_line, self.start_vec = line_no, vec_i
            self.bits.append(1 if tdo == "H" else 0)
            self._last_line, self._last_vec = line_no, vec_i
            if len(self.bits) == self.width:
                self._emit(line_no, vec_i)
        else:
            # X, 1, or anything else: ignored
            if self.split_on_ignore and self.bits:
                self._emit(self._last_line, self._last_vec, partial=True)

    def finish(self):
        if self.bits:
            self._emit(self._last_line, self._last_vec, partial=True)
        self.out.write(f"# done: {self.word_count} word(s), "
                       f"{self.vec_index} vector row(s)\n")
        self.out.flush()


def follow(fh, poll):
    """Yield lines from fh forever, waiting for new data like `tail -f`."""
    buf = ""
    while True:
        chunk = fh.readline()
        if not chunk:
            time.sleep(poll)
            continue
        buf += chunk
        if buf.endswith("\n"):
            yield buf
            buf = ""


def main():
    ap = argparse.ArgumentParser(
        description="Decode JTAG TDO register reads from an STBP pattern.")
    ap.add_argument("pattern", help="STBP pattern file ('-' for stdin)")
    ap.add_argument("-o", "--output", default="tdo_reads.txt",
                    help="output text file (default: tdo_reads.txt)")
    ap.add_argument("-w", "--width", type=int, default=32,
                    help="register width in bits (default: 32)")
    ap.add_argument("--col", type=int, default=3,
                    help="0-based TDO column in the vector (default: 3 = 4th)")
    ap.add_argument("--msb-first", action="store_true",
                    help="first valid bit is the MSB (default: LSB first)")
    ap.add_argument("--split-on-ignore", action="store_true",
                    help="end the current word when TDO returns to X/1 "
                         "(reports a PARTIAL word if it is short)")
    ap.add_argument("--follow", action="store_true",
                    help="keep reading as the pattern file grows (Ctrl-C to stop)")
    ap.add_argument("--poll", type=float, default=0.5,
                    help="poll interval in seconds for --follow")
    args = ap.parse_args()

    src = sys.stdin if args.pattern == "-" else open(args.pattern, "r",
                                                     errors="replace")
    with open(args.output, "w") as out:
        dec = TdoDecoder(out, args.width, args.col, args.msb_first,
                         args.split_on_ignore)
        lines = follow(src, args.poll) if args.follow else src
        try:
            for n, line in enumerate(lines, start=1):
                dec.feed_line(line, n)
        except KeyboardInterrupt:
            pass
        finally:
            dec.finish()
            if src is not sys.stdin:
                src.close()
    print(f"Decoded {dec.word_count} word(s) -> {args.output}")


if __name__ == "__main__":
    main()
