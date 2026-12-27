"""Differential test: Lib/wave.py against lean/PyLean/TextLibs/Wv.

The real methods run over a file object that takes from a tape what each step does: raise, read or write less, read more. The outcome of each call, all
attributes after it, the log of the steps and the bytes of the file at the end must be those of the model.

Usage: python3 difftest/textlibs_wave.py --cases 20000 --seed 1
"""

import builtins
import os
import struct
import sys
import wave
from types import SimpleNamespace

import common

sys.unraisablehook = lambda _: None  # __del__ at the end of a case
EXC = {"error": struct.error, "Error": wave.Error}


class File:
    """What Tape.lean calls `file`"""

    def __init__(self, c):
        self.data, self.pos, self.kind = bytearray(c.get("data", [])), c.get("pos", 0), c.get("kind", 1)
        self.tape, self.log, self.m = list(c.get("tape", [])), [], c.get("fmode")
        self.own = bool(c.get("path"))

    def op(self, n, a=(), b=()):
        self.log.append([n, list(a), list(b)])
        i = self.tape.pop(0) if self.tape else {}
        if "raise" in i:
            n, m = i["raise"]
            raise (EXC.get(n) or getattr(builtins, n))(m)
        return i

    def able(self):
        if self.kind != 1:
            raise (AttributeError if self.kind else OSError)("no")

    def read(self, n):
        i = self.op("read", [n])
        d = bytes(self.data[self.pos:] if n < 0 else self.data[self.pos:self.pos + n])
        if i.get("cut") is not None:
            d = d[:i["cut"]]
        self.pos += len(d)
        return d + bytes(i.get("more", []))

    def write(self, b):
        b = bytes(b)
        i = self.op("write", (), b)
        if i.get("cut") is not None:
            b = b[:i["cut"]]
        self.data += bytes(max(0, self.pos - len(self.data)))
        self.data[self.pos:self.pos + len(b)] = b
        self.pos += len(b)
        return len(b)

    def seek(self, p, w):
        self.op("seek", [-99 if p is None else p, w])
        self.able()
        if p is None:
            raise TypeError("None")
        q = [0, self.pos, len(self.data)][w] + p
        if q < 0:
            raise ValueError("negative")
        self.pos = q

    def tell(self):
        self.op("tell")
        self.able()
        return self.pos

    def flush(self):
        self.op("flush")

    def close(self):
        self.op("close")

    def __bool__(self):
        return self.own or self.op("bool").get("b", True)  # what builtins.open gives is always true

    def __getattr__(self, n):
        if n != "mode":
            raise AttributeError(n)
        first = not self.__dict__.pop("asked", False)
        i = self.op("hasmode" if first else "mode")
        if self.m is None:
            raise AttributeError(n)
        if first:
            self.asked = True
            return "x"
        return "".join(map(chr, self.m)) if i.get("b", True) else 7


def exc(e):
    return [type(e).__name__, str(e)]


def chunk(c):
    return [c.closed, bool(c.align), list(c.chunkname), c.chunksize, c.size_read, c.offset if c.seekable else None]


def text(t):
    return None if t is None else [ord(x) for x in t]


def rd(r, riff):
    return [r._file is None, r._i_opened_the_file is not None, chunk(riff), chunk(r._data_chunk), [r._format, r._nchannels, r._framerate, r._sampwidth], r._nframes, r._soundpos,
            bool(r._data_seek_needed)]


def wr(w):
    return [w._file is None, w._i_opened_the_file is not None, [w._nchannels, w._format, w._sampwidth, w._framerate, w._nframes, w._nframeswritten, w._datawritten, w._datalength],
            w._fact_sample_count_pos, w._headerwritten, text(getattr(w, "_comptype", None)), text(getattr(w, "_compname", None)), getattr(w, "_form_length_pos", None), getattr(w, "_data_length_pos", None)]


class Rate:
    def __init__(self, v):
        self.v = v

    def __round__(self):
        if isinstance(self.v, dict):
            raise getattr(builtins, self.v["raise"][0])(self.v["raise"][1])
        return self.v


def params(p):
    return [list(p[:4]), text(p[4]), text(p[5])]


def chunk_op(k, o):
    r = getattr(k, o[0])(*o[1:])
    return list(r) if isinstance(r, bytes) else r


def read_op(r, o):
    n = o[0]
    simple = {"close": "close", "del": "__del__", "rewind": "rewind", "tell": "tell", "nch": "getnchannels", "nframes": "getnframes", "width": "getsampwidth", "rate": "getframerate",
              "format": "getformat", "setpos": "setpos"}
    if n in simple:
        return getattr(r, simple[n])(*o[1:])
    if n == "exit":
        return r.__exit__(None, None, None)
    if n == "enter":
        return rd(r.__enter__(), r._riff)
    if n == "getfp":
        f = r.getfp()
        return f if f is None else chunk(f)
    if n in ("comptype", "compname"):
        return text(getattr(r, "get" + n)())
    if n == "params":
        return params(r.getparams())
    return list(r.readframes(o[1]))


class Buf:
    """An object whose `memoryview` is a step"""

    def __init__(self, f, b):
        self.f, self.b = f, b

    def __buffer__(self, flags):
        self.f.op("cast")
        return memoryview(self.b)


def write_op(w, o, f):
    n = o[0]
    simple = {"close": "close", "del": "__del__", "tell": "tell", "nch": "getnchannels", "nframes": "getnframes", "width": "getsampwidth", "rate": "getframerate", "format": "getformat",
              "setnch": "setnchannels", "setwidth": "setsampwidth", "setnframes": "setnframes", "setformat": "setformat", "needs": "_needs_fact_chunk", "header": "_write_header",
              "ensure": "_ensure_header_written", "patch": "_patchheader"}
    if n in simple:
        return getattr(w, simple[n])(*o[1:])
    if n == "initfp":
        return w.initfp(f)
    if n == "exit":
        return w.__exit__(None, None, None)
    if n == "enter":
        return wr(w.__enter__())
    if n == "setrate":
        return w.setframerate(o[1] if isinstance(o[1], int) and o[1] % 2 else Rate(o[1]))
    if n == "setcomptype":
        return w.setcomptype(*("".join(map(chr, t)) for t in o[1:]))
    if n == "setparams":
        return w.setparams(tuple("".join(map(chr, t)) if isinstance(t, list) else t for t in o[1:]))
    if n in ("comptype", "compname"):
        return text(getattr(w, "get" + n)())
    if n == "params":
        return params(w.getparams())
    d = bytes(o[2])
    d = (bytearray(d) if len(d) % 3 == 0 else d) if o[1] else Buf(f, d)
    return (w.writeframesraw if n == "raw" else w.writeframes)(d)


def run_python(c):
    f = File(c)
    fn = c["fn"][3:]
    if fn == "swap":
        return common.py_result(lambda: list(wave._byteswap(bytes(c["data"]), c["width"])))
    out = []
    log = lambda: [out, [list(f.data), f.pos, [list(x) for x in f.log]]]
    real_open, real_sys = builtins.open, wave.sys

    def fake_open(p, m):
        f.op("open", (), m.encode())
        return f

    def calls(o, enc, call):
        out.append(enc(o))
        for x in c.get("ops", []):
            try:
                r = {"ok": call(o, x)}
            except BaseException as e:
                r = exc(e)
            out.append([r, enc(o)])
        return log()
    arg = "name" if c.get("path") else f
    if c.get("big"):
        wave.sys = SimpleNamespace(byteorder="big")
    if c.get("path"):
        builtins.open = fake_open
    try:
        try:
            if fn == "chunk":
                o = wave._Chunk(f, align=c["align"], bigendian=c["bigendian"], inclheader=c["incl"])
            elif fn == "read":
                o = wave.Wave_read(arg)
                o._riff = o._file
            elif fn == "write":
                o = wave.Wave_write(arg)
            else:
                m = c.get("mode")
                o = wave.open(arg, *([] if m is None else [7 if m is True else "".join(map(chr, m))]))
                if isinstance(o, wave.Wave_read):
                    out[:] = ["r", rd(o, o._file)]
                else:
                    out[:] = ["w", wr(o)]
                return {"ok": log()}
        except BaseException as e:
            out.append(exc(e))
            return {"ok": log()}  # before __del__ closes the file once more
        if fn == "chunk":
            return {"ok": calls(o, chunk, chunk_op)}
        if fn == "read":
            return {"ok": calls(o, lambda r: rd(r, r._riff), read_op)}
        return {"ok": calls(o, wr, lambda w, x: write_op(w, x, f))}
    finally:
        builtins.open, wave.sys = real_open, real_sys


RAISE = [["OSError", "x"], ["AttributeError", "x"], ["EOFError", "x"], ["error", "x"], ["ValueError", "x"], ["KeyboardInterrupt", "x"], ["Error", "x"]]
PCM = list(wave.KSDATAFORMAT_SUBTYPE_PCM)


def u(n, k):
    return list((n % 256 ** k).to_bytes(k, "little"))


def tape(rng, n):
    if rng.random() < .55:
        return []
    out = []
    for _ in range(rng.randrange(1, n)):
        x = rng.random()
        out.append({} if x < .86 else {"raise": rng.choice(RAISE)} if x < .92 else {"cut": rng.randrange(0, 5)} if x < .95 else {"more": [rng.randrange(256) for _ in range(rng.randrange(1, 4))]}
                   if x < .97 else {"b": False})
    return out


def some(rng, n):
    return [rng.randrange(256) for _ in range(n)]


def fmt_chunk(rng):
    form = rng.choice([1, 1, 1, 3, 65534, 65534, 0, 2])
    b = u(form, 2) + u(rng.choice([1, 2, 1, 2, 3, 0, 65535]), 2) + u(rng.choice([8000, 0, 2 ** 32 - 1, 44100]), 4) + some(rng, 6) + u(rng.choice([8, 16, 24, 32, 9, 1, 0, 65535, 65529]), 2)
    if form == 65534 or rng.random() < .1:
        b += some(rng, 8) + (PCM if rng.random() < .7 else some(rng, 16) if rng.random() < .7 else PCM[:rng.randrange(16)])
    if rng.random() < .1:
        b = b[:rng.randrange(len(b))]
    if rng.random() < .15:
        b += some(rng, rng.randrange(1, 4))
    return b


def wav(rng):
    chunks = []
    kinds = ["fmt ", "data"]
    if rng.random() < .3:
        kinds.insert(rng.randrange(3), rng.choice(["LIST", "fact", "fmt ", "junk", "data"]))
    if rng.random() < .06:
        kinds.pop(rng.randrange(len(kinds)))
    if rng.random() < .04:
        rng.shuffle(kinds)
    for k in kinds:
        b = fmt_chunk(rng) if k == "fmt " else some(rng, rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13]))
        n = len(b) if rng.random() < .92 else rng.choice([len(b) + 1, len(b) + 2, max(0, len(b) - 1), 2 ** 32 - 1, 2 ** 31, 0, 9000])
        chunks += list(k.encode()) + u(n, 4) + b + ([0] if len(b) % 2 and rng.random() < .85 else [])
    n = 4 + len(chunks)
    n = n if rng.random() < .9 else rng.choice([n + 1, n - 1, 0, 3, 4, 12, n + 8, 2 ** 32 - 1])
    d = list(b"RIFF" if rng.random() < .97 else b"RIFX") + u(n, 4) + list(b"WAVE" if rng.random() < .97 else b"WAVX") + chunks
    if rng.random() < .08:
        d = d[:rng.randrange(len(d) + 1)]
    return d + (some(rng, 3) if rng.random() < .1 else [])


def gen_read(rng):
    ops = []
    for _ in range(rng.randrange(0, 9)):
        n = rng.choice(["close", "del", "exit", "enter", "getfp", "rewind", "rewind", "tell", "nch", "nframes", "width", "rate", "format", "comptype", "compname", "params"] + ["setpos"] * 8 + ["frames"] * 14)
        ops.append([n] + ([rng.choice([0, 1, 2, 3, 4, 5, 9, -1, -2])] if n in ("setpos", "frames") else []))
    pre = some(rng, 2) if rng.random() < .1 else []
    return {"data": pre + wav(rng), "pos": len(pre), "ops": ops}


def gen_chunk(rng):
    n = rng.choice([0, 1, 2, 3, 4, 5, 8, 8, 9, 13])
    d = some(rng, n)
    size = rng.choice([n, n, n, n, n + 1, max(0, n - 1), 8192, 8193, 20000, 2 ** 32 - 1])
    if size in (8192, 8193, 20000) and rng.random() < .3:
        d = [7] * rng.choice([size, size + 1, 9000])
    be = rng.random() < .5
    data = some(rng, 4) + (u(size, 4)[::-1] if be else u(size, 4)) + d + some(rng, rng.randrange(3))
    if rng.random() < .1:
        data = data[:rng.randrange(9)]
    ops = []
    for _ in range(rng.randrange(1, 8)):
        o = rng.choice(["getname", "seek", "seek", "seek", "tell", "read", "read", "read", "read", "skip", "close"])
        ops.append([o] + ([rng.choice([0, 1, 2, 3, 5, 8, 9, -1, -2, -9]), rng.choice([0, 0, 1, 2])] if o == "seek" else [rng.choice([-1, 0, 1, 2, 3, 4, 5, 8, 9, 20, -7])] if o == "read" else []))
    return {"data": data, "align": rng.random() < .7, "bigendian": be, "incl": rng.random() < .2, "ops": ops}


NONE = text("NONE")
BIG = [0, 1, 2, 3, 4, 8, -1, 65535, 65536, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 32 - 37, 2 ** 32 - 38, 2 ** 40]


def gen_params(rng, seven=False):
    f = rng.choice([1, 1, 3, 3, 2]) if seven else 1
    p = [rng.choice([1, 2, 1, 2, 3, 0]), rng.choice([1, 2, 3, 4, 4, 8, 8, 5, 0] if rng.random() < .3 else [4, 8] if f == 3 else [1, 2, 3, 4]), rng.choice([8000, 8000, 44100, 1, 0, 2 ** 31]), rng.choice([0, 0, 0, 1, 2, 3, 7]),
         NONE if rng.random() < .95 else text("ULAW"), text(rng.choice(["not compressed", ""]))]
    return p + ([f] if seven else [])


def gen_write(rng):
    ops = []
    if rng.random() < .8:
        ops.append(["setparams"] + gen_params(rng, rng.random() < .5))
    for _ in range(rng.randrange(1, 10)):
        n = rng.choice(["close", "close", "del", "exit", "enter", "setnch", "setwidth", "setrate", "setnframes", "setformat", "setcomptype", "setparams", "nch", "width", "rate", "nframes", "format", "tell", "comptype", "compname",
                        "params", "needs", "header", "ensure", "patch", "initfp"] + ["raw"] * 9 + ["frames"] * 9)
        o = [n]
        if n in ("setnch", "setnframes", "header", "ensure"):
            o.append(rng.choice([1, 2, 3, 0, 4, 8]) if rng.random() < .8 else rng.choice(BIG))
        elif n == "setwidth":
            o.append(rng.choice([1, 2, 3, 4, 8, 0, 5, -1]))
        elif n == "setformat":
            o.append(rng.choice([1, 3, 3, 0, 65534]))
        elif n == "setrate":
            o.append(rng.choice([8000, 1, 0, -5, 2 ** 32, {"raise": ["ValueError", "nan"]}]))
        elif n == "setcomptype":
            o += [rng.choice([NONE, NONE, text("X")]), text("n")]
        elif n == "setparams":
            o += gen_params(rng, rng.random() < .5) if rng.random() < .9 else [1] * rng.choice([0, 1, 5, 8, 9])
        elif n in ("raw", "frames"):
            o += [rng.random() < .8, some(rng, rng.choice([0, 1, 2, 3, 4, 6, 8, 12, 16]))]
        ops.append(o)
    if rng.random() < .6:
        ops.append(["close"])
    pre = some(rng, 3) if rng.random() < .15 else []
    return {"data": pre, "pos": len(pre), "ops": ops}


def gen_case(rng):
    fn = rng.choice(["swap", "chunk", "chunk", "chunk", "read", "read", "read", "read", "read", "write", "write", "write", "write", "write", "open"])
    if fn == "swap":
        w = rng.choice([1, 2, 3, 4, 0, 8])
        return {"mod": "textlibs", "fn": "wv.swap", "data": some(rng, rng.choice([w * rng.randrange(4), rng.randrange(9)])), "width": w}
    if fn == "open":
        c = {"data": wav(rng), "mode": rng.choice([None, None, None, text("r"), text("rb"), text("w"), text("wb"), text("x"), text(""), text("rw"), True]),
             "fmode": rng.choice([None, text("r"), text("rb"), text("wb"), text("w"), text("rb+")])}
    else:
        c = {"chunk": gen_chunk, "read": gen_read, "write": gen_write}[fn](rng)
    c |= {"mod": "textlibs", "fn": "wv." + fn, "kind": rng.choice([1, 1, 1, 1, 0, 2]), "tape": tape(rng, 30)}
    if fn != "chunk":
        c |= {"path": rng.random() < .25, "big": rng.random() < .2}
    if fn == "open" and c["path"] and c["mode"] is None:  # a name has no attribute `mode`
        c["mode"] = text("rb")
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
