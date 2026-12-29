"""Differential test: Lib/gzip.py against lean/PyLean/TextLibs/Gz.

The real functions run with the files, the buffers of `io`, the objects of `zlib`, `time.time`, `open` and `warnings` replaced by objects whose calls are steps: a step writes its arguments to a log and gives something chosen when the case is made, or raises. The model gets these outcomes as a tape and must give the same outcome, the same attributes of the object and the same log. `crc32` is the real one. A step of a BufferedWriter may first give pieces to `_write_raw` of its object, as the real one does through `_WriteBufferStream`.

Usage: python3 difftest/textlibs_gzip.py --cases 20000 --seed 1
"""

import gzip as Z
import io
import random
import struct
import sys
import types
import warnings
import weakref
import zlib
from types import SimpleNamespace as NS

import common
import textlibs_zipfile as G
from textlibs_zipfile import S, T, U, blob, nxt, step

Z = types.ModuleType("gzip_copy")
Z.__dict__.update({"__file__": sys.modules["gzip"].__file__})
exec(compile(open(Z.__file__).read(), Z.__file__, "exec"), Z.__dict__)
OSE = ("OSError", "ValueError", "RuntimeError")
rnd = lambda p: S.rng.random() < p
HDR = b"\x1f\x8b\x08"
CUR = NS(gz=None, fin=False)


def sure(name, args, make):
    """A step that cannot raise"""
    p, S.p = S.p, 0
    try:
        return step(name, args, make=make)
    finally:
        S.p = p


class Obj:
    """A file name that is no str and no bytes, but may be a path"""

    def __init__(self, n):
        self.n = n


class Pth(Obj):
    pass


def ofname(v):
    return {"s": T(v)} if isinstance(v, str) else {"b": list(v)} if isinstance(v, bytes) else v.n


def toname(j, cls=Pth):
    return U(j["s"]) if isinstance(j, dict) and "s" in j else bytes(j["b"]) if isinstance(j, dict) and "b" in j else cls(j["p"] if isinstance(j, dict) else j)


def namet(v):
    return "s" + v if isinstance(v, str) else b"b" + v if isinstance(v, bytes) else "o" + chr(0 if v is None else v.n)


def oftm(t):
    return {"f": struct.unpack("<Q", struct.pack("<d", t))[0]} if isinstance(t, float) else t


def totm(j):
    return struct.unpack("<d", struct.pack("<Q", j["f"]))[0] if isinstance(j, dict) else j


def tm(r):
    x = r.choice([0, 1, -1, 5, 2**32 - 1, 2**32, 2**31, -(2**70), r.randrange(2**32), 0.0, -0.0, 0.5, -0.5, 1.99, 4294967295.0, 4294967295.9, 4294967296.0, float("inf"), float("-inf"), float("nan"), 1e300, r.random() * 5e9])
    return oftm(x)


class File:
    def __init__(self, n):
        self.k = n

    def read(self, n):
        return bytes(step("fread", [chr(self.k)], [n], make=lambda: feed(n), raises=OSE))

    seek = lambda s, n: step("fseek", [chr(s.k)], [n], make=lambda: n, raises=OSE)
    write = lambda s, d: step("write", [chr(s.k), d], raises=OSE)
    flush = lambda s: step("fflush", [chr(s.k)], raises=OSE)
    close = lambda s: step("fclose", [chr(s.k)], raises=OSE)
    fileno = lambda s: step("fileno", [chr(s.k)], make=lambda: 7, raises=OSE)
    __repr__ = lambda s: "<f>" if CUR.fin else U(step("repr", [chr(s.k)], make=lambda: T(S.rng.choice(["<f 1>", "", "x", "ab"]))))

    @property
    def name(self):
        return toname(step("name", [chr(self.k)], make=lambda: S.rng.choice([{"s": T("a.gz")}, {"s": []}, {"b": list(b"q/b.gz")}, 4]), raises=("ValueError",)))

    @property
    def mode(self):
        v = step("mode", [chr(self.k)], make=lambda: S.rng.choice([T("rb"), T("wb"), T("ab"), T("r+b"), T("xb"), T("q"), [], "int"]), raises=("ValueError",))
        return 5 if v == "int" else U(v)


def feed(n):
    """What a file gives: the bytes of a stream that is made for the case, less than asked for now and then"""
    f = S.feed
    k = len(f) if n < 0 else n
    if rnd(.1) and k > 1:
        k = S.rng.randrange(1, k)
    d, S.feed = f[:k], f[k:]
    return list(d)


class Comp:
    def __init__(self, n):
        self.n = n

    compress = lambda s, d: bytes(step("compress", [s.n, bytes(d)], make=lambda: list(blob(S.rng, 4)), raises=OSE))
    flush = lambda s, *m: bytes(step("cflush", [s.n], m, make=lambda: list(blob(S.rng, 4)), raises=OSE))


class Dec:
    """A decompressor that knows the sums of what it gives, so that the end of a member can be right"""

    def __init__(self, wbits):
        assert wbits == -15
        self.n = U(step("newdec", make=lambda: T(S.rng.choice(["d", "e"]))))

    eof = property(lambda s: step("eof", [s.n], make=lambda: S.end))
    needs_input = property(lambda s: step("needs", [s.n], make=lambda: rnd(.8)))
    unused_data = property(lambda s: bytes(step("unused", [s.n], make=lambda: list(S.unused))))

    def decompress(self, d, n):
        def make():
            S.unused = b""
            o = blob(S.rng, 6) if rnd(.8) else b""
            S.crc, S.n = zlib.crc32(o, S.crc), S.n + len(o)
            S.end = rnd(.5)
            if S.end:
                S.unused = trailer(S.crc, S.n) + more() if rnd(.8) else b""
                if not S.unused:
                    S.feed = trailer(S.crc, S.n) + more()
                S.crc = S.n = 0
            return list(o)
        return bytes(step("decompress", [self.n, d], [n], make=make, raises=("ValueError", "OSError")))


def trailer(c, n):
    r = S.rng
    return struct.pack("<LL", c ^ r.choice([0] * 12 + [1, 1 << 31]), n + r.choice([0] * 12 + [1])) [:r.choice([8] * 9 + [5])]


def more():
    r = S.rng
    return bytes(r.choice([0, 0, 0, 1, 3])) + (header(r) + blob(r, 5) if r.random() < .4 else r.choice([b"", b"", b"", b"x", b"\x1f"]))


def header(r):
    f = r.choice([0, 0, 8, 8, 2, 4, 16, 1, 32, r.randrange(32), r.randrange(32), 30, 26, r.randrange(256)])
    d = r.choice([HDR] * 12 + [b"\x1f\x8b\x07", b"\x1f\x8a\x08"]) + bytes([f]) + struct.pack("<L", r.choice([0, 5, 2**32 - 1, r.randrange(2**32)])) + b"\0\xff"
    if f == 8:
        return d + r.choice([b"n\0", b"\0", b"na\xff\0"])
    if f & 4:
        x = blob(r, 5)
        d += struct.pack("<H", len(x)) + x
    for b in (8, 16):
        if f & b:
            d += r.choice([b"\0", b"ab\0", b"\xe9\0"])
    if f & 2:
        d += struct.pack("<H", zlib.crc32(d) & 0xffff ^ r.choice([0] * 9 + [1, 256]))
    return d if r.random() < .93 else d[:r.randrange(len(d))]


class Buf:
    """A buffer of `io`, with the object that it writes to"""

    def __init__(self, n, raw):
        self.k, self.raw_, self.gz = n, raw, CUR.gz

    def go(self, name, ints=(), make=lambda: None, *more):
        def mk():
            o = {"v": make()}
            if self.gz.mode == "wb" and rnd(.5 if name in ("bwrite", "bflush", "bclose") else .03):
                o["raw"] = [list(blob(S.rng, 5)) for _ in range(S.rng.randrange(1, 3))]
            return o
        o = nxt(name, [chr(self.k), *more], ints, mk, raises=OSE)
        for d in o.get("raw", []):
            self.gz._write_raw(bytes(d))
        return o["v"]
    flush = lambda s: s.go("bflush")
    close = lambda s: s.go("bclose")
    closed = property(lambda s: s.go("bclosed", make=lambda: rnd(.1)))
    read = lambda s, n: bytes(s.go("bread", [n], lambda: list(blob(S.rng, 5))))
    read1 = lambda s, n: bytes(s.go("bread1", [n], lambda: list(blob(S.rng, 5))))
    peek = lambda s, n: bytes(s.go("bpeek", [n], lambda: list(blob(S.rng, 5))))
    readinto = lambda s, b: s.go("binto", [b], lambda: 3)
    readinto1 = lambda s, b: s.go("binto1", [b], lambda: 4)
    seek = lambda s, o, w=0: s.go("bseek", [o, w], lambda: S.rng.randrange(50))
    readline = lambda s, n: bytes(s.go("bline", [n], lambda: [97, 10]))

    @property
    def raw(self):
        return NS(_last_mtime=self.go("bmtime", make=lambda: S.rng.choice([None, 0, 77])))

    def write(self, d):
        if isinstance(d, str):
            raise TypeError("a bytes-like object is required, not 'str'")
        return self.go("bwrite", (), lambda: len(d), d)


def reader(raw):
    n = step("newreader", [chr(raw._fp.file.k)], make=lambda: 21, raises=OSE)
    return Buf(n, raw)


def writer(raw, buffer_size):
    assert isinstance(raw, Z._WriteBufferStream) and raw.gzip_file() is CUR.gz
    o = nxt("newwriter", (), [buffer_size], lambda: {"v": 22}, raises=OSE)
    return Buf(o["v"], raw)


def fspath(n):
    return toname(step("fspath", [chr(n.n)], make=lambda: S.rng.choice([{"s": T("p/q.gz")}, {"b": list(b"z")}]), raises=("TypeError",))) if isinstance(n, Obj) else n


def open_(n, mode):
    return File(step("open", [namet(n), mode], make=lambda: S.rng.choice([5, 6]), raises=("FileNotFoundError", "PermissionError", "OSError", "ValueError")))


class Wrap:
    def __init__(self, f, encoding, errors, newline):
        q = lambda x: "" if x is None else "\1" + x
        self.f, self.n = f, step("wrap", [encoding, q(errors), q(newline)], make=lambda: 9, raises=("ValueError", "LookupError"))


def warn(m, c, *a, **k):
    if m == "unclosed GzipFile":
        assert c is ResourceWarning and k == {"source": CUR.gz, "stacklevel": 2}
    else:
        assert c is FutureWarning and a == (2,) and m.startswith("GzipFile was opened for writing, but this will change")
    step("warn", ["unclosed" if c is ResourceWarning else "mode"], raises=("ValueError",))


class Group:
    def __init__(self, p, g):
        self.p, self.g = p, g

    def add_argument(self, *names, action="", nargs="", default=(), metavar="", help=""):
        self.p.d.append("|".join([",".join(names), action, nargs, ",".join(default), metavar, help, str(int(self.g))]))


class Parser(Group):
    def __init__(self, description):
        super().__init__(self, False)
        self.d = [description]

    def add_mutually_exclusive_group(self):
        return Group(self, True)

    def parse_args(self):
        def make():
            k = S.rng.choice(["fast", "best", "decompress", "decompress", ""])
            return {**{x: x == k for x in ("fast", "best", "decompress")}, "args": [T(S.rng.choice(["-", "-", "a.gz", "b", ".gz", "é'.gz", "d/f.gz", "gz"])) for _ in range(S.rng.choice([1, 1, 2, 0]))]}
        v = step("parse", self.d, make=make)
        return NS(fast=v["fast"], best=v["best"], decompress=v["decompress"], args=[U(a) for a in v["args"]])


class SystemExit_(Exception):
    pass


SystemExit_.__name__ = "SystemExit"


def exit_(m):
    raise SystemExit_(m)


now = lambda: totm(step("now", make=lambda: tm(S.rng), raises=("ValueError",)))
Z.builtins = NS(open=open_)
Z.hex = lambda n: hex(48879) if n > 2**32 else hex(n)
Z.id = lambda o: 2**40
Z.time = NS(time=now)
Z.os = NS(PathLike=Pth, fspath=fspath, path=NS(basename=lambda n: n.rpartition(b"/" if isinstance(n, bytes) else "/")[2]))
Z.io = NS(BufferedReader=reader, BufferedWriter=writer, DEFAULT_BUFFER_SIZE=131072, SEEK_SET=0, SEEK_CUR=1, BytesIO=io.BytesIO, TextIOWrapper=Wrap,
          text_encoding=lambda e: U(step("encoding", [] if e is None else [e], make=lambda: T("utf-8" if e is None else e))))


def compressobj(*a):
    assert a[1:] == (8, -15, 8, 0)
    return Comp(U(step("compressobj", (), a[:1], make=lambda: T("c1"), raises=("ValueError",))))


class Do:
    def __init__(self, wbits):
        assert wbits == -15

    def decompress(self, d):
        def make():
            o, k = blob(S.rng, 6), S.rng.randrange(min(len(d), 4) + 1)
            rest = trailer(zlib.crc32(o), len(o)) + (more() if rnd(.6) else bytes(S.rng.randrange(3)))
            return {"v": list(o), "eof": rnd(.95), "rest": list(rest)}
        o = nxt("inflate", [d], make=make, raises=("ValueError",))
        self.eof, self.unused_data = o["eof"], bytes(o["rest"])
        return bytes(o["v"])


def zcompress(d, level, wbits):
    return bytes(step("zcompress", [d], [level, wbits], make=lambda: list(zlib.compress(d, level=6, wbits=31) if rnd(.9) else blob(S.rng, 12)), raises=("ValueError",)))


Z.zlib = NS(crc32=zlib.crc32, _ZlibDecompressor=Dec, compressobj=compressobj, decompressobj=Do, compress=zcompress, DEFLATED=8, MAX_WBITS=15, DEF_MEM_LEVEL=8)


def pad(p):
    return [None if p._buffer is None else list(p._buffer), p._length, p.file.k if p.file else 0, p._read]


def rdj(r):
    g = lambda n: getattr(r, n, None)
    return [pad(r._fp), r._eof, r._pos, r._size, None if r._decompressor is None else T(r._decompressor.n), r._new_member, r._last_mtime, g("_crc"), g("_stream_size")]


def gzj(z):
    g = lambda n: getattr(z, n, None)
    m = z._write_mtime if hasattr(z, "_write_mtime") else None
    k = lambda f: None if f is None else f.k
    return [None if g("mode") is None else T(z.mode), k(g("fileobj")), k(g("_buffer")), k(z.myfileobj), ofname(z.name) if hasattr(z, "name") else None, g("crc"), g("size"), g("offset"), g("compress") and T(z.compress.n),
            None if not hasattr(z, "_write_mtime") else "none" if m is None else oftm(m), g("_buffer_size")]



def outcome(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return [type(e).__name__, str(e)]


class Gzf(Z.GzipFile):
    """The class with its finalizer off: `__del__` is called as a step of the case"""

    def __del__(self):
        pass

    def __init__(self, *a, **k):
        CUR.gz = self
        super().__init__(*a, **k)


Gzf.__name__ = "GzipFile"
BASE = Z.GzipFile
Z.GzipFile = Gzf


def dele(z):
    """`__del__` of the class: a print of an exception is a step, and Python calls it on the interpreter's hook"""
    old = sys.unraisablehook
    err = []

    def hook(u):
        try:
            step("unraisable", [type(u.exc_value).__name__, str(u.exc_value)])
        except Exception as e:
            err.append(e)
    sys.unraisablehook = hook
    CUR.gz, CUR.fin = z, True  # the repr of the object in the printed text is no step
    try:
        BASE.__del__(z)
    finally:
        CUR.fin = False
        sys.unraisablehook = old
        z.__dict__.pop("_finalizing", None)
    if err:
        raise err[0]


def call(c):
    S.log = []
    r = Z._GzipReader.__new__(Z._GzipReader)
    r._fp = Z._PaddedFile(File(0))
    r._eof, r._pos, r._size, r._decompressor, r._new_member, r._last_mtime = False, 0, -1, None, True, None
    r._decomp_factory, r._decomp_args = Dec, {"wbits": -15}
    z = Gzf.__new__(Gzf)
    z.mode = z.fileobj = z._buffer = None
    CUR.gz = z
    w = Z._WriteBufferStream.__new__(Z._WriteBufferStream)
    held = NS(ref=0)
    s = lambda j: None if j is None else U(j)
    f3 = File(3)
    out = []

    class Weak:
        def _write_raw(self, d):
            return step("raw", [chr(held.ref), d], make=lambda: len(d), raises=OSE)

    def init(n, m, l, f, t):
        z.__init__(None if n is None else toname(n), s(m), l, None if f is None else File(f), totm(t))

    def wbsinit(n):
        k = Weak()
        w.__init__(k)
        assert type(w.gzip_file) is weakref.ref and w.gzip_file() is k
        held.ref, held.k = n, k
        w.gzip_file = lambda: k if sure("alive", [chr(n)], lambda: rnd(.8)) else None

    def opened(f, m, l=6, e=None, er=None, nl=None):
        f = NS() if f is None else (File(f) if isinstance(f, int) else toname(f))
        v = Z.open(f, U(m), l, s(e), s(er), s(nl))
        return [v.n, gzj(v.f)] if isinstance(v, Wrap) else [None, gzj(v)]
    data = lambda d: "text" if d is None else bytes(d)

    def quiet(f):
        CUR.gz = z
        return f()
    zz = lambda n, enc=lambda v: v: lambda *a: quiet(lambda: enc(getattr(z, n)(*a)))
    calls = {
        "write32u": lambda v: Z.write32u(f3, v), "exact": lambda n: list(Z._read_exact(f3, n)), "null": lambda x: Z._read_until_null(f3, x), "header": lambda: Z._read_gzip_header(f3),
        "padinit": lambda n, d: r._fp.__init__(File(n), bytes(d)), "padread": lambda n: list(r._fp.read(n)), "prepend": lambda d: r._fp.prepend(bytes(d)), "padseek": lambda n: r._fp.seek(n), "padseekable": lambda: r._fp.seekable(),
        "rdinit": lambda n: r.__init__(File(n)), "initread": lambda: r._init_read(), "rdheader": lambda: r._read_gzip_header(), "readeof": lambda: r._read_eof(), "rdread": lambda n: list(r.read(n)), "rdrewind": lambda: r._rewind(),
        "compress": lambda d, l, t: list(Z.compress(bytes(d), l, mtime=totm(t))), "decompress": lambda d: list(Z.decompress(bytes(d))),
        "init": init, "mtime": lambda: z.mtime, "repr": lambda: T(repr(z)), "initwrite": lambda n: z._init_write(toname(n)), "tell": zz("tell"), "gzheader": zz("_write_gzip_header"), "write": lambda d: z.write(data(d)), "writeraw": lambda d: z._write_raw(data(d)),
        "checkread": lambda n: z._check_read(U(n)), "read": zz("read", list), "read1": zz("read1", list), "readinto": zz("readinto"), "readinto1": zz("readinto1"), "peek": zz("peek", list), "closed": lambda: z.closed, "close": zz("close"), "shut": zz("_close"),
        "flush": zz("flush"), "fileno": zz("fileno"), "rewind": zz("rewind"), "readable": zz("readable"), "writable": zz("writable"), "seekable": zz("seekable"), "seek": zz("seek"), "readline": zz("readline", list), "del": lambda: dele(z),
        "cls": lambda n: setattr(z, "__class__", type(U(n), (Gzf,), {})),
        "bufsize": lambda n: setattr(z, "_buffer_size", n), "wbsinit": wbsinit, "wbswrite": lambda d: w.write(bytes(d)), "wbsseekable": lambda: w.seekable(), "wbswritable": lambda: w.writable(), "open": opened, "openpath": lambda n, m: opened({"p": n}, m), "main": lambda: Z.main()}
    keep = sys.modules.get("argparse"), warnings.warn
    sys.modules["argparse"], warnings.warn = NS(ArgumentParser=Parser), warn
    Z.sys = NS(exit=exit_, stdin=NS(buffer=File(0)), stdout=NS(buffer=File(1)))
    try:
        for m, *x in c["args"]:
            v = outcome(lambda: calls[m](*x))
            out.append([v, [rdj(r), gzj(z), held.ref]])
    finally:
        sys.modules["argparse"], warnings.warn = keep
        w.gzip_file = None
    return [out, list(S.log)]


NAMES = ["a", "d/b.gz", ".gz", "", "x.gz.gz", "é.gz", "Ж.gz", "n\0m", "a/", "gz", "\xff\u0100"]


def gen_case(r):
    while True:
        try:
            return gen_one(r)
        except SystemExit:
            pass


def gen_one(r):
    yn = lambda p=.5: r.random() < p
    num = lambda: r.choice([0, 1, -1, 2, 5, 8, 100, 2**31, 2**32 - 1, 2**32, r.randrange(20)])
    data = lambda: list(blob(r, 9))
    name = lambda: r.choice([{"s": T(r.choice(NAMES))}, {"s": T(r.choice(NAMES))}, {"b": list(r.choice([b"a.gz", b"d/\xff.gz", b"", b".gz", b"x"]))}, 4])
    mode = lambda ms: T(r.choice(ms))
    kind = r.choice(["help", "pad", "read", "read", "read", "z", "gz", "gz", "gz", "gz", "gz", "wbs", "open", "open", "main", "main"])
    c = {"mod": "textlibs", "fn": "gz.seq"}
    S.feed = header(r) + blob(r, 9)
    if kind == "help":
        a = [r.choice([["write32u", num()], ["exact", num() % 30 - 1], ["null", r.choice([None, 0, 5, 2**32 - 1])], ["header"], ["header"], ["header"]]) for _ in range(r.randrange(1, 3))]
    elif kind == "pad":
        a = [["padinit", r.randrange(3, 6), data()]] + G.ops(r, [["padread", lambda: r.randrange(12)]] * 6 + [["prepend", data]] * 3 + [["padseek", num], ["padseekable"]], 9)
    elif kind == "read":
        a = [["rdinit", 3]] if yn(.97) else []
        a += G.ops(r, [["rdread", lambda: r.choice([-1, 0, 1, 5, 99])]] * 9 + [["initread"], ["rdheader"], ["readeof"], ["readeof"], ["rdrewind"], ["padread", lambda: 3]], 8)
    elif kind == "z":
        ms = b"".join(header(r) + blob(r, 6) for _ in range(1))
        a = [["compress", data(), r.choice([0, 1, 6, 9, -1, 10]), r.choice([None, tm(r), tm(r)])]] if yn() else [["decompress", list(r.choice([ms, ms, ms, b"", b"\0"]))]]
    elif kind == "gz":
        ms = r.choice([["r", "rb"], ["r", "rb"], ["w", "wb", "x", "ab", "a"], ["wb"], ["w"], ["rt", "U", "", "q", "b", "br", "rw", "wt"]] if yn(.8) else [["r", "w"]])
        a = [["init", r.choice([None, name(), name()]), None if yn(.15) else mode(ms), r.choice([0, 1, 6, 6, 9]), r.choice([None, 3, 4]), r.choice([None, tm(r)])]] if yn(.98 if not (long := yn(.15)) else .4) else []
        a = [["cls", T(r.choice(["Sub", "\xe9", "a" * 100, "a" * 101, "a" + "\xe9" * 60, "a" * 98 + "\u4e2d\u6587"]))]] * long + a
        rd = [["read", num], ["read1", num], ["readinto", lambda: 5], ["readinto1", lambda: 6], ["peek", num], ["rewind"], ["readline", num], ["mtime"]]
        wr = [["write", lambda: None if yn(.05) else data()]] * 6 + [["writeraw", lambda: None if yn(.05) else data()]] * 3 + [["flush", lambda: r.choice([2, 3, 4])]] * 3 + [["gzheader", lambda: r.choice([1, 6, 9])], ["initwrite", lambda: r.choice([{"s": T(r.choice(NAMES))}, {"b": list(b"d/a.gz")}])]]
        al = [["tell"], ["tell"], ["closed"], ["close"], ["close"], ["shut"], ["fileno"], ["readable"], ["writable"], ["seekable"], ["seek", lambda: r.randrange(-3, 40), lambda: r.choice([0, 0, 1, 1, 2])], ["seek", lambda: r.randrange(40), lambda: r.choice([0, 1])],
              ["repr"], ["del"], ["del"], ["checkread", lambda: T("read")]]
        a += [["bufsize", r.choice([1, 3, 10, 50])]] if yn(.7) else []
        a += G.ops(r, al + (rd * 2 + wr[:1] if ms[0][:1] == "r" else wr * 2 + rd[:3]), 9)
        if yn(.4):
            a.append(["close"])
    elif kind == "wbs":
        a = [["wbsinit", r.randrange(1, 9)]] + G.ops(r, [["wbswrite", data]] * 4 + [["wbsseekable"], ["wbswritable"]], 6)
    elif kind == "open":
        o = lambda p: None if yn(p) else T(r.choice(["utf-8", "", "x"]))
        m = r.choice(["rb", "r", "rt", "wt", "wt", "xt", "at", "tr", "rtb", "w", "wb", "rtt", "t", "", "q"])
        p = .5 if "t" in m else .93
        f = r.choice([None, 3, 3, name(), name(), name()])
        a = [["openpath", 4, T(m)]] if f == 4 else [["open", f, T(m), r.choice([1, 6, 9]), o(p), o(p), o(p)]]
    else:
        a = [["main"]]
    c["args"] = a
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, .03, .1]), None, []
    S.end, S.unused, S.crc, S.n = False, b"", 0, 0
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
