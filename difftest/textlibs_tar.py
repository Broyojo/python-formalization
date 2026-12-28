"""Differential test: Lib/tarfile.py against lean/PyLean/TextLibs/Ta.

The real functions run with `os`, `sys`, `shutil`, `time`, `print`, the files and the objects of `zlib`, `bz2`, `lzma` and `compression.zstd` replaced by objects whose calls are steps: a step writes its
arguments to a log and gives something chosen when the case is made, or raises. The model gets these outcomes as a tape and must give the same outcome, the same attributes of the objects, and the same log.
An attribute that is not set is the text 'unset' in the comparison, on both sides, and not None. No real compression module is used, so that bz2 can be missing.

Usage: python3 difftest/textlibs_tar.py --cases 20000 --seed 1
"""

import builtins
import io
import random
import struct
import sys
import types
import zlib
from types import SimpleNamespace as NS

import common
import textlibs_zipfile as G
from textlibs_gzip import oftm, tm, totm
from textlibs_zipfile import S, T, U, blob, step

rnd = lambda p: S.rng.random() < p


class LZMAError(Exception):
    pass


class ZstdError(Exception):
    pass


G.EXC.update({"LZMAError": LZMAError, "ZstdError": ZstdError})
ANY = ("OSError", "ValueError", "error", "LZMAError", "ZstdError")


class Reader:
    """`io.BufferedReader`: only what `ExFileObject.__init__` gives to it"""

    def __init__(self, raw):
        assert type(raw) is Z._FileInFile
        step("buffered", [raw.name], [raw.fileobj.k, raw.offset, raw.size, raw.position, int(raw.closed), raw.map_index] + [x for b in raw.map for x in blk(b)])


class Cmp:
    """A compressor or a decompressor. A real object has the methods of one of the two; this one has all, as the model: a call of the wrong kind (`write` on a stream that was opened for reading) is a step here."""

    def __init__(self, n):
        self.n = n

    compress = lambda s, d: bytes(step("compress", [s.n, bytes(d)], make=lambda: list(blob(S.rng, 9)), raises=ANY))
    flush = lambda s: bytes(step("flush", [s.n], make=lambda: list(blob(S.rng, 5)), raises=ANY))

    unconsumed_tail = property(lambda s: bytes(step("tail", [s.n], make=lambda: list(blob(S.rng, 5)) if rnd(.4) else [], raises=ANY)))
    needs_input = property(lambda s: step("needs", [s.n], make=lambda: rnd(.7)))
    decompress = lambda s, d, n: bytes(step("decompress", [s.n, d], [n], make=lambda: list(blob(S.rng, 7)), raises=ANY))


def plain(a, k):
    assert not k
    return a


def maker(cls, name, chk=plain):
    def f(*a, **k):
        a = [x for n in chk(a, k) for x in ([0] if n is None else [1, n])]
        return cls(U(step("make", [name], a, make=lambda: T("c1"), raises=ANY)))
    return f


def preset(a, k):
    assert not a and list(k) == ["preset"]
    return [k["preset"]]


MODS = {
    "zlib": NS(crc32=zlib.crc32, error=struct.error, DEFLATED=8, MAX_WBITS=15, DEF_MEM_LEVEL=8, compressobj=maker(Cmp, "zlib.compressobj"), decompressobj=maker(Cmp, "zlib.decompressobj")),
    "bz2": NS(BZ2Decompressor=maker(Cmp, "bz2.BZ2Decompressor"), BZ2Compressor=maker(Cmp, "bz2.BZ2Compressor")),
    "lzma": NS(LZMAError=LZMAError, LZMADecompressor=maker(Cmp, "lzma.LZMADecompressor"), LZMACompressor=maker(Cmp, "lzma.LZMACompressor", preset)),
    "compression": NS(zstd=NS(ZstdError=ZstdError, ZstdDecompressor=maker(Cmp, "zstd.ZstdDecompressor"), ZstdCompressor=maker(Cmp, "zstd.ZstdCompressor"))),
}


def imp(name, g=None, l=None, fromlist=(), level=0):
    if name == "warnings":
        return NS(warn=lambda text, cls, stacklevel: step("warn", [text, cls.__name__], [stacklevel], raises=("DeprecationWarning", "ValueError")))
    if name == "io":
        return NS(**{**vars(io), "BufferedReader": Reader})
    if name in MODS:
        assert name != "compression" or fromlist == ("zstd",)
        step("import", ["compression.zstd" if name == "compression" else name], raises=("ImportError", "ImportError", "ValueError"))
        return MODS[name]
    return __import__(name, g, l, fromlist, level)


def print_(s, end):
    step("print", [s, end], raises=ANY)


Z = types.ModuleType("tarfile_copy")
Z.__dict__.update({"__name__": "tarfile", "__file__": sys.modules["io"].__file__.replace("io.py", "tarfile.py"), "__builtins__": {**vars(builtins), "__import__": imp, "print": print_}})
exec(compile(open(Z.__file__, encoding="utf-8").read(), Z.__file__, "exec"), Z.__dict__)


class File:
    def __init__(self, k):
        self.k = k

    def read(self, n):
        return bytes(step("fread", [chr(self.k)], [n], make=lambda: feed(n), raises=ANY))

    def write(self, b):
        step("write", [chr(self.k), b], raises=ANY)
        return S.rng and 1

    seek = lambda s, n: step("fseek", [chr(s.k)], [n], raises=ANY)
    seekable = lambda s: step("seekable", [chr(s.k)], make=lambda: rnd(.5), raises=ANY)
    close = lambda s: step("fclose", [chr(s.k)], raises=ANY)


def feed(n):
    """What a file gives: the bytes that are made for the case; now and then less or more than asked for"""
    f = S.feed
    if f is None:
        return list(S.rng.randbytes(max(0, n + S.rng.choice([0] * 12 + [-1, 1]))))
    k = len(f) if n < 0 else min(n, 16)
    if rnd(.2) and k > 1:
        k = S.rng.randrange(1, k)
    d, S.feed = f[:k], f[k:]
    return list(d)


class Name:
    def __init__(self, n):
        self.n = n


def llf(name, mode):
    return File(step("open", ["" if name is None else chr(name.n), mode], make=lambda: S.rng.choice([5, 6]), raises=ANY))


def osx(binary):
    d = NS(O_RDONLY=0, O_WRONLY=1, O_CREAT=64, O_TRUNC=512, fspath=lambda n: U(step("fspath", [chr(n.n)], make=lambda: T(S.rng.choice(NAMES)), raises=("TypeError",))), path=NS(basename=lambda n: n.rpartition("/")[2]),
           open=lambda n, f, m: step("os.open", [chr(n)], [f, m], make=lambda: S.rng.choice([0, 3, 7]), raises=ANY), close=lambda f: step("os.close", (), [f], raises=ANY),
           read=lambda f, n: bytes(step("os.read", (), [f, n], make=lambda: list(blob(S.rng, 6)), raises=ANY)), write=lambda f, b: step("os.write", [b], [f], make=lambda: S.rng.randrange(len(b) + 1), raises=ANY))
    if binary:
        d.O_BINARY = 32768
    return d


class Out:
    @property
    def encoding(self):
        v = step("encoding", make=lambda: S.rng.choice([None, T("utf-8"), T("ascii")]), raises=("ValueError",))
        return None if v is None else U(v)


class Text(str):
    def encode(self, encoding, errors):
        return Bytes(step("encode", [self, encoding, errors], make=lambda: list(blob(S.rng, 5)), raises=ANY))


class Bytes(bytes):
    def decode(self, encoding):
        return U(step("decode", [bytes(self), encoding], make=lambda: T("dé"), raises=ANY))


Z.shutil = NS(copyfileobj=lambda s, d, n: step("copyall", [chr(s.k), chr(d.k)], [n], raises=ANY))
Z.time = NS(time=lambda: totm(step("time", make=lambda: tm(S.rng), raises=("ValueError",))))
Z.sys = NS(stdout=Out())
LowLevel = Z._LowLevelFile
CODECS = [("utf-8", "surrogateescape"), ("utf-8", "strict"), ("ascii", "strict")]
ERRS = [Z.AbsolutePathError, Z.OutsideDestinationError, Z.SpecialFileError, Z.AbsoluteLinkError, Z.LinkOutsideDestinationError, Z.LinkFallbackError]
EXN = {struct.error: "zlib.error", OSError: "OSError", LZMAError: "lzma.LZMAError", ZstdError: "zstd.ZstdError"}
NAMES = ["a", "d/b.gz", ".gz", "", "x.gz.gz", "é.gz", "Ж.gz", "n\0m", "a/", "gz", "\xff\u0100", "/a/b.tar.gz"]


def blk(b):
    return [int(b[0]), b[1], b[2]] + ([0] if b[3] is None else [1, b[3]])


def proxj(p):
    return [p.fileobj.k, list(p.buf), p.__dict__["read"].__self__.k if "read" in p.__dict__ else "unset"]


def stj(s):
    d = dict(s.__dict__)
    q = lambda n, f=lambda v: v: f(d.pop(n)) if n in d else "unset"
    out = [q("_extfileobj"), q("name", T), q("mode", T), q("comptype", T), q("fileobj", lambda f: f.k if type(f) is File else proxj(f)), q("bufsize"), q("buf", list), q("pos"), q("closed"), "zlib" in d, q("crc"), q("exception", lambda c: T(EXN[c])), q("cmp", lambda c: T(c.n))]
    assert d.pop("zlib", MODS["zlib"]) is MODS["zlib"] and not d, d
    return out


def outcome(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return [type(e).__name__, str(e)]


BASE = Z._Stream


class Stream(BASE):
    """The class with its finalizer off: `__del__` is called as a step of the case"""

    def __del__(self):
        pass


Stream.__name__ = "_Stream"


def call(c):
    S.log = []
    ll, st = LowLevel.__new__(LowLevel), Stream.__new__(Stream)
    px = Z._StreamProxy.__new__(Z._StreamProxy)
    px.fileobj, px.buf = File(0), b""
    ff = Z._FileInFile.__new__(Z._FileInFile)
    ff.fileobj, ff.offset, ff.size, ff.position, ff.name, ff.closed, ff.map_index, ff.map = File(0), 0, 0, 0, "", True, 0, []
    mp = lambda m: None if m is None else [tuple(x) for x in m]
    ap = lambda j: None if j is None else j

    def err(k, n, p):
        i = NS(name=U(n))
        e = ERRS[k](i, U(p)) if k in (1, 4, 5) else ERRS[k](i)
        assert e.tarinfo is i and len(e.args) == 1 and set(e.__dict__) <= {"tarinfo", "_path"} and isinstance(e, Z.FilterError) and isinstance(e, Z.TarError)
        return [type(e).__name__, T(e.tarinfo.name), T(e._path) if "_path" in e.__dict__ else None, T(e.args[0])]

    def into(b):
        a = bytearray(b)
        return [ff.readinto(a), list(a)]

    def llinit(n, m, b):
        Z.os = osx(b)
        ll.__init__(n, U(m))

    def ffinit(k, o, s, n, m):
        ff.__dict__.clear()
        ff.__init__(File(k), o, s, U(n), *([] if m is None else [mp(m)]))

    def pxinit(k):
        px.__dict__.pop("read", None)
        old = dict(px.__dict__)
        try:
            px.__init__(File(k))
        except BaseException:
            px.__dict__.update(old)  # the model makes a new object
            raise

    def init(n, m, ct, f, b, l, p, t):
        st.__init__(None if n is None else Name(n), U(m), U(ct), None if f is None else File(f), b, l, p, totm(t))
    f1, f2 = File(1), File(2)
    calls = {
        "stn": lambda k, s, n: list(Z.stn(None if s is None else U(s), n, *CODECS[k])), "nts": lambda k, b: T(Z.nts(bytes(b), *CODECS[k])), "nti": lambda b: Z.nti(bytes(b)), "itn": lambda n, d, f: (lambda b: [{bytearray: True, bytes: False}[type(b)], list(b)])(Z.itn(totm(n), d, f)),
        "chksums": lambda b: list(Z.calc_chksums(bytes(b))), "copy": lambda l, b, e: Z.copyfileobj(f1, f2, l, [OSError, Z.ReadError][e], b), "saferead": lambda n: list(Z._safe_read(f1, n)), "print": lambda s: Z._safe_print(Text(U(s))), "err": err,
        "llinit": llinit, "llclose": lambda: ll.close(), "llread": lambda n: list(ll.read(n)), "llwrite": lambda b: ll.write(bytes(b)),
        "pxinit": pxinit, "pxread": lambda n: list(px.read(n)), "pxtype": lambda: T(px.getcomptype()), "pxclose": lambda: px.close(),
        "ffinit": ffinit, "ffread": lambda n: list(ff.read(n) if n is not None else ff.read()), "ffinto": into, "ffseek": lambda p, w: ff.seek(p, w), "fftell": lambda: ff.tell(), "ffseekable": lambda: ff.seekable(), "ffclose": lambda: ff.close(), "ffflush": lambda: ff.flush(),
        "ffmode": lambda: T(ff.mode), "ffreadable": lambda: ff.readable(), "ffwritable": lambda: ff.writable(), "ex": lambda k, o, s, n, m: Z.ExFileObject(NS(fileobj=File(k)), NS(offset_data=o, size=s, name=U(n), sparse=mp(m))) and None,
        "init": init, "write": lambda b: st.write(bytes(b)), "rawwrite": lambda b: st._Stream__write(bytes(b)), "close": lambda: st.close(), "del": lambda: BASE.__del__(st), "read": lambda n: list(st.read(n)), "readin": lambda n: list(st._read(n)), "rawread": lambda n: list(st._Stream__read(n)),
        "readgz": lambda: st._init_read_gz(), "writegz": lambda l, t: st._init_write_gz(l, totm(t)), "tell": lambda: st.tell(), "seek": lambda p: st.seek(p)}
    Z.os, Z._LowLevelFile = osx(True), llf
    out = []
    for m, *x in c["args"]:
        v = outcome(lambda: calls[m](*x))
        out.append([v, [ll.__dict__.get("fd", "unset"), proxj(px), [ff.fileobj.k, ff.offset, ff.size, ff.position, T(ff.name), ff.closed, ff.map_index, [blk(b) for b in ff.map]], stj(st)]])
    return [out, list(S.log)]


def gen_case(r):
    while True:
        try:
            return gen_one(r)
        except SystemExit:
            pass


def field(r):
    """A number field, right or nearly"""
    k = r.randrange(9)
    if k < 2:
        return [r.choice([128, 255])] + list(blob(r, 12))
    if k == 2:
        return list(blob(r, 13))
    d = "".join(r.choice("01234567") for _ in range(r.randrange(12)))
    if k > 5:
        d = r.choice(["", "", " ", "\t ", "+", "-", " -", "0o", "0O_", "+0o", "0_", "_", "0b"]) + d + r.choice(["", "", " ", "\n", "_", "_7", "__7", "8", "\x1c", "\x0b", "\x85", "x"])
    return list(d.encode("latin-1")) + r.choice([[], [0], [0, 32], [32, 0], [0, 200], [32]])


def head(r):
    f = r.choice([0, 0, 8, 8, 4, 16, 2, 28, 30, 12, 26, r.randrange(256)])
    d = r.choice([b"\x1f\x8b\x08"] * 14 + [b"\x1f\x8b\x07", b"\x1f\x8a\x08"]) + bytes([f]) + r.randbytes(6)
    if f & 4:
        x = blob(r, 5)
        d += struct.pack("<H", len(x)) + x
    for b in (8, 16):
        if f & b:
            d += r.choice([b"\0", b"ab\0", b"\xe9\0"])
    if f & 2:
        d += b"\1\2"
    return d if r.random() < .9 else d[:r.randrange(len(d))]


MAGIC = [b"\x1f\x8b\x08", b"\x1f\x8b\x08", b"\x1f\x8b", b"BZh91AY&SY", b"BZh91AY&S", b"BZ0", b"\x5d\0\0\x80", b"\x5d\0\0\0", b"\xfd7zXZ", b"\xfd7zX", b"\x28\xb5\x2f\xfd", b"\x28\xb5", b"", b"abc"]


def gen_one(r):
    yn = lambda p=.5: r.random() < p
    data = lambda n=9: list(blob(r, n))
    name = lambda: T(G.txt(r))
    size = lambda: r.choice([0, 1, 2, 3, 5, 8, 20, -1, -3, None] if yn(.3) else [0, 1, 2, 3, 5, 8, 20])
    nsize = lambda: r.choice([0, 1, 2, 5, 8, 20, -1, -2])
    kind = r.choice(["num", "num", "num", "sum", "copy", "print", "err", "ll", "px", "ff", "ff", "ff", "st", "st", "st", "st", "st", "st"])
    c = {"mod": "textlibs", "fn": "tar.seq"}
    S.feed = blob(r, 40)
    if kind == "num":
        def one():
            k = r.randrange(6)
            if k == 0:
                return ["stn", r.randrange(3), None if yn(.05) else name(), r.randrange(12)]
            if k == 1:
                b = blob(r, 6) if yn(.3) else G.txt(r).encode("utf-8", "surrogatepass")
                return ["nts", r.randrange(3), list(b + r.choice([b"", b"\0", b"\0a\0", b"\0\xff"]))]
            if k < 4:
                return ["nti", field(r)]
            d = r.choice([2, 3, 8, 8, 12])
            e = r.choice([8 ** (d - 1), 256 ** (d - 1), -(256 ** (d - 1)), 0, r.randrange(256 ** d), -r.randrange(256 ** d), r.randrange(8 ** d)]) + r.choice([-1, 0, 0, 1])
            return ["itn", r.choice([e, e, e, e, e, tm(r), None]), d, r.choice([0, 1, 1, 1, 2, 5])]
        a = [one() for _ in range(4)]
    elif kind == "sum":
        b = r.choice([r.randbytes(512), r.randbytes(512), bytes(512), b"\xff" * 512, r.randbytes(r.choice([0, 5, 511, 513, 600]))])
        a = [["chksums", list(b)]]
    elif kind == "copy":
        S.feed = None if yn(.9) else S.feed
        n = r.choice([None, 0, 1, 2, 3, 5, 6, 7, 12, 40])
        a = [["copy", n, r.choice([None, 0, 1, 2, 3, 7, 512]) if n is None or n < 9 else r.choice([None, 3, 7, 512]), r.randrange(2)]]
        if yn(.3):
            S.feed = blob(r, 40)
            a = [["saferead", r.choice([0, 5, -1, 2**20, 2**20 + 1, 2**20 + 7, 2**21, 2**40])]]
    elif kind == "print":
        a = [["print", name()]]
    elif kind == "err":
        a = [["err", r.randrange(6), name(), name()] for _ in range(3)]
    elif kind == "ll":
        a = [["llinit", r.randrange(1, 9), T(r.choice(["r", "w", "r", "w", "a", "rb", "", "'"])), yn()]] if yn(.9) else []
        a += G.ops(r, [["llread", nsize], ["llwrite", data], ["llclose"]], 5)
    elif kind == "px":
        S.feed = r.choice(MAGIC) + blob(r, 9)
        a = [["pxinit", r.randrange(3, 6)], ["pxtype"]] + G.ops(r, [["pxread", nsize], ["pxread", nsize], ["pxtype"], ["pxclose"]], 6)
    elif kind == "ff":
        S.feed = None if yn(.9) else S.feed
        n, m, p = r.choice([0, 1, 5, 9, 20, 30]), None, 0
        if yn(.7):
            m = []
            for _ in range(r.randrange(5)):
                o = p + r.choice([0, 0, 1, 2, 4])
                k = r.randrange(5)
                m.append([o, k])
                p = o + k
            n = p + r.choice([0, 0, 1, 4])
            if yn(.1):
                m = [[x + r.choice([0, 0, -1, 1, 3]), y + r.choice([0, 0, -1, 2])] for x, y in m]
        a = [["ffinit", r.randrange(3, 6), r.choice([0, 512, 1024, 7]), n, name(), m]]
        a += G.ops(r, [["ffread", size], ["ffread", size], ["ffread", size], ["ffinto", data], ["ffseek", lambda: r.randrange(-6, 34), lambda: r.choice([0, 0, 0, 1, 1, 2, 2, 3, -1])], ["ffseek", lambda: r.randrange(20), lambda: 0], ["fftell"], ["ffseekable"], ["ffclose"], ["ffflush"], ["ffmode"], ["ffreadable"], ["ffwritable"]], 12)
        if yn(.1):
            a = [["ex", *a[0][1:]]]
    else:
        ct = r.choice(["tar", "tar", "gz", "gz", "gz", "bz2", "xz", "zst", "*", "*", "zip", "'"] if yn(.8) else ["gz", "xz"])
        m = r.choice(["r", "r", "r", "w", "w"]) if ct != "*" or yn(.1) else "r"
        S.feed = (head(r) if ct == "gz" else r.choice(MAGIC + [head(r)] * 9) if ct == "*" else b"") + blob(r, 40)
        bs = r.choice([1, 2, 3, 5, 512, 10240] + ([0, -1] if m == "r" else []))
        a = [["init", None if yn(.2) else r.randrange(1, 9), T(m), T(ct), None if yn() else 4, bs, r.choice([9, 1, None]), r.choice([None, 6]), tm(r) if yn(.7) else None]] if yn(.97) else []
        nb = [["read", size], ["read", size], ["read", size], ["seek", lambda: r.randrange(30)], ["seek", lambda: r.randrange(30)], ["readin", nsize], ["rawread", nsize], ["readgz"]]
        wr = [["write", lambda: data(12)], ["write", lambda: data(12)], ["write", lambda: data(12)], ["rawwrite", data], ["writegz", lambda: r.choice([None, 9]), lambda: tm(r)]]
        a += G.ops(r, [["tell"], ["close"], ["del"]] + (nb * 2 + wr[:1] if m == "r" and bs > 0 else nb * 2 if m == "r" else wr * 2 + nb[:1]), 9)
        if yn(.4):
            a.append(["close"])
    c["args"] = a
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, .03, .1]), None, []
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
