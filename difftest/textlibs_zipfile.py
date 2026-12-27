"""Differential test: Lib/zipfile/__init__.py against lean/PyLean/TextLibs/Zf.

The real functions run with `os`, `sys`, `stat`, `time` and the compression modules of the module replaced by objects whose calls are steps: a step writes its arguments to a log and gives something chosen when
the case is made, or raises. The model gets these outcomes as a tape and must give the same outcome, the same attributes of the object, and the same log. A file is bytes and a place in them; its steps can raise
or read less than asked for.

Usage: python3 difftest/textlibs_zipfile.py --cases 20000 --seed 1
"""

import builtins
import io
import os
import random
import struct
import warnings
import zipfile as Z
import zlib
from types import SimpleNamespace as NS

import common

REAL = NS(os=os, sys=Z.sys, stat=Z.stat, time=Z.time, bz2=Z.bz2, lzma=Z.lzma, zstd=Z.zstd, zlib=Z.zlib)
S = NS(rng=None, log=[], p=0, out=[], play=None)
T = lambda s: list(bytes(s)) if isinstance(s, (bytes, bytearray, memoryview)) else [ord(c) for c in s]
U = lambda t: "".join(map(chr, t))
EXC = {"BadZipFile": Z.BadZipFile, "error": struct.error}
SLOTS = [("orig_filename", "s"), ("filename", "s"), ("date_time", "t"), ("compress_type", "i"), ("compress_level", "o"), ("comment", "b"), ("extra", "b"), ("create_system", "i"), ("create_version", "i"), ("extract_version", "i"), ("reserved", "i"),
         ("flag_bits", "i"), ("volume", "i"), ("internal_attr", "i"), ("external_attr", "i"), ("header_offset", "u"), ("CRC", "u"), ("compress_size", "i"), ("file_size", "i"), ("_raw_time", "u"), ("_end_offset", "o")]


def nxt(name, args=(), ints=(), make=lambda: {}, raises=("ValueError", "OSError", "RuntimeError")):
    if len(S.log) > 400:
        raise SystemExit("too many steps")
    S.log.append([name, [T(a) for a in args], list(ints)])
    if S.play is not None:
        o = S.play.pop(0) if S.play else {}
    else:
        o = make() if S.rng.random() >= S.p else {"raise": [S.rng.choice(raises), "x"]}
        S.out.append(o)
    if "raise" in o:
        raise (EXC.get(o["raise"][0]) or getattr(builtins, o["raise"][0]))(o["raise"][1])
    return o


def step(name, args=(), ints=(), make=lambda: None, **k):
    return nxt(name, args, ints, lambda: {"v": make()}, **k)["v"]


class Pth:
    def __init__(self, n):
        self.n = n


def txt(r, n=8, pool=None):
    pool = pool or r.choice(["ab/", "ab/\\.", "a\0b/", "é░ÿ\x80\x7f√", "aЖ漢\U0001f600", "a\ud800\udfff", "'\"\n\\", "\xa0\x9fß"])
    return "".join(r.choice(pool) for _ in range(r.randrange(n)))


def blob(r, n):
    return bytes(r.randrange(256) for _ in range(r.randrange(n)))


def num(r, k):
    """An int around the borders of a field of k bytes"""
    m = 256 ** k
    return r.choice([0, 0, 1, 2, m - 1, m, -1, m // 2, m // 2 - 1, r.randrange(m), r.randrange(m), r.randrange(m)])


def okn(r, k):
    return max(0, min(num(r, k), 256 ** k - 1))


def extra(r):
    out = b""
    for _ in range(r.choice([0, 0, 1, 1, 2, 3])):
        k = r.choice([1, 1, 0x7075, 0x7075, 0x5455, r.randrange(65536)])
        if k == 1:
            d = b"".join(struct.pack("<Q", okn(r, 8)) for _ in range(r.randrange(4))) + r.choice([b"", b"", b"\1\2\3"])
        elif k == 0x7075:
            d = bytes([r.choice([1, 1, 1, 2])]) + struct.pack("<L", r.choice([77, 77, 77, 5])) + r.choice([b"", b"\xff", b"a\\b/", b"\0x", "Жé".encode(), "漢/".encode()[:r.randrange(1, 5)]])
            d = d[:r.choice([99, 99, 99, 4, 5])]
        else:
            d = blob(r, 6)
        out += struct.pack("<HH", k, max(0, len(d) + r.choice([0, 0, 0, 0, 0, 0, 1, -1]))) + d
    return out + r.choice([b"", b"", b"", b"\1", b"\1\0\1"])


def rinfo(r, good=False):
    d = [r.choice([1980, 1981, 2024, 2107, 2107, 2108, 1979]), r.choice([1, 12, 13, 0]), r.randrange(32), r.randrange(24), r.randrange(60), r.randrange(61)]
    if r.random() < .06:
        d = d[:r.randrange(6)]
    big = lambda: r.choice([0, 1, 5, r.randrange(2**32), 2**31 - 1, 2**31, 2**32 - 1, 2**32 - 1, 2**32, 2**64 - 1, 2**64] + ([] if good else [-1]))
    f = r.choice([0, 0, 8, 1 << 11, 1 << 11 | 1, 2, r.randrange(65536), num(r, 2)])
    opt = lambda v: r.choice([None, v, v, v, v])
    ct = r.choice([0, 0, 8, 8, 12, 14, 93, 1, 9, 97, 98, 99, 11, -3, 65536])
    ver = lambda: r.choice([20, 20, 45, 46, 63, 70, 0, 255, 256, -1])
    return [T(txt(r)), T(txt(r)), d, ct, r.choice([None, 0, 6]), list(blob(r, 3)), list(extra(r)), num(r, 1), ver(), ver(), r.choice([0, 0, 0, 1, 256]), f, num(r, 2), num(r, 2),
            r.choice([0, 0o600 << 16, 0o40775 << 16 | 16, 16, 0x8000, r.randrange(2**32), -1, -65536]), opt(r.choice([0, 9, 2**32 - 1, 2**32 - 1, 2**32])), opt(okn(r, 4)), big(), big(), opt(3), r.choice([None, 7])]


def toinfo(l, cls=Z.ZipInfo):
    z = cls.__new__(cls)
    for (n, k), v in zip(SLOTS, l):
        if k != "u" or v is not None:
            setattr(z, n, U(v) if k == "s" else tuple(v) if k == "t" else bytes(v) if k == "b" else v)
    return z


def ofinfo(z):
    f = {"s": T, "t": list, "b": list, "i": lambda v: v, "o": lambda v: v, "u": lambda v: v}
    return [f[k](getattr(z, n)) if k != "u" or hasattr(z, n) else None for n, k in SLOTS]


class File:
    def __init__(self, data, pos, disk):
        self.d, self.pos, self.disk = bytes(data), pos, disk

    def read(self, n):
        o = nxt("read", (), [n], lambda: {"cut": S.rng.randrange(30)} if S.rng.random() < S.p else {})
        r = self.d[self.pos:] if n < 0 else self.d[self.pos:self.pos + n]
        r = r[:o.get("cut")]
        self.pos += len(r)
        return r

    def seek(self, *a):
        nxt("seek", (), a)
        p, w = a[0], a[1] if len(a) > 1 else 0
        q = [0, self.pos, len(self.d)][w] + p
        if q < 0:
            if self.disk:
                raise OSError("[Errno 22] Invalid argument")
            if w == 0:
                raise ValueError(f"negative seek value {p}")
            q = 0
        self.pos = q

    def tell(self):
        nxt("tell")
        return self.pos

    def __enter__(self):
        return self

    def __exit__(self, *a):
        step("close")


def endfile(r):
    """Something like the end of an archive: every check is near its border."""
    body = blob(r, 12) + r.choice([b"", b"", bytes(60)])
    n = r.choice([0, 1, 1, 1, 2])
    size = r.choice([0, 46, 46, 47, 45, 500])
    cd = (r.choice([b"PK\1\2"] * 4 + [b"PK\1\3"]) + bytes(max(0, size - 4)))[:min(size, 60)]
    front = blob(r, 6)
    off = r.choice([0, len(body), len(body), len(body)])
    com = r.choice([b"", b"", b"hello", b"PK\5\6", b"PK\5\6" + bytes(18), blob(r, 30)])
    dk = r.choice([0, 0, 0, 1])
    rec = struct.pack("<4s4H2LH", r.choice([b"PK\5\6"] * 9 + [b"PK\5\7"]), 0, dk, n, n, size if r.random() < .7 else 0, off, r.choice([len(com)] * 5 + [0, 3])) + com
    if r.random() < .5:
        real = len(body) + len(cd)
        rel = r.choice([real] * 5 + [0, real + 1, real + len(front), real + len(front) + 3])
        r64 = struct.pack("<4sQ2H2L4Q", r.choice([b"PK\6\6"] * 6 + [b"PK\6\7"]), r.choice([44] * 5 + [45, 44 + len(front)]), 45, 45, 0, 0, n, n, r.choice([len(cd)] * 6 + [len(cd) + 1]), len(body))
        ext = r.choice([b"", b"", b"", b"xx"])
        loc = struct.pack("<4sLQL", r.choice([b"PK\6\7"] * 6 + [b"PK\6\6"]), r.choice([0] * 9 + [1]), rel, r.choice([1] * 6 + [0, 2]))
        rec = r64 + ext + loc + rec
    d = front + body + cd + rec
    if r.random() < .1:
        d = d[r.randrange(len(d)):]
    if r.random() < .1:
        d = d[:r.randrange(len(d) + 1)]
    return d


class Comp:
    """An object of a compression module, which is only its name"""

    def __init__(self, n):
        self.n = n

    compress = lambda s, d: bytes(step("compress", [s.n, d], make=lambda: list(bytes(d)[::-1])))
    flush = lambda s: bytes(step("flush", [s.n], make=lambda: [1, 2]))
    decompress = lambda s, d, *m: bytes(step("decompress", [s.n, d], m, make=lambda: list(d[:S.rng.choice([1, 3, 99])] * S.rng.choice([1, 1, 2])), raises=("ValueError", "OSError", "TypeError", "TypeError")))
    unconsumed_tail = property(lambda s: bytes(step("tail", [s.n], make=lambda: list(blob(S.rng, 5)) if S.rng.random() < .4 else [])))
    eof = property(lambda s: step("eof", [s.n], make=lambda: S.rng.random() < .3))
    needs_input = property(lambda s: step("needs", [s.n], make=lambda: S.rng.random() < .5))


name = lambda: T(S.rng.choice(["o1", "o2"]))
mk = lambda k, *i: Comp(U(step(k, (), i, make=name)))


def patch(c):
    sep, alt = chr(c.get("sep", 47)), c.get("alt")
    alt = alt and chr(alt)
    Z.os = NS(SEEK_SET=0, SEEK_CUR=1, SEEK_END=2, sep=sep, altsep=alt, PathLike=Pth, fspath=lambda p: U(step("fspath", ["P" + p.n], make=lambda: T("p" + p.n))), environ=NS(get=lambda k: (lambda v: v if v is None else U(v))(step("epoch", make=lambda: S.rng.choice([None, T(""), T("12")])))),
              path=NS(sep=sep, altsep=alt, splitdrive=lambda s: ("C:", U(step("splitdrive", [s], make=lambda: T(s)))), normpath=lambda s: U(step("normpath", [s], make=lambda: T(S.rng.choice([s, s, ".", "/", "//a", "\\/b"]))))),
              stat=lambda p: (lambda v: NS(st_mode=v[0], st_mtime=v[1], st_size=v[2]))(step("stat", [p], make=lambda: [S.rng.choice([0o100644, 0o40755, 0o120777, 0o140000, 0o60000]), S.rng.randrange(99), S.rng.randrange(99)])))
    Z.sys = NS(platform="win32" if c.get("win") else "linux")
    Z.stat = NS(filemode=lambda m: f"m{m}", S_ISDIR=REAL.stat.S_ISDIR)
    tm = lambda: [S.rng.choice([1979, 1980, 2020, 2107, 2108]), 2, 3, 4, 5, 6, 9, 9, 9][:9]
    Z.time = NS(localtime=lambda t: tuple(step("localtime", (), [t], make=tm)), gmtime=lambda t: tuple(step("gmtime", (), [t], make=tm)), time=lambda: step("now", make=lambda: 5))
    warnings.warn = lambda t, stacklevel: step("warn", [t])
    Z.int = lambda s: step("int", [s], make=lambda: 12)
    Z.print = lambda t, *a: step("print", [t], a)
    Z.open = lambda f, m: (step("open"), f)[1]
    on = c.get("args") if c["fn"] in ("zf.check", "zf.compressor", "zf.decompressor") else [0, 1, 1, 1, 1]
    Z.zlib = NS(DEFLATED=8, Z_DEFAULT_COMPRESSION=-1, compressobj=lambda *a: mk("compressobj", *a), decompressobj=lambda *a: mk("decompressobj", *a)) if on[1] else None
    Z.bz2 = NS(BZ2Compressor=lambda *a: mk("bz2comp", *a), BZ2Decompressor=lambda *a: mk("bz2decomp", *a)) if on[2] else None
    opt = lambda level: mk("zstdcomp", *([] if level is None else [level]))
    Z.zstd = NS(ZstdCompressor=opt, ZstdDecompressor=lambda *a: mk("zstddecomp", *a)) if on[4] else None

    def raw(k):
        def f(fmt, filters):
            assert fmt == "RAW"
            f, = filters
            return Comp(U(step(k, [f], make=name)))
        return f

    def enc(d):
        assert d == {"id": "L1"}
        return bytes(step("enc", make=lambda: [5, 6, 7][:S.rng.randrange(4)] if S.rng.random() < .97 else [0] * 65536))

    def dec(i, p):
        assert i == "L1"
        return U(step("dec", [p], make=lambda: T("f")))
    Z.lzma = NS(FILTER_LZMA1="L1", FORMAT_RAW="RAW", _encode_filter_properties=enc, _decode_filter_properties=dec, LZMACompressor=raw("comp"), LZMADecompressor=raw("decomp")) if on[3] else None


class Base(io.BufferedIOBase):
    """Its `readline`, which ZipExtFile calls by the name of the class, is a step"""

    def readline(self, limit=-1):
        return bytes(step("line", (), [limit], make=lambda: [97, 10]))


Z.io = NS(**{**vars(io), "BufferedIOBase": Base})


class Src(File):
    def seekable(self):
        return step("seekable", make=lambda: S.rng.random() < .9, raises=("ValueError", "AttributeError"))

    def close(self):
        step("close")


class Look:
    def __init__(self, n):
        self.n = n


class ShFile(File):
    @property
    def seekable(self):
        return Look(step("look", [chr(1)], make=lambda: S.rng.choice([5, 6]), raises=("ValueError", "AttributeError")))


class Lock:
    def __enter__(self):
        step("enter")

    def __exit__(self, *a):
        step("exit")


class Out(File):
    def __init__(self, n, *a):
        super().__init__(*a)
        self.n = n

    def write(self, d):
        step("write", [chr(self.n), d])


def keys(d):
    u = dict(zip(d.__code__.co_freevars, (c.cell_contents for c in d.__closure__)))["update_keys"]
    k = dict(zip(u.__code__.co_freevars, (c.cell_contents for c in u.__closure__)))
    return [k["key0"], k["key1"], k["key2"]]


def ofext(z):
    g = lambda n, d=None: getattr(z, n, d)
    dec = g("_decompressor")
    return [int(z._fileobj is z.first), z.closed, None if z._pwd is None else list(z._pwd), z._close_fileobj, z._compress_type, z._compress_left, z._left, dec and T(dec.n), g("_eof", False), list(g("_readbuffer", b"")), g("_offset", 0), g("newlines"), T(g("mode", "")), T(g("name", "")), g("_expected_crc"), g("_running_crc"), g("_seekable", False),
            [z._orig_compress_start, z._orig_compress_size, z._orig_file_size] if hasattr(z, "_orig_file_size") else None, [z._orig_start_crc, z._orig_crc] if hasattr(z, "_orig_crc") else None, g("_decrypter") and keys(z._decrypter)]


def extcall(c, f):
    z, out = Z.ZipExtFile.__new__(Z.ZipExtFile), []
    z.first = f
    calls = {"init": lambda m, i, p, k: z.__init__(f, U(m), toinfo(i), p if p is None else bytes(p), k), "read": lambda n: list(z.read(n)), "read1": lambda n: list(z.read1(n)), "peek": lambda n: list(z.peek(n)), "readline": lambda n: list(z.readline(n)),
             "seek": lambda o, w: z.seek(o, w), "tell": z.tell, "close": z.close, "readable": z.readable, "seekable": z.seekable, "repr": lambda: T(repr(z)), "step": lambda n: list(z._read1(n)), "read2": lambda n: list(z._read2(n)), "crc": lambda d: z._update_crc(bytes(d))}
    try:
        for m, *x in c["args"]:
            r = outcome(lambda: calls[m](*x))
            out.append([r, ofext(z)])
            if m == "init" and "ok" not in r:
                c["args"] = c["args"][:1]  # nobody can have the object
                break
        return out
    finally:
        io.IOBase.close(z)


def wrcall(c, f):
    z, out = Z._ZipWriteFile.__new__(Z._ZipWriteFile), []
    info = toinfo(c["info"])
    zf = NS(fp=c["fp"] if c["fp"] is None else f, start_dir=7, filelist=[NS(ref=i) for i in c["files"]], NameToInfo={U(k): NS(ref=i) for k, i in c["names"]}, _writing=True)
    ref = lambda i: 9 if i is info else i.ref
    kinds = [bytes, bytearray, memoryview, lambda d: memoryview(d).cast("H") if len(d) % 2 == 0 else d]

    def setc(a, b):
        z._file_size, z._compress_size = a, b
    g = lambda n, d=None: getattr(z, n, d)
    calls = {"init": lambda b: z.__init__(zf, info, b), "write": lambda d, k: z.write("text" if d is None else kinds[k](bytes(d))), "set": setc, "close": z.close, "file": lambda: z._fileobj and z._fileobj.n, "name": lambda: T(z.name), "mode": lambda: T(z.mode), "writable": z.writable}
    try:
        for m, *x in c["args"]:
            r = outcome(lambda: calls[m](*x))
            out.append([r, [ref(z._zinfo), ofinfo(z._zinfo), 8 if z._zipfile is zf else 0, z._zip64, g("_compressor") and T(z._compressor.n), g("_file_size", 0), g("_compress_size", 0), g("_crc", 0), z.closed, zf.fp and zf.fp.n, zf.start_dir, [ref(i) for i in zf.filelist], [[T(k), ref(i)] for k, i in zf.NameToInfo.items()], zf._writing]])
            if m == "init" and "ok" not in r:
                c["args"] = c["args"][:1]
                break
        return out
    finally:
        io.IOBase.close(z)


def shcall(c, f):
    z, out = Z._SharedFile.__new__(Z._SharedFile), []

    def closed(x):
        assert x is f
        step("close")
    lock, writing = Lock(), lambda: step("writing", make=lambda: S.rng.random() < .1)
    kept = lambda n: next((i for i, o in enumerate([None, f, closed, lock, writing]) if o is not None and o is getattr(z, n, None)), 0)
    calls = {"init": lambda p: z.__init__(f, p, closed, lock, writing), "read": lambda n: list(z.read(n)), "seek": lambda o, w: z.seek(o, w), "tell": z.tell, "close": z.close}
    for m, *x in c["args"]:
        out.append([outcome(lambda: calls[m](*x)), [kept("_file") or None, z._pos, kept("_close"), kept("_lock"), kept("_writing"), getattr(z, "seekable", NS(n=None)).n]])
    return out


def tlcall(c):
    mkf = lambda k: NS(n=k, write=lambda d: step("write", [chr(k), d], make=lambda: S.rng.choice([len(d), len(d), 1])), flush=lambda: step("flush", [chr(k)]), close=lambda: step("close", [chr(k)]))
    z, out = Z._Tellable.__new__(Z._Tellable), []
    calls = {"init": lambda k: z.__init__(mkf(k)), "write": lambda d: z.write(bytes(d)), "tell": z.tell, "flush": z.flush, "close": z.close}
    for m, *x in c["args"]:
        out.append([outcome(lambda: calls[m](*x)), [z.fp.n, z.offset]])
    return out


def outcome(f, enc=lambda v: v):
    try:
        return {"ok": enc(f())}
    except Exception as e:
        return [type(e).__name__, str(e)]


def call(c):
    """The outcome of the case, with the steps from S"""
    patch(c)
    S.log = []
    fn, a = c["fn"][3:], c["args"]
    f = File(c.get("data", []), c.get("pos", 0), a and a[0] is True)
    ex = lambda e: [list(e), e.id]
    log = lambda: [S.log, f.pos if fn in ("endrec", "end64", "checkzip", "iszipfile") else 0]
    oni = lambda g, enc=lambda v: v: (lambda z: [outcome(lambda: g(z), enc), ofinfo(z), log()])(toinfo(a[0]))
    end = lambda b, com, loc: [*struct.unpack("<4s4H2LH", bytes(b)), bytes(com), loc]
    ende = lambda e: None if e is None else [list(e[0]), *e[1:8], list(e[8]), e[9]]
    if fn in ("shared", "tellable", "ext", "wr"):
        cls = {"shared": ShFile, "ext": Src, "wr": lambda *a: Out(c["fp"], *a)}.get(fn, File)
        f = cls(c.get("data", []), c.get("pos", 0), False)
        keep = Z.LZMACompressor, Z.LZMADecompressor
        Z.LZMACompressor, Z.LZMADecompressor = lambda: mk("lzmacomp"), lambda: mk("lzmadecomp")
        try:
            out = {"shared": shcall, "ext": extcall, "wr": wrcall}[fn](c, f) if fn != "tellable" else tlcall(c)
        finally:
            Z.LZMACompressor, Z.LZMADecompressor = keep
        return [out, [list(S.log), f.pos]]
    if fn == "sanitize":
        return Z._sanitize_filename(U(a[0]))
    if fn == "readone":
        e, r = Z._Extra.read_one(bytes(a[0]))
        return [ex(e), list(r)]
    if fn == "split":
        return [ex(e) for e in Z._Extra.split(bytes(a[0]))]
    if fn == "strip":
        return list(Z._Extra.strip(bytes(a[0]), a[1]))
    if fn == "init":
        return oni(lambda z: z.__init__(U(a[1]), tuple(a[2])))
    if fn == "level":
        def lev(z):
            v = z._compresslevel
            z._compresslevel = a[1]
            return v
        return oni(lev)
    if fn == "isdir":
        return toinfo(a[0]).is_dir()
    if fn == "repr":
        return T(repr(toinfo(a[0], type(U(a[1]), (Z.ZipInfo,), {}))))
    if fn == "header":
        return oni(lambda z: z.FileHeader(*([] if a[1] is None else [a[1]])), list)
    if fn == "encname":
        b, g = toinfo(a[0])._encodeFilenameFlags()
        return [list(b), g]
    if fn == "decode":
        return oni(lambda z: z._decodeExtra(a[1]))
    if fn == "fromfile":
        p = U(a[0])
        return [outcome(lambda: Z.ZipInfo.from_file(Pth(p[1:]) if p[:1] == "P" else p, a[1] if a[1] is None else U(a[1]), strict_timestamps=a[2]), ofinfo), log()]
    if fn == "forarchive":
        def go(z):
            assert z._for_archive(NS(compression=a[1], compresslevel=a[2])) is z
        return oni(go)
    if fn == "endrec":
        return [outcome(lambda: Z._EndRecData(f), ende), log()]
    if fn == "end64":
        return [outcome(lambda: Z._EndRecData64(f, a[1], end(a[2], a[3], a[1])), ende), log()]
    if fn == "prepended":
        return [outcome(lambda: Z._handle_prepended_data(end(a[0], b"", a[1]), a[2]), list), log()]
    if fn == "checkzip":
        return [outcome(lambda: Z._check_zipfile(f)), log()]
    if fn == "iszipfile":
        return [outcome(lambda: Z.is_zipfile(f)), log()] if a[1] else [outcome(lambda: Z.is_zipfile(NoRead(f))), log()]
    if fn == "decrypt":
        Z._crctable = Z._crctable if a[0] else None
        d = Z._ZipDecrypter(bytes(a[1]))
        return [list(d(bytes(x))) for x in a[2]]
    if fn == "gencrc":
        return Z._gen_crc(a[0])
    if fn == "check":
        return [outcome(lambda: Z._check_compression(a[0])), log()]
    if fn == "compressor":
        return [outcome(lambda: Z._get_compressor(a[0], a[5]), lambda o: o and (T(o.n) if isinstance(o, Comp) else lz(o, "comp"))), log()]
    if fn == "decompressor":
        return [outcome(lambda: Z._get_decompressor(a[0]), lambda o: o and (T(o.n) if isinstance(o, Comp) else lz(o, "decomp"))), log()]
    if fn == "lzcomp":
        z, out = Z.LZMACompressor(), []
        for m, *x in a:
            r = outcome(lambda: list(z.compress(bytes(x[0]))) if m == "compress" else z.__init__() if m == "init" else list(z.flush()))
            out.append([r, z._comp and T(z._comp.n)])
        return [out, log()]
    if fn == "lzdec":
        z, out = Z.LZMADecompressor(), []
        for m, *x in a:
            r = outcome(lambda: list(z.decompress(bytes(x[0]), *([] if x[1] == -1 else [x[1]]))) if m == "decompress" else z.__init__() if m == "init" else z.needs_input)
            out.append([r, [z._decomp and T(z._decomp.n), list(z._unconsumed) if hasattr(z, "_unconsumed") else None, z.eof]])
        return [out, log()]
    raise ValueError(fn)


def lz(o, k):
    """Our two LZMA classes are made by a step in the model; here nothing is called, so the step is written down."""
    assert type(o) is {"comp": Z.LZMACompressor, "decomp": Z.LZMADecompressor}[k]
    return step("lzma" + k, make=name)


class NoRead:
    def __init__(self, f):
        self.f = f

    def __enter__(self):
        return self.f

    def __exit__(self, *a):
        step("close")


KINDS = ["sanitize", "readone", "split", "strip", "init", "level", "isdir", "repr", "header", "header", "header", "encname", "decode", "decode", "decode", "fromfile", "fromfile", "forarchive", "endrec", "endrec", "end64", "end64", "prepended", "checkzip", "checkzip",
         "iszipfile", "iszipfile", "iszipfile", "decrypt", "gencrc", "check", "compressor", "decompressor", "lzcomp", "lzdec", "lzdec", "shared", "shared", "tellable"] + ["ext"] * 14 + ["wr"] * 5


def ops(r, table, n):
    return [[m, *(g() for g in gs)] for m, *gs in (r.choice(table) for _ in range(r.randrange(1, n)))]


def ext_case(r, c):
    size = r.choice([0, 1, 5, 20, 60, 60, 4095, 4096, 4097, 5000, 9000])
    data = bytes(r.choice(b"ab\n") for _ in range(size)) if size < 99 else r.randbytes(size - 1) + b"\n"
    pre = r.randrange(4)
    i = rinfo(r)
    i[3] = r.choice([0, 0, 0, 0, 8, 8, 12, 14, 93, 9])
    pwd = r.choice([None, None, None, [], T("pw")])
    head = r.randbytes(12) if pwd and r.random() < .95 else b""
    if len(head) == 12 and r.random() < .9:
        h = Z._ZipDecrypter(bytes(pwd))(head)[11]
        i[11], i[16], i[19] = i[11] | 8, i[16], h << 8 | 5
    i[17] = len(head) + size + r.choice([0] * 8 + [3, -3])
    i[18] = r.choice([size] * 7 + [max(0, size - 2), size + 9, 0, 2**24 + 5 if i[3] else size])
    if i[3] == 0 and not head and r.random() < .7:
        i[16] = zlib.crc32(data)
    c["data"], c["pos"] = list(bytes(pre) + head + data + r.choice([b"", b"tail"])), pre
    n = lambda: r.choice([None, -1, 0, 1, 2, 3, 7, size, size + 1, 4096, 4097, r.randrange(size + 2)])
    k = lambda: n() or 0
    o = lambda: r.choice([1, 1, -1]) * k()
    t = [["read", n]] * 5 + [["read1", n]] * 4 + [["peek", k]] * 4 + [["readline", lambda: r.choice([-1, -1, 4])]] * 3 + [["seek", o, lambda: r.choice([0, 0, 1, 1, 2, 2, 3])]] * 6 + [["tell"]] * 2 + [["close"], ["readable"], ["seekable"], ["repr"], ["step", k], ["read2", k], ["crc", lambda: list(blob(r, 4))]]
    return [["init", T("r"), i, pwd, r.random() < .5]] + ops(r, t, 9)


def wr_case(r, c):
    z = rinfo(r)
    z[3] = r.choice([0, 0, 0, 8, 8, 12, 14, 93, 1])
    if r.random() < .8:
        z[2], z[8], z[9], z[10], z[11], z[15], z[17], z[18] = [2020, 1, 2, 3, 4, 5], 20, 20, 0, r.choice([0, 8]), r.randrange(30), 0, 0
    c["info"], c["fp"], c["pos"], c["data"] = z, r.choice([1, 1, 1, 1, 1, 1, 1, None]), r.randrange(99), []
    old = [(rinfo(r)[1], i) for i in range(20, 20 + r.randrange(3))]
    c["files"], c["names"] = [i for _, i in old], [list(i) for i in {str(i[0]): i for i in old + r.choice([[], [(z[1], 30)]])}.values()]
    lim = lambda: r.choice([0, 2**31 - 1, 2**31, 2**32, 2**64, 5])
    return [["init", r.random() < .4]] + ops(r, [["write", lambda: r.choice([None, *[list(blob(r, 9)) for _ in range(5)]]), lambda: r.randrange(4)]] * 5 + [["close"]] * 3 + [["set", lim, lim], ["file"], ["name"], ["mode"], ["writable"]], 7)


def gen_case(r):
    while True:
        try:
            return gen_one(r)
        except SystemExit:
            pass


def gen_one(r):
    fn = r.choice(KINDS)
    c = {"mod": "textlibs", "fn": "zf." + fn, "win": r.random() < .3}
    c["sep"], c["alt"] = r.choice([(47, None), (47, None), (92, 47), (92, 47), (58, None), (47, 92), (58, 92)])
    e = lambda: list(r.choice([extra(r), extra(r), blob(r, 12)]))
    head = lambda: list(struct.pack("<4s4H2LH", b"PK\5\6", *[okn(r, 2) for _ in range(4)], okn(r, 4), okn(r, 4), okn(r, 2)))
    yn = lambda: r.random() < .5
    if fn == "sanitize":
        a = [T(txt(r))]
    elif fn in ("readone", "split"):
        a = [e()]
    elif fn == "strip":
        a = [e(), r.choice([[1], [1], [], [0x7075, 1], [0x5455]])]
    elif fn == "init":
        a = [rinfo(r), T(txt(r)), rinfo(r)[2]]
    elif fn == "level":
        a = [rinfo(r), r.choice([None, 0, 9])]
    elif fn in ("isdir", "encname"):
        a = [rinfo(r)]
    elif fn == "repr":
        a = [rinfo(r), T(r.choice(["ZipInfo", "Sub"]))]
    elif fn == "header":
        z = rinfo(r)
        if yn():
            z[2], z[8], z[9], z[10], z[3] = [r.randrange(1980, 2108), r.randrange(1, 13), r.randrange(1, 32), r.randrange(24), r.randrange(60), r.randrange(60)], 20, 20, 0, max(0, min(z[3], 99))
            z[11], z[16] = z[11] & 0xffff, z[16] or 0
        a = [z, r.choice([None, None, True, False])]
    elif fn == "decode":
        a = [rinfo(r), 77]
    elif fn == "fromfile":
        a = [T(r.choice(["Pa", "a", "/a/b", ""])), r.choice([None, T("x/y"), T(""), T("/")]), yn()]
    elif fn == "forarchive":
        a = [rinfo(r), r.choice([0, 8]), r.choice([None, 5])]
    elif fn in ("endrec", "checkzip"):
        a = [yn()]
    elif fn == "iszipfile":
        a = [yn(), yn()]
    elif fn == "end64":
        d = endfile(r)
        at = d.rfind(b"PK\5\6")
        a = [yn(), r.choice([at, at, at, at, 5, 19, 20, 76]), head(), list(blob(r, 4))]
        c["data"], c["pos"] = list(d), r.randrange(9)
    elif fn == "prepended":
        a = [head(), r.randrange(2**33), r.choice([0, 2, 3, 3])]
    elif fn == "decrypt":
        a = [yn(), list(blob(r, 9)), [list(blob(r, 20)) for _ in range(r.randrange(1, 4))]]
    elif fn == "gencrc":
        a = [r.choice([r.randrange(256), r.randrange(2**32)])]
    elif fn in ("check", "compressor", "decompressor"):
        a = [r.choice([0, 8, 12, 14, 93, 0, 8, 12, 14, 93, 1, 9, 97, 11, -1])] + [r.random() < .8 for _ in range(4)] + [r.choice([None, None, 0, 1, 9])]
    elif fn == "ext":
        a = ext_case(r, c)
    elif fn == "wr":
        a = wr_case(r, c)
    elif fn == "shared":
        c["data"], c["pos"] = list(blob(r, 9)), r.randrange(9)
        q = lambda: r.randrange(-4, 9)
        a = [["init", r.randrange(9)]] + ops(r, [["read", q]] * 4 + [["seek", q, lambda: r.choice([0, 1, 1, 2])]] * 4 + [["tell"], ["close"]], 9)
    elif fn == "tellable":
        a = [["init", r.randrange(1, 5)]] + ops(r, [["write", lambda: list(blob(r, 6))]] * 5 + [["tell"]] * 2 + [["flush"], ["close"], ["init", lambda: r.randrange(1, 5)]], 9)
    elif fn == "lzcomp":
        a = [r.choice([["compress", list(blob(r, 6))], ["compress", list(blob(r, 6))], ["flush"], ["flush"], ["init"]]) for _ in range(r.randrange(1, 6))]
    else:
        n = r.randrange(6)
        d = bytes([9, 4]) + struct.pack("<H", n) + bytes(range(n)) + blob(r, 9)
        a = []
        while d or yn():
            k = r.choice([1, 2, 4, 5, 9, 99])
            a += [["decompress", list(d[:k]), r.choice([-1, 0, 7])]] + [["needs"]] * (r.random() < .2) + [["init"]] * (r.random() < .02)
            d = d[k:]
    if fn in ("endrec", "checkzip", "iszipfile"):
        c["data"], c["pos"] = list(endfile(r)), r.randrange(9)
    c["args"] = a
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, .1, .3]), None, []
    if fn in ("iszipfile", "checkzip") or fn.startswith("end"):
        S.p = r.choice([0, 0, 0, 0, .08])
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: (lambda v: T(v) if isinstance(v, str) else v)(call(c)))


if __name__ == "__main__":
    common.main(gen_case, run_python)
