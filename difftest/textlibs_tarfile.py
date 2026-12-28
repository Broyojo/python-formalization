"""Differential test: the class `TarFile` of Lib/tarfile.py, how an archive is opened, read and closed, `is_tarfile` and `__getattr__`, against lean/PyLean/TextLibs/Tar/{Base,Walk,Open}.lean.

The class runs as it is, in the copy of the module of textlibs_tar.py, on files whose methods are steps: the bytes are those of small archives that are made for the case, with changes, short reads and exceptions now and then. `os.path`, `builtins.open`, the files of the compression modules, `_Stream`, the imports, `print` and
`warnings._deprecated` are steps too. After each call come its outcome, also of an exception that is no Exception, and all attributes of the archive with those of each member; a member is known by its number. The generators of `__iter__` are kept and go on between other calls.

Usage: python3 difftest/textlibs_tarfile.py --cases 20000 --seed 1
"""

import io
import ntpath
import posixpath
import random
import struct
from types import SimpleNamespace as NS

import common
import textlibs_tarhead as H
import textlibs_tarinfo as I
import textlibs_tarproc as P
import textlibs_zipfile as G
from textlibs_gzip import oftm, tm, totm
from textlibs_tar import LZMAError, ZstdError, Z
from textlibs_zipfile import S, T, U, step

G.EXC["InvalidHeaderError"] = Z.InvalidHeaderError
G.EXC["ReadError"] = Z.ReadError
READ = ("OSError", "OSError", "EOFError", "ValueError", "error", "LZMAError", "ZstdError", "KeyboardInterrupt", "InvalidHeaderError")
ANY = ("OSError", "ValueError", "KeyboardInterrupt")
NOW = NS(file=lambda k: File(k), data=b"", keep=[], ids={}, made=0, tf=None, names={})
opt = lambda t: "\0" if t is None else "\1" + t
oi = lambda n: [0] if n is None else [1, n]


def outcome(f):
    try:
        return {"ok": f()}
    except BaseException as e:
        if type(e) is SystemExit:
            raise
        return [type(e).__name__, str(e)]


def tag(t, n):
    NOW.keep.append(t)
    NOW.ids[id(t)] = n
    return t


class TarInfo(Z.TarInfo):
    """The class with the number of the object in the place of its address"""
    @classmethod
    def fromtarfile(cls, tar):
        t = super().fromtarfile(tar)
        n = tar.__dict__.setdefault("made", 0)
        tar.made += 1
        return tag(t, n)


Z.id = lambda o: NOW.ids[id(o)]


class File:
    """A file; what a compression module or `_Stream` gives too"""

    def __init__(self, k):
        self.__dict__["k"], self.__dict__["f"], self.__dict__["seen"] = k, io.BytesIO(NOW.data), {}

    def read(self, n):
        return bytes(step("fread", [chr(self.k)], [n], make=lambda: list(self.f.read(n if S.rng.random() < .995 else S.rng.randrange(600))), raises=READ))

    def go(self, p):
        self.f.seek(min(max(p, 0), 2**40))

    tell = lambda s: step("ftell", [chr(s.k)], make=lambda: s.f.tell() if S.rng.random() < .99 else 1024, raises=ANY)
    seek = lambda s, p: step("fseek", [chr(s.k)], [p], make=lambda: s.go(p), raises=ANY)
    write = lambda s, b: step("fwrite", [chr(s.k), bytes(b)], raises=ANY)
    close = lambda s: step("fclose", [chr(s.k)], raises=ANY)
    __bool__ = lambda s: step("truth", [chr(s.k)], make=lambda: S.rng.random() < .9, raises=ANY)

    def once(self, n, times, make):
        """An attribute that the code asks for more than once in a row is one step"""
        if n not in self.seen:
            self.seen[n] = [times, step(n, [chr(self.k)], make=make, raises=ANY)]
        self.seen[n][0] -= 1
        v = self.seen[n][1]
        if v is None or self.seen[n][0] == 0 or type(v) is int and self.seen[n][0] == times - 2:
            del self.seen[n]
        if v is None:
            raise AttributeError(n)
        return v if type(v) is int else U(v)
    name = property(lambda s: s.once("nameof", 3, lambda: S.rng.choice([None, 7, T("n.tar"), []])))
    mode = property(lambda s: s.once("modeof", 2, lambda: S.rng.choice([None, T("rb"), T("rb+")])))


new = lambda: S.rng.choice([5, 6])
src = lambda x: "\2" + chr(x.k) if type(x) is File else opt(x)
nt = lambda t: "" if t is None else str(t) if type(t) is int else "f" + str(oftm(t)["f"])
fk = lambda f: None if f is None else f.k


def imp(name, g=None, l=None, fromlist=(), level=0):
    if name == "warnings":
        return NS(_deprecated=lambda v, remove: step("deprecated", [v], list(remove), raises=("DeprecationWarning", "ValueError")))
    if name in ("gzip", "bz2", "lzma", "compression.zstd", "zlib"):
        step("import", [name], raises=("ImportError", "ImportError", "ValueError"))
        return NS(error=struct.error, LZMAError=LZMAError, ZstdError=ZstdError, GzipFile=lambda n, m, c, f, mtime: File(step("gzip", [opt(n), m, nt(mtime)], [c, *oi(fk(f))], make=new, raises=ANY)),
                  BZ2File=lambda x, m, compresslevel: File(step("bz2", [src(x), m], [compresslevel], make=new, raises=ANY)), LZMAFile=lambda x, m, preset: File(step("xz", [src(x), m], oi(preset), make=new, raises=ANY)),
                  ZstdFile=lambda x, m, level, options, zstd_dict: File(step("zst", [src(x), m], [*oi(level), *oi(options), *oi(zstd_dict)], make=new, raises=ANY)))
    return __import__(name, g, l, fromlist, level)


def print_(s, file):
    assert file is Z.sys.stderr
    step("err", [s], raises=ANY)


def path(n, make):
    return lambda a: U(step(n, [a], make=lambda: T(make(a)), raises=ANY))


def world():
    Z.__dict__["__builtins__"]["__import__"], Z.print, Z.sys = imp, print_, NS(stderr=object())
    Z.bltn_open = lambda n, m: File(step("bopen", [opt(n), m], make=new, raises=ANY))
    Z.os = NS(sep="/", path=NS(exists=lambda n: step("exists", [opt(n)], make=lambda: S.rng.random() < .6, raises=("TypeError",)), abspath=path("abspath", lambda a: posixpath.join("/w", a)), normpath=path("normpath", posixpath.normpath), dirname=path("dirname", posixpath.dirname)))
    Z._Stream = lambda n, m, c, f, b, l, p, t: File(step("stream", [opt(n), m, c, nt(t)], [*oi(fk(f)), b, l, *oi(p)], make=new, raises=("OSError", "ReadError", "ValueError")))


world()

FIELDS = ["cls", "name", "mode", "_mode", "fileobj", "_extfileobj", "stream", "format", "dereference", "ignore_zeros", "encoding", "errors", "pax_headers", "debug", "errorlevel", "copybufsize", "closed", "members", "_loaded", "offset", "inodes", "_unames", "_gnames", "firstmember", "made"]
KNOWN = {*FIELDS} - {"cls"}


def memj(t):
    if t is None:
        return None
    r = H.show(t)
    if hasattr(t, "_tarfile"):
        r[0][17] = [None if t._tarfile is None else 0 if t._tarfile is NOW.tf else t._tarfile]
    return [NOW.ids[id(t)], r]


def tfj(t):
    if t is None:
        return None
    assert set(t.__dict__) <= KNOWN, set(t.__dict__) - KNOWN
    q = lambda v: None if v is None else T(v)
    return [T(type(t).__name__), q(t.name), T(t.mode), T(t._mode), t.fileobj.k, t._extfileobj, t.stream, t.format, t.dereference, t.ignore_zeros, T(t.encoding), T(t.errors), [[T(k), T(v)] for k, v in t.pax_headers.items()], t.debug, t.errorlevel, t.copybufsize, t.closed, [memj(m) for m in t.members], t._loaded, t.offset, [[*k, T(v)] for k, v in t.inodes.items()],
            [[k, T(v)] for k, v in t._unames.items()], [[k, T(v)] for k, v in t._gnames.items()], memj(t.firstmember) if "firstmember" in t.__dict__ else "unset", t.__dict__.get("made", 0)]


def mem(j):
    """A member from its JSON"""
    k, i = j
    t = TarInfo.__new__(TarInfo)
    for n, v in zip(I.ATTRS, i):
        if v is not None or n in ("mode", "uid", "gid", "mtime", "uname", "gname", "sparse"):
            setattr(t, n, I.dec(n, v))
    return tag(t, k)


def tarfile(cls, j):
    t = cls.__new__(cls)
    q = lambda v: None if v is None else U(v)
    (_, name, t.mode, t._mode, f, t._extfileobj, t.stream, t.format, t.dereference, t.ignore_zeros, t.encoding, t.errors, pax, t.debug, t.errorlevel, t.copybufsize, t.closed, ms, t._loaded, t.offset, inodes, unames, gnames, first, made) = j
    t.name, t.mode, t._mode, t.encoding, t.errors = q(name), U(t.mode), U(t._mode), U(t.encoding), U(t.errors)
    t.fileobj, t.pax_headers, t.members, t.inodes, t._unames, t._gnames, t.made = NOW.file(f), {U(k): U(v) for k, v in pax}, [mem(m) for m in ms], {(a, b): U(n) for a, b, n in inodes}, {k: U(v) for k, v in unames}, {k: U(v) for k, v in gnames}, made
    if first != "unset":
        t.firstmember = first and mem(first)
    return t


def classes(c):
    name, fmt, deref, ign, enc, dbg, lev = c["cls"]
    return type(U(name), (Z.TarFile,), {"format": fmt, "dereference": deref, "ignore_zeros": ign, "encoding": U(enc), "debug": dbg, "errorlevel": lev, "tarinfo": TarInfo})


def kwargs(k):
    d = {}
    for n, v in k.items():
        d[n] = U(v) if n in ("encoding", "errors") and v is not None else {U(a): U(b) for a, b in v} if n == "pax_headers" and v is not None else totm(v) if n == "mtime" else v
    return d


def call(c, data=b"", calls=None):
    S.log = []
    TarInfo.__name__ = "TarInfo"
    NOW.data, NOW.keep, NOW.ids = data, [], {}
    cls = classes(c)
    held = NS(tf=c["tf"] and tarfile(cls, c["tf"]), its=[])
    q = lambda v: None if v is None else U(v)

    def keep(f):
        def g(name, mode, fileobj, kw, *a):
            t = f(q(name), U(mode), None if fileobj is None else File(fileobj), *a, **kwargs(kw))
            assert type(t) is cls and t.tarinfo is TarInfo
            t.__dict__.setdefault("made", 0)
            held.tf, held.its = t, []
        return g

    def ref(j):
        if j is None:
            return None
        k, m = j
        return held.tf.members[k % len(held.tf.members)] if k is not None and held.tf and held.tf.members else mem(m)

    def it():
        held.its.append(iter(held.tf))

    def go(k):
        if not held.its:
            return None
        try:
            return [memj(next(held.its[k % len(held.its)]))]
        except StopIteration:
            return "stop"

    def enter():
        x = held.tf.__enter__()
        return 7 if x is held.tf else 0 if x is None else 1

    def members():
        l = held.tf.getmembers()
        assert l is held.tf.members
        return [memj(m) for m in l]
    Z.open = lambda name=None, mode="r", fileobj=None, bufsize=10240, **k: cls.open(name, mode, fileobj, bufsize, **k)
    F = {"init": keep(lambda n, m, f, **k: cls(n, m, f, **k)), "method": keep(lambda n, m, f, ty, **k: getattr(cls, Z.TarFile.OPEN_METH[U(ty)])(n, m, f, **k)), "open": keep(lambda n, m, f, b, **k: cls.open(n, m, f, b, **k)),
         "istar": lambda f, n: Z.is_tarfile(File(f) if f is not None else U(n)), "attr": lambda n: T(Z.__getattr__(U(n))), "check": lambda m: held.tf._check(*([] if m is None else [U(m)])), "dbg": lambda n, m: held.tf._dbg(n, U(m)), "close": lambda: held.tf.close(), "enter": enter,
         "exit": lambda none: held.tf.__exit__(*([None] * 3 if none else [ValueError, ValueError("x"), None])), "next": lambda: memj(held.tf.next()), "load": lambda: held.tf._load(), "getmembers": members, "getnames": lambda: [T(n) for n in held.tf.getnames()],
         "getone": lambda n, t, norm: memj(held.tf._getmember(U(n), ref(t), norm)), "getmember": lambda n: memj(held.tf.getmember(U(n))), "target": lambda t: memj(held.tf._find_link_target(ref(t))), "iter": it, "step": go}
    F.update(calls(held, cls, ref) if calls else {})
    out = []
    for m, *x in c["args"]:
        NOW.tf = held.tf
        v = outcome(lambda: F[m](*x))
        NOW.tf = held.tf
        out.append([v, tfj(held.tf)])
    return [out, list(S.log)]


NAMES = ["n", "d/", "d", "a/b", "./n", "a//b", "l", "", "x/../n"]


def archive(r):
    """Up to five members with their data, and the end; now and then something wrong"""
    b = b""
    for _ in range(r.choice([0, 1, 2, 2, 3, 4])):
        t = r.choice([b"0"] * 6 + [b"5", b"2", b"1", b"L", b"x", b"S", b"g"])
        size, d = (0, b"") if t in (b"5", b"2", b"1") else P.body(r, t)
        n = r.choice(NAMES)
        if t in (b"L", b"K", b"x", b"g"):
            b += P.header(r, t, size) + d + P.header(r, b"0", 3) + P.pad(b"abc")
        else:
            h = bytearray(P.header(r, t, size, n))
            if t in b"12":
                h[157:257] = r.choice(NAMES).encode().ljust(100, b"\0")
                h[148:156] = b"        "
                h[148:156] = b"%06o\0 " % Z.calc_chksums(bytes(h))[0]
            b += bytes(h) + P.pad(d[:size].ljust(size, b"\0"))
        if r.random() < .06:
            b += r.choice([b"\0" * 512, r.randbytes(512), b"\0" * 100, b"x" * 100])
    b += bytes(r.choice([0, 512, 1024, 1024, 1024, 1536]))
    if r.random() < .08:
        b = b[:r.randrange(len(b) + 1)]
    if r.random() < .04:
        b = r.choice([b"", r.randbytes(700), bytes(10240)])
    return b


def member(r, k):
    return [k, I.info(r) if r.random() < .5 else [T(r.choice(NAMES)), 0o644, 0, 0, 0, 0, 0, list(r.choice([b"0", b"2", b"1"])), T(r.choice(NAMES)), [], [], 0, 0, r.choice([0, 512, 1024]), 512, [], None, r.choice([None, [None]]), None]]


def tarobj(r, cls):
    mode = r.choice(["r"] * 6 + ["a", "w", "x"])
    ms = [member(r, 100 + k) for k in range(r.choice([0, 0, 0, 1, 3]))]
    made = 0
    return [cls[0], r.choice([None, T("/w/a.tar")]), T(mode), T("rb"), 3, r.random() < .5, r.random() < .1, r.choice([0, 1, 2]), r.random() < .3, r.random() < .2, T("utf-8"), T(r.choice(["surrogateescape", "strict"])), r.choice([[], [], [[T("uname"), T("u")]]]), r.choice([0, 1, 2, 3]), r.choice([0, 1, 2]), r.choice([None, 1024]), r.random() < .04,
            ms, r.random() < .15, r.choice([0, 0, 0, 0, 0, 512, 1024, 10240, -5]), r.choice([[], [[5, 1, T("n")]]]), r.choice([[], [[0, T("root")]]]), [], r.choice([None] * 6 + ["unset", member(r, 200)]) if mode == "r" else r.choice(["unset", "unset", "unset", None]), made]


def keywords(r):
    k = {}
    for n, g in [("format", lambda: r.choice([None, 0, 1, 2, 2])), ("dereference", lambda: r.choice([None, True, False])), ("ignore_zeros", lambda: r.choice([None, True, False])), ("encoding", lambda: r.choice([None, T("utf-8"), T("ascii")])), ("errors", lambda: r.choice([T("strict"), T("surrogateescape")])), ("pax_headers", lambda: r.choice([None, [], [[T("a"), T("b")]], [[T("uname"), T("\u0416")]]])),
                 ("debug", lambda: r.choice([None, 0, 1, 3])), ("errorlevel", lambda: r.choice([None, 0, 1, 2])), ("copybufsize", lambda: r.choice([None, 5, 0])), ("stream", lambda: r.random() < .5)]:
        if r.random() < .15:
            k[n] = g()
    for n, g in [("compresslevel", lambda: r.choice([1, 9])), ("preset", lambda: r.choice([None, 6])), ("mtime", lambda: tm(r)), ("level", lambda: r.choice([None, 3])), ("options", lambda: r.choice([None, 4])), ("zstd_dict", lambda: r.choice([None, 5]))]:
        if r.random() < .05:
            k[n] = g()
    return k


def opens(r):
    name = lambda: r.choice([None, T(""), T("a.tar"), T("a.tar"), T("a.tar")])
    f = lambda: r.choice([None, 3, 3, 4])
    m = lambda: T(r.choice(["r", "r", "r", "a", "w", "x"] + ["rb", "", "r:"] * (r.random() < .2)))
    pick = r.randrange(8)
    if pick < 3:
        return ["init", name(), m(), f(), keywords(r)]
    if pick < 5:
        return ["method", name(), m(), f(), keywords(r), T(r.choice(["tar", "gz", "bz2", "xz", "zst"]))]
    mode = r.choice(["r", "r:*", "r:", "a", "w", "x", ":", "|", "z"]) if r.random() < .5 else r.choice(["r", "w", "", "x", "a"]) + r.choice([":", "|"]) + r.choice(["", "tar", "gz", "bz2", "xz", "zst", "*", "zip", "it's", "gz:x"])
    return ["open", name(), T(mode), f(), keywords(r), r.choice([10240, 512])]


def reads(r):
    n = lambda: T(r.choice(NAMES))
    own = lambda: r.choice([None, [r.randrange(4), member(r, 300)], [r.randrange(4), member(r, 300)], [None, member(r, 301)]])
    return G.ops(r, [["next"], ["next"], ["load"], ["getmembers"], ["getnames"], ["getone", n, own, lambda: r.random() < .5], ["getmember", n], ["getmember", n], ["target", lambda: own() or [0, member(r, 302)]], ["iter"], ["iter"], ["step", lambda: r.randrange(3)], ["step", lambda: r.randrange(3)], ["step", lambda: r.randrange(3)], ["step", lambda: 0], ["close"] if r.random() < .3 else ["next"], ["enter"], ["exit", lambda: r.random() < .5] if r.random() < .3 else ["step", lambda: 1],
                     ["check", lambda: r.choice([None, T("r"), T("ra"), T("awx"), T("")])], ["dbg", lambda: r.randrange(4), lambda: T("m\u0416")]], 9)


def record(r, c, data, call):
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, .02, .1, .25]), None, []
    P.TAB.clear()
    call(c, data)
    c["tape"], c["tab"] = S.out, {k: [list(x) for x in v] for k, v in P.TAB.items()}
    return c


def gen_case(r):
    cls = [T(r.choice(["TarFile", "TarFile", "My"])), r.choice([2, 2, 1, 0]), r.random() < .1, r.random() < .1, T("utf-8"), r.choice([0, 0, 2]), r.choice([1, 1, 0, 2])]
    k = r.randrange(10)
    c = {"mod": "textlibs", "fn": "tarf.seq", "cls": cls, "tf": None}
    if k < 5:
        c["tf"], c["args"] = tarobj(r, cls), reads(r)
    elif k < 9:
        c["args"] = [opens(r)]
    else:
        c["args"] = [["istar", r.choice([None, 3]), T("a.tar")], ["attr", T(r.choice(["version", "version", "x", "it's"]))]]
    try:
        c = record(r, c, archive(r), call)
        return c
    except SystemExit:
        return None


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
