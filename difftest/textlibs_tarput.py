"""Differential test: what goes into an archive and out of it, and `main`, of Lib/tarfile.py, against lean/PyLean/TextLibs/Tar/{Write,Extract}.lean.

The class runs as it is on the files and the archive object of textlibs_tarfile.py; every function of `os`, `os.path`, `pwd`, `grp`, `time` and `stat` that gives something of the outside, `builtins.open`, `print` and the output are steps, which now and then raise; the platform (which functions `os` has, whether `pwd` and `grp`
are there, the separator, `os.name`) is made for each case. A filter that is given answers with None, the member, another member, a changed copy, or closes the archive first. After each call come its outcome and all attributes of the archive, those of its members too. Nothing is written to a disk.

Usage: python3 difftest/textlibs_tarput.py --cases 20000 --seed 1
"""

import ast
import builtins
import copy
import ntpath
import posixpath
import random
import stat
import sys

import common
import textlibs_tarfile as F
import textlibs_tarinfo as I
import textlibs_zipfile as G
from textlibs_gzip import oftm, tm, totm
from textlibs_tar import Out, Text, Z
from textlibs_tarfile import ANY, NOW, NS, S, T, U, File, TarInfo, mem, memj, nt, step, tag

GONE, BAD = "[Errno 99] gone: \"f'n\"", "[Errno 98] bad"
FILTER = ["FilterError", "AbsolutePathError", "OutsideDestinationError", "LinkFallbackError"]
OS = ("OSError", "OSError", "FileNotFoundError", "FileExistsError", "PermissionError", "NotImplementedError", "AttributeError", "KeyError", "OverflowError", "UnicodeEncodeError", "ExtractError", "KeyboardInterrupt", "ValueError")
OSE = ("OSError", "OSError", "FileNotFoundError", "FileExistsError", "PermissionError")
UEE = str(UnicodeEncodeError("ascii", "x", 0, 1, "m"))


def oserr(c):
    return lambda m: c(99, "gone", "f'n") if m == GONE else c(98, "bad") if m == BAD else c(m)


def named(c):
    def f(m):
        e = c.__new__(c, m)
        e.args = (m,)
        return e
    return f


G.EXC.update({n: oserr(getattr(builtins, n)) for n in ("OSError", "FileNotFoundError", "FileExistsError", "PermissionError")})
G.EXC.update({n: named(getattr(Z, n)) for n in [*FILTER, "ExtractError", "StreamError"]})
G.EXC["UnicodeEncodeError"] = lambda m: UnicodeEncodeError("ascii", "x", 0, 1, "m")
G.EXC["KeyError"] = lambda m: KeyError(ast.literal_eval(m))
nxt = G.nxt


def nxt2(*a, **k):
    """The texts of some exceptions are other than 'x'"""
    n = len(S.out)
    try:
        return nxt(*a, **k)
    except SystemExit:
        raise
    except BaseException:
        if S.play is not None or len(S.out) == n:
            raise
        r = S.out[-1]["raise"]
        r[1] = UEE if r[0] == "UnicodeEncodeError" else "'x'" if r[0] == "KeyError" else S.rng.choice(["x", GONE, GONE, BAD]) if r[0] in OSE else r[1]
        raise G.EXC.get(r[0], lambda m: getattr(builtins, r[0])(m))(r[1]) from None


G.nxt = nxt2
F.NOW.keep_text = None


class PFile(File):
    """A file with what the methods of this test ask for"""
    name = property(lambda s: U(step("fname", [chr(s.k)], make=lambda: T(pick(PATHS)), raises=OS)))
    fileno = lambda s: step("fileno", [chr(s.k)], make=lambda: 7, raises=OS)
    truncate = lambda s: step("ftruncate", [chr(s.k)], raises=OS)
    __enter__ = lambda s: s
    __exit__ = lambda s, *a: s.close()


class Stream(PFile):
    pass


pick = lambda l: S.rng.choice(l)
PATHS = ["n", "d", "d/", "d/e", "/d/x", "a//b", "", "./n", "..", "d\\e", "\u0416", "it's"]
NOW.file = lambda k: (Stream if k == 9 else PFile)(k)
Z._Stream = Stream
Z.bltn_open = lambda n, m: PFile(step("bopen", [n, m], make=lambda: pick([5, 6]), raises=OS))


def fresh(t):
    tf = NOW.tf
    tf.made += 1
    return tag(t, tf.made - 1)


class Meta(type):
    def __call__(cls, *a):
        t = super().__call__(*a)
        return fresh(t) if sys._getframe(1).f_code.co_name == "gettarinfo" else t


TarInfo2 = Meta("TarInfo", (TarInfo,), {})


def tobuf(t, *a):
    """The str and the round of the numbers of the member go into the tables of the case."""
    for n in ("uid", "gid", "size", "mtime"):
        v = getattr(t, n)
        k = oftm(v) if v is not None else None
        for name, f in [("str", lambda: T(str(v)))] + [("round", lambda: round(v))] * isinstance(v, float):
            e = [k, F.H.tab(f)]
            if e not in F.P.TAB.setdefault(name, []):
                F.P.TAB[name].append(e)
    return Z.TarInfo.tobuf(t, *a)


TarInfo.tobuf = tobuf

Z.copy = NS(copy=lambda t: fresh(copy.copy(t)))
Z.time = NS(localtime=lambda t: (*step("localtime", [nt(t)], make=lambda: [pick([1970, 2026, 12345, 7]), pick([1, 12]), pick([9, 31]), pick([0, 23]), 5, 59], raises=("OSError", "OverflowError", "ValueError")), 0, 0, 0))
plain_print = Z._safe_print
Z._safe_print = lambda s: plain_print(Text(s))
MISSING = object()


def fmode(n):
    def f():
        try:
            return T(stat.filemode(n))
        except (OverflowError, TypeError):
            return T("?")
    return U(step("filemode", ints=[n], make=f, raises=OS))


Z.stat = NS(**{**vars(stat), "filemode": fmode})
Z.sys = NS(stdout=Out(), stderr=object())


def print_(*a, end=None, file=None):
    if file is Z.sys.stderr:
        return step("sayerr" if NOW.main else "err", a, raises=OS)
    if end is not None:
        return step("print", [*a, end], raises=OS)
    return step("say", a, raises=OS) if a else step("newline", raises=OS)


Z.print = print_
NOW.main = False


def mkstat():
    r = S.rng
    m = pick([0o100000] * 6 + [0o040000] * 3 + [0o010000, 0o120000, 0o120000, 0o020000, 0o060000, 0o140000, 0]) | pick([0o644, 0o755, 0, 0o7777])
    return [m, pick([0, 5, 5, 6]), 1, pick([1, 1, 2, 2]), pick([0, 0, 7]), pick([0, 8]), pick([0, 1, 511, 512, 700]), tm(r) or 0, pick([0, 2049])]


def tostat(v):
    return NS(**dict(zip(["st_mode", "st_ino", "st_dev", "st_nlink", "st_uid", "st_gid", "st_size", "st_mtime", "st_rdev"], [*v[:7], totm(v[7]), v[8]])))


def platform(p):
    pwd, grp, dev, nt_, fifo, nod, mdev, uid, lch, uti, back = p
    P = ntpath if back else posixpath
    text = lambda name, g, **k: lambda *a: U(step(name, list(a), make=lambda: T(g(*a)), **{"raises": OS, **k}))
    yes = lambda name, q=.5: lambda a: step(name, [a], make=lambda: S.rng.random() < q, raises=OS)
    do = lambda name: lambda *a: step(name, list(a), raises=OS)
    o = NS(sep=P.sep, name="nt" if nt_ else "posix", curdir=".", fspath=lambda x: x)
    base = I.paths({}, P).path

    def realpath(p, strict=None):
        return U(step("realpath1", [p], make=lambda: T(P.normpath("/r/" + p)), raises=OS)) if strict is None else base.realpath(p, strict)
    base2 = {**vars(base), "sep": P.sep, "realpath": realpath, "exists": yes("exists"), "lexists": yes("lexists"), "isdir": yes("isdir"), "abspath": text("abspath", lambda a: posixpath.join("/w", a)), "splitdrive": lambda a: ("", U(step("splitdrive", [a], make=lambda: T(P.splitdrive(a)[1]), raises=OS))),
             "splitext": lambda a: ("", U(step("splitext", [a], make=lambda: T(posixpath.splitext(a)[1]), raises=OS)))}
    o.path = NS(**base2)

    def listdir(p):
        d = NOW.deep = NOW.deep + 1
        return [U(x) for x in step("listdir", [p], make=lambda: [T(pick(["b", "a", "\u0416", "a", "c.d"])) for _ in range(pick([0, 1, 2, 3]) if d < 4 else 0)], raises=OS)]
    o.listdir, o.readlink = listdir, text("readlink", lambda a: pick(PATHS))
    for n in ("lstat", "stat"):
        setattr(o, n, lambda p, n=n: tostat(step(n, [p], make=mkstat, raises=OS)))
    o.fstat = lambda n: tostat(step("fstat", ints=[n], make=mkstat, raises=OS))
    o.makedirs = lambda p, exist_ok: exist_ok is True and do("makedirs")(p)
    o.mkdir = lambda p, m=None: step("mkdir", [p], [0] if m is None else [1, m], raises=OS)
    o.unlink, o.symlink, o.link = do("unlink"), do("symlink"), do("link")
    o.chmod = lambda p, m: step("chmod", [p], [m], raises=OS)
    if dev:
        o.major, o.minor = (lambda n: step("major", ints=[n], make=lambda: 8, raises=OS)), (lambda n: step("minor", ints=[n], make=lambda: 1, raises=OS))
    elif S.rng and S.rng.random() < .5:
        o.minor = None
    if fifo:
        o.mkfifo = do("mkfifo")
    if nod:
        o.mknod = lambda p, m, d: step("mknod", [p], [m, d], raises=OS)
    if mdev:
        o.makedev = lambda a, b: step("makedev", ints=[a, b], make=lambda: 2049, raises=OS)
    if uid:
        o.geteuid = lambda: step("geteuid", make=lambda: pick([0, 0, 0, 7]), raises=OS)
    o.chown = lambda p, u, g: step("chown", [p], [u, g], raises=OS)
    if lch:
        o.lchown = lambda p, u, g: step("lchown", [p], [u, g], raises=OS)
    if uti:
        def utime(p, t):
            assert t[0] is t[1]
            return step("utime", [p, nt(t[0])], raises=OS)
        o.utime = utime
    KE = (*["KeyError"] * 6, *OS)
    byid = lambda n: lambda i: (U(step(n, ints=[i], make=lambda: T(pick(["root", "\u0416", ""])), raises=KE)), 0)
    byname = lambda n: lambda t: ("", 0, step(n, [t], make=lambda: pick([3, 0]), raises=KE))
    Z.os, Z.pwd, Z.grp = o, NS(getpwuid=byid("pwuid"), getpwnam=byname("pwnam")) if pwd else None, NS(getgrgid=byid("grgid"), getgrnam=byname("grnam")) if grp else None


class Odd:
    """An object that cannot be called"""

    def __init__(self, r, e):
        self.r, self.e = r, e

    def __repr__(self):
        return self.r

    def __hash__(self):
        if self.e:
            raise (G.EXC.get(self.e[0]) or getattr(builtins, self.e[0]))(self.e[1].partition("(")[2][:-1] or self.e[1])
        return 1


NAMED = {"trusted": Z.fully_trusted_filter, "tar": Z.tar_filter, "data": Z.data_filter}


def userfilter(k):
    def f(m, path=""):
        a = step("filter", [path, m.name], [k, NOW.ids[id(m)]], make=lambda: answer(S.rng), raises=(*FILTER, *FILTER, *OS))
        if a[0] == 0:
            return None
        if a[0] == 2:
            return mem(a[1])
        if a[0] == 3:
            NOW.tf.close()
        if a[0] == 4:
            m = Z.copy.copy(m)
            m.name, m.type = U(a[1]), bytes(a[2])
        return m
    f.k = k
    return f


def answer(r):
    k = r.choice([0, 1, 1, 1, 2, 3, 4, 4])
    return [k] + ([member(r, 400)] if k == 2 else [T(pick(PATHS)), list(r.choice(TYPES))] if k == 4 else [])


def farg(a):
    return None if a[0] == "none" else U(a[1]) if a[0] == "text" else userfilter(a[1]) if a[0] == "call" else Odd(U(a[1]), a[2])


def flt(a):
    return None if a is None else NAMED[a] if type(a) is str else userfilter(a)


def fname(f):
    for n, g in NAMED.items():
        if f is g:
            return n
    return f.k


def calls(held, cls, ref):
    cls.tarinfo = TarInfo2
    h = lambda f: lambda *a: f(held.tf, *a)
    q = lambda v: None if v is None else U(v)
    fil = lambda k: None if k is None else NOW.file(k)
    R = lambda f: lambda m, *a: f(held.tf, ref(m), *a)
    either = lambda j: U(j[1]) if type(j[0]) is str else ref(j)

    def handler(name):
        def f(t, e):
            try:
                raise (G.EXC.get(e[0]) or getattr(builtins, e[0]))(e[1])
            except BaseException as x:
                getattr(t, name)(x)
        return f

    def fileobject(tar, t):
        assert tar is held.tf
        Z.ExFileObject(tar, t)
        return t
    cls.fileobject = staticmethod(fileobject)
    return {"gettarinfo": h(lambda t, n, a, f: memj(t.gettarinfo(U(n), q(a), fil(f)))), "list": h(lambda t, v, m: t.list(v, members=None if m is None else [ref(x) for x in m])),
            "add": h(lambda t, n, a, r, f: t.add(U(n), q(a), r, filter=None if f is None else userfilter(f))), "addfile": R(lambda t, m, f: t.addfile(m, fil(f))), "getfilter": h(lambda t, a: fname(t._get_filter_function(farg(a)))),
            "extractall": h(lambda t, p, m, n, f: t.extractall(U(p), None if m is None else [either(x) for x in m], numeric_owner=n, filter=farg(f))), "nofix": R(lambda t, m, r: t._log_no_directory_fixup(m, U(r))),
            "extract": h(lambda t, m, p, s, n, f: t.extract(either(m), U(p), s, numeric_owner=n, filter=farg(f))),
            "getextract": h(lambda t, m, f, p: (lambda x: None if x == (None, None) else [memj(y) for y in x])(t._get_extract_tarinfo(either(m), flt(f), U(p)))),
            "extractone": R(lambda t, m, p, s, n, f: t._extract_one(m, U(p), s, n, flt(f))), "nonfatal": h(handler("_handle_nonfatal_error")), "fatal": h(handler("_handle_fatal_error")), "extractfile": h(lambda t, m: memj(t.extractfile(either(m)))),
            "member": R(lambda t, m, p, s, n, f, r: t._extract_member(m, U(p), s, n, filter_function=flt(f), extraction_root=q(r))), "makedir": R(lambda t, m, p: t.makedir(m, U(p))), "makefile": R(lambda t, m, p: t.makefile(m, U(p))), "makeunknown": R(lambda t, m, p: t.makeunknown(m, U(p))),
            "makefifo": R(lambda t, m, p: t.makefifo(m, U(p))), "makedev": R(lambda t, m, p: t.makedev(m, U(p))), "makelink": R(lambda t, m, p: t.makelink(m, U(p))), "makelinkwith": R(lambda t, m, p, f, r: t.makelink_with_filter(m, U(p), flt(f), q(r))),
            "chown": R(lambda t, m, p, n: t.chown(m, U(p), n)), "chmod": R(lambda t, m, p: t.chmod(m, U(p))), "utime": R(lambda t, m, p: t.utime(m, U(p)))}


# ---- main

class Group:
    def __init__(self, p, own):
        self.p, self.own = p, own

    def add_argument(self, *names, nargs=None, metavar=None, help, action=None, default=None, choices=None):
        assert (action, default) == (("store_true", False) if "-v" in names else (None, None)) and (choices is None or choices is Z._NAMED_FILTERS)
        m = [] if metavar is None else [metavar] if type(metavar) is str else list(metavar)
        self.p.d.append("|".join([",".join(names), nargs or "-", ",".join(m + list(choices or ())), help, "1" if self.own else "0"]))


class Parser(Group):
    def __init__(self, description):
        super().__init__(self, False)
        self.d = [description]

    def add_mutually_exclusive_group(self, required):
        assert required is True
        return Group(self, True)

    def parse_args(self):
        v = step("parse", self.d, make=mkargs, raises=ANY)
        s, l = lambda x: x if x is None else U(x), lambda x: x if x is None else [U(y) for y in x]
        return NS(verbose=v["verbose"], filter=s(v["filter"]), list=s(v["list"]), test=s(v["test"]), extract=l(v["extract"]), create=l(v["create"]))

    def exit(self, n, t):
        step("bye", [t], [n], raises=ANY)
        raise Quit(n)

    format_help = lambda self: U(step("help", make=lambda: T("usage\n"), raises=ANY))


class Quit(BaseException):
    pass


Quit.__name__ = "SystemExit"
EXTS = [".gz", ".tgz", ".xz", ".txz", ".bz2", ".tbz", ".tbz2", ".tb2", ".zst", ".tzst", "", ".tar", ".GZ", "."]


def mkargs():
    r = S.rng
    n = lambda: T(r.choice(["a", "it's", "", ".", "d/e"]))
    v = {"list": n(), "test": n(), "extract": [n() for _ in range(r.choice([0, 1, 1, 2, 2, 2, 3]))], "create": ([T(r.choice(["a", "b.c"]) + r.choice(EXTS))] if r.random() < .95 else []) + [n() for _ in range(r.randrange(3))]}
    on = r.choice(["list", "test", "extract", "extract", "create", "create", "none"])
    return {**{x: v[x] if x == on or r.random() < .03 else None for x in v}, "verbose": r.random() < .5, "filter": r.choice([None, None, [], T("data"), T("tar")]) if on != "extract" else r.choice([None, T("data"), T("fully_trusted")])}


class Handle:
    def __init__(self, n):
        self.n = n

    def __enter__(self):
        return Handle(step("enter", ints=[self.n], make=lambda: S.rng.choice([self.n, 4]), raises=ANY))

    def __exit__(self, t, v, b):
        step("exit", ints=[self.n, int(t is None)], raises=ANY)
    getmembers = lambda s: Rep(U(step("members", ints=[s.n], make=lambda: T("[<TarInfo>]"), raises=ANY)))
    list = lambda s, verbose: step("list", ints=[s.n, int(verbose)], raises=ANY)
    extractall = lambda s, path, filter: step("extractall", [path, F.opt(filter).replace("\1", "\1", 1)], [s.n], raises=ANY)
    add = lambda s, f: step("add", [f], [s.n], raises=ANY)


class Rep(str):
    pass


def run_main():
    keep = Z.TarFile, Z.open, Z.is_tarfile, Z.__dict__["__builtins__"]["__import__"]
    op = lambda n, m: Handle(step("open", [n, m], make=lambda: 3, raises=ANY))
    imp = lambda name, *a: NS(ArgumentParser=Parser) if name == "argparse" else keep[3](name, *a)
    Z.TarFile, Z.open, Z.is_tarfile, Z.__dict__["__builtins__"]["__import__"], NOW.main = NS(open=op), op, lambda n: step("istar", [n], make=lambda: S.rng.random() < .85, raises=ANY), imp, True
    try:
        return F.outcome(Z.main)
    finally:
        Z.TarFile, Z.open, Z.is_tarfile, Z.__dict__["__builtins__"]["__import__"], NOW.main = *keep, False


def call(c, data=b""):
    platform(c["plat"])
    NOW.deep = 0
    if c["fn"] == "tarx.main":
        S.log = []
        return [run_main(), list(S.log)]
    x = c["xf"]
    old = F.classes
    F.classes = lambda c: (lambda k: (setattr(k, "extraction_filter", None if x[0] == "none" else U(x[1]) if x[0] == "text" else staticmethod(userfilter(x[1]))), k)[1])(old(c))
    try:
        return F.call(c, data, calls)
    finally:
        F.classes = old


TYPES = [b"0"] * 5 + [b"\0", b"7", b"S", b"5", b"5", b"5", b"2", b"2", b"1", b"1", b"1", b"3", b"4", b"6", b"L", b"K", b"Z", b"'", b"\x90"]


def member(r, k):
    i = I.info(r)
    if r.random() < .8:
        i[0], i[7], i[8] = T(r.choice(PATHS)), list(r.choice(TYPES)), T(r.choice(PATHS))
    if r.random() < .8:
        i[4] = r.choice([0, 0, 1, 5, 511, 512, 513, 1030])
    if r.random() < .6 and i[16]:
        i[16] = [[0, 5], [512, 7]]
    if r.random() < .8:
        i[1], i[15] = r.choice([None, 0o644, 0o755, 0o4777]), []
        i[2], i[3] = r.choice([0, 7, 7, 9, None]), r.choice([0, 7, 7, 9, None])
        i[13], i[14] = r.choice([0, 512, 1024]), r.choice([0, 512])
        i[11], i[12] = 1, 2
    if r.random() < .5:  # nothing that tobuf refuses
        i[1:4], i[5], i[9:11] = [x or 0 for x in i[1:4]], i[5] or 0, [x or [] for x in i[9:11]]
    i[17] = None if r.random() < .5 else [None]
    return [k, i]


def ops(r):
    # The member comes from the archive if it has one at that place.
    own = lambda: [r.choice([None, 0, 1, 2]), member(r, 300 + r.randrange(50))]
    p = lambda: T(r.choice(PATHS))
    b = lambda: r.random() < .5
    path = lambda: T(r.choice([".", "", "/t", "out", "out/"]))
    either = lambda: ["name", T(r.choice(PATHS))] if r.random() < .3 else own()
    f = lambda: r.choice([["none"], ["text", T("data")], ["text", T("tar")], ["text", T("fully_trusted")], ["text", T("fully_trusted")], ["call", 1], ["call", 2], ["call", 2]] + [["text", T("it's")], ["other", T("<odd>"), None], ["other", T("<odd>"), ["TypeError", "cannot use 'Odd' as a frozendict key (unhashable)"]], ["other", T("<odd>"), ["KeyError", "'k'"]]] * (r.random() < .2))
    ft = lambda: r.choice(["trusted", "trusted", "tar", "data", 1, 2, 2])
    fo = lambda: r.choice([None, ft()])
    few = lambda g: r.choice([None, None, [g() for _ in range(r.randrange(5))]])
    e = lambda: (lambda n: [n, r.choice(["x", GONE, BAD]) if n in OSE else UEE if n == "UnicodeEncodeError" else "x"])(r.choice([*OSE, "UnicodeEncodeError", "ExtractError", "FilterError", "LinkFallbackError"]))
    fil = lambda: r.choice([None, 4, 4])
    return G.ops(r, [["gettarinfo", p, lambda: r.choice([None, p()]), fil], ["gettarinfo", p, lambda: r.choice([None, p()]), lambda: None], ["list", b, lambda: few(own)], ["list", b, lambda: None], ["add", p, lambda: r.choice([None, p()]), lambda: r.random() < .8, lambda: r.choice([None, None, 1])],
                     ["add", p, lambda: r.choice([None, p()]), lambda: r.random() < .8, lambda: r.choice([None, None, 1])], ["addfile", own, fil], ["addfile", own, fil], ["getfilter", f], ["extractall", path, lambda: few(either), b, f], ["extractall", path, lambda: None, b, f], ["extractall", path, lambda: few(either), b, f],
                     ["nofix", own, p], ["extract", either, path, b, b, f], ["extract", either, path, b, b, f], ["getextract", either, ft, path], ["extractone", own, path, b, b, fo], ["nonfatal", e], ["fatal", e], ["fatal", e], ["extractfile", either], ["extractfile", either], ["member", own, p, b, b, fo, lambda: r.choice([None, path(), path()])],
                     ["makedir", own, p], ["makefile", own, p], ["makeunknown", own, p], ["makefifo", own, p], ["makedev", own, p], ["makelink", own, p], ["makelinkwith", own, p, fo, lambda: r.choice([None, path(), path()])], ["makelinkwith", own, p, fo, lambda: r.choice([None, path(), path()])],
                     ["chown", own, p, b], ["chmod", own, p], ["utime", own, p], ["close"], ["iter"], ["step", lambda: 0], ["getmembers"]], 5)


def gen_case(r):
    plat = [r.random() < .85 for _ in range(3)] + [r.random() < .15] + [r.random() < .85 for _ in range(6)] + [r.random() < .15]
    cls = [T(r.choice(["TarFile", "My"])), r.choice([2, 2, 1, 0]), False, False, T("utf-8"), 0, 1]
    c = {"mod": "textlibs", "fn": "tarx.main" if r.random() < .1 else "tarx.seq", "plat": plat, "cls": cls, "tf": None, "xf": r.choice([["none"], ["none"], ["none"], ["call", 5], ["text", T("data")]])}
    if c["fn"] == "tarx.seq":
        t = c["tf"] = F.tarobj(r, cls)
        t[4] = r.choice([3, 3, 3, 9])
        t[17] = [member(r, 100 + k) for k in range(r.choice([0, 1, 2, 4]))]
        t[23] = None
        t[16] = r.random() < .03
        t[18] = r.random() < .6
        c["args"] = ops(r)
        into = c["args"][0][0] in ("gettarinfo", "add", "addfile")
        t[2] = T(r.choice("aw") if into == (r.random() < .93) else "r")
        if into:
            t[10] = T(r.choice(["utf-8", "utf-8", "ascii"]))
    try:
        return F.record(r, c, F.archive(r) if r.random() < .8 else b"", call)
    except SystemExit:
        return None


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
