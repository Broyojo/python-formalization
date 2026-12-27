"""Differential test: ZipFile, PyZipFile and main of Lib/zipfile/__init__.py against lean/PyLean/TextLibs/Zm.

A case is one object and calls of its methods, one after the other. The archive is a file in memory that is written and read; every step of it, of other files, of `os`, of the compressors, of the lock and of what is
printed goes to a log and can raise. After each call all attributes of the object, all entries that can be reached (by identity) and all open handles are compared, at the end also the bytes of the archive.

What a finalizer does is left out: the handles and the ZipFile have a `__del__` that does nothing here.

Usage: python3 difftest/textlibs_zipmain.py --cases 20000 --seed 1
"""

import argparse
import importlib._bootstrap_external
import importlib.machinery
import importlib.util
import io
import ntpath
import posixpath
import py_compile
import random
import struct
import sys

import common
import textlibs_zipfile as G
from textlibs_zipfile import NS, S, T, U, Z, blob, nxt, ofext, ofinfo, rinfo, step, toinfo, txt

spec = importlib.util.spec_from_file_location("zipref", Z.__file__, submodule_search_locations=Z.__path__)
R = importlib.util.module_from_spec(spec)
sys.modules["zipref"] = R
spec.loader.exec_module(R)
DEL = Z.ZipFile.__del__
for k in (Z.ZipFile, Z.ZipExtFile, Z._ZipWriteFile):
    k.__del__ = lambda s: None
Z._Tellable.__repr__ = lambda s: U(step("repr", [chr(0)], make=lambda: T("<t>")))
OSE = ("ValueError", "OSError", "FileNotFoundError")
rnd = lambda p: S.rng.random() < p


def outcome(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return [type(e).__name__, e.args[0] if isinstance(e, KeyError) else str(e)]


class Arch(G.File):
    """The archive: file 1"""
    noseek = False

    def write(self, d):
        d = bytes(d)
        if self.pos > 10**6:
            raise SystemExit("too large")
        k = step("write", [chr(1), d], make=lambda: len(d))
        self.d = self.d.ljust(self.pos, b"\0")
        self.d, self.pos = self.d[:self.pos] + d + self.d[self.pos + len(d):], self.pos + len(d)
        return k

    def refuse(self):
        return {"raise": [S.rng.choice(["OSError", "AttributeError"]), "x"]} if self.noseek and rnd(.8) else {}

    def tell(self):
        nxt("tell", make=self.refuse)
        return self.pos

    def seek(self, *a):
        # the step is written down first, and then the place decides
        keep = G.nxt
        G.nxt = lambda *x: keep(*x, make=self.refuse)
        try:
            super().seek(*a)
        finally:
            G.nxt = keep

    def truncate(self):
        step("truncate", [chr(1)])
        self.d = self.d[:self.pos]

    def flush(self):
        step("flush", [chr(1)])

    def close(self):
        step("fclose", [chr(1)])

    @property
    def seekable(self):
        f = lambda: step("canseek", [chr(1)], make=lambda: rnd(.9), raises=("ValueError", "AttributeError"))
        f = Called(f)
        f.n = step("look", [chr(1)], make=lambda: S.rng.choice([5, 6]), raises=("ValueError", "AttributeError"))
        return f

    @property
    def name(self):
        v = step("name", [chr(1)], make=lambda: S.rng.choice([None, T("a'.zip")]))
        return v if v is None else U(v)

    def __repr__(self):
        return U(step("repr", [chr(1)], make=lambda: T("<f>")))


class Called:
    def __init__(self, f):
        self.f = f

    def __call__(self):
        return self.f()


class Other:
    def __init__(self, n):
        self.n = n

    def read(self, k):
        return bytes(step("read2", [chr(self.n)], [k], make=lambda: list(blob(S.rng, 6)) if rnd(.6) else []))

    def write(self, d):
        return step("write", [chr(self.n), d], make=lambda: len(d))

    def __enter__(self):
        return self

    def __exit__(self, *a):
        step("fclose", [chr(self.n)])


class Group:
    def __init__(self, p, g):
        self.p, self.g = p, g

    def add_argument(self, *names, metavar, help, nargs=None):
        j = lambda x: ",".join([x] if isinstance(x, str) else x)
        self.p.d.append("|".join([j(names), "-" if nargs is None else str(nargs), j(metavar), help, str(int(self.g))]))


class Parser(Group):
    def __init__(self, description):
        super().__init__(self, False)
        self.d = [description]

    def add_mutually_exclusive_group(self, required):
        assert required is True
        return Group(self, True)

    def parse_args(self, a):
        assert a is None
        v = step("parse", self.d, make=mkargs)
        s = lambda x: x if x is None else U(x)
        l = lambda x: x if x is None else [U(y) for y in x]
        return NS(list=s(v["list"]), test=s(v["test"]), extract=l(v["extract"]), create=l(v["create"]), metadata_encoding=s(v["metadata_encoding"]))


def mkargs():
    r = S.rng
    k = r.choice(["list", "test", "extract", "create", "create", "none"])
    n = lambda: T(r.choice(["a", "d/b", "d/", ".", "../", "d/.."]))
    v = {"list": T("z"), "test": T("z"), "extract": [T("z"), T("out")], "create": [T("z")] + [n() for _ in range(r.randrange(3))]}
    return {**{x: v[x] if x == k else None for x in v}, "metadata_encoding": r.choice([None, None, None, [], T("latin-1")])}


class SystemExit_(Exception):
    pass


SystemExit_.__name__ = "SystemExit"


def patch(c, f):
    G.patch(c)
    p = ntpath if c["win"] else posixpath
    old, me = Z.os.path, NS(**vars(Z.os.path))

    def norm(t):
        return old.normpath(t) if sys._getframe(1).f_code.co_name == "from_file" else p.normpath(t)
    yes = lambda name, q: lambda t: step(name, [t], make=lambda: rnd(q))
    names = lambda: [T(n) for n in S.rng.sample(["__init__.py", "a.py", "B.py", "c.txt", "d", "e", "é.py"], S.rng.randrange(5))] + ([T("__init__.py")] if rnd(.3) else [])
    for n in ("splitroot", "join", "dirname", "basename", "split", "splitext"):
        setattr(me, n, getattr(p, n))
    me.normpath, me.exists, me.isdir, me.isfile, me.curdir, me.pardir = norm, yes("exists", .5), yes("isdir", .4), yes("isfile", .4), ".", ".."
    Z.os.path, Z.os.curdir, Z.os.pardir = me, ".", ".."
    Z.os.fspath = lambda q: U(step("fspath", ["P" + q.n if isinstance(q, G.Pth) else q], make=lambda: T("p" + q.n) if isinstance(q, G.Pth) else T(q)))
    Z.os.getcwd = lambda: U(step("getcwd", make=lambda: T("/cwd")))
    Z.os.listdir = lambda t: [U(x) for x in step("listdir", [t], make=names)]
    Z.os.mkdir = lambda t: step("mkdir", [t], raises=("FileExistsError", "FileExistsError", "OSError"))

    def makedirs(t, exist_ok):
        assert exist_ok is True
        step("makedirs", [t])
    Z.os.makedirs = makedirs

    def open_(n, mode):
        here = sys._getframe(1).f_code.co_name == "__init__"
        k = step("open", ["P" + n.n if isinstance(n, G.Pth) else n, mode], make=lambda: 1 if here else 2, raises=OSE)
        return f if k == 1 else Other(k)
    Z.io.open = Z.open = open_
    err = object()
    Z.sys.stderr = err

    def exit_(n):
        raise SystemExit_(n)
    Z.sys.exit = exit_

    def show(*a, file=None):
        if isinstance(a[0], list):
            return step("print", ["endrec"], [*a[0][1:8], a[0][9]])
        if isinstance(a[0], tuple):
            return step("print", ["centdir"], a[0][1:])
        if not all(isinstance(x, str) for x in a):
            return step("print", [a[0]], a[1:])
        return step("say" if file is None else "sayerr" if file is err else "out", a)
    Z.print = show
    G.warnings.warn = lambda t, **k: step("warn", [t])
    Z.threading = NS(RLock=G.Lock)
    Z.LZMACompressor, Z.LZMADecompressor = lambda: G.mk("lzmacomp"), lambda: G.mk("lzmadecomp")
    for k in (Z.ZipFile, Z.PyZipFile):
        if "_windows_illegal_name_trans_table" in vars(k):
            k._windows_illegal_name_trans_table = None


class Loader:
    def __init__(self, a, b):
        assert a == "<py_compile>"
        self.b = b

    def get_data(self, p):
        assert p == self.b
        return bytes(step("getdata", [p], make=lambda: list(blob(S.rng, 5))))

    def source_to_code(self, b, n):
        return U(step("tocode", [b, n], make=lambda: T("co"), raises=("ValueError", "SyntaxError", "TypeError")))

    def path_stats(self, p):
        assert p == self.b
        v = step("stats", [p], make=lambda: [S.rng.randrange(99), S.rng.randrange(99)])
        return {"mtime": v[0], "size": v[1]}


def msg(t, e, f):
    assert t is type(e)
    return NS(msg=U(step("errtext", [t.__name__, f], make=lambda: T("sorry"))))


def state(z, h):
    g = lambda n, d=None: getattr(z, n, d)
    al = []
    for i in [*g("filelist", []), *g("NameToInfo", {}).values(), *h.mine, *(w._zinfo for w in h.wr)]:
        if not any(i is x for x in al):
            al.append(i)
    ix = lambda i: next(k for k, x in enumerate(al) if x is i)
    fp = lambda f: None if f is None else [1, f.offset] if isinstance(f, Z._Tellable) else 1
    tb = type(z)._windows_illegal_name_trans_table
    none = lambda v, e=T: None if v is None else e(v)
    rd = lambda f: [[None, *ofext(f)[1:]], None if f._fileobj._file is None else 1, f._fileobj._pos, f._fileobj.seekable.n]
    wr = lambda w: [ix(w._zinfo), w._zip64, w._compressor and T(w._compressor.n), w._file_size, w._compress_size, w._crc, w.closed]
    return [fp(g("fp")), bool(g("_filePassed", False)), none(g("filename")), g("_fileRefCnt", 0), g("_seekable", False), g("_writing", False), g("_allowZip64", False), g("_didModify", False), g("debug", 0), [[T(k), ix(v)] for k, v in g("NameToInfo", {}).items()],
            [ix(i) for i in g("filelist", [])], g("compression", 0), g("compresslevel"), T(g("mode", "")), none(g("pwd")), list(g("_comment", b"")), g("_strict_timestamps", False), none(g("metadata_encoding")), g("start_dir", 0), g("_optimize"), [list(p) for p in (tb or {}).items()],
            [ofinfo(i) for i in al], [ix(i) for i in h.mine], [rd(f) for f in h.rd], [wr(w) for w in h.wr]]


def call(c):
    f = Arch(c["data"], c["pos"], False)
    f.noseek = c["noseek"]
    patch(c, f)
    S.log = []
    py = c["args"][0][0] == "pyinit"
    z = (Z.PyZipFile if py else Z.ZipFile).__new__(Z.PyZipFile if py else Z.ZipFile)
    h, out = NS(rd=[], wr=[], mine=[]), []
    nm = lambda j: h.mine[j] if isinstance(j, int) else U(j)
    s = lambda j: None if j is None else U(j)
    path = lambda j: G.Pth(U(j)[1:]) if U(j)[:1] == "P" else U(j)
    file = lambda j: f if j is None else path(j)
    pwd = lambda j: ("text" if j else 0) if isinstance(j, bool) else j if j is None else bytes(j)
    filt = lambda j: (lambda p: step("filter", [p], make=lambda: rnd(.7))) if j else None
    first = lambda: [*z.filelist, *z.NameToInfo.values(), *h.mine, *(w._zinfo for w in h.wr)]

    def ix(i):
        al = []
        for x in first():
            if not any(x is y for y in al):
                al.append(x)
        return next(k for k, x in enumerate(al) if x is i)

    def open_(n, m, p, force):
        v = z.open(nm(n), U(m), pwd(p), force_zip64=force)
        if U(m) == "r":
            v.first = None
        (h.rd if U(m) == "r" else h.wr).append(v)
    at = lambda l, i, g: g(l[i]) if i < len(l) else None
    calls = {
        "init": lambda a, m, k, al, lv, st, me: z.__init__(file(a), U(m), k, al, lv, strict_timestamps=st, metadata_encoding=s(me)), "pyinit": lambda a, m, k, al, o: z.__init__(file(a), U(m), k, al, o),
        "debug": lambda n: setattr(z, "debug", n), "ignore": lambda b: setattr(z, "_ignore_invalid_names", b), "startdir": lambda n: setattr(z, "start_dir", n), "contents": lambda: z._RealGetContents(),
        "enter": lambda: None if z.__enter__() is z else 1, "exit": lambda: z.__exit__(None, None, None), "del": lambda: DEL(z), "close": lambda: z.close(), "repr": lambda: T(repr(z)), "namelist": lambda: [T(n) for n in z.namelist()],
        "infolist": lambda: [ix(i) for i in z.infolist()] if z.infolist() is z.filelist else 1, "printdir": lambda b: z.printdir(object()) if b else z.printdir(), "testzip": lambda: (lambda v: v if v is None else T(v))(z.testzip()), "getinfo": lambda n: ix(z.getinfo(U(n))),
        "setpassword": lambda p: z.setpassword(pwd(p)), "comment": lambda: list(z.comment), "setcomment": lambda b: setattr(z, "comment", {"str": "x", "int": 5}[b] if isinstance(b, str) else bytes(b)), "read": lambda n, p: list(z.read(nm(n), pwd(p))), "open": open_,
        "hread": lambda i, n: at(h.rd, i, lambda x: list(x.read(n))), "hclose": lambda i: at(h.rd, i, lambda x: x.close()), "wwrite": lambda i, d: at(h.wr, i, lambda x: x.write(bytes(d))), "wclose": lambda i: at(h.wr, i, lambda x: x.close()),
        "entry": lambda i: h.mine.append(toinfo(i)), "writecheck": lambda i: z._writecheck(h.mine[i]), "writestr": lambda n, t, d, k, l: z.writestr(nm(n), U(d) if t else bytes(d), k, l), "mkdir": lambda n, m: z.mkdir(5 if n is None else nm(n), m),
        "write": lambda n, a, k, l: z.write(path(n), s(a), k, l), "winname": lambda n, k: T(z._sanitize_windows_name(U(n), chr(k))), "extract": lambda n, p, w: (lambda v: v if v is None else T(v))(z.extract(nm(n), p if p is None else path(p), pwd(w))),
        "extractall": lambda p, l, w: z.extractall(p if p is None else path(p), l if l is None else [nm(n) for n in l], pwd(w)), "endrecord": lambda: z._write_end_record(), "fpclose": lambda: z.fp and z._fpclose(z.fp),
        "getcode": lambda p, b: (lambda v: [T(v[0]), list(v[1])])(z._get_code(U(p), U(b))), "writepy": lambda p, b, w: z.writepy(path(p), U(b), filt(w)), "main": lambda: Z.main(None)}
    keep = importlib.machinery.SourceFileLoader, importlib._bootstrap_external._code_to_timestamp_pyc, py_compile.PyCompileError, sys.modules["argparse"], Z.LZMACompressor
    importlib.machinery.SourceFileLoader, importlib._bootstrap_external._code_to_timestamp_pyc, py_compile.PyCompileError = Loader, lambda a, b, n: bytes(step("pyc", [a], [b, n], make=lambda: [1, 2, 3])), msg
    sys.modules["argparse"] = NS(ArgumentParser=Parser)
    try:
        for m, *x in c["args"]:
            r = outcome(lambda: calls[m](*x))
            if m == "main":
                Z.ZipFile._windows_illegal_name_trans_table = None  # that of the class, which the objects of main share
            if m == "repr" and "ok" in r and py:
                r = {"ok": T(U(r["ok"]).replace("PyZipFile", "ZipFile", 1))}
            out.append([r, state(z, h)])
            if m in ("init", "pyinit") and "ok" not in r:
                c["args"] = c["args"][:1]
                break
    finally:
        importlib.machinery.SourceFileLoader, importlib._bootstrap_external._code_to_timestamp_pyc, py_compile.PyCompileError, sys.modules["argparse"], _ = keep
        for w in h.rd + h.wr:
            io.IOBase.close(w)
        z.fp = None
    return [out, list(S.log), list(f.d), f.pos]


NAMES = ["a", "b.txt", "d/", "d/e", "é", "Ж", "../x", "/abs", "a:b?.", "C:\\q", "", ".", "x\0y", "d\\w", "漢/"]


def archive(r):
    """An archive of the real module, sometimes with its limits lowered, and sometimes broken somewhere"""
    G.warnings.warn = lambda *a, **k: None
    keep = R.ZIP64_LIMIT, R.ZIP_FILECOUNT_LIMIT
    if r.random() < .15:
        R.ZIP64_LIMIT, R.ZIP_FILECOUNT_LIMIT = r.choice([(9, 65535), (40, 1), (2**31 - 1, 0)])
    b = io.BytesIO()
    pre = r.choice([b"", b"", b"", b"front"])
    b.write(pre)
    try:
        with R.ZipFile(b, "w") as z:
            for _ in range(r.choice([0, 1, 1, 2, 2, 3])):
                i = R.ZipInfo(r.choice(NAMES), (r.choice([1980, 2020, 2107]), 2, 3, 4, 5, 6))
                i.compress_type = r.choice([0, 0, 0, 0, 0, 8])
                i.comment = r.choice([b"", b"", b"c"])
                i.extra = r.choice([b"", b"", b"", b"UT\2\0xx"])
                z.writestr(i, blob(r, 8))
            z.comment = r.choice([b"", b"", b"hey"])
    except RuntimeError:
        pass  # a deflated member above the lowered limit is left as it is
    finally:
        R.ZIP64_LIMIT, R.ZIP_FILECOUNT_LIMIT = keep
    d = b.getvalue()
    if pre and r.random() < .5:
        d = d[len(pre):]
    if r.random() < .3 and d:
        d = bytearray(d)
        for _ in range(r.randrange(1, 3)):
            c = d.find(b"PK\1\2")
            at = r.choice([r.randrange(len(d)), c + r.choice([6, 8, 9, 24, 28, 42]) if 0 <= c < len(d) - 46 else 6, 6, 26])
            d[min(at, len(d) - 1)] ^= r.choice([1, 32, 64, 128, 255, 8])
    return bytes(d)


def gen_case(r):
    while True:
        try:
            return gen_one(r)
        except SystemExit:
            pass


def gen_one(r):
    yn = lambda p=.5: r.random() < p
    c = {"mod": "textlibs", "fn": "zm.seq", "win": yn(.3), "sep": 47, "alt": None, "noseek": yn(.15)}
    if c["win"]:
        c["sep"], c["alt"] = 92, 47
    kind = r.choice(["read"] * 4 + ["write"] * 5 + ["append"] * 3 + ["py"] * 3 + ["main"])
    d = archive(r) if kind in ("read", "append", "main") or yn(.1) else blob(r, 9)
    if yn(.04):
        d = blob(r, 40)
    mode = {"read": "r", "append": "a", "main": "w"}.get(kind) or r.choice("wwwx")
    if yn(.02):
        mode = r.choice(["r", "rw", ""])
    c["data"], c["pos"] = list(d if mode in "ra" or yn(.1) else b""), 0
    ct = lambda: r.choice([0, 0, 0, 0, 0, 0, 8, 8, 12, 14, 93, 99])
    lv = lambda: r.choice([None, None, None, 0, 6])
    fa = r.choice([None, None, None, T("f'.zip"), T("Pf.zip")])
    if kind == "py":
        a = [["pyinit", fa, T(mode), ct(), yn(.9), r.choice([-1, 0, 2])]]
    else:
        a = [["init", fa, T(mode), ct(), yn(.8), lv(), yn(), r.choice([None] * 8 + [[], T("latin-1"), T("latin-1"), T("bogus")])]]
    mine = r.choice([0, 1, 2]) if kind != "main" else 0
    for _ in range(mine):
        i = rinfo(r)
        i[0] = i[1] = T(r.choice(NAMES))
        if yn(.75):
            i[2], i[3], i[7], i[8], i[9], i[10], i[11], i[12], i[13] = [2020, 1, 2, 3, 4, 5], ct(), 3, 20, 20, 0, 0, 0, 0
        if yn(.6):
            i[6], i[17], i[18] = [], 0, r.choice([0, 0, 5, 2045222521, 2045222522, 2**31, 2**1024, 2**1023])
        if yn(.7):
            i[15] = r.choice([0, 5, 30, None])
        a.append(["entry", i])
    n = lambda: r.randrange(mine) if mine and yn(.3) else T(r.choice(NAMES)) if yn(.4) else T(r.choice(S.names or NAMES))
    S.names = R.ZipFile(io.BytesIO(d)).namelist() if ok_zip(d) else []
    pw = lambda: r.choice([None] * 7 + [[], [112], True, False])
    data = lambda: list(blob(r, 12))
    small = lambda: r.randrange(60)
    ops = {
        "all": [["enter"], ["repr"], ["namelist"], ["infolist"], ["printdir", yn], ["getinfo", lambda: T(r.choice(S.names or NAMES))], ["setpassword", pw], ["comment"], ["setcomment", lambda: r.choice(["str", "int", data(), data(), [1] * 65536 if yn(.05) else []])], ["debug", lambda: r.randrange(4)], ["ignore", yn],
                ["open", n, lambda: T(r.choice("rrrrwwq")), pw, lambda: yn(.2)], ["close"], ["fpclose"]],
        "read": [["read", n, pw]] * 6 + [["testzip"]] * 4 + [["open", n, lambda: T("r"), pw, lambda: False]] * 5 + [["hread", lambda: r.randrange(2), lambda: r.choice([None, 1, 3, 99])]] * 5 + [["hclose", lambda: r.randrange(2)]] * 4 + [["contents"]] * 2
                + [["extract", n, lambda: r.choice([None, T("out"), T("Pq/r")]), pw]] * 8 + [["extractall", lambda: r.choice([None, T("out"), T("Pq")]), lambda: r.choice([None, None, [n(), n()]]), pw]] * 4 + [["winname", lambda: T(txt(r, 9, "a:<.. /\\?*|\"")), lambda: r.choice([92, 47])]] * 2,
        "write": [["writestr", n, lambda: False, data, lambda: None if yn(.8) else ct(), lv]] * 7 + [["writestr", n, lambda: True, lambda: T(txt(r)), lambda: None, lambda: None]] * 3 + [["mkdir", lambda: None if yn(.05) else n(), lambda: r.choice([511, 511, 0o755, 0, -1, 2**20 + 1])]] * 4
                 + [["write", lambda: T(r.choice(["Pa", "a", "/a/b"])), lambda: r.choice([None, T("x/y"), T("d")]), lambda: r.choice([None, None, 8, 0]), lv]] * 6 + [["open", n, lambda: T("w"), lambda: None, lambda: yn(.2)]] * 5 + [["wwrite", lambda: r.randrange(2), data]] * 7
                 + [["wclose", lambda: r.randrange(2)]] * 7 + [["close"]] * 3 + [["del"], ["exit"], ["endrecord"]] + ([["writecheck", lambda: r.randrange(mine)]] if mine else []) + [["read", n, pw]] * 3 + [["testzip"]],
        "py": [["getcode", lambda: T(r.choice(["/p/m", "q", "é\\w"])), lambda: T(r.choice(["", "k", "k/l"]))]] * 2 + [["writepy", lambda: T(r.choice(["/p/m.py", "Pq", "/p", "d/m.txt", "x.py", "py"])), lambda: T(r.choice(["", "", "k"])), lambda: yn(.3)]] * 6 + [["debug", lambda: r.choice([0, 1])]] * 3 + [["close"], ["namelist"], ["repr"]]}
    table = {"read": ops["read"] * 2 + ops["all"], "write": ops["write"] * 2 + ops["all"] + ops["read"][:12], "append": ops["write"] * 2 + ops["all"] + ops["read"][:12], "py": ops["py"]}.get(kind)
    if table:
        a += G.ops(r, table, 8)
        if yn(.06):
            a += [["startdir", r.choice([2**31 - 1, 2**31, 2**32, 2**64, -1])], ["endrecord"], ["startdir", 0]]
        if yn():
            a.append(["close"])
    else:
        a = [["main"]]
    c["args"] = a
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, .03, .1]), None, []
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def ok_zip(d):
    try:
        R.ZipFile(io.BytesIO(d))
        return True
    except Exception:
        return False


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
