"""Differential test: `Maildir` of Lib/mailbox.py against lean/PyLean/TextLibs/Mb/Maildir.lean.

The class runs as it is on files in memory. Every call of os, os.path (but join, split, basename and dirname, which are the real ones), open, a file, time, socket, a factory and a method of the message that get_message makes is a step, which now and then raises. When a case is made the steps answer from the files and are written down; then the same answers are played to the class and to the model.
A mailbox is made and up to nine of its methods are called. After each come its outcome and all attributes, and at the end the list of the steps with their arguments. `self[key]` in next is a step. Nothing is written to a disk.

Usage: python3 difftest/textlibs_mbmd.py --cases 20000 --seed 1
"""

import mailbox as M
import posixpath
import random
import struct
from types import SimpleNamespace as NS

import common
import textlibs_mbsf as Z
import textlibs_mbbox as X
from textlibs_mbsf import ANY, FS, IO, Natural, OSE, S, T, U, enoent, err, outcome, step
import textlibs_mbfile as F

bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
flt = lambda n: struct.unpack("<d", struct.pack("<Q", n))[0]
ft = lambda x: T(str(bits(float(x))))
D = NS(dirs=set(), time={}, now=0.0)
REAL_INIT = M.Message.__init__


class Fac:
    def __init__(self, n):
        self.n = n

    def __bool__(self):
        return step("truth", ints=[self.n], make=lambda: S.rng.random() < .8, raises=ANY)

    def __call__(self, f):
        return built([self.n], f)


def built(a, f):
    m = Msg.__new__(Msg)
    m.n = step("build", [chr(f.k)], a, make=lambda: S.rng.randrange(9), raises=ANY)
    return m


class Msg(M.MaildirMessage):
    def __init__(self, f):
        self.n = built([], f).n
    get_subdir = lambda s: s.x[0]
    get_info = lambda s: s.x[1]
    get_date = lambda s: s.x[2]
    set_subdir = lambda s, t: step("setsub", [t], [s.n], raises=ANY)
    set_info = lambda s, t: step("setinf", [t], [s.n], raises=ANY)
    set_date = lambda s, t: step("setdat", ["".join(map(chr, ft(t)))], [s.n], raises=ANY)


class File(Z.File):
    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()

    def read(self, n=-1):
        return super().read(n)


class Box(M.Maildir):
    __getitem__ = lambda s, k: step("item", [k], make=lambda: S.rng.randrange(9), raises=ANY + ("KeyError",) * 6)


def tick():
    D.now += S.rng.choice([0, 0, .25, 1, 2, 2.1, 2.2, 5, 1e5, 1.3e5, 1e-6])
    return bits(D.now)


def times(p):
    enoent2(p)
    return bits(D.time.setdefault(p, S.rng.choice([0.0, 1.5, D.now, D.now - 129600, D.now - 129600.5, D.now - 2e5, D.now + 5])))


def enoent2(p):
    if p not in FS.files and p not in D.dirs:
        raise Natural("FileNotFoundError", "[ENOENT]")


def listdir(p):
    if p not in D.dirs:
        raise Natural("FileNotFoundError", "[ENOENT]")
    l = [T(q[len(p) + 1:]) for q in [*FS.files, *sorted(D.dirs)] if q.startswith(p + "/") and "/" not in q[len(p) + 1:]]
    return l


def mkdir(p):
    if p in D.dirs or p in FS.files:
        raise Natural("FileExistsError", "[EEXIST]")
    D.dirs.add(p)


def rmdir(p):
    enoent2(p)
    if listdir(p):
        raise Natural("OSError", "[ENOTEMPTY]")
    D.dirs.discard(p)


def rename(a, b):
    enoent(a)
    if posixpath.dirname(b) not in D.dirs:
        raise Natural("FileNotFoundError", "[ENOENT]")
    FS.files[b] = FS.files.pop(a)


def link(a, b):
    enoent(a)
    if posixpath.dirname(b) not in D.dirs:
        raise Natural("FileNotFoundError", "[ENOENT]")
    if b in FS.files:
        raise Natural("FileExistsError", "[EEXIST]")
    if S.rng.random() < .2:
        raise Natural(*S.rng.choice([("PermissionError", "[EACCES]"), ("AttributeError", "link")]))
    FS.files[b] = FS.files[a]


def tree(p):
    names = [U(x) for x in listdir(p)]
    ds, fs = [x for x in names if p + "/" + x in D.dirs], [x for x in names if p + "/" + x in FS.files]
    return [y for d in ds for y in tree(p + "/" + d)] + [[T(p), [T(x) for x in ds], [T(x) for x in fs]]]


class Walk:
    def __init__(self, p):
        self.l = None

        def go():
            self.l = tree(p) if p in D.dirs else []
            return 1
        self.n = err(lambda: step("walk", [p], make=go, raises=OSE))

    def __iter__(self):
        return self

    def __next__(self):
        x = err(lambda: step("walknext", ints=[self.n], make=lambda: self.l.pop(0) if self.l else None, raises=OSE))
        if x is None:
            raise StopIteration
        return U(x[0]), [U(y) for y in x[1]], [U(y) for y in x[2]]


def open_(p, m):
    f = Z.open_(p, m)
    f.__class__ = File
    return f


def isdir(p):
    return p in D.dirs


def state(b):
    d = dict(b.__dict__)
    d.pop("_onetime_keys", None)
    c = d.pop("colon", ":")
    assert set(d) == {"_path", "_factory", "_paths", "_toc", "_toc_mtimes", "_last_read", "_skewfactor"} and list(b._toc_mtimes) == ["cur", "new"] and list(b._paths) == ["tmp", "new", "cur"], d
    return [T(b._path), None if b._factory is None else b._factory.n, [T(x) for x in b._paths.values()], [[T(k), T(v)] for k, v in b._toc.items()], [ft(x) for x in (*b._toc_mtimes.values(), b._last_read, b._skewfactor)], ord(c), M.Maildir._count]


def msg(j):
    if j[1] is None:
        return X.msg(j[0]) if j[0][0] != "email" else Z.msg(j[0])
    m = Msg.__new__(Msg)
    m.n, m.x = j[0][1], (U(j[1][0]), U(j[1][1]), flt(j[1][2]))
    return m


LAST = NS(key="a")


def key(o, i):
    if o[i] == "last":
        o[i] = T(LAST.key)
    return U(o[i])


TYPES = {str(type(x)): x for x in (5, None, b"S")}
arg = lambda j: U(j[1]) if j[0] else TYPES[U(j[1])]


def op(b, o):
    n = o[0]
    if n == "add":
        LAST.key = b.add(msg(o[1]))
        return T(LAST.key)
    if n == "set":
        b[key(o, 1)] = msg(o[2])
        return None
    if n in ("remove", "discard"):
        return getattr(b, n)(key(o, 1))
    if n in ("setinfo", "setflags", "addflag", "rmflag"):
        return {"setinfo": b.set_info, "setflags": b.set_flags, "addflag": b.add_flag, "rmflag": b.remove_flag}[n](key(o, 1), arg(o[2]))
    if n in ("info", "flags", "bytes"):
        r = getattr(b, "get_" + n)(key(o, 1))
        return list(r) if type(r) is bytes else T(r)
    if n == "message":
        return b.get_message(key(o, 1)).n
    if n == "file":
        return F.state(b.get_file(key(o, 1)))
    if n == "keys":
        return [T(k) for k in b.iterkeys()]
    if n == "has":
        return key(o, 1) in b
    if n == "len":
        return len(b)
    if n == "folders":
        return [T(x) for x in b.list_folders()]
    if n in ("folder", "addfolder"):
        return state((b.get_folder if n == "folder" else b.add_folder)(U(o[1])))
    if n == "rmfolder":
        return b.remove_folder(U(o[1]))
    if n == "noop":
        r = [b.flush(), b.lock(), b.unlock(), b.close()]
        assert r == [None] * 4
        return None
    return {"clean": b.clean, "next": b.next}[n]()


def call(c):
    S.log = []
    FS.files, FS.n = {}, 0
    M.linesep = bytes(c["linesep"])
    P = U(c["new"][0])
    D.dirs, D.time, D.now = {U(x) for x in c["dirs"]}, {}, 1700000000.25
    for k, b in c["files"]:
        FS.files[U(k)] = bytearray(b)
    LAST.key = "a"
    fcntl, fsync = c["plat"]
    s1 = lambda n, make=lambda *a: None: lambda *a: err(lambda: step(n, a, make=lambda: make(*a), raises=OSE))
    sf = lambda n, make: lambda *a: flt(err(lambda: step(n, a, make=lambda: make(*a), raises=OSE)))

    def md(p, m):
        assert m == 0o700
        s1("mkdir", mkdir)(p)

    def osopen(p, fl, m):
        assert (fl, m) == (3, 0o666)
        return err(lambda: step("osopen", [p], make=lambda: (FS.files.setdefault(p, bytearray()), 9)[1], raises=OSE))

    def walk(p, topdown):
        assert topdown is False
        return Walk(p)
    M.os = NS(link=s1("link", link), rename=s1("rename", rename), remove=s1("remove", Z.remove), getpid=lambda: err(lambda: step("pid", make=lambda: 77, raises=ANY)), mkdir=md, rmdir=s1("rmdir", rmdir),
              listdir=lambda p: [U(x) for x in err(lambda: step("listdir", [p], make=lambda: listdir(p), raises=OSE))], stat=s1("look", enoent2), walk=walk, open=osopen, O_CREAT=1, O_WRONLY=2,
              close=lambda n: err(lambda: step("osclose", ints=[n], raises=OSE)), utime=lambda p, t: err(lambda: step("utime", [p, "".join(map(chr, ft(t[0]))), "".join(map(chr, ft(t[1])))], raises=OSE)),
              path=NS(exists=s1("exists", lambda p: p in FS.files or p in D.dirs), isdir=s1("isdir", isdir), getmtime=sf("mtime", times), getatime=sf("atime", times), join=posixpath.join, split=posixpath.split,
                      basename=posixpath.basename, dirname=posixpath.dirname, expanduser=lambda p: U(step("expanduser", [p], make=lambda: T(p), raises=ANY)), abspath=lambda p: U(step("abspath", [p], make=lambda: T(p), raises=ANY))))
    if fsync:
        M.os.fsync = lambda n: step("fsync", ints=[n], raises=ANY)
    keep = M.time, M.open, M.MaildirMessage, M.socket
    M.time, M.open, M.MaildirMessage = NS(time=lambda: flt(err(lambda: step("now", make=tick, raises=ANY)))), open_, Msg
    M.socket = NS(gethostname=lambda: U(err(lambda: step("host", make=lambda: T(S.rng.choice(["h.x", "a/b:c", ""])), raises=ANY))))
    M.Maildir._count = c["count"]

    def go():
        p, f, create = c["new"]
        b = Box(U(p), None if f is None else Fac(f), create)
        if c["colon"] != 58:
            b.colon = chr(c["colon"])
        r = [state(b)]
        for o in c["ops"]:
            r.append([outcome(lambda: op(b, o)), state(b)])
        return r
    try:
        return [outcome(go), S.log]
    finally:
        M.time, M.open, M.MaildirMessage, M.socket = keep


NAMES = ["a", "b:2,S", "a:2,", ".x", "c:1,x:y", "d", "e:", "b", "f!2,FS", "a:2,RS", ":2,S"]


def gen_case(r):
    P = "/m"
    dirs = {P, P + "/tmp", P + "/new", P + "/cur"} if r.random() < .93 else set()
    files = {}
    if dirs:
        for d in ("new", "cur", "cur", "tmp"):
            for _ in range(r.randrange(4)):
                files[f"{P}/{d}/{r.choice(NAMES)}"] = list(Z.text(r)) if r.random() < .5 else [97, 13, 10, 98, 10]
        if r.random() < .2:
            dirs.add(P + "/cur/" + r.choice(["sub", "sub:2,S"]))
        for f in ("f", "g"):
            if r.random() < .5:
                q = f"{P}/.{f}"
                dirs |= {q, q + "/tmp", q + "/new", q + "/cur"}
                for x in ("/maildirfolder", "/cur/.x", "/new/m", "/tmp/t"):
                    if r.random() < .25:
                        files[q + x] = []
                if r.random() < .15:
                    dirs.add(q + "/.h")
        if r.random() < .2:
            files[P + "/.file"] = []
    c = {"mod": "textlibs", "fn": "mb.md", "plat": [True, r.random() < .8], "linesep": r.choice([[10], [10], [13, 10]]), "new": [T(P), r.choice([None, None, None, 3]), r.random() < .8], "count": r.choice([1, 7]),
         "colon": r.choice([58, 58, 58, 33]), "dirs": [T(d) for d in sorted(dirs)], "files": [[T(k), v] for k, v in files.items()]}
    k = lambda: r.choice(["last", "last", T("a"), T("a"), T("b"), T("c"), T("d"), T("e"), T("f"), T(""), T("it's"), T("a:2,"), T("zz")])
    info = lambda: [True, T(r.choice(["2,S", "2,", "", "1,x", "a:b", "2,TS", "x/y", "2", "!"]))] if r.random() < .93 else [False, T(r.choice(list(TYPES)))]
    fl = lambda: [True, T(r.choice(["S", "", "FS", "SF", "SS", "RxT", "T", ":", "S:2,F", "é"]))] if r.random() < .93 else [False, T(r.choice(list(TYPES)))]
    m = lambda: [Z.message(r), None] if r.random() < .5 else [["email", r.randrange(1, 9), None, None, None], [T(r.choice(["new", "cur", "cur"])), T(r.choice(["", "2,S", "1,x", "2,FS:a"])), bits(r.choice([0.0, 1.5, 1.6e9]))]]
    fo = lambda: T(r.choice(["f", "f", "g", "g", "h", "", "a/b", "file"]))
    ops = [lambda: ["add", m()]] * 4 + [lambda: ["remove", k()], lambda: ["discard", k()]] + [lambda: ["set", k(), m()]] * 3 + [lambda: ["message", k()]] * 2 + [lambda: [r.choice(["bytes", "file", "info", "flags", "has"]), k()]] * 5 + \
        [lambda: ["setinfo", k(), info()]] * 2 + [lambda: [r.choice(["setflags", "addflag", "rmflag"]), k(), fl()]] * 4 + [lambda: ["keys"], lambda: ["len"], lambda: ["noop"], lambda: ["clean"], lambda: ["folders"], lambda: ["next"], lambda: ["next"], lambda: ["next"]] + \
        [lambda: [r.choice(["folder", "addfolder", "rmfolder", "rmfolder"]), fo()]] * 3
    c["ops"] = [r.choice(ops)() for _ in range(r.randrange(1, 9))]
    S.rng, S.p, S.odd, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .01, .03, .1]), r.choice([0, 0, 0, .02]), None, []
    X.F.G.nxt = Z.new
    try:
        call(c)
    except SystemExit:
        return None
    finally:
        X.F.G.nxt = F.REAL
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
