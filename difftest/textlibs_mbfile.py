"""Differential test: _ProxyFile, _PartialFile and the functions for files of Lib/mailbox.py, against lean/PyLean/TextLibs/Mb/File.lean.

The module runs as it is. The file under a proxy has a content and a place, and each of its methods is a step, which now and then gives something else or raises; it may have no read1, close or closed. For the functions every call of os, fcntl, open, time and socket is a step.
After each call come its outcome and all attributes of the proxy, and at the end the list of the steps with their arguments. Nothing is written to a disk.

Usage: python3 difftest/textlibs_mbfile.py --cases 20000 --seed 1
"""

import builtins
import errno
import io
import mailbox as M
import random
from types import SimpleNamespace as NS

import common
import textlibs_zipfile as G
from textlibs_zipfile import S, T, U, step

ANY = ("OSError", "ValueError", "KeyboardInterrupt")
OSE = ("OSError", "FileExistsError", "PermissionError", "AttributeError", "KeyboardInterrupt", "FileNotFoundError")
oi = lambda n: [0] if n is None else [1, n]
NOW = NS(data=b"")


class File:
    def __init__(self, k):
        self.k, self.f, self.answer = k, io.BytesIO(NOW.data), None

    def __getattr__(self, n):
        if n in ("read", "read1", "readline"):
            step("look", [chr(self.k), n], raises=("AttributeError",))
            return lambda size: bytes(step(n, [chr(self.k)], [size], make=lambda: list(getattr(self.f, n)(size)), raises=ANY))
        if n in ("readable", "writable", "seekable", "flush"):
            return lambda: step("ask", [chr(self.k), n], make=lambda: S.rng.choice([True, False, None, 7]), raises=ANY)
        if n in ("close", "closed"):  # hasattr asks first
            if self.answer != n:
                if not step("has", [chr(self.k), n], make=lambda: S.rng.random() < .85, raises=ANY):
                    raise AttributeError(n)
                self.answer = n
                return None
            self.answer = None
            if n == "close":
                return lambda: step("close", [chr(self.k)], raises=ANY)
            return step("ask", [chr(self.k), n], make=lambda: S.rng.choice([True, False, 7]), raises=ANY)
        raise AssertionError(n)

    def seek(self, *a):
        off, w = a[0], a[1] if len(a) > 1 else None

        def go():
            if off is not None and w in (None, 0, 1, 2) and (w or off >= 0):
                self.f.seek(off, w or 0)
        step("seek", [chr(self.k)], [*oi(off), *oi(w)], make=go, raises=ANY)

    def tell(self):
        return step("tell", [chr(self.k)], make=lambda: self.f.tell() if S.rng.random() < .97 else S.rng.randrange(40), raises=ANY)


def outcome(f):
    try:
        return {"ok": f()}
    except BaseException as e:
        if type(e) is SystemExit:
            raise
        return [type(e).__name__, str(e)]


def state(p):
    d = p.__dict__
    return [T(type(p).__name__), isinstance(p, M._PartialFile), d["_file"].k if "_file" in d else None, d["_pos"], d.get("_start"), d.get("_stop")]


class Mine(M._PartialFile):
    pass


def op(p, o):
    n, a = o[0], o[1:]
    if n in ("read", "read1", "readline"):
        return T(getattr(p, n)(*a))
    if n == "next":
        x = next(iter(p), None)
        return None if x is None else T(x)
    if n == "readlines":
        return [T(x) for x in p.readlines(*a)]
    if n == "enter":
        return p.__enter__() is p
    if n == "exit":
        return p.__exit__(None, None, None)
    if n == "closed":
        return p.closed
    return getattr(p, n)(*a)


class Lock:
    def __init__(self, k):
        self.k, self.name = k, "/m/box" if k == 1 else "tmp" + chr(48 + k)
    flush = lambda s: step("flush", [chr(s.k)], raises=ANY)
    close = lambda s: err(lambda: step("close", [chr(s.k)], raises=OSE))
    fileno = lambda s: step("fileno", [chr(s.k)], make=lambda: 9, raises=ANY)


ERR = ["EAGAIN", "EACCES", "EROFS", "ENOENT"]


def err(f):
    """The errno of an exception is in its text."""
    try:
        return f()
    except OSError as e:
        e.errno = getattr(errno, e.args[0][1:].split("]")[0])
        raise


def call(c):
    S.log = []
    fn = c["fn"]
    if fn == "mb.px":
        NOW.data = bytes(c["data"])
        part, cls, k, a, b = c["new"]
        cls = {"_ProxyFile": M._ProxyFile, "_PartialFile": M._PartialFile, "Mine": Mine}[U(cls)]

        def go():
            p = cls(File(k), a, b) if part else cls(File(k), a)
            r = [state(p)]
            for o in c["ops"]:
                if "_file" in p.__dict__:
                    p._file.answer = None
                r.append([outcome(lambda: op(p, o)), state(p)])
            return r
        return [outcome(go), S.log]
    fcntl, fsync = c["plat"]
    s1 = lambda n, make=lambda: None: lambda *a: err(lambda: step(n, a, make=make, raises=OSE))
    os_ = NS(link=s1("link"), rename=s1("rename"), unlink=s1("unlink"), remove=s1("remove"), getpid=lambda: err(lambda: step("pid", make=lambda: 77, raises=ANY)), path=NS(exists=s1("exists", lambda: S.rng.random() < .7)))
    if fsync:
        os_.fsync = lambda n: step("fsync", ints=[n], raises=ANY)
    old = {n: M.__dict__.get(n) for n in ("os", "fcntl", "time", "socket", "open")}
    M.os = os_
    M.fcntl = NS(LOCK_EX=2, LOCK_NB=4, LOCK_UN=8, lockf=lambda f, n: err(lambda: step("lockf", [chr(f.k)], [{6: 1, 8: 0}[n]], raises=OSE))) if fcntl else None
    M.time = NS(time=lambda: err(lambda: step("time", make=lambda: S.rng.choice([5, 1700000000]), raises=ANY)) + .75)
    M.socket = NS(gethostname=lambda: U(err(lambda: step("host", make=lambda: T("h.x"), raises=ANY))))
    M.open = lambda p, m: err(lambda: Lock(step("open", [p, m], make=lambda: 2, raises=OSE)))
    try:
        f = Lock(1)
        return [outcome({"mb.lock": lambda: M._lock_file(f, c["dot"]), "mb.unlock": lambda: M._unlock_file(f), "mb.temporary": lambda: M._create_temporary(U(c["path"])).k,
                         "mb.carefully": lambda: M._create_carefully(U(c["path"])).k, "mb.flush": lambda: M._sync_flush(f), "mb.sclose": lambda: M._sync_close(f)}[fn]), S.log]
    finally:
        for n, v in old.items():
            if v is None:
                del M.__dict__[n]
            else:
                M.__dict__[n] = v


def gen_case(r):
    c = {"mod": "textlibs", "fn": "mb.px" if r.random() < .6 else r.choice(["mb.lock"] * 5 + ["mb.unlock", "mb.temporary", "mb.carefully", "mb.flush", "mb.sclose"])}
    if c["fn"] == "mb.px":
        c["data"] = [r.choice([10, 10, 97, 98, 99, 13]) for _ in range(r.choice([0, 1, 5, 12, 30]))]
        n = len(c["data"])
        at = lambda: r.choice([None, 0, 0, n, r.randrange(n + 3), r.randrange(n + 3)]) if r.random() < .5 else r.randrange(n + 1)
        part = r.random() < .65
        a, b = at(), at()
        if part and a is not None and b is not None and r.random() < .85:
            a, b = min(a, b), max(a, b)
        c["new"] = [part, T(r.choice(["_PartialFile", "_PartialFile", "Mine"]) if part else "_ProxyFile"), r.choice([3, 4]), a, b]
        size = lambda: r.choice([None, -1, 0, 1, 2, 5, 50, -7])
        c["ops"] = [r.choice([lambda: ["read", size()], lambda: ["read1", size()], lambda: ["readline", size()], lambda: ["next"], lambda: ["readlines", r.choice([None, None, 0, 1, 3, 7, -1])], lambda: ["tell"], lambda: ["tell"],
                              lambda: ["seek", r.choice([0, 1, 3, -1, -3, 40]), r.choice([0, 0, 1, 1, 2, 2, 3])], lambda: ["seek", 0, 0], lambda: [r.choice(["close", "exit"])] if r.random() < .4 else ["enter"], lambda: ["closed"],
                              lambda: [r.choice(["readable", "writable", "seekable", "flush"])]])() for _ in range(r.randrange(1, 9))]
    else:
        c.update(plat=[r.random() < .8, r.random() < .8], dot=r.random() < .85, path=T(r.choice(["/m/box", "", "é"])))
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .05, .2, .5]), None, []
    G.nxt = new
    try:
        call(c)
    except SystemExit:
        return None
    finally:
        G.nxt = REAL
    c["tape"] = S.out
    return c


REAL = G.nxt


def new(name, args=(), ints=(), make=lambda: {}, raises=("ValueError",)):
    """A new step; the text of an exception has its errno, which the model reads there."""
    if len(S.log) > 400:
        raise SystemExit("too many steps")
    S.log.append([name, [T(a) for a in args], list(ints)])
    o = make() if S.rng.random() >= S.p else {"raise": [S.rng.choice(raises), "[" + S.rng.choice(ERR) + "]"]}
    S.out.append(o)
    if "raise" in o:
        raise getattr(builtins, o["raise"][0])(o["raise"][1])
    return o


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
