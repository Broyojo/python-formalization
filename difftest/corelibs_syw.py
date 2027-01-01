"""Text for sys.stdout and sys.stderr from C code, Python/sysmodule.c: lean/PyLean/CoreLibs/Syw against the C functions.

The files are objects of the test that note each call of write() and raise now and then; stdout and stderr of C are streams in memory while the function runs."""

import sys

import common
from corelibs_cln import build

shim = build("corelibs_sya_shim")
NULL = shim.NULL
FNS = ["unicode", "bytes", "writeout", "writeerr", "formatout", "formaterr"]
COUNT = {}
RESULT = {}
LOG = []


def tell(e):
    return [type(e).__name__, str(e)]


def error(rng):
    return rng.choice([ValueError("closed"), OSError("o"), UnicodeEncodeError("ascii", "é", 0, 1, "r"), KeyboardInterrupt(), AttributeError("write"), SystemExit(3), RuntimeError("")])


class File:
    def __init__(self, name, writes):
        self.name, self.todo = name, list(writes)

    def write(self, s):
        LOG.append("%s %s" % (self.name, s))
        e = self.todo.pop(0) if self.todo else None
        if e is not None:
            raise e


class Shown:
    def __init__(self, r):
        self.r = r

    def __str__(self):
        if isinstance(self.r, BaseException):
            raise self.r
        return self.r

    __repr__ = __str__


class Sub(str):
    pass


def word(rng):
    n = rng.choice([0, 1, 5, 5, 5, 20, 21, 998, 999, 1000, 1000, 1001, 1001, 1002, 2000, 5000, rng.randrange(1500)])
    t = rng.choice(["a", "line ", "ab\n", "é", "日本", "x\U0001f40d", "%s%n"])
    s = (rng.choice(["", "", "b", "bc"]) + t * (n // len(t.encode()) + 1)).encode()[:n]
    return s


def gen_case(rng):
    i = rng.randrange(6)
    fn = FNS[i]
    c = {"mod": "corelibs", "fn": "syw." + fn, "formaterr": None, "utf8err": None, "text": ""}
    some = 0 if rng.random() < 0.55 else 0.4
    b = word(rng)
    if rng.random() < some / 4:
        b += rng.choice([b"\xff", b"\xc3", b"\xed\xa0\x80"])
    n = rng.choice([0, 7, -3, 2 ** 31 - 1, -2 ** 31])
    form = rng.choice([0, 0, 1, 2, 3]) if i > 3 else rng.choice([0, 0, 0, 1, 2])
    c["all"] = list(b if i < 2 or form == 0 else b"%d of %.20s" % (n, b) if form == 1 else b"plain")
    o = b.decode("utf-8", "replace")
    if rng.random() < some / 4:
        o += "\0" + "behind"
    # A lone surrogate cannot be told to the model as a text: the message is told without it, and only files that do not show it get it.
    lone = i > 3 and form < 3 and rng.random() < some / 4
    writes = [error(rng) if rng.random() < some else None for _ in range(2)]
    if i > 3:
        if lone:
            try:
                "\ud800".encode()
            except UnicodeEncodeError as e:
                c["utf8err"] = tell(e)
        c["text"] = o if form in (0, 2) else "%s: %d" % (o, n) if form == 1 else "plain"
        if form in (1, 2) or rng.random() < 0.1 and form == 0:
            r = o
            if form and rng.random() < some / 2:
                r = error(rng)
                c["formaterr"] = tell(r)
            o = Shown(r) if form else Sub(o)
        if lone:
            if isinstance(o, Shown):
                if isinstance(o.r, str):
                    o.r += "\ud800"
            else:
                o += "\ud800"
    elif i == 0:
        c["text"] = o
        if rng.random() < 0.1:
            o = Sub(o)
    c["writes"] = [e and tell(e) for e in writes]
    where = rng.choice(["ok"] * 12 + ["none", "lost"]) if some else "ok"
    c["none"] = where == "none"
    c["lost"] = c["null"] = where == "lost"
    pending = error(rng) if i > 1 and rng.random() < 0.3 else None
    c["pending"] = pending and tell(pending)
    LOG.clear()
    old = sys.stdout, sys.stderr
    try:
        sys.stdout, sys.stderr = (None, None) if where == "none" else (File("stdout", writes), File("stderr", writes))
        if where == "lost":
            del sys.stdout, sys.stderr
        file = NULL if where == "lost" else None if where == "none" else File("file", writes)
        r, e, p, q = shim.write(i, file, form, b, o, n, pending)
    finally:
        sys.stdout, sys.stderr = old
    if e is not None and e is pending:
        t = "%s: %s" % tuple(tell(e))
    else:
        t = "-" if e is None else "UnicodeDecodeError" if type(e) is UnicodeDecodeError else "%s: %s" % tuple(tell(e))
        if pending is not None:
            t += " (another)"
    res = [str(r), t, str(list(p)), str(list(q))] + [s.replace("\ud800", "") for s in LOG]
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += not p and not q and r != -1 and c["formaterr"] is None
    RESULT[id(c)] = {"ok": res}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
