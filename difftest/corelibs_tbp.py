"""Python/traceback.c, printing: lean/PyLean/CoreLibs/Tbp against PyTraceBack_Print() and _Py_DisplaySourceLine(), called through corelibs_tbp_shim.c.

A case has a folder with source files (with and without a coding line, a BOM, bytes that cannot be decoded, blanks of three kinds, no line end at the end), code objects with a file and a name each, two of which can have equal names of files, which are two objects only when they are of a subclass of str, a chain of tracebacks, sys.path, sys.tracebacklimit and a file for the output.
The module io is the real one, or one of the test with files that write each call down and that raise, or answer something else, at a call that the case chooses; it can be missing, or have no open().
The test shows the answer, the exception that is set with class, arguments and whether it has a context, what *truncation and *line hold, and each call with its arguments."""

import importlib.util
import io
import os
import random
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common
import corelibs_exs as X

HERE = Path(__file__).resolve().parent
TMP = tempfile.TemporaryDirectory()
so = TMP.name + "/corelibs_tbp_shim.so"
subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(HERE / "corelibs_tbp_shim.c"), "-o", so], check=True)
spec = importlib.util.spec_from_file_location("corelibs_tbp_shim", so)
shim = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shim)

K = type("K", (KeyboardInterrupt,), {})
CLASSES = X.BUILTIN + [types.FrameType, KeyboardInterrupt, AttributeError, EOFError, FileNotFoundError, SyntaxError, ModuleNotFoundError, UnicodeEncodeError, OverflowError, K]
NOFD = 900000


class N(str):
    """A code object interns a str, so that equal names of files are one object, but not an instance of a subclass."""


NAMES = ["a.py", "b.py", "d/a.py", "d/c.py", "e/c.py", "e/b.py"]
COUNT = {}


def make_files(rng, folder):
    """The files of a folder as the model has them, and on the disk"""
    files = []
    for name in NAMES:
        if rng.random() < 0.1:
            continue
        cookie = rng.choice([None, None, None, "utf-8", "latin-1", "zz", "bom"])
        lines = []
        for _ in range(rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 9, 9])):
            lines.append("".join(rng.choice(["", " ", "    ", "\t", "\f", "  \t "])) + "".join(rng.choice("abc =\t \f\xe9(") for _ in range(rng.randrange(0, 7))) + "\n")
        enc = {"latin-1": "iso-8859-1", "utf-8": "utf-8", "bom": "utf-8"}.get(cookie)
        if cookie == "bom":
            lines.insert(0, "\ufeffx = 1\n")
        elif cookie:
            lines.insert(rng.randrange(2) if lines and lines[0].isspace() else 0, "# coding: %s\n" % cookie)
        if lines and rng.random() < 0.3:
            lines[-1] = lines[-1][:-1]
            if not lines[-1]:
                lines.pop()
        data = "".join(lines).encode("latin-1" if cookie == "latin-1" else "utf-8")
        odd = cookie != "latin-1" and len(lines) > 3 and rng.random() < 0.2
        if odd:
            data += b"\n\xff\n"
        path = folder / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
        files.append({"name": list(map(ord, name)), "enc": enc and list(map(ord, enc)), "lines": [list(map(ord, l)) for l in lines], "odd": odd})
    return files


SETS = []
for k in range(60):
    folder = Path(TMP.name, "s%d" % k)
    folder.mkdir()
    SETS.append(make_files(random.Random(k), folder))

TEXT = "import sys\n\ndef f(a=1):\n b = [a,\n  a + 1]\n for c in b:\n  a += c\n return sys._getframe()\n"
SPACE = {}
exec(compile(TEXT, "t", "exec"), SPACE)
CODE = SPACE["f"].__code__


class S:
    pass


def text(x):
    return "[%s]" % ", ".join(str(ord(c)) for c in x)


def value(j):
    if isinstance(j, list):
        return {"b": lambda x: bytes(x), "s": lambda x: "".join(map(chr, x)), "o": lambda x: S.out, "n": lambda x: S.strs[x]}[j[0]](j[1])
    return j


def call(what, k):
    n = len(S.log)
    S.log.append(what)
    if n in S.case["empties"] and type(getattr(sys, "path", None)) is list:
        del sys.path[:]
    for i, kind, v in S.case["acts"]:
        if i == n:
            if kind == "exc":
                raise CLASSES[v](what.split("[")[0] if what[0] != "w" or what.startswith("wrap") else "write")
            if kind == "set":
                raise S.excs[v]
            return value(v)
    return k()


class Out:
    __module__ = "m"

    def write(self, x):
        return call("w" + text(x), lambda: None)


class File:
    __module__ = "m"

    def __init__(self, name):
        self.f = REAL.open(name, "rb")
        OPEN.append(self.f)

    def fileno(self):
        return call("fileno", self.f.fileno)

    def close(self):
        return call("close", self.f.close)


class Text:
    __module__ = "m"

    def __init__(self, b, enc):
        self.f = REAL.TextIOWrapper(b.f, enc)
        OPEN.append(self.f)

    def readline(self):
        return call("readline", self.f.readline)

    def close(self):
        return call("close", self.f.close)


REAL = io
OPEN = []
BARE = types.ModuleType("io")
STUB = types.ModuleType("io")


def open_(name, mode, *rest, **more):
    if type(name) is int:
        # The tokenizer, which looks for the encoding, opens the descriptor again for itself.
        return REAL.open(name, mode, *rest, **more)
    assert mode == "rb"
    return call("open" + text(name), lambda: File(name))


STUB.open = open_
STUB.TextIOWrapper = lambda b, enc: call("wrap" + text(enc), lambda: Text(b, enc))


def make_frame(c, k):
    code = CODE.replace(co_filename=S.strs[c[0]], co_name="".join(map(chr, c[1])), co_firstlineno=c[2])
    return types.FunctionType(code, SPACE)(1)


def run_python(case):
    S.case, S.log, S.out = case, [], Out()
    S.strs = [(N if k in case["own"] else str)("".join(map(chr, x))) for k, x in enumerate(case["strs"])]
    S.excs = [CLASSES[c]() for c in case["excs"]]
    frames = [make_frame(c, k) for k, c in enumerate(case["codes"])]
    tbs = []
    for n, f, i, l in case["tbs"]:
        tbs.append(types.TracebackType(None if n < 0 else tbs[n], frames[f], i, l))
    old = sys.path
    op = case["op"]
    os.chdir("%s/s%d" % (TMP.name, case["set"]))
    try:
        if case["path"] == "missing":
            del sys.path
        else:
            sys.path = None if case["path"] is None else [value(x) for x in case["path"]]
        if case["limit"] != "missing":
            sys.tracebacklimit = value(case["limit"])
        sys.modules["io"] = [None, BARE, STUB, REAL][case["io"]]
        if op[0] == "print":
            v = op[1]
            r, e = shim.print(None if v == "NULL" else tbs[v[1]] if isinstance(v, list) and v[0] == "tb" else value(v), v == "NULL", value(op[2]))
            a = str(r)
        else:
            r, t, l, e = shim.display(value(op[1]), None if op[2] == "NULL" else value(op[2]), op[2] == "NULL", *op[3:])
            a = "%d %s %s" % (r, "none" if t is None else "(some %d)" % t, "none" if l is None else "(some %s)" % X.enc(l))
    finally:
        sys.modules["io"] = REAL
        sys.path = old
        if case["limit"] != "missing":
            del sys.tracebacklimit
        for f in OPEN:
            try:
                f.close()
            except ValueError:
                pass
        OPEN.clear()
    n = COUNT.setdefault(op[0], [0, 0, 0])
    n[0] += 1
    n[1] += r == 0 and e is None
    n[2] += any(x.startswith("w[32, 32, 91") or x == "w[10]" for x in S.log)
    c = "NULL" if e is None else "%s[%s] %s" % (type(e).__name__, ", ".join(map(X.enc, e.args)), str(e.__context__ is not None).lower())
    return {"ok": [a, c, S.log]}


def gen_case(rng):
    k = rng.randrange(len(SETS))
    chars = lambda x: list(map(ord, x))
    word = lambda: rng.choice([*NAMES * 7, "zz/c.py", "q/a.py", "c.py", "c.py", "none.py", "<string>", "<a.py", "a>", "<", "", "a.py\0b", "z/b.py\0/q", "\udcff/c.py", "\udcff.py", "\ud800.py", "zz/", "/zz/c.py"])
    strs = [chars(word()) for _ in range(rng.choice([1, 2, 3]))]
    if rng.random() < 0.3:
        strs.append(list(strs[0]))
    own = [k for k in range(len(strs)) if rng.random() < 0.3]
    one = [k if k in own else next(i for i in range(k + 1) if i not in own and strs[i] == strs[k]) for k in range(len(strs))]
    codes = []
    for _ in range(rng.choice([1, 1, 2, 3])):
        codes.append([one[rng.randrange(len(strs))], chars(rng.choice(["f", "g", "<module>", "\xe9"])), rng.choice([1, 1, 2, 5])])
    nt = rng.choice([1, 2, 3, 4, 5, 6, 8, 12])
    tbs = []
    size = len(CODE.co_code) // 2
    same = None
    for n in range(nt):
        if same is None or rng.random() < 0.3:
            same = [rng.randrange(len(codes)), rng.randrange(size) * 2, rng.choice([-1, -1, 1, 1, 2, 3, 0, -2, 40])]
        tbs.append([n - 1, *same])
    real = rng.random() < 0.4
    items = ["", "d", "d/", "e", "e/", "zz", "\udcff", "\ud800", "d\0", ".", None, 5]
    path = [None if x is None else x if x == 5 else ["s", chars(x)] for x in (rng.choice(items) for _ in range(rng.randrange(0, 5)))]
    if rng.random() < 0.05:
        path.insert(0, ["s", [120] * rng.choice([4088, 4089, 4090, 4091, 4092])])
    path = rng.choice([path] * 12 + ["missing", None])
    excs = [rng.choice([5, 22, 30]) for _ in range(2)]
    acts, empties = [], []
    if rng.random() < 0.4:
        for n in sorted(rng.sample(range(16 if rng.random() < 0.7 else 40), rng.choice([1, 1, 2]))):
            kind = rng.choice(["exc", "exc", "set", "val"])
            acts.append([n, kind, rng.choice([5, 8, 22, 30, 6]) if kind == "exc" else rng.randrange(2) if kind == "set" else rng.choice([None, -1, NOFD, 2**40, ["s", []], ["s", [32, 9, 97, 10]], ["s", [120]], ["b", []], ["b", [97, 98, 99, 10]]])])
    if rng.random() < 0.05:
        empties = [rng.randrange(6)]
    out = ["o", 90] if rng.random() < 0.95 else rng.choice([None, 3, ["s", [97]]])
    limit = rng.choice(["missing"] * 20 + [nt, nt - 1, 1, 2, 3, 5, 0, -1, 2**63 - 1, 2**63, 2**80, -2**63, -2**63 - 1, None, ["s", [49]]])
    if rng.random() < 0.6:
        op = ["print", ["tb", nt - 1] if rng.random() < 0.95 else rng.choice(["NULL", None, 3, ["s", [97]]]), out]
    else:
        op = ["display", out, "NULL" if rng.random() < 0.03 else ["n", rng.randrange(len(strs))], rng.choice([1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 6, 9, 0, -1]), rng.choice([0, 2, 4, 9, 10, 11, 20, 25, -1]), rng.choice([None, 4, 77]), rng.random() < 0.8]
    info = []
    for c in codes:
        x = CODE.replace(co_firstlineno=c[2])
        info.append({"first": c[2], "lines": [list(l) for l in x.co_lines()], "instr": 0})
    return {"mod": "corelibs", "fn": "tbp.run", "set": k, "files": SETS[k], "strs": strs, "own": own, "codes": codes, "frames": info, "tbs": tbs, "path": path, "limit": limit, "io": 3 if real else rng.choice([2] * 20 + [0, 1]), "excs": excs, "acts": acts, "empties": empties, "op": op}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        os.chdir("/")
        TMP.cleanup()
        print({k: "%d/%d, a line shown %d" % (b, a, c) for k, (a, b, c) in sorted(COUNT.items())})
