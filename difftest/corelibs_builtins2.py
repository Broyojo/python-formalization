"""Difftest of CoreLibs/Blt/Env: the functions of Python/bltinmodule.c that ask one object, the frame or a file.

The real builtin gets ordinary values and stand-ins. A method of a stand-in is written to a log and answers what is next on the tape of the case,
an exception too; result, log, the attributes of the ordinary object and the identity of the objects are compared. The call stands in an
expression with its own globals and locals, sys.stdout and sys.breakpointhook are those of the case, and an audit hook writes to the log.
"""

import math
import operator
import os
import pty
import struct
import sys
import tempfile
import termios

import common


class StrSub(str):
    pass


class Boom(Exception):
    pass


class SubAttr(AttributeError):
    pass


class C:
    """The case that runs"""
    hook = False


FNS = {"neg": operator.neg, "count": lambda *a, **k: len(a) + len(k)}
CLASSES = {c.__name__: c for c in (int, bool, str, float, object, bytes, type)}
RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}


def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def flt(b):
    return struct.unpack("<d", struct.pack("<Q", int(b)))[0]


def pop(name, args, dflt, names=()):
    C.log.append([name, [enc(a) for a in args], list(names)])
    t = C.tape.pop(0) if C.tape else dflt
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    return dec(t)


def exact(t, v, other):
    return v if type(v) is t else other


class Stand:
    __slots__ = ("n",)

    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __abs__(self):
        return pop("abs", [self], ["n"])

    def __repr__(self):
        return exact(str, pop("repr", [self], ["n"]), "R")

    def __str__(self):
        return exact(str, pop("str", [self], ["n"]), "S")

    def __index__(self):
        return exact(int, pop("index", [self], ["n"]), 7)

    def __format__(self, spec):
        return exact(str, pop("format", [self, spec], ["n"]), "F")

    def __divmod__(self, o):
        return pop("divmod", [self, o], ["n"])

    def __pow__(self, *a):
        return pop("pow", [self, *a], ["n"])

    def __hash__(self):
        return exact(int, pop("hash", [self], ["n"]), 7)

    def __len__(self):
        return exact(int, pop("len", [self], ["n"]), 7)

    def __bool__(self):
        v = pop("bool", [self], ["n"])
        return type(v) in (bool, int) and v != 0

    def __instancecheck__(self, x):
        return pop("instancecheck", [self, x], ["n"])

    def __subclasscheck__(self, x):
        return pop("subclasscheck", [self, x], ["n"])

    def __call__(self, *a, **k):
        return pop("call", [self, *a, *k.values()], ["n"], k)

    def __setattr__(self, name, v):
        return pop("setattr", [self, name, v], ["n"])

    def __delattr__(self, name):
        return pop("delattr", [self, name], ["n"])

    def __getattr__(self, name):
        return pop("getattr", [self, name], ["raise", "attr", 0])

    @property
    def __dict__(self):
        return pop("dict", [self], ["n"])

    def __round__(self, *a):
        return pop("round", [self, *a], ["n"])

    def __dir__(self):
        return [exact(str, pop("dir", [self], ["n"]), "q"), "m"]

    def write(self, s):
        return pop("write", [self, s], ["n"])

    def flush(self):
        return pop("flush", [self], ["n"])

    def fileno(self):
        return pop("fileno", [self], ["n"])

    def readline(self):
        return pop("readline", [self], ["n"])


class Obj:
    """The ordinary object of the case, with its attributes"""


def audit(event, args):
    if C.hook and event in ("builtins.id", "builtins.breakpoint", "builtins.input", "builtins.input/result"):
        pop("audit " + event, args, ["n"])


sys.addaudithook(audit)


def dec(j):
    t = j[0]
    if t == "n":
        return None
    if t == "b" or t == "s":
        return j[1]
    if t == "i":
        return int(j[1])
    if t == "f":
        return flt(j[1])
    if t == "S":
        return StrSub(j[1])
    if t == "y":
        return bytes(j[1])
    if t == "a":
        return bytearray(j[1])
    if t == "k":
        return CLASSES[j[1]]
    if t == "t":
        return tuple(dec(x) for x in j[1])
    if t == "fn":
        return FNS[j[1]]
    if t == "o":
        return C.obj
    if t == "x":
        if j[1] not in C.stands:
            C.stands[j[1]] = Stand(j[1])
        return C.stands[j[1]]
    if j[1] not in C.plain:
        C.plain[j[1]] = type(j[2], (), {"n": j[1], "__slots__": (), "__repr__": lambda self: "P"})()
    return C.plain[j[1]]


def address(x):
    """The address in the default repr"""
    return int(object.__repr__(x).rsplit(" ", 1)[1][:-1], 16)


def enc(v):
    t = type(v)
    if v is None:
        return ["n"]
    if t is bool:
        return ["b", v]
    if t is int:
        for n, x in C.stands.items():
            if v == address(x):
                return ["i", str(10**30 + n)]
        return ["i", str(v)]
    if t is float:
        return ["f", "nan" if math.isnan(v) else bits(v)]
    if t is str:
        return ["s", v]
    if t is StrSub:
        return ["S", str(v)]
    if t is bytes or t is bytearray:
        return ["y" if t is bytes else "a", list(v)]
    if v is C.obj:
        return ["o"]
    if v is C.obj.__dict__:
        return ["od"]
    if v is C.G:
        return ["G"]
    if v is C.L:
        return ["L"]
    if t is Stand:
        return ["x", v.n] if C.stands.get(v.n) is v else ["copy"]
    for k, f in FNS.items():
        if f is v:
            return ["fn", k]
    for k, f in CLASSES.items():
        if f is v:
            return ["k", k]
    if t in (tuple, list):
        return ["t" if t is tuple else "new", [enc(x) for x in v]]
    return ["p", v.n, t.__name__] if C.plain.get(v.n) is v else ["copy"]


def enc_exc(e):
    if type(e) in (Boom, SubAttr) or str(e).startswith("#"):
        if not any(e is r for r in C.raised):
            return ["another exception", str(e)]
    return ["raise", type(e).__name__, str(e)]


BUILTIN = {f.__name__: f for f in (abs, ascii, repr, bin, oct, hex, format, divmod, pow, hash, len, callable, isinstance, issubclass, setattr, delattr, getattr, hasattr, id, round,
                                   breakpoint, dir, vars, globals, locals, chr, ord, print, input)}


class Terminal:
    """A pseudo-terminal in the place of the C stdin and stdout, and a file for stderr, where the C library writes the prompt"""

    def __init__(self):
        self.master, self.slave = pty.openpty()
        mode = termios.tcgetattr(self.slave)
        mode[0] = 0
        mode[1] = 0
        mode[3] = termios.ICANON
        termios.tcsetattr(self.slave, termios.TCSANOW, mode)
        self.err = tempfile.TemporaryFile()

    def run(self, line, thunk):
        """The answer of thunk() and what is written to stderr; line is None at the end of the file, and else a line that may lack its newline"""
        old = [os.dup(n) for n in range(3)]
        sys.stderr.flush()
        self.err.seek(0)
        self.err.truncate()
        try:
            for n, fd in enumerate((self.slave, self.slave, self.err.fileno())):
                os.dup2(fd, n)
            line = bytes(line or [])
            os.write(self.master, line if line.endswith(b"\n") else line + b"\4\4\4" if line else b"\4")
            r = thunk()
        finally:
            termios.tcflush(self.slave, termios.TCIFLUSH)
            for n, fd in enumerate(old):
                os.dup2(fd, n)
                os.close(fd)
        self.err.seek(0)
        return r, self.err.read()


TERMINAL = Terminal()


def run_python(case):
    C.stands, C.plain, C.log, C.raised, C.obj = {}, {}, [], [], Obj()
    C.G = C.L = None
    for k, v in case["attrs"]:
        C.obj.__dict__[k] = dec(v)
    C.tape = list(case["tape"])
    args = [dec(j) for j in case["args"]]
    kw = {k: dec(v) for k, v in case["kw"]}
    glob = {"f_": BUILTIN[case["fn"][5:]], "a_": args, "k_": kw}
    C.G, C.L = glob, {k: 1 for k in case["names"]}
    if case["fn"] == "blt2.input":
        old, names = (sys.stdin, sys.stdout, sys.stderr), ("stdin", "stdout", "stderr")

        def go():
            for k, j in zip(names, case["sys"]):
                if j:
                    setattr(sys, k, dec(j))
                else:
                    delattr(sys, k)
            C.hook = True
            try:
                return enc(input(*args))
            except Exception as e:
                return enc_exc(e)
            finally:
                C.hook = False
                sys.stdin, sys.stdout, sys.stderr = old
        r, err = TERMINAL.run(case["line"], go)
        return {"ok": [r, C.log, list(err)]}
    old = sys.stdout, sys.breakpointhook
    stdout, hook = (dec(j) if j else None for j in case["sys"])
    try:
        sys.stdout, sys.breakpointhook = stdout, hook
        if not case["sys"][0]:
            del sys.stdout
        if not case["sys"][1]:
            del sys.breakpointhook
        C.hook = True
        try:
            r = eval("f_(*a_, **k_)", C.G, C.L)
        finally:
            C.hook = False
            sys.stdout, sys.breakpointhook = old
        r = enc(r)
    except Exception as e:
        r = enc_exc(e)
    return {"ok": [r, C.log, [[k, enc(v)] for k, v in C.obj.__dict__.items()]]}


# --- cases
INTS = [0, 1, -1, 2, 3, 7, 255, -256, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**61 - 1, 2**61, 2**63 - 1, -2**63, 2**63, -2**63 - 1, 2**64, 10**30, -10**30, 2**200 + 5]
FLTS = [0.0, -0.0, 0.5, 1.5, 2.5, -0.5, -1.5, 3.7, 1e16, 1e100, 1e308, 5e-324, math.inf, -math.inf, math.nan, 0.49999999999999994, 2.0**53 + 2]
STRS = ["", "a", "b", "ab", "hello", "Z", "é", "\U0001f600", "it's", 'say "x"', "it's \"x\"", "a\nb\t\\", "\x7f\x00", "€uro", "\ud800"[:0] + "ÿ"]
NAMES = ["Plain", "A", "L" * 130, "é" * 120, "x" + "é" * 101, "N" * 250]
ATTRS = ["foo", "bar", "é", "a b", "x1"]


def num(rng):
    return ["i", str(rng.randint(-9, 99) if rng.random() < 0.5 else rng.choice(INTS) if rng.random() < 0.7 else rng.randint(-2**70, 2**70))]


def string(rng):
    return ["s", rng.choice(STRS)]


def plain(rng):
    k = rng.randrange(len(NAMES))
    return ["p", k, NAMES[k]]


def stand(rng):
    return ["x", rng.randint(1, 4)]


def boolean(rng):
    return ["b", rng.random() < 0.5]


def none(rng):
    return ["n"]


def flo(rng):
    return ["f", bits(rng.choice(FLTS) if rng.random() < 0.7 else rng.uniform(-100, 100))]


def cls(rng):
    return ["k", rng.choice(sorted(CLASSES))]


def obj(rng):
    return ["o"]


def among(rng, *fs):
    return rng.choice(fs)(rng)


def anyval(rng):
    return among(rng, num, num, boolean, string, none, stand, plain, obj, cls)


def answers(rng, *fs):
    """What the methods of the stand-ins answer: most often of the kinds that fit"""
    out = []
    for _ in range(rng.choice([0, 1, 1, 2, 3, 5])):
        r = rng.random()
        out.append(rng.choice(fs)(rng) if r < 0.7 else anyval(rng) if r < 0.85 else ["raise", rng.choice(["attr", "subattr", "boom", "boom"]), rng.randint(1, 9)])
    return out


def name(rng):
    return ["s", rng.choice(ATTRS)] if rng.random() < 0.93 else among(rng, num, none, plain)


def member(rng):
    return ["t", [among(rng, cls, cls, stand) for _ in range(rng.randint(0, 3))]] if rng.random() < 0.3 else among(rng, cls, cls, cls, stand, num)


def file(rng):
    return stand(rng) if rng.random() < 0.9 else among(rng, num, plain, obj)


FN = {
    "abs": lambda r, c: ([among(r, num, num, boolean, flo, stand, stand, string, none, plain)], [], answers(r, num)),
    "ascii": lambda r, c: ([among(r, string, string, num, boolean, none, stand, plain)], [], answers(r, string)),
    "repr": lambda r, c: ([among(r, string, string, num, boolean, none, stand, plain)], [], answers(r, string)),
    "bin": lambda r, c: ([among(r, num, num, boolean, stand, stand, flo, string, plain)], [], answers(r, num)),
    "format": lambda r, c: ([among(r, num, string, boolean, none, stand, stand, plain)], [], answers(r, string)),
    "divmod": lambda r, c: ([among(r, num, num, num, boolean, stand, stand, string, plain), among(r, num, num, num, stand, boolean, none, plain)], [], answers(r, num)),
    "pow": lambda r, c: ([among(r, num, num, num, boolean, stand, stand, string, plain), among(r, *[lambda r: ["i", str(r.randint(0, 12))]] * 4, stand, boolean, none, plain)], [], answers(r, num)),
    "hash": lambda r, c: ([among(r, num, num, boolean, stand, stand, lambda r: ["a", []])], [], answers(r, num)),
    "len": lambda r, c: ([among(r, string, stand, stand, lambda r: [r.choice("ya"), [r.randrange(256) for _ in range(r.randint(0, 5))]], num, none, plain)], [], answers(r, num)),
    "callable": lambda r, c: ([anyval(r)], [], []),
    "isinstance": lambda r, c: ([among(r, num, num, boolean, string, flo, none, cls, stand, plain), member(r)], [], answers(r, boolean, stand)),
    "issubclass": lambda r, c: ([among(r, cls, cls, cls, cls, cls, num), member(r)], [], answers(r, boolean, stand)),
    "setattr": lambda r, c: ([among(r, obj, obj, stand, num, plain, none), name(r), anyval(r)], [], answers(r, num)),
    "delattr": lambda r, c: ([among(r, obj, obj, obj, stand, num, plain, none), name(r)], [], answers(r, num)),
    "getattr": lambda r, c: ([among(r, obj, obj, obj, stand, stand, num, plain, none), name(r), *([anyval(r)] if r.random() < 0.5 else [])] if r.random() < 0.94 else [anyval(r) for _ in range(r.choice([0, 1, 4, 5]))], [], answers(r, num)),
    "hasattr": lambda r, c: ([among(r, obj, obj, obj, stand, stand, num, plain, none), name(r)], [], answers(r, num)),
    "id": lambda r, c: ([stand(r)], [], answers(r, num)),
    "round": lambda r, c: ([among(r, num, flo, flo, stand, stand, plain, string)], [], answers(r, num)),
    "breakpoint": lambda r, c: ([anyval(r) for _ in range(r.randint(0, 3))], [[k, anyval(r)] for k in r.sample(["a", "b", "header"], r.choice([0, 0, 1, 2]))], answers(r, num)),
    "dir": lambda r, c: ([], [], []) if r.random() < 0.4 else ([stand(r)], [], answers(r, string)) if r.random() < 0.9 else ([anyval(r) for _ in range(r.choice([2, 3]))], [], []),
    "vars": lambda r, c: ([], [], []) if r.random() < 0.3 else ([among(r, obj, stand, stand, num, plain, none)], [], answers(r, num)) if r.random() < 0.9 else ([anyval(r) for _ in range(r.choice([2, 3]))], [], []),
    "globals": lambda r, c: ([], [], []),
    "locals": lambda r, c: ([], [], []),
    "chr": lambda r, c: ([["i", str(r.choice([0, 97, 233, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10fffe, 0x10ffff, 0x110000, 2**32 + 97, -2**32 + 97, r.randrange(0xd800), r.randrange(0xe000, 0x110000)]))] if r.random() < 0.6 else among(r, num, stand, stand, boolean, flo, string, plain)], [], [among(r, num, lambda r: ["i", str(r.randrange(0xd800))])] if r.random() < 0.7 else answers(r, num)),
    "ord": lambda r, c: ([["s", chr(r.choice([97, r.randrange(0xd800), r.randrange(0xe000, 0x110000)]))] if r.random() < 0.4 else ["S", r.choice(STRS)] if r.random() < 0.2 else among(r, string, lambda r: [r.choice("ya"), [r.randrange(256) for _ in range(r.choice([0, 1, 1, 1, 2, 3]))]], num, none, plain)], [], []),
}
FN["oct"] = FN["hex"] = FN["bin"]


def print_(r, c):
    kw = []
    for k in ("sep", "end"):
        if r.random() < 0.5:
            kw.append([k, among(r, none, string, string, string, lambda r: ["S", "+"], lambda r: among(r, num, plain, stand))])
    if r.random() < 0.5:
        kw.append(["file", file(r) if r.random() < 0.85 else ["n"]])
    if r.random() < 0.4:
        kw.append(["flush", boolean(r)])
    r.shuffle(kw)
    return [among(r, num, string, string, boolean, none, stand) for _ in range(r.choice([0, 1, 1, 2, 3, 4]))], kw, answers(r, string) if r.random() < 0.6 else []


FN["print"] = print_
CODECS = [["s", "utf-8"], ["s", "utf-8"], ["s", "latin-1"], ["s", "ascii"]]


def input_(r, c):
    """sys.stdin and sys.stdout as streams on the terminal with a chance of 2/3, where the tape has an answer for each call in turn"""
    prompt = [among(r, string, string, num, none, stand)] if r.random() < 0.7 else []
    codec = lambda: [r.choice(CODECS) if r.random() < 0.95 else among(r, lambda r: ["s", "foo"], none, stand), ["s", r.choice(["strict", "strict", "replace"])] if r.random() < 0.95 else none(r)]
    if r.random() < 0.67:
        tape = [["n"], ["n"], ["i", "0"], ["i", "1"], *codec(), ["n"], *(codec() if prompt else [])]
        if prompt and prompt[0][0] == "x":
            tape.append(string(r))
        tape.append(["n"])
    else:
        tape = [["n"], ["n"], r.choice([["i", "0"], ["i", "5"], ["i", "-1"], ["n"], ["i", str(2**64)], ["raise", "boom", 1]])]
        if tape[-1] == ["i", "0"]:
            tape.append(r.choice([["i", "0"], ["i", "2"], ["n"], ["raise", "attr", 1]]))
        if prompt:
            tape += [["n"]] * (2 if prompt[0][0] == "x" else 1)
        tape += [["n"], ["s", r.choice(["", "\n", "abc\n", "abc", "a\r\n", "é\n"])] if r.random() < 0.9 else among(r, num, none, lambda r: ["y", list(r.choice([b"", b"ab\n", b"ab", b"\n"]))])]
    if r.random() < 0.3:
        tape[r.randrange(len(tape))] = among(r, none, num, string, stand, lambda r: ["raise", r.choice(["attr", "boom"]), 7])
    return prompt, [], tape


FN["input"] = input_
KEYS = sorted(FN)


def gen_case(rng):
    k = rng.choice(KEYS)
    c = {"mod": "corelibs", "fn": "blt2." + k, "names": rng.sample(["zeta", "a", "B", "_x", "é", "m1"], rng.randint(0, 4)), "attrs": [[n, anyval(rng)] for n in rng.sample(ATTRS, rng.randint(0, 4))]}
    c["args"], c["kw"], c["tape"] = FN[k](rng, c)
    if k in ("delattr", "getattr", "hasattr") and c["args"][:1] == [["o"]] and len(c["args"]) > 1 and c["attrs"] and rng.random() < 0.6:
        c["args"][1] = ["s", rng.choice(c["attrs"])[0]]
    if k == "format" and rng.random() < 0.7:
        c["args"].append(["s", rng.choice(["", "d", "d"])])
    if k == "pow" and rng.random() < 0.5:
        m = among(rng, num, num, none, stand, string)
        c["args"].append(m) if rng.random() < 0.5 else c["kw"].append(["mod", m])
    if k == "round" and rng.random() < 0.6:
        nd = ["n"] if rng.random() < 0.5 or c["args"][0][0] == "f" else among(rng, lambda r: ["i", str(r.randint(0, 5))], string, plain) if c["args"][0][0] != "x" else anyval(rng)
        c["args"].append(nd) if rng.random() < 0.5 else c["kw"].append(["ndigits", nd])
    if k == "input":
        c["line"] = None if rng.random() < 0.1 else list(rng.choice([b"\n", b"abc\n", b"abc\r\n", b"\r\n", b"a b\r\r\n", "h\u00e9\n".encode(), b"x" * 150 + b"\n", b"abc", b"a", b"ab\r"]))
        c["sys"] = [stand(rng) if rng.random() < 0.98 else rng.choice([["n"], None]) for _ in range(3)]
        return c
    c["sys"] = [stand(rng) if rng.random() < 0.8 else rng.choice([["n"], ["n"], None, ["i", "5"]]), among(rng, stand, stand, lambda r: ["fn", "count"], lambda r: ["fn", "count"], none) if rng.random() < 0.95 else None]
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
