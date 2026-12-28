"""Differential test: the class Mailbox of Lib/mailbox.py, against lean/PyLean/TextLibs/Mb/Box.lean.

Each case calls one method of a real subclass of Mailbox. The other methods that a subclass can give are steps there, as are the iterators, the factory and its file, the parser and the generator of email, warnings, and the source and target of `_dump_message`. Each step now and then raises, often a KeyError.
`linesep` of the module is b"\\n" or, as on Windows, b"\\r\\n" (the attribute is replaced), and `_append_newline` is False or True.

Usage: python3 difftest/textlibs_mbbox.py --cases 20000 --seed 1
"""

import email.message
import io
import mailbox as M
import random
from types import SimpleNamespace as NS

import common
from textlibs_mbfile import S, T, U, outcome, step
import textlibs_mbfile as F

ANY = ("KeyError", "KeyError", "OSError", "ValueError", "KeyboardInterrupt")
BYTES = lambda r: [c for _ in range(r.randrange(5)) for c in r.choice([b"From ", b"\nFrom ", b"\n", b"\r\n", b"\r", b"a", b"\xff", b">", b"Fro"])]


class KeyE(KeyError):
    """The text without quotes, as the model writes it"""
    __str__ = Exception.__str__


KeyE.__name__ = "KeyError"
F.builtins = NS(KeyError=KeyE, **{n: v for n, v in vars(F.builtins).items() if n != "KeyError"})
F.G.EXC["KeyError"] = KeyE
small = lambda: S.rng.randrange(1, 9)
num = lambda n, *ints: step(n, ints=ints, make=small, raises=ANY)
unit = lambda n, *ints: step(n, ints=ints, raises=ANY)


class It:
    def __init__(self, n, pair=False):
        self.n, self.pair = n, pair

    def __iter__(self):
        return self

    def __next__(self):
        x = step("next", ints=[self.n], make=lambda: None if S.rng.random() < .25 else [small(), small()] if self.pair else small(), raises=ANY)
        if x is None:
            raise StopIteration
        return tuple(x) if self.pair else x


class Arg:
    """What update gets: `iteritems` and `items` may be there."""

    def __init__(self, n):
        self.n, self.seen = n, None

    def __getattr__(self, name):
        if name not in ("iteritems", "items", "buffer"):
            raise AttributeError(name)
        if self.seen != name:
            if not step("has", [name], [self.n], make=lambda: S.rng.random() < .5, raises=("ValueError", "OSError")):
                raise AttributeError(name)
            self.seen = name
            return None
        got = lambda: Arg(step("ask", [name], [self.n], make=small, raises=ANY))
        return File(got().n) if name == "buffer" else got

    def __iter__(self):
        return It(step("iter", ints=[self.n], make=small, raises=ANY), True)


class File(Arg):
    def read(self):
        raise AssertionError

    def readline(self):
        return bytes(step("readline", ints=[self.n], make=lambda: list((bytes(BYTES(S.rng)) or b"x").split(b"\n")[0] + b"\n") if S.rng.random() < .8 else BYTES(S.rng) if S.rng.random() < .3 else [], raises=ANY))


class Sio(io.StringIO):
    def getvalue(self):
        return U(step("getvalue", ints=[self.n], make=lambda: text(S.rng), raises=ANY))


class Factory:
    def __init__(self, n):
        self.n = n

    def __bool__(self):
        return step("truth", ints=[self.n], make=lambda: S.rng.random() < .8, raises=ANY)

    def __call__(self, f):
        return num("build", self.n, f.n)


class Gen:
    def __init__(self, buffer, mangle, maxlen):
        assert maxlen == 0 and buffer.getvalue() == b""
        self.b, self.m = buffer, mangle

    def flatten(self, m):
        self.b.write(bytes(step("flatten", ints=[m.n, int(self.m)], make=lambda: BYTES(S.rng), raises=ANY)))


STEPS = {"lock": lambda s: unit("lock"), "close": lambda s: unit("close"), "remove": lambda s, k: unit("remove", k), "discard": lambda s, k: unit("discard", k), "__setitem__": lambda s, k, v: unit("setitem", k, v),
         "__getitem__": lambda s, k: num("getitem", k), "get_message": lambda s, k: num("get_message", k), "get_bytes": lambda s, k: bytes(step("get_bytes", ints=[k], make=lambda: BYTES(S.rng), raises=ANY)),
         "get_file": lambda s, k: (lambda n: NS(n=n, close=lambda: unit("closeF", n)))(num("get_file", k)), "pop": lambda s, k: num("pop", k), "keys": lambda s: step("keys", make=lambda: [small() for _ in range(S.rng.randrange(4))], raises=ANY),
         "iterkeys": lambda s: It(num("iterkeys")), "itervalues": lambda s: It(num("itervalues")), "iteritems": lambda s: It(num("iteritems"), True)}
ABSTRACT = {"add": 1, "remove": 1, "__setitem__": 2, "get_message": 1, "get_bytes": 1, "get_file": 1, "iterkeys": 0, "__contains__": 1, "__len__": 0, "flush": 0, "lock": 0, "unlock": 0, "close": 0}
E = email.message
M.email = NS(message=E, message_from_bytes=lambda b: (lambda n: NS(as_string=lambda: U(step("as_string", ints=[n], make=lambda: text(S.rng), raises=ANY))))(step("parse", [b.decode("latin-1")], make=small, raises=ANY)), generator=NS(BytesGenerator=Gen))
M.warnings = NS(warn=lambda t, c, n: (step("warn", [t], raises=("ValueError",)), c is DeprecationWarning and n == 3 or 1 / 0)[0])


def msg(j):
    k, x = j
    if k == "email":
        m = E.Message()
        m.n = x
        return m
    if k == "sio":
        m = Sio()
        m.n = x
        return m
    return {"str": lambda: U(x), "bytes": lambda: bytes(x), "file": lambda: File(x), "other": lambda: 5}[k]()


def call(c):
    S.log = []
    op, a = c["op"], c["args"]
    M.linesep = bytes(c["linesep"])
    if op == "abstract":
        b = M.Mailbox.__new__(M.Mailbox)
        d = dict(b.__dict__)
        r = outcome(lambda: getattr(M.Mailbox, c["name"])(b, *range(ABSTRACT[c["name"]])))
        assert b.__dict__ == d
        return [r, S.log]
    Box = type("Box", (M.Mailbox,), {n: f for n, f in STEPS.items() if n != op} | {"_append_newline": c["append"]})
    if op == "init":
        old, M.os = M.os, NS(path=NS(expanduser=lambda p: U(step("expanduser", [p], make=lambda: T("/h"), raises=ANY)), abspath=lambda p: U(step("abspath", [p], make=lambda: T("/h/x"), raises=ANY))))
        try:
            def go():
                b = Box(U(a[0]), a[1], bool(len(S.log)))
                assert set(b.__dict__) == {"_path", "_factory"}
                return [T(b._path), b._factory]
            return [outcome(go), S.log]
        finally:
            M.os = old
    b = Box.__new__(Box)
    b._factory = Factory(a[1]) if op == "__getitem__" and a[1] is not None else None

    def go():
        if op == "__enter__":
            x = b.__enter__()
            return 7 if x is b else 0 if x is None else 1
        if op == "__exit__":
            return b.__exit__(None, None, None)
        if op in ("itervalues", "iteritems"):
            r = []
            for x in getattr(b, op)():
                r.append(list(x) if op == "iteritems" else x)
            return r + [None]
        if op == "__iter__":
            return iter(b).n
        if op == "items":
            return [list(x) for x in b.items()]
        if op == "popitem":
            return list(b.popitem())
        if op == "update":
            return b.update(Arg(a[0]))
        if op == "get_string":
            return T(b.get_string(a[0]))
        if op == "_string_to_bytes":
            return list(b._string_to_bytes(U(a[0])))
        if op == "_dump_message":
            return b._dump_message(msg(a[0]), NS(write=lambda x: step("write", [x.decode("latin-1")], raises=ANY)), a[1])
        if op == "__getitem__":
            return b[a[0]]
        return getattr(b, op)(*a)
    return [outcome(go), S.log]


text = lambda r: [c if c != 0xFF else r.choice([0xE9, 0xD800, 0x7F]) for c in BYTES(r)]


def gen_case(r):
    op = r.choice(["abstract", "init", "__enter__", "__exit__", "__delitem__", "get_string", "_string_to_bytes", "__iter__"] + 2 * ["discard", "get", "keys", "values", "items", "clear", "pop", "popitem", "__getitem__"] + 4 * ["itervalues", "iteritems", "update"] + 12 * ["_dump_message"])
    k = lambda: r.randrange(1, 9)
    a = {"init": lambda: [T(r.choice(["~/m", "x"])), r.choice([None, 3])], "get": lambda: [k(), k()], "pop": lambda: [k(), k()], "__getitem__": lambda: [k(), r.choice([None, 3, 4])], "_string_to_bytes": lambda: [text(r)],
         "_dump_message": lambda: [r.choice([lambda: ["email", k()], lambda: ["str", text(r)], lambda: ["bytes", BYTES(r)], lambda: ["sio", k()], lambda: ["file", k()], lambda: ["file", k()], lambda: ["other", T("<class 'int'>")] if r.random() < .3 else ["bytes", BYTES(r)]])(), r.random() < .5]}
    a = a[op]() if op in a else [k()] if op in ("__delitem__", "discard", "get_string", "update") else []
    c = {"mod": "textlibs", "fn": "mb.box", "op": op, "args": a, "linesep": r.choice([[10], [10], [13, 10]]), "append": r.random() < .6}
    if op == "abstract":
        c["name"] = r.choice(list(ABSTRACT))
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .05, .2, .5]), None, []
    F.G.nxt = F.new
    try:
        call(c)
    except SystemExit:
        return None
    finally:
        F.G.nxt = F.REAL
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
