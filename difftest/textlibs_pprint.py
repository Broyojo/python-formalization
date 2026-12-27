"""Lib/pprint.py against lean/PyLean/TextLibs/Pp: bodies with every operation on an object and every other method scripted (a log, and a tape of
values, exceptions and changes of the printer), and `_wrap_bytes_repr` on real bytes.

    python3 difftest/textlibs_pprint.py [--cases N] [--seed S]
"""
import dataclasses
import pprint as M

import common

P = M.PrettyPrinter
REAL = {n: getattr(M, n) for n in ("pprint", "pformat", "pp", "saferepr", "isreadable", "isrecursive", "PrettyPrinter", "_StringIO", "_sys")}
EXC = {c.__name__: c for c in (ValueError, TypeError, KeyError)}
LOG, TAPE, SELF = [], [], [None]
J = lambda t: [ord(c) for c in t]
U = lambda l: "".join(map(chr, l))


class Mine(Exception):
    pass


def enc(v):
    if type(v) is Obj:
        return ["o", v.n]
    if type(v) is str:
        return ["s", J(v)]
    if type(v) is dict:
        return "dict"
    return v


def dec(j):
    return Obj(j[1]) if isinstance(j, list) else j


NAMES = dict(width="_width", indent="_indent_per_level", pending="_pending_prefix_len", expand="_expand", readable="_readable", depth="_depth", stream="_stream")


def setp(p, d):
    for k, v in (d or {}).items():
        setattr(p, NAMES[k], dec(v))


def op(name, *a, raw=False):
    LOG.append([name] + (list(a) if raw else [enc(x) for x in a]))
    j = TAPE.pop(0) if TAPE else {}
    if SELF[0] is not None:
        setp(SELF[0], j.get("set"))
    if "raise" in j:
        c, m = j["raise"]
        raise EXC.get(c, Mine)(m)
    return j


o_ = lambda j: Obj(j.get("o", 0))
b_ = lambda j: j.get("b", False)
i_ = lambda j: j.get("i", 0)
t_ = lambda j: U(j.get("t", []))


def r_(j):
    l = j.get("r", [])
    return (dec(l[0]) if l else Obj(0), dec(l[1]) if l else True, dec(l[2]) if l else False)


class Gen:
    pass


class Obj:
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n

    def __bool__(self):
        return b_(op("bool", self))

    def __int__(self):
        return i_(op("int", self))

    def __le__(self, z):
        assert z == 0
        return b_(op("le0", self))

    def __len__(self):
        return i_(op("len", self))

    def __lt__(self, x):
        return o_(op("lt", self, x))

    def __getitem__(self, k):
        return o_(op("item", self, k))

    data = property(lambda self: o_(op("data", self)))
    write = property(lambda self: lambda x: op("write", self, x) and None)

    def getvalue(self):
        return o_(op("getvalue", self))

    def __contains__(self, k):
        return b_(op("has", self, k))

    def copy(self):
        return o_(op("copy", self))

    def __setitem__(self, k, v):
        assert v == 1
        op("add", self, k)

    def __delitem__(self, k):
        op("del", self, k)

    __class__ = property(lambda self: type if b_(op("istype", self)) else Obj)

    @property
    def __dataclass_params__(self):
        r = Gen()
        r.repr = b_(op("params", self))
        return r

    @property
    def __repr__(self):
        r = Gen()
        if FIRST.pop(0):
            if b_(op("haswrapped", self)):
                r.__wrapped__ = 1
            FIRST.insert(0, False)
        else:
            FIRST.insert(0, True)
            r.__wrapped__ = Gen()
            r.__wrapped__.__qualname__ = "__create_fn__.<locals>.x" if b_(op("generated", self)) else "x"
        return r


FIRST = [True]


class Name:
    """`type` as the module sees it: `type(o)` whose name and text are asked for `o`."""
    def __init__(self, o):
        self.o = o

    __name__ = property(lambda self: t_(op("typename", self.o)))
    __repr__ = property(lambda self: self.o)

    def __str__(self):
        return t_(op("typestr", self.o))


class TypeShim(type):
    def __call__(cls, *a):
        return Name(a[0]) if len(a) == 1 and type(a[0]) is Obj else type(*a)

    def __instancecheck__(cls, o):
        return isinstance(o, type)


class shim(metaclass=TypeShim):
    pass


class Table:
    def get(self, o, d):
        assert d is None
        return (lambda self, *a: op("printer", *a) and None) if b_(op("dispatch", o)) else None


class Scripted(P):
    _dispatch = Table()

    def _safe_repr(self, *a):
        return r_(op("_safe_repr", *a))

    def format(self, *a):
        return r_(op("format", *a))

    def _repr(self, *a):
        return o_(op("_repr", *a))

    def _format(self, *a):
        op("_format", *a)

    def _pprint_dataclass(self, *a):
        op("_pprint_dataclass", *a)


class Fake:
    """What the functions of the module get from `PrettyPrinter(...)`."""
    def __init__(self, indent=1, width=80, depth=None, stream=None, *, compact=False, expand=False, sort_dicts=True, underscore_numbers=False):
        self.o = o_(op("PrettyPrinter", indent, width, depth, stream, compact, expand, sort_dicts, underscore_numbers))

    def pprint(self, o):
        op("pprint", self.o, o)

    def pformat(self, o):
        return o_(op("pformat", self.o, o))

    def _safe_repr(self, *a):
        return r_(op("_safe_repr", self.o, *a))


class Sys:
    stdout = property(lambda self: o_(op("stdout")))


def with_shims(f):
    M.id = lambda o: 1000 + o.n if type(o) is Obj else 0
    M.type = shim
    M._StringIO = lambda: o_(op("StringIO"))
    M._sys = Sys()
    isd, dataclasses.is_dataclass = dataclasses.is_dataclass, lambda o: b_(op("is_dataclass", o))
    try:
        return f()
    finally:
        del M.id, M.type
        dataclasses.is_dataclass = isd
        for k, v in REAL.items():
            setattr(M, k, v)


def run_python(c):
    fn = c["fn"][3:]
    if fn == "wrap":
        return {"ok": [J(x) for x in M._wrap_bytes_repr(bytes(c["o"]), c["width"], c["allowance"])]}
    LOG[:], TAPE[:], FIRST[:] = [], list(c["tape"]), [True]
    p = SELF[0] = object.__new__(Scripted)
    p._depth, p._indent_per_level, p._width, p._stream, p._compact, p._expand = None, 1, 80, Obj(90), False, False
    p._sort_dicts, p._underscore_numbers, p._pending_prefix_len, p._readable, p._recursive = Obj(91), Obj(92), 0, True, False
    setp(p, c.get("state"))
    v = [dec(x) for x in c["args"]] + [None] * 9
    g = lambda k: c.get(k, 0)
    kw = dict(compact=v[5], expand=v[6], sort_dicts=v[7], underscore_numbers=v[8])
    same = lambda x: x
    six = (v[0], v[1], g("indent"), g("allowance"), v[2], g("level"))

    def module(f, *a, **k):
        M.PrettyPrinter = Fake
        return f(*a, **k)

    def pp():
        def fake(*a, **k):
            op("pprint", [enc(x) for x in a], [[J(n), enc(x)] for n, x in k.items()], raw=True)
        M.pprint = fake
        return REAL["pp"](v[0], v[1], v[2], sort_dicts=v[3], compact=v[4])

    def tup():
        r = M._safe_tuple(v[0])
        return [enc(r[0].obj), enc(r[1].obj)]
    f = {
        "lt": (lambda: M._safe_key(v[0]) < M._safe_key(v[1]), enc),
        "tuple": (tup, same),
        "recursion": (lambda: M._recursion(v[0]), enc),
        "init": (lambda: P.__init__(p, v[1], v[2], v[3], v[4], **kw), same),
        "pprint": (lambda: P.pprint(p, v[0]), same), "pformat": (lambda: P.pformat(p, v[0]), enc),
        "isrecursive": (lambda: P.isrecursive(p, v[0]), enc), "isreadable": (lambda: P.isreadable(p, v[0]), enc),
        "format": (lambda: P.format(p, v[0], v[1], v[2], g("level")), lambda r: [enc(x) for x in r]),
        "repr": (lambda: P._repr(p, v[0], v[1], g("level")), enc),
        "_format": (lambda: P._format(p, *six), same),
        "start": (lambda: P._format_block_start(p, U(c.get("t", [])), g("indent")), J), "end": (lambda: P._format_block_end(p, U(c.get("t", [])), g("indent")), J),
        "childindent": (lambda: P._child_indent(p, g("indent"), g("prefix")), same),
        "child": (lambda: P._format_child(p, *six, g("prefix")), same),
        "padding": (lambda: P._write_indent_padding(p, v[0].write), same),
        "user_dict": (lambda: P._pprint_user_dict(p, *six), same), "user_list": (lambda: P._pprint_user_list(p, *six), same),
        "user_string": (lambda: P._pprint_user_string(p, *six), same),
        "m.pprint": (lambda: module(REAL["pprint"], v[0], v[4], v[1], v[2], v[3], **kw), same),
        "m.pformat": (lambda: module(REAL["pformat"], v[0], v[1], v[2], v[3], **kw), enc),
        "m.pp": (pp, same),
        "m.saferepr": (lambda: module(REAL["saferepr"], v[0]), enc), "m.isreadable": (lambda: module(REAL["isreadable"], v[0]), enc),
        "m.isrecursive": (lambda: module(REAL["isrecursive"], v[0]), enc),
    }[fn]

    def go():
        try:
            return f[1](f[0]())
        except Exception as e:
            return ["Mine" if type(e) is Mine else type(e).__name__, e.args[0] if e.args else ""]
    r = with_shims(go)
    return {"ok": [r, list(LOG), [enc(p._depth), p._indent_per_level, p._width, enc(p._stream), p._compact, p._expand, enc(p._sort_dicts),
                                  enc(p._underscore_numbers), p._pending_prefix_len, p._readable, p._recursive]]}


FNS = ["lt", "lt", "tuple", "recursion", "init", "init", "init", "pprint", "pformat", "isrecursive", "isreadable", "format", "repr", "repr", "_format", "_format",
       "_format", "_format", "_format", "start", "end", "childindent", "child", "child", "padding", "user_dict", "user_list", "user_string", "m.pprint",
       "m.pformat", "m.pp", "m.saferepr", "m.isreadable", "m.isrecursive"]


def item(rng):
    j = {"o": rng.randrange(1, 9), "b": rng.random() < .6, "i": rng.choice([0, 1, 2, 3, 5, 8, 20, 80, 100]), "t": J(rng.choice(["", "a", "b", "ab", "é", "<class 'a'>"])),
         "r": [["o", rng.randrange(9)], rng.choice([True, False, ["o", 1], None]), rng.choice([True, False, False, ["o", 2]])]}
    if rng.random() < .1:
        j["raise"] = rng.choice([["ValueError", "v"], ["TypeError", "t"], ["TypeError", "t"], ["Mine", "m"]])
    if rng.random() < .15:
        j["set"] = state(rng, .3)
    return j


def state(rng, q):
    d = dict(width=rng.choice([1, 5, 10, 80, -1]), indent=rng.choice([0, 1, 2, 4]), pending=rng.choice([0, 3, 7]), expand=rng.random() < .5,
             readable=rng.random() < .5, depth=rng.choice([None, 1, ["o", 80]]), stream=rng.choice([None, ["o", 81], ["o", 82]]))
    return {k: v for k, v in d.items() if rng.random() < q}


def gen_case(rng):
    if rng.random() < .3:
        n = rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 16, 24, 30, rng.randrange(60)])
        o = [rng.choice([97, 97, 97, 0, 39, 34, 92, 10, 255, rng.randrange(256)]) for _ in range(n)]
        return dict(mod="textlibs", fn="pp.wrap", o=o, width=rng.choice([-1, 0, 1, 7, 11, 15, 16, 20, 40]), allowance=rng.choice([0, 1, 1, 2, 5]))
    fn = rng.choice(FNS)
    obj = lambda: ["o", rng.randrange(10, 20)]
    args = [obj() for _ in range(9)]
    if fn in ("init", "m.pprint", "m.pformat"):
        args = [obj()] + [rng.choice([obj(), a, b]) for a, b in ((1, -1), (80, 0), (None, 0), (None, None), (False, True), (False, True), (True, False), (True, False))]
    if fn == "lt" and rng.random() < .2:
        args[1] = args[0]
    tape = [item(rng) for _ in range(rng.randrange(14))]
    if fn == "lt" and tape and rng.random() < .7:
        tape[0]["raise"] = ["TypeError", "t"]
    return dict(mod="textlibs", fn="pp." + fn, args=args, tape=tape, state=state(rng, .5), level=rng.randrange(4), indent=rng.choice([0, 1, 4, -1]),
                allowance=rng.randrange(4), prefix=rng.randrange(6), t=J(rng.choice(["", "[", "x({"])))


if __name__ == "__main__":
    common.main(gen_case, run_python)
