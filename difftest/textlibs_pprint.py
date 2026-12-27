"""Lib/pprint.py against lean/PyLean/TextLibs/Pp: bodies with every operation on an object and every other method scripted (a log, and a tape of
values, exceptions and changes of the printer), and `_wrap_bytes_repr` on real bytes.

    python3 difftest/textlibs_pprint.py [--cases N] [--seed S]
"""
import dataclasses
import pprint as M
import types
import warnings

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
    if type(v) in (Obj, UObj, WObj):
        return ["o", v.n]
    if type(v) is Write:
        return ["o", v.st.n]
    if type(v) is tuple:
        return ["t", [enc(x) for x in v]]
    if type(v) is list:  # what _pprint_dataclass makes of the scripted fields
        assert len(v) == 1 and v[0][0] == "nm"
        return enc(v[0][1])
    if type(v) is str:
        return ["s", J(v)]
    if type(v) is dict:
        return "dict"
    return v


def dec(j):
    return Obj(j[1]) if isinstance(j, list) else j


NAMES = dict(compact="_compact", width="_width", indent="_indent_per_level", pending="_pending_prefix_len", expand="_expand", readable="_readable", depth="_depth", stream="_stream")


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


class Write:
    def __init__(self, st):
        self.st = st

    def __call__(self, x):
        op("write", self.st, x)


class Cls:
    """`o.__class__`"""
    def __init__(self, o):
        self.o = o

    __name__ = property(lambda self: t_(op("clsname", self.o)))


MODE, NM = [""], [0]


class Obj:
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n

    def __bool__(self):
        return b_(op("bool", self))

    def __int__(self):
        return i_(op("int", self))

    def __le__(self, z):
        if MODE[0] == "safe":
            return b_(op("ge", z, self))
        assert z == 0
        return b_(op("le0", self))

    def __len__(self):
        return i_(op("len", self))

    def __lt__(self, x):
        return o_(op("lt", self, x))

    def __getitem__(self, k):
        return o_(op("item", self, k))

    data = property(lambda self: o_(op("data", self)))
    write = property(lambda self: Write(self))

    def __format__(self, spec):
        assert spec == "_d"
        return t_(op("grouped", self))

    def startswith(self, t):
        assert t == "<"
        return b_(op("startswith", self))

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

    @property
    def __class__(self):
        if MODE[0] == "_format":
            return type if b_(op("istype", self)) else Obj
        if MODE[0] == "_pprint_set" and b_(op("isset", self)):
            return set
        return Cls(self)

    def __iter__(self):
        return o_(op("iter", self))

    def __next__(self):
        j = op("next", self)
        if j.get("stop") or "o" not in j:
            raise StopIteration
        return UObj(j["o"])

    def __str__(self):
        return t_(op("text", self))

    def items(self):
        return o_(op("items", self))

    def most_common(self):
        return o_(op("most_common", self))

    @property
    def maxlen(self):
        j = op("maxlen", self)
        return None if j.get("none") else o_(j)

    @property
    def __dict__(self):
        r = Gen()
        r.items = lambda: o_(op("dictitems", self))
        return r

    nm = property(lambda self: Obj(NM[0]))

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


for _n in ("_mapping", "default_factory", "maps", "strings", "interpolations", "value", "expression", "conversion", "format_spec"):
    setattr(Obj, _n, property(lambda self, _n=_n: o_(op(_n, self))))


class UObj(Obj):
    """An item of a loop, which `for i, (key, ent) in ...` takes apart."""
    __slots__ = ()

    def __iter__(self):
        j = op("unpack", self)
        return iter((o_(j), Obj(j.get("o2", 0))))


class WObj(Obj):
    """What `_wrap_bytes_repr` gives, its own iterator."""
    __slots__ = ()

    def __iter__(self):
        return self


FIRST = [True]
ASKED = []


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
        if MODE[0] == "_pprint_simplenamespace":
            return NS if b_(op("isns", a[0])) else None
        if MODE[0] == "safe" and not ASKED:
            ASKED.append(1)
            return Typ(CASE[0], a[0])
        return Name(a[0]) if len(a) == 1 and type(a[0]) is Obj else type(*a)

    def __instancecheck__(cls, o):
        return isinstance(o, type)


class shim(metaclass=TypeShim):
    pass


class Table:
    def get(self, o, d):
        assert d is None
        return (lambda self, *a: op("printer", *a) and None) if b_(op("dispatch", o)) else None


NS = object()


class ItemsView(type):
    def __instancecheck__(cls, o):
        return b_(op("isitems", o))


class Scripted(P):
    _dict_items_view = ItemsView("V", (), {})

    def _write_indent_padding(self, w):
        op("_write_indent_padding", w)

    def _child_indent(self, *a):
        return i_(op("_child_indent", *a))

    def _format_block_start(self, *a):
        return t_(op("_format_block_start", *a))

    def _format_block_end(self, *a):
        return t_(op("_format_block_end", *a))

    _dispatch = Table()

    def _safe_repr(self, *a):
        return r_(op("_safe_repr", *a))

    _view_reprs = property(lambda self: Reprs())

    def format(self, *a):
        j = op("format", *a)
        if MODE[0] == "safe":
            l = j.get("r", ["x", True, False])
            return U(l[0]["s"]) if type(l[0]) is dict else dec(l[0]) if j.get("r") else "x", dec(l[1]), dec(l[2])
        return r_(j)

    def _repr(self, *a):
        return o_(op("_repr", *a))

    def _format(self, *a):
        op("_format", *a)

    def _pprint_dataclass(self, *a):
        op("_pprint_dataclass", *a)


for _n in ("_format_items", "_format_dict_items", "_format_namespace_items", "_format_child", "_pprint_dict", "_pprint_bytes"):
    setattr(Scripted, _n, lambda self, *a, _n=_n: op(_n, *a) and None)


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


class Types:
    SimpleNamespace = NS


def fields(o):
    NM[0] = op("fields", o).get("o", 0)
    f, g = Gen(), Gen()
    f.name, f.repr, g.name, g.repr = "nm", True, "other", False
    return [g, f]


SHIMS = dict(repr=lambda o: o_(op("repr", o)) if type(o) is Obj else repr(o), sorted=lambda o, key: o_(op("sorted", key is M._safe_tuple, o)),
             list=lambda o: o_(op("list", o)), bytes=lambda o: o_(op("bytes", o)))


class Typ:
    """The type of the object of `_safe_repr`."""
    def __init__(self, c, o):
        self.k, self.c, self.o = c["kind"], c, o
        self.__repr__ = {"int": int, "dict": dict, "frozendict": frozendict, "list": list, "tuple": tuple}.get(self.k, Typ).__repr__

    __name__ = property(lambda self: t_(op("typename", self.o)))


def subclass(t, c):
    k = t.k
    if c is M._collections.abc.MappingView:
        return k == "view"
    if type(c) is tuple:
        return t.c["items"]
    return c.__name__ == k


class Kinds:
    def __contains__(self, t):
        return t.k == "scalar"


class Reprs:
    def __contains__(self, r):
        return CASE[0]["kind"] == "view"


def has(o, n):
    assert n == "_mapping"
    return CASE[0]["mapping"] if type(o) is Typ else b_(op("hasmapping", o))


CASE = [None]
SAFE = dict(issubclass=subclass, hasattr=has, repr=SHIMS["repr"], sorted=SHIMS["sorted"])


def with_shims(f):
    if MODE[0] == "safe":
        for k, v in SAFE.items():
            setattr(M, k, v)
        scalars, M._builtin_scalars = M._builtin_scalars, Kinds()
        try:
            return with_shims1(f)
        finally:
            M._builtin_scalars = scalars
            for k in SAFE:
                delattr(M, k)
    if MODE[0].startswith("_pprint"):
        for k, v in SHIMS.items():
            setattr(M, k, v)
        M._types, wrap = Types, M._wrap_bytes_repr
        M._wrap_bytes_repr = lambda *a: WObj(op("wrap", *a).get("o", 0))
        fs, dataclasses.fields = dataclasses.fields, fields
        try:
            return with_shims1(f)
        finally:
            M._wrap_bytes_repr, dataclasses.fields = wrap, fs
            for k in SHIMS:
                delattr(M, k)
            M._types = types
    return with_shims1(f)


def with_shims1(f):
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


def tree(j):
    """The value of a `pp.plain` case."""
    if "s" in j:
        return U(j["s"])
    if "l" in j:
        return [tree(x) for x in j["l"]]
    if "t" in j:
        return tuple(tree(x) for x in j["t"])
    if "d" in j:
        return {tree(k): tree(v) for k, v in j["d"]}
    return int(j["i"]) if "i" in j else {"None": None, "True": True, "False": False}[j["a"]]


def val(v):
    """The JSON of a plain value, None for any other."""
    if type(v) in (bool, type(None)):
        return {"a": repr(v)}
    if type(v) is int:
        return {"i": str(v)}
    if type(v) is str:
        return {"s": J(v)}
    if type(v) in (list, tuple):
        l = [val(x) for x in v]
        return None if None in l else {"l" if type(v) is list else "t": l}
    if type(v) is dict:
        l = [[val(x) for x in p] for p in v.items()]
        return None if any(None in p for p in l) else {"d": l}
    return None


def evaluate(t):
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            return val(eval(t, {"__builtins__": {}}))
    except (Exception, MemoryError):
        return None


def same_val(v, w):
    """The same types and contents, and the same dicts in any order."""
    if type(v) is not type(w):
        return False
    if type(v) in (list, tuple):
        return len(v) == len(w) and all(map(same_val, v, w))
    if type(v) is dict:
        return len(v) == len(w) and all(any(same_val(k, x) and same_val(v[k], w[x]) for x in w) for k in v)
    return v == w


def run_python(c):
    fn = c["fn"][3:]
    if fn == "plain":
        v = tree(c["v"])
        t = REAL["pformat"](v, c["indent"], c["width"], compact=c["compact"], expand=c["expand"], sort_dicts=False)
        assert same_val(v, eval(t)), t
        assert same_val(v, eval(REAL["pformat"](v, c["indent"], c["width"], compact=c["compact"], expand=c["expand"]))), t
        return {"ok": [J(t), val(v)]}
    if fn == "eval":
        return {"ok": True}
    if fn == "wrap":
        return {"ok": [J(x) for x in M._wrap_bytes_repr(bytes(c["o"]), c["width"], c["allowance"])]}
    LOG[:], TAPE[:], FIRST[:] = [], list(c["tape"]), [True]
    MODE[0] = {"str": "_pprint_str"}.get(fn, fn)
    CASE[0] = c
    del ASKED[:]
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

    def bound(f, *a, **k):
        """A call with any arguments: the TypeError of the binding has a text that is not compared."""
        M.PrettyPrinter = Fake
        try:
            return f(*a, **k)
        except TypeError as e:
            if not LOG and "argument" in str(e) and not str(e).startswith("int()"):
                raise TypeError("~arguments") from None
            raise

    def bound_pp(*a, **k):
        def fake(*a, **k):
            op("pprint", [enc(x) for x in a], [[J(n), enc(x)] for n, x in k.items()], raw=True)
        M.pprint = fake
        return bound(REAL["pp"], *a, **k)

    def key():
        a, b = M._safe_key(dec(c["args"][0])), M._safe_key(dec(c["args"][1]))
        if c["again"]:
            assert a.__init__(v[2]) is None
        r = a < b
        return [[enc(a.obj), enc(b.obj)], enc(r)]
    kws = {U(n): dec(x) for n, x in c.get("kw", [])}
    given = [dec(x) for x in c["args"]]

    def tup():
        r = M._safe_tuple(v[0])
        return [enc(r[0].obj), enc(r[1].obj)]
    f = {
        "lt": (lambda: M._safe_key(v[0]) < M._safe_key(v[1]), enc),
        "tuple": (tup, same), "keytuple": (tup, same), "key": (key, same),
        "c.pprint": (lambda: bound(REAL["pprint"], *given, **kws), same), "c.pformat": (lambda: bound(REAL["pformat"], *given, **kws), enc),
        "c.pp": (lambda: bound_pp(*given, **kws), same), "c.init": (lambda: bound(P.__init__, p, *given, **kws), same),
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
        "safe": (lambda: P._safe_repr(p, v[0], v[1], v[2], g("level")), lambda r: [enc(x) for x in r]),
        "str": (lambda: P._pprint_str(p, U(c["text"]), *six[1:]), same),
    }
    f = f[fn] if fn in f else (lambda: getattr(P, fn)(p, *six), same)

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


PR = ["_pprint_dataclass", "_pprint_dict", "_pprint_frozendict", "_pprint_ordered_dict", "_pprint_dict_view", "_pprint_mapping_abc_view", "_pprint_list",
      "_pprint_tuple", "_pprint_set", "_pprint_bytes", "_pprint_bytearray", "_pprint_mappingproxy", "_pprint_simplenamespace", "_format_dict_items",
      "_format_namespace_items", "_format_items", "_format_items", "_format_items", "_pprint_default_dict", "_pprint_counter", "_pprint_chain_map",
      "_pprint_chain_map", "_pprint_deque", "_pprint_template", "_pprint_interpolation"]


def item(rng, loop=False):
    j = {"o": rng.randrange(1, 9), "o2": rng.randrange(1, 9), "stop": rng.random() < (.12 if loop else .3), "none": rng.random() < .5, "b": rng.random() < .6, "i": rng.choice([0, 1, 2, 3, 5, 8, 20, 80, 100]), "t": J(rng.choice(["", "a", "b", "ab", "é", "<class 'a'>"])),
         "r": [["o", rng.randrange(9)], rng.choice([True, False, ["o", 1], None]), rng.choice([True, False, False, ["o", 2]])]}
    if loop:
        j["i"] = rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5, 8, 20])
    if rng.random() < (.03 if loop else .1):
        j["raise"] = rng.choice([["ValueError", "v"], ["TypeError", "t"], ["TypeError", "t"], ["Mine", "m"]])
    if rng.random() < .15:
        j["set"] = state(rng, .3)
    return j


def state(rng, q):
    d = dict(width=rng.choice([1, 5, 10, 80, -1]), indent=rng.choice([0, 1, 2, 4]), pending=rng.choice([0, 3, 7]), expand=rng.random() < .5,
             readable=rng.random() < .5, depth=rng.choice([None, 1, ["o", 80]]), stream=rng.choice([None, ["o", 81], ["o", 82]]))
    return {k: v for k, v in d.items() if rng.random() < q}


def plain(rng, d, key=False):
    k = rng.random()
    if d == 0 or k < .3:
        if rng.random() < .5:
            return rng.choice([{"i": str(rng.choice([0, 1, 1, 123456, -7, -1, 10**25, rng.randrange(-10**9, 10**9)]))}, {"a": rng.choice(["None", "True", "False"])}])
        return {"s": J("".join(rng.choice(["a", "bcd", "'", '"', "\\", " ", " ", "\n", "é", "word", "\0", "\x7f", "\ud800", "\U0001f600", "\U000e0001"]) for _ in range(rng.choice([0, 1, 2, 6, 12]))))}
    if key or k < .55:
        return {"t": [plain(rng, d - 1, key) for _ in range(rng.choice([0, 1, 1, 2, 3]))]}
    if k < .8:
        return {"l": [plain(rng, d - 1) for _ in range(rng.choice([0, 1, 2, 3, 6]))]}
    seen, l = set(), []
    for _ in range(rng.choice([0, 1, 2, 3])):
        k = plain(rng, min(d - 1, 2), True)
        if tree(k) not in seen:
            seen.add(tree(k))
            l.append([k, plain(rng, d - 1)])
    return {"d": l}


TOK = ["1", "0", "00", "007", "12", "-", "-3", "None", "True", "False", "Nope", "1.5", "1e3", "'a'", "'b'", '"c"', "''", "'\\x41'", "'\\u00e9'", "'\\U0001F600'",
       "'\\U00110000'", "'\\xZ'", "'\\q'", "'\\''", "'a\n'", "'a", "\"'\"", "'\\a\\b\\f\\v\\n\\r\\t\\\\'", "'\x00'", "[", "]", "(", ")", "{", "}", ",", ",", ":", " ", "\n", "b'x'", "+", "1_0", "é"]


def text(rng, d, pure):
    """A text of the grammar, or near it."""
    ws = lambda: rng.choice(["", "", "", " ", "\n", " \n "])
    k = rng.random()
    if d == 0 or k < .35:
        return rng.choice(TOK[:28] if rng.random() < .06 and not pure else ["1", "0", "12", "-3", "- 3", "None", "True", "False", "'a'", "'a' 'b'", "'a' \"b\"", "''", "'\\x41'", "'\\''"])
    l = [text(rng, d - 1, pure) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    if k < .8:
        a, b = rng.choice(["[]", "()"])
    else:
        a, b = "{}"
        l = [ws().join([x, ":", text(rng, d - 1, pure)]) for x in l]
    return a + ws() + (ws() + "," + ws()).join(l) + ws() + (rng.choice(["", ","]) if l else "") + ws() + b


def eval_case(rng):
    k, whole = rng.random(), False
    if k < .3:
        t = "".join(rng.choice(TOK) for _ in range(rng.randrange(1, 7)))
    elif k < .34:
        n = rng.choice([1, 5, 150, 198, 199, 200, 201])
        t = "[" * n + rng.choice(["", "1", "'a'"]) + "]" * n
    elif k < .37:
        t = rng.choice(["", "-", "["]) + rng.choice(["1", "0", "9"]) * rng.choice([4299, 4300, 4301])
    else:
        whole = rng.random() < .7
        t = text(rng, rng.randrange(4), whole)
        if rng.random() < .3 and t:
            whole = False
            i = rng.randrange(len(t))
            t = t[:i] + rng.choice(TOK + ["", ""]) + t[i + 1:]
    v = evaluate(t)
    return dict(mod="textlibs", fn="pp.eval", text=J(t), expect=v, sure=v is not None and (whole or repr(eval(t)) == t))


NM_KW = ["object", "stream", "indent", "width", "depth", "compact", "expand", "sort_dicts", "underscore_numbers"]


def call_case(rng):
    kw = {n: rng.choice([["o", rng.randrange(10, 20)], None, True, False, 1, 5]) for n in rng.sample(NM_KW, rng.choice([0, 0, 1, 1, 2, 3])) if n != "object" or rng.random() < .3}
    if rng.random() < .1:
        kw[rng.choice(["bogus", "args", "Width"])] = 1
    args = [rng.choice([["o", rng.randrange(10, 20)], ["o", 10], None, True, 1, 7]) for _ in range(rng.choice([0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 6]))]
    return dict(mod="textlibs", fn="pp.c." + rng.choice(["pprint", "pformat", "pp", "init"]), args=args, kw=[[J(n), x] for n, x in kw.items()],
                tape=[item(rng) for _ in range(rng.randrange(8))], state={})


def gen_case(rng):
    if rng.random() < .15:
        return eval_case(rng)
    if rng.random() < .15:
        return call_case(rng)
    if rng.random() < .05:
        return dict(mod="textlibs", fn=rng.choice(["pp.key", "pp.key", "pp.keytuple"]), args=[["o", rng.randrange(10, 14)] for _ in range(3)], again=rng.random() < .5,
                    tape=[dict(item(rng), **({"raise": ["TypeError", "t"]} if i == 0 and rng.random() < .5 else {})) for i in range(rng.randrange(6))], state={})
    if rng.random() < .15:
        e = rng.random() < .4
        return dict(mod="textlibs", fn="pp.plain", v=plain(rng, rng.randrange(5)), indent=rng.choice([0, 1, 1, 2, 4]), width=rng.choice([1, 5, 10, 20, 30, 40, 80, -1]),
                    expand=e, compact=not e and rng.random() < .5)
    if rng.random() < .3:
        n = rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 16, 24, 30, rng.randrange(60)])
        o = [rng.choice([97, 97, 97, 0, 39, 34, 92, 10, 255, rng.randrange(256)]) for _ in range(n)]
        return dict(mod="textlibs", fn="pp.wrap", o=o, width=rng.choice([-1, 0, 1, 7, 11, 15, 16, 20, 40]), allowance=rng.choice([0, 1, 1, 2, 5]))
    if rng.random() < .2:
        t = "".join(rng.choice(["a", "bcd", "'", '"', " ", " ", "  ", "\n", "\r\n", "\t", "é", "\x85", "\x1c", "\u2028", "\xa0", "\ud800", "word", "longerword"])
                    for _ in range(rng.choice([0, 1, 2, 5, 9, 20])))
        return dict(mod="textlibs", fn="pp.str", text=J(t), args=[None, ["o", 10], ["o", 11]], tape=[item(rng, True) for _ in range(rng.choice([0, 40, 40]))],
                    state=dict(width=rng.choice([1, 5, 10, 14, 20, 80]), expand=rng.random() < .4, indent=rng.choice([0, 1, 4])), level=rng.choice([0, 1, 1, 2]),
                    indent=rng.choice([0, 1, 4]), allowance=rng.choice([0, 1, 3]))
    if rng.random() < .6:
        st = state(rng, .5)
        s = [st, dict(st, compact=rng.random() < .6)][rng.random() < .5]
        return dict(mod="textlibs", fn="pp." + rng.choice(PR), args=[["o", rng.randrange(10, 14)] for _ in range(3)], tape=[item(rng, True) for _ in range(rng.choice([0, 5, 12, 25, 40]))],
                    state=s, level=rng.choice([0, 1, 1, 2]), indent=rng.choice([0, 1, 4]), allowance=rng.randrange(4))
    if rng.random() < .5:
        def one():
            j = item(rng, True)
            if rng.random() < .93:
                j["r"][0] = {"s": J(rng.choice(["1", "'a'", "[]", "x: y", ""]))}
            return j
        return dict(mod="textlibs", fn="pp.safe", kind=rng.choice(["scalar", "int", "dict", "dict", "dict", "frozendict", "frozendict", "list", "list", "tuple", "tuple", "view", "view", "view", "other"]),
                    items=rng.random() < .5, mapping=rng.random() < .3, args=[["o", 10], ["o", 11], rng.choice([None, None, ["o", 12]])],
                    tape=[one() for _ in range(rng.choice([0, 3, 12, 40, 40]))], level=rng.randrange(4))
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
