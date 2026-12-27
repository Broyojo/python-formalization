"""Differential test: Lib/traceback.py against lean/PyLean/TextLibs/Tb.

A body runs in a copy of the module whose globals are fakes. Every step that a fake sees, such as a call, an attribute, the truth of an object or its text,
writes a line to a log and takes what it does from a tape. The model runs over the same tape and must give the same outcome and the same log.

Usage: python3 difftest/textlibs_traceback.py --cases 50000 --seed 1
"""

import ast
import builtins
import collections.abc
import functools
import importlib.util
import sys
import traceback as REAL
import types
from types import SimpleNamespace

import common

_spec = importlib.util.spec_from_file_location("traceback_under_test", REAL.__file__)
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)

ROOTS = {n: getattr(M, n) for n in dir(M) if callable(getattr(M, n))}
METHODS = {"format", "print", "clear", "reverse", "format_exception_only", "_set_lines", "items", "rstrip", "strip", "startswith", "partition", "split", "co_positions", "indent",
           "append", "add", "format_frame_summary", "_extract_from_extended_frame_gen", "get", "isascii", "rpartition", "removeprefix", "endswith", "iterdir", "_format_syntax_error", "emit", "_load_lines"}
NUMS = {"exception_group_depth", "max_group_width", "max_group_depth"}
MAYBE = {"tb_next", "f_back", "_lines", "_lines_dedented", "lineno", "end_lineno", "_code", "exceptions", "__cause__", "__context__", "__notes__"}
LOG, TAPE, OBJ, GEN, FN = [], [], {}, [], [""]
SOURCE = open(REAL.__file__, encoding="utf-8").read().splitlines()
CONST = {1: str, 2: M.BUILTIN_EXCEPTION_LIMIT, 3: M._sentinel, 4: NotImplemented, 5: repr, 6: M._shutdown_theme}
EMPTY = {"o": [0], "b": False, "t": [], "stop": True}


def T(s):
    return [ord(c) for c in s]


def op(name, *args):
    LOG.append([name, [enc(a) for a in args]])
    i = TAPE.pop(0) if TAPE else EMPTY
    if "raise" in i:
        c, m = i["raise"]
        raise getattr(__import__("builtins"), c)(m)
    return i


class Meta(type):
    @property
    def __name__(cls):
        return dec(op(".__name__", cls)["o"])

    def __getattribute__(cls, name):
        return fn("_.__dir__", cls) if name == "__dir__" else type.__getattribute__(cls, name)


def res(i, k="c"):
    return dec(i.get(k, i.get("o")))


def binary(name, field=None):
    """An operator with a fake on the left, and with one on the right only."""
    def left(self, o):
        i = op(name, self, o)
        return i[field] if field else res(i)

    def right(self, o):
        return res(op(name, o, self))
    return left, right


class Fake(metaclass=Meta):
    __slots__ = ("n",)

    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattr__(self, name):
        if name in METHODS:
            return fn("_." + name, self)
        if name == "__module__" and PENDING:
            raise PENDING.pop()
        if name == "close":
            raise AttributeError
        if FN[0] == "formatGen" and name in NUMS:
            return op("." + name, self).get("i", 0)
        return res(op("." + name, self), "m" if name in MAYBE else "o")

    def __setattr__(self, name, v):
        op("." + name + "=", self, v)

    def __bool__(self):
        return op("bool", self)["b"]

    def __format__(self, spec):
        return "".join(map(chr, op("str", self)["t"]))

    def __iter__(self):
        r = res(op("iter(_)", self))
        if self.n in (60, 63):
            return obj(self.n + 1)
        return r if isinstance(r, Fake) else obj(62)

    def __next__(self):
        i = op("next", self)
        if i["stop"]:
            raise StopIteration
        if self.n == 64:
            return res(i, "o"), res(i)
        return res(i, "o" if self.n == 61 else "x")

    def __call__(self, *a, **k):
        return fn("_", self)(*a, **k)

    def __str__(self):
        return res(op("_(_)", str, self))

    def __dir__(self):
        return fn("_.__dir__", self)()

    def __repr__(self):
        return "".join(map(chr, op("ascii(_)" if "!a}" in SOURCE[sys._getframe(1).f_lineno - 1] else "repr(_)", self)["t"]))

    def __contains__(self, x):
        return op("_ in _", x, self)["b"]

    def __eq__(self, o):
        if FN[0] in SUGGEST:
            if "in d" in SOURCE[sys._getframe(1).f_lineno - 1]:
                return self is o
            return op("_ == _", self, o)["b"]
        if type(o) is str and o == "__main__":
            return op("_ in _", self, ("__main__", "builtins"))["b"]
        if type(o) is str and o == "builtins":
            return False
        return res(op("_ == _", *((o, self) if type(o) is tuple else (self, o))))

    def __getitem__(self, i):
        if type(i) is slice and i.start is None:
            return res(op("_[:_]", self, i.stop))
        return res(op("_[_:]", self, i.start) if type(i) is slice else op("_[_]", self, i))

    def __neg__(self):
        return res(op("-_", self))
    __hash__ = object.__hash__
    __ne__ = binary("_ != _", "b")[0]
    __lt__ = binary("_ < _", "b")[0]
    __ge__ = binary("_ >= _", "b")[0]
    __add__, __radd__ = binary("_ + _")
    __sub__, __rsub__ = binary("_ - _")

    def __iadd__(self, o):
        return res(op("_ += _" if FN[0] == "init" else "_ + _", self, o))
    __mul__, __rmul__ = binary("_ * _")
    __floordiv__, __rfloordiv__ = binary("_ // _")


PENDING = []


def module_of(o):
    """A property that raises AttributeError makes Python ask __getattr__ again: that must not be a second step."""
    try:
        return o.__getattr__("__module__")
    except AttributeError as e:
        PENDING.append(e)
        raise


def obj(n):
    if n not in OBJ:
        OBJ[n] = type.__call__(Meta, "Fake", (Fake,), {"__slots__": (), "__module__": property(module_of)})(n)
    return OBJ[n]


def seq(k, l):
    r = [k, len(l)]
    for x in l:
        e = enc(x)
        r += [len(e)] + e
    return r


def enc(v):
    if v is None:
        return [0]
    if v is True or v is False:
        return [1, int(v)]
    if type(v) is int:
        return [2, v]
    if type(v) is str:
        return [3] + T(v)
    if type(v) is tuple:
        return seq(5, v)
    if type(v) is list:
        return seq(6, v)
    if type(v) is dict:
        return [8] + [x for k, y in v.items() for e in (enc(k), enc(y)) for x in [len(e)] + e]
    for n, c in CONST.items():
        if v is c:
            return [9, n]
    if v is type(None):
        return [7, -1]
    if isinstance(v, Fake):
        return [4, v.n]
    if isinstance(v, types.GeneratorType):
        GEN.append(v)
        return [4, 50]
    if isinstance(v, Meta):
        return [7, next(n for n, o in OBJ.items() if type(o) is v)]
    return [7, -2]


def dec(e):
    k = e[0]
    if k == 0:
        return None
    if k == 1:
        return bool(e[1])
    if k == 2:
        return e[1]
    if k == 3:
        return "".join(map(chr, e[1:]))
    if k == 4:
        return obj(e[1])
    if k == 7:
        return type(None) if e[1] == -1 else type(obj(e[1]))
    if k == 9:
        return CONST[e[1]]
    r, i = [], 2 if k in (5, 6) else 1
    while i < len(e):
        r.append(dec(e[i + 1:i + 1 + e[i]]))
        i += 1 + e[i]
    return tuple(r) if k == 5 else r if k == 6 else dict(zip(r[::2], r[1::2]))


def fn(name, *first, kw=None, field="o", void=False):
    """A call that is a step. `kw` names the keywords that are given one by one; what else there is goes into `**_`."""
    def f(*a, **k):
        a = first + a
        names = ["_"] * (len(a) - (len(first) if name.startswith("_") else 0)) + [f"{n}=_" for n in k if kw is None or n in kw]
        vals = list(a) + [k[n] for n in k if kw is None or n in kw]
        if kw is not None:
            names.append("**_")
            vals.append({n: v for n, v in k.items() if n not in kw})
        i = op(f"{name}({', '.join(names)})", *vals)
        if name in ("_.rstrip", "_.strip"):
            return "".join(map(chr, i["t"]))
        if name == "_" and not k and len(a) == 1 and "c" in i:
            return obj(60)
        return i["b"] if field == "b" else None if void else res(i)
    f.__name__ = name
    return f


class Names:
    """A module or class of which each use is a step."""
    def __init__(self, name, calls=(), values=(), **more):
        self.__dict__.update(more)
        self.name, self.calls, self.values, self.__name__ = name, calls, values, name

    def __getattr__(self, a):
        if a in self.calls:
            return fn(f"{self.name}.{a}")
        assert a in self.values, (self.name, a)
        return res(op(f"{self.name}.{a}"))

    def __call__(self):
        return res(op(f"{self.name}()"))


SYS = Names("sys", ["exception", "_getframe"], ["stderr", "__stderr__", "last_exc", "last_type", "last_value", "last_traceback"])
SS = Names("StackSummary", ["from_list", "extract", "_extract_from_extended_frame_gen"])
def safe_string(value, what, **k):
    if k:
        assert k == {"func": repr}
        return res(op("_safe_string(_, _, func=repr)", value, what))
    return res(op("_safe_string(_, _)", value, what))


def indent(t, ind, pred):
    assert pred("") is True
    return res(op("textwrap.indent(_, _, lambda line: True)", t, ind))


def warn(m, cat, stacklevel):
    assert cat is DeprecationWarning
    op("warnings.warn(_, DeprecationWarning, stacklevel=_)", m, stacklevel)


def get_attr(o, n, *d):
    assert o is SYS and n == "tracebacklimit" and d == (None,)
    return res(op("getattr(sys, 'tracebacklimit', None)"), "m")


BASE = {
    "linecache": Names("linecache", ["getline", "_getline_from_code", "lazycache", "checkcache"]), "textwrap": Names("textwrap", ["dedent"], indent=indent),
    "itertools": Names("itertools", ["islice"]), "collections": Names("collections", ["deque"]), "warnings": Names("warnings", warn=warn), "getattr": get_attr,
    "set": lambda: obj(51), **{n: fn(n) for n in ["range", "tuple", "len", "next", "FrameSummary", "_get_code_position"]},
    "_colorize": Names("_colorize", ["get_theme", "can_colorize"]), "sys": SYS, "StackSummary": SS,
    "isinstance": lambda o, c: op(f"isinstance(_, {c.__name__})", o)["b"], "hasattr": lambda o, n: op(f"hasattr(sys, {n!r})")["b"],
    "print": fn("print", void=True), "list": fn("list"), "_safe_string": safe_string,
    **{n: fn(n) for n in ["extract_tb", "print_list", "_walk_tb_with_full_positions", "_parse_value_tb", "TracebackException", "_safe_can_colorize", "print_exception",
                          "format_exception", "_safe_get_theme", "extract_stack", "format_list", "walk_stack"]},
}
NAMES = {"getTheme": "_safe_get_theme", "canColorize": "_safe_can_colorize", "printList": "print_list", "formatList": "format_list", "printTb": "print_tb", "formatTb": "format_tb",
         "extractTb": "extract_tb", "parse": "_parse_value_tb", "printException": "print_exception", "bltin": "_print_exception_bltin", "formatException": "format_exception",
         "formatOnly": "format_exception_only", "safeString": "_safe_string", "finalLine": "_format_final_exc_line", "printExc": "print_exc", "formatExc": "format_exc",
         "printLast": "print_last", "printStack": "print_stack", "formatStack": "format_stack", "extractStack": "extract_stack", "clear": "clear_frames"}
KEYS = {"getTheme": ["force_color", "force_no_color"], "canColorize": ["file"], "printList": [0, "file"], "formatList": [0], "printTb": [0, "limit", "file"], "formatTb": [0, "limit"],
        "extractTb": [0, "limit"], "parse": [0, 0, 0], "printException": [0, "value", "tb", "limit", "file", "chain", "colorize"], "bltin": [0, 1],
        "formatException": [0, "value", "tb", "limit", None, "chain", "colorize"], "formatOnly": [0, "value", "show_group", "colorize"], "safeString": [0, "func"],
        "finalLine": [0, 0, "insert_final_newline", "colorize"], "printExc": ["limit", "file", "chain", None], "formatExc": ["limit", "chain"], "printLast": ["limit", "file", "chain"],
        "printStack": ["f", "limit", "file"], "formatStack": ["f", "limit"], "extractStack": ["f", "limit"], "clear": [0], "fromException": [0, 0, None], "print": [0, "file", "chain", "colorize"]}


FS, STS, TE, CTX = ROOTS["FrameSummary"], ROOTS["StackSummary"], ROOTS["TracebackException"], ROOTS["_ExceptionPrintContext"]


def run_gen(g):
    for v in g:
        op("yield", v)


def walk_stack(f):
    g = ROOTS["walk_stack"](f)
    op("yield", obj(77))
    run_gen(g)


def opts(names, a):
    return {n: v for n, v in zip(names, a) if v is not common}


def extract(k, g, *a):
    STS.extract.__func__(k, g, **opts(["limit", "lookup_lines", "capture_locals"], a))
    run_gen(GEN[-1])


FRAME = {
    "frameInit": lambda s, f, l, n, *a: FS.__init__(s, f, l, n, **opts(["lookup_line", "locals", "line", "end_lineno", "colno", "end_colno", "_code"], a)),
    "frameEq": FS.__eq__, "frameGetitem": FS.__getitem__, "frameIter": lambda s: list(FS.__iter__(s)), "frameRepr": FS.__repr__, "setLines": FS._set_lines,
    "originalLines": FS._original_lines.fget, "dedentedLines": FS._dedented_lines.fget, "line": FS.line.fget, "walkStack": walk_stack,
    "walkTb": lambda t: run_gen(ROOTS["walk_tb"](t)), "walkFull": lambda t: run_gen(ROOTS["_walk_tb_with_full_positions"](t)), "position": ROOTS["_get_code_position"], "extract": extract,
    "extractExt": lambda k, g, *a: STS._extract_from_extended_frame_gen.__func__(k, g, **opts(["limit", "lookup_lines", "capture_locals"], a)), "fromList": lambda l: STS.from_list.__func__(STS, l),
    "stackFormat": lambda s, *a: STS.format(s, **opts(["colorize"], a)), "ctxInit": CTX.__init__, "ctxIndent": CTX.indent,
    "emit": lambda s, g, *a: run_gen(CTX.emit(s, g, **opts(["margin_char"], a))), "note": lambda *a: run_gen(ROOTS["_format_note"](*a)), "excType": TE.exc_type.fget,
    "excTypeStr": TE.exc_type_str.fget, "loadLines": TE._load_lines, "teEq": TE.__eq__, "teStr": lambda s: TE.__str__(s)}


class Star:
    """What is given on with a star."""
    def __init__(self, v):
        self.v = v

    def __iter__(self):
        yield self


class Nt:
    def __eq__(self, o):
        assert o == "nt"
        return op("os.name == 'nt'")["b"]


def suggest_attr(o, n, *d):
    if d:
        assert d == (None,) and n in ("__dict__", "discover")
        return res(op(f"getattr(_, {n!r}, None)", o))
    return res(op("getattr(_, _)", o, n))


def suggest_len(l):
    return len(l) if type(l) is list else op("len(_)", l).get("i", 0)


CLASSES = {types.ModuleType: "ModuleType", types.LazyImportType: "LazyImportType"}
IMPORTLIB = SimpleNamespace(util=Names("importlib.util", ["find_spec"]), machinery=Names("importlib.machinery", [], ["EXTENSION_SUFFIXES"]), resources=Names("importlib.resources", ["files"], readers=SimpleNamespace(
    MultiplexedPath=lambda s: res(op("importlib.resources.readers.MultiplexedPath(*_)", s.v)))))
IMPORTS = {"inspect": SimpleNamespace(getattr_static=fn("getattr_static")), "unicodedata": SimpleNamespace(normalize=fn("normalize")), "importlib.machinery": IMPORTLIB, "importlib.resources.readers": IMPORTLIB}


def importer(name, g=None, *a):
    if g is not M.__dict__:
        return IMPORT(name, g, *a)
    if name == "_suggestions":
        op("import _suggestions")
        return Names("_suggestions", ["_generate_suggestions"])
    return IMPORTS[name]


IMPORT = builtins.__import__
SUGGEST = {
    "isLazy": ROOTS["_is_lazy_import"], "nested": ROOTS["_check_for_nested_attribute"], "hint": ROOTS["_get_cross_language_hint"], "safeDir": ROOTS["_get_safe___dir__"],
    "compute": ROOTS["_compute_suggestion_error"], "findExt": ROOTS["_find_incompatible_extension_module"]}
SUGGEST_BASE = {
    "isinstance": lambda o, c: op(f"isinstance(_, {CLASSES.get(c, c.__name__)})", o)["b"], "getattr": suggest_attr, "len": suggest_len, "list": fn("list"), "sorted": lambda g: res(op("sorted(_)", list(g))),
    "hasattr": lambda o, n: op("hasattr(_, '__get__')", o)["b"] if type(n) is str else op("hasattr(_, _)", o, n)["b"], "importlib": IMPORTLIB, "sys": Names("sys", [], ["meta_path", "path"]),
    "_levenshtein_distance": lambda *a: op("_levenshtein_distance(_, _, _)", *a).get("i", 0), "os": SimpleNamespace(name=Nt(), path=SimpleNamespace(isdir=1)), "pathlib": SimpleNamespace(Path=2),
    "filter": lambda f, l: res(op("filter(os.path.isdir, _)", l)) if f == 1 else 1 / 0, "map": lambda f, l: Star(res(op("map(pathlib.Path, _)", l))) if f == 2 else 1 / 0,
    **{n: fn(n) for n in ["_is_lazy_import", "_check_for_nested_attribute", "_get_safe___dir__", "__import__"]}}


def class_test(what):
    def f(o, c):
        name = "(str, bytes)" if type(c) is tuple and c[1] is bytes else "collections.abc.Sequence" if c is collections.abc.Sequence else c.__name__
        return op(f"{what}(_, {name})", o)["b"]
    return f


def error_string(value, what, *r, **k):
    if k:
        return safe_string(value, what, **k)
    if r:
        return res(op("_safe_string(e, _, _)", what, *r))
    return res(op("_safe_string(_, _)", value, what))


TE_BASE = {
    "collections": SimpleNamespace(abc=collections.abc), "isinstance": class_test("isinstance"), "issubclass": class_test("issubclass"), "len": suggest_len, "getattr": lambda o, n, d: res(op(f"getattr(_, {n!r}, None)", o)),
    "hasattr": lambda o, n: op(f"hasattr(_, {n!r})", o)["b"], "set": lambda: obj(51), "StackSummary": SS, "_safe_string": error_string, "zip": lambda a, b: op("zip(_, _)", a, b) and obj(63),
    "sys": Names("sys", [], ["stdlib_module_names"], flags=Names("sys.flags", [], ["no_site"])), "_MISSING_STDLIB_MODULE_MESSAGES": Names("_MISSING_STDLIB_MODULE_MESSAGES", ["get"]),
    **{n: fn(n) for n in ["_safe_get_theme", "_format_final_exc_line", "_format_note", "_ExceptionPrintContext", "id", "str", "_walk_tb_with_full_positions", "_compute_suggestion_error",
                          "_find_incompatible_extension_module", "_get_cross_language_hint", "TracebackException"]}}
INIT = ["limit", "lookup_lines", "capture_locals", "compact", "max_group_width", "max_group_depth", "save_exc_type", "_seen"]
TES = {"onlyGen": lambda s, g, c, d: run_gen(TE.format_exception_only(s, _depth=d, **opts(["show_group", "colorize"], [g, c]))), "formatGen": lambda s, *a: run_gen(TE.format(s, **opts(["chain", "_ctx", "colorize"], a))),
       "init": lambda s, t, e, b, *a: TE.__init__(s, t, e, b, **opts(INIT, a))}


def te_case(rng):
    f = rng.choice(list(TES))
    ob = lambda: [4, rng.randrange(10)]
    none, yes, no = [0], [1, 1], [1, 0]
    maybe = lambda *v: None if rng.random() < .5 else some(rng, *v)
    args = {"onlyGen": lambda: [ob(), maybe(yes), maybe(yes), [2, rng.choice([0, 0, 1, 2])]], "formatGen": lambda: [ob(), maybe(yes, no), maybe(none), maybe(yes)],
            "init": lambda: [ob(), rng.choice([ob(), ob(), ob(), ob(), none]), rng.choice([ob(), ob(), ob(), ob(), none]), ob(), maybe(none), maybe(no, yes), maybe(), maybe(yes, no), maybe(none), maybe(), maybe(no), maybe(none)]}[f]()
    tape, raises, often = [], rng.choice([.004, .04]), rng.choice([.2, .5, .8])
    for k in range(rng.randrange(20, 110)):
        i = item(rng, raises, lambda rng: ob())
        if "o" in i:
            i.update(t=T(rng.choice(["", "a", "x y"])), stop=rng.random() < .3, b=rng.random() < often, i=rng.choice([0, 0, 1, 2, 3, -1]), m=some(rng, none, none), c=none if f == "init" and rng.random() < .15 else ob())
            if f == "init" and rng.random() < .1:
                i["o"] = none
        tape.append(i)
    return dict(mod="textlibs", fn="tb." + f, args=args, tape=tape + [{"raise": ["ValueError", "end"]}])


def suggest_case(rng):
    f = rng.choice([*SUGGEST, "compute", "compute", "compute"])
    ob = lambda: [4, rng.randrange(10)]
    args = {"isLazy": lambda: [ob(), ob()], "nested": lambda: [ob(), ob(), ob()], "hint": lambda: [ob(), [3, *T(rng.choice([*M._CROSS_LANGUAGE_HINTS, "x", "", "Push"]))]],
            "compute": lambda: [ob(), some(rng, [0]), rng.choice([ob(), ob(), ob(), ob(), [0]])]}.get(f, lambda: [ob()])()
    tape, raises, stop, kind = [], rng.choice([.01, .1]), rng.choice([.03, .15, .5]), rng.randrange(4)
    for k in range(rng.randrange(70)):
        i = item(rng, raises, lambda rng: ob())
        if "o" in i:
            i.update(m=[0] if rng.random() < .8 else ob(), stop=rng.random() < stop, i=rng.choice([751, 40, 41, -1]) if rng.random() < .03 else rng.randrange(9))
            i["c"] = [9, 3] if f == "nested" and rng.random() < .3 else [0] if f == "isLazy" and rng.random() < .2 else ob()
            if f == "hint":
                i["b"] = rng.random() < .3
            if f == "compute" and k == 0:
                i["b"] = rng.random() < .95
            if f == "compute" and k == 2:
                i["b"] = rng.random() < .7
            if f == "compute" and 2 < k < 7 and rng.random() < .8:
                i["b"] = k == 3 + kind
        tape.append(i)
    if f == "findExt" and len(tape) > 7:
        t = {"o": seq(5, [obj(1), ".", obj(2)]), "b": rng.random() < .5}
        tape[5] = {"o": [4, 1], "b": rng.random() < .5}
        for k in (0, 2):
            if rng.random() < .9:
                tape[k]["b"] = True
        if tape[5]["b"] and rng.random() < .1:
            tape[6] = {"raise": ["ValueError", "m"]}
        else:
            tape[7 if tape[5]["b"] else 6] = t
    elif f == "findExt":
        del tape[5:]
    return dict(mod="textlibs", fn="tb." + f, args=args, tape=tape + [{"raise": ["ValueError", "end"]}])


def call(c):
    f, args = c["fn"][3:], c["args"]
    if f in TES:
        return TES[f](*[common if a is None else dec(a) for a in args])
    if f in SUGGEST:
        return SUGGEST[f](*map(dec, args))
    if f in FRAME:
        return FRAME[f](*[common if a is None else dec(a) for a in args])
    pos = [dec(a) for a, k in zip(args, KEYS[f]) if k == 0 or k == 1 and a is not None]
    kw = {k: dec(a) for a, k in zip(args, KEYS[f]) if type(k) is str and a is not None}
    if f == "printExc":
        M.print_exception = fn("print_exception", kw=["limit", "file", "chain"], void=True)
        return M_["print_exc"](*pos, **kw, **dec(args[3]))
    if f == "fromException":
        def make(*a, **k):
            return dec(op("_(_, _, _, *_, **_)", pos[0], *a, k)["o"])
        return ROOTS["TracebackException"].from_exception.__func__(make, pos[1], *map(dec, c["rest"]), **dec(args[2]))
    if f == "print":
        return ROOTS["TracebackException"].print(*pos, **kw)
    if f == "safeString":
        pos.append("".join(map(chr, c["what"])))
    if f == "finalLine":
        return M_[NAMES[f]](*pos, **kw)
    return M_[NAMES[f]](*pos, **kw)


M_ = dict(ROOTS)


def distance(a, b):
    """The distance by its definition."""
    @functools.cache
    def d(i, j):
        if not i or not j:
            return 2 * (i + j)
        x, y = a[i - 1], b[j - 1]
        return min(d(i - 1, j) + 2, d(i, j - 1) + 2, d(i - 1, j - 1) + (0 if x == y else 1 if x.lower() == y.lower() else 2))
    return d(len(a), len(b))


def raising(v):
    if type(v) is dict:
        raise getattr(builtins, v["raise"][0])(v["raise"][1])
    return v


class Val:
    """An object of which the truth and the text are given, and may raise."""
    def __init__(self, d):
        self.d = d

    def __bool__(self):
        return raising(self.d["truth"])

    def __format__(self, spec):
        return "".join(map(chr, raising(self.d["text"])))
    __str__ = None


def syn(o, d):
    s = lambda v: None if v is None else "".join(map(chr, v))
    o.filename, o.lineno, o.end_lineno = d["filename"] and Val(d["filename"]), s(d["lineno"]), s(d["end_lineno"])
    o.text = s(d["text"]) if d["text"] is not None else d.get("no", None)
    o.offset, o.end_offset, o.msg = d["offset"], d["end_offset"], Val(d["msg"])


def run_text(f, c):
    t = "".join(map(chr, c.get("line", c.get("seg", []))))
    if f == "typos":
        return {"ok": typo_run(c, lambda kind, x: next(v for k, v in c[kind] if k == T(x)))}
    if f == "frameText":
        return {"ok": frame_text(c)[0]}
    if f in ("anchors", "show"):
        try:
            if f == "show":
                return {"ok": STS._should_show_carets(None, c["start"], c["stop"], ["".join(map(chr, l)) for l in c["all"]], c["anchors"] and M._Anchors(*c["anchors"]))}
            r = ROOTS["_extract_caret_anchors_from_line_segment"](t)
            assert r is None or r[4:] == ("~", "^")
            return {"ok": r and list(r[:4])}
        except Exception as e:
            return {"ok": type(e).__name__}
    if f == "byte":
        try:
            return {"ok": ROOTS["_byte_offset_to_character_offset"](t, c["offset"])}
        except UnicodeEncodeError as e:
            return {"ok": type(e).__name__}
    if f == "width":
        w = ROOTS["_display_width"]
        carets = ["".join(map(chr, x)) for x in c["carets"]]
        return {"ok": [ROOTS["_str_width"](t[:1] or "\0"), ROOTS["_wlen"](t), w(t), w(t, c["offset"]), [[T(a), T(b)] for a, b in ROOTS["_zip_display_width"](t, carets)]]}
    te = object.__new__(TE)
    syn(te, c)

    def typos():
        if c["typos"]:
            syn(te, c["typos"])
            raising({"raise": c["typos"]["raise"]} if "raise" in c["typos"] else 0)
    te._find_keyword_typos = typos
    th = ["".join(map(chr, x)) for x in c["theme"]]
    theme = SimpleNamespace(traceback=SimpleNamespace(filename=th[0], line_no=th[1], reset=th[2], type=th[3], message=th[4], error_highlight=th[5]))
    old, M._safe_get_theme = M._safe_get_theme, lambda **k: theme if k == ({"force_color": True} if c["color"] else {"force_no_color": True}) else 1 / 0
    out = []
    try:
        for x in te._format_syntax_error("".join(map(chr, c["stype"])), colorize=c["color"]):
            out.append(T(x))
        return {"ok": [out, None]}
    except BaseException as e:
        return {"ok": [out, type(e).__name__]}
    finally:
        M._safe_get_theme = old


def parsed(t):
    """What the model is told about `ast.parse(t)`."""
    span = lambda e: [e.lineno, e.col_offset, e.end_lineno, e.end_col_offset]

    def expr(e):
        if isinstance(e, ast.BinOp):
            return dict(k="binop", a=span(e.left), b=span(e.right))
        if isinstance(e, ast.Subscript):
            return dict(k="subscript", a=span(e.value))
        return dict(k="call", a=span(e.func), named=isinstance(e.func, ast.Name)) if isinstance(e, ast.Call) else dict(k="other")

    def stmt(s):
        n = {ast.Expr: "expr", ast.Return: "ret", ast.Assign: "assign"}.get(type(s))
        if n is None or s.value is None:
            return dict(s="other")
        return dict(s=n, e=expr(s.value), at=span(s.value), targets=[isinstance(x, ast.Name) for x in getattr(s, "targets", [])])
    try:
        return [stmt(s) for s in ast.parse(t).body]
    except Exception as e:
        return {"raise": [type(e).__name__, "~"]}


def expr_of(rng, d=2):
    gap = lambda: rng.choice(["", "", " ", "  ", "\n", " # +(\n", " \\\n ", " # )[é\n\n", "\t"])
    e = lambda: expr_of(rng, d - 1)
    k = rng.randrange(6) if d else 0
    if k == 0:
        return rng.choice(["a", "é", "漢字", "x1", "'(+'", "1", "'é#'", "()"])
    if k == 1:
        return "(" + gap() + e() + gap() + ")"
    if k == 2:
        return e() + gap() + "[" + gap() + e() + gap() + "]"
    if k == 3:
        return e() + gap() + "(" + gap() + e() + gap() + ")"
    return e() + gap() + rng.choice(["+", "-", "**", "//", "@", "<<", "%", "and", "<"]) + gap() + e()


def frame_text(c):
    """The real function, and what `ast.parse` and `iter_graphemes` were asked for."""
    import textwrap
    s = lambda k: None if c[k] is None else "".join(map(chr, c[k]))
    f = SimpleNamespace(filename=s("filename"), name=s("name"), lineno=c["lineno"], end_lineno=c["end_lineno"], colno=c["colno"], end_colno=c["end_colno"], _original_lines=s("original"),
                        _dedented_lines=s("dedented"), line=s("line"), locals={"".join(map(chr, a)): "".join(map(chr, b)) for a, b in c["locals"]})

    def theme(k):
        th = ["".join(map(chr, x)) for x in c[k]]
        return SimpleNamespace(traceback=SimpleNamespace(filename=th[0], line_no=th[1], reset=th[2], frame=th[3], error_highlight=th[4], error_range=th[5]))
    asked, lines, parse, theme_of, zipped = [], [], ast.parse, M._safe_get_theme, M._zip_display_width

    def note(t, *a, **k):
        asked.append(t)
        return parse(t, *a, **k)

    def zipping(l, carets):
        lines.append(l)
        return zipped(l, carets)
    ast.parse, M._zip_display_width = note, zipping
    M._safe_get_theme = lambda **k: theme({"force_color": "theme", "force_no_color": "plain"}[next(k for k, v in k.items() if v is True)])
    try:
        r = T(STS.format_frame_summary(REAL.StackSummary(), f, **({"colorize": True} if c["color"] else {})))
    except Exception as e:
        r = type(e).__name__
    finally:
        ast.parse, M._safe_get_theme, M._zip_display_width = parse, theme_of, zipped
    return r, asked, lines


def source_case(rng):
    import textwrap
    import unicodedata
    pad = " " * rng.choice([0, 0, 2, 4])
    t = rng.choice(["", "", "return ", "x = ", "é = "]) + (lambda e: "f(" + e + ")" if rng.random() < .3 else e)(expr_of(rng)) + rng.choice(["", "", "", "  # c", " + 1"])
    if rng.random() < .25:
        t = "(" + t + rng.choice(["\n"] * 3 + ["+1", " +\n é\n\n", ",\n\t漢"]) * rng.randrange(6) + ")"
    lines = [pad + l for l in (t.splitlines() or [""])]
    n = len(lines)
    places = []
    try:
        places = [(e.lineno, e.end_lineno, e.col_offset, e.end_col_offset) for e in ast.walk(ast.parse("if 1:\n" + "\n".join(lines) if pad else "\n".join(lines))) if isinstance(e, ast.expr)]
        if pad:
            places = [(a - 1, b - 1, c, d) for a, b, c, d in places]
    except Exception:
        pass
    if places and rng.random() < .85:
        a, b, c, d = rng.choice(places)
    else:
        a = rng.randrange(1, n + 1)
        b = rng.randrange(a, n + 1)
        c, d = rng.randrange(0, 12), rng.randrange(0, 16)
    original = "\n".join(lines[a - 1:b])
    if rng.random() < .03:
        original = ""
    k = rng.randrange(1, 50)
    case = dict(filename=T(rng.choice(["f.py", "<stdin-3>", "<stdin-3", "<stdin>", "é"])), name=T(rng.choice(["g", "<module>"])), lineno=k, end_lineno=k + b - a + (rng.random() < .03), colno=rng.choice([None] + [c] * 9),
                end_colno=rng.choice([None] + [d] * 9), original=T(original), dedented=rng.choice([None, [32, 10]]) if rng.random() < .06 else T(textwrap.dedent(original)), line=T(original.splitlines()[0].strip() if original else ""),
                locals=[[T(a), T(b)] for a, b in rng.choice([[], [], [("a", "1"), ("b", "'x\ny'")]])], color=rng.random() < .4,
                theme=[T(x) for x in rng.choice([["", "", "", "", "", ""], ["<f>", "<l>", "<r>", "<n>", "<h>", "<e>"]])], plain=[T(x) for x in rng.choice([["", "", "", "", "", ""], ["(f)", "(l)", "(r)", "(n)", "(h)", "(e)"]])])
    if rng.random() < .03:
        case["lineno"] = None
        if rng.random() < .8:
            case["end_lineno"] = None
    elif rng.random() < .01:
        case["end_lineno"] = None
    _, asked, zipped = frame_text(case)
    return dict(mod="textlibs", fn="tb.frameText", **case, table=[[T(x), parsed(x)] for x in asked], graph=[[T(l), [T(str(g)) for g in unicodedata.iter_graphemes(l)]] for l in zipped], uni=uni(T(t + pad)))


def typo_run(c, ask):
    """The real function; `ask(kind, text)` gives what a parameter gives."""
    import codeop
    import difflib
    import keyword
    import tokenize
    s = lambda v: None if v is None else "".join(map(chr, v))
    te = object.__new__(TE)
    te._is_syntax_error, te.msg, te.filename, te.text = c["is"], s(c["msg"]), s(c["filename"]), s(c["text"])
    te._exc_metadata = c["info"] and (c["info"][0], c["info"][1], s(c["info"][2]))
    te.lineno = None if c["lineno"] is None else str(c["lineno"])
    te.offset = te.end_offset = te.end_lineno = 7
    before = dict(te.__dict__)

    def get(kind, x):
        r = ask(kind, x)
        if isinstance(r, dict) and "raise" in r and "l" not in r:
            raise {"TokenError": tokenize.TokenError}.get(r["raise"][0]) or getattr(builtins, r["raise"][0])("m")
        return r

    def tokens(readline):
        r = get("tokens", readline.__self__.getvalue())
        for name, t, a, b, e, f, l in r["l"]:
            yield SimpleNamespace(type=tokenize.NAME if name else -7, string=s(t), start=(a, b), end=(e, f), line=s(l))
        if "raise" in r:
            raise {"TokenError": tokenize.TokenError}.get(r["raise"][0]) or getattr(builtins, r["raise"][0])("m")

    def opener(name):
        r = get("files", name)
        if r is None:
            raise OSError
        import io
        return io.StringIO(s(r))
    names = [(codeop, "compile_command", lambda t, symbol, flags: get("compile", t) if (symbol, flags) == ("exec", codeop.PyCF_ONLY_AST) else 1 / 0), (tokenize, "generate_tokens", tokens),
             (difflib, "get_close_matches", lambda w, l, n, cutoff: [s(x) for x in get("close", w)] if (l is keyword.kwlist, n, cutoff) == (True, 3, .5) else 1 / 0)]
    old = [(m, n, getattr(m, n)) for m, n, _ in names]
    module, had = sys.modules.get("_suggestions"), "_suggestions" in sys.modules
    sys.modules["_suggestions"] = None if c["suggest"] is None else SimpleNamespace(_generate_suggestions=lambda l, w: s(get("suggest", w)) if l is keyword.kwlist else 1 / 0)
    M.open = opener
    for m, n, f in names:
        setattr(m, n, f)
    try:
        assert TE._find_keyword_typos(te) is None
        return None if te.__dict__ == before else [T(te.text), te.offset, te.end_offset, te.lineno, te.end_lineno, T(te.msg)]
    except Exception as e:
        return type(e).__name__
    finally:
        del M.open
        for m, n, f in old:
            setattr(m, n, f)
        if had:
            sys.modules["_suggestions"] = module
        else:
            del sys.modules["_suggestions"]


def typo_case(rng):
    import codeop
    import difflib
    import io
    import keyword
    import tokenize
    word = lambda: rng.choice(["improt", "x", "fro", "whlie", "ture", "Tru", "esle", "y1", "for", "in", "é", "esync", "deff", "clas", "retrun", "="])
    line = lambda: " " * rng.choice([0, 0, 0, 2]) + " ".join(word() for _ in range(rng.choice([1, 2, 3, 4, 14] if rng.random() < .3 else [1, 2, 3]))) + rng.choice(["", ":", " 1", " (", " # improt", " '"])
    src = "\n".join(line() for _ in range(rng.choice([1, 1, 2, 3]))) + rng.choice(["", "\n"])
    if rng.random() < .03:
        src += " " + "x" * rng.choice([1000, 1010, 1024, 1100])
    some = lambda x: None if rng.random() < .3 else x
    n = src.count("\n") + 1
    c = {"is": rng.random() < .98, "msg": T(rng.choice(["invalid syntax"] * 8 + ["invalid syntax. Perhaps you forgot a comma?", "Perhaps you forgot a comma", "other", ""])),
         "info": rng.choice([None] + [[rng.randrange(-1, n + 1), rng.randrange(5), some(T(src))]] * 9), "lineno": rng.choice([None] + [rng.randrange(-1, n + 2)] * 5 + [n] * 5), "filename": rng.choice([None, [], T("a"), T("a"), T("b")]),
         "text": rng.choice([None] + [T(src)] * 9), "suggest": rng.choice([None, []]), "close": [], "files": [[T("a"), T(src)], [T("b"), None]], "compile": [], "tokens": [], "keywords": [T(k) for k in keyword.kwlist]}
    fake = rng.random() < .5
    err = lambda *n: {"raise": [rng.choice(n), "~"]}

    def ask(kind, x):
        for k, v in c[kind]:
            if k == T(x):
                return v
        if kind == "compile":
            if fake:
                v = err("SyntaxError", "IndentationError") if not c[kind] or rng.random() < .7 else err("ValueError", "OverflowError") if rng.random() < .1 else 0
            else:
                try:
                    v = codeop_compile(x, symbol="exec", flags=codeop.PyCF_ONLY_AST) and 0
                    v = 0
                except Exception as e:
                    v = err(type(e).__name__)
        elif kind == "close":
            v = err("ValueError") if rng.random() < .01 else [T(w) for w in (rng.choices(["for", "", x, "if", "import"], k=rng.randrange(5)) if fake else close(x, keyword.kwlist, n=3, cutoff=.5))]
        elif kind == "suggest":
            v = err("ValueError") if rng.random() < .01 else rng.choice([None, [], T("for"), T("import"), T(x)])
        else:
            v = {"l": []}
            try:
                for t in generate(io.StringIO(x).readline):
                    v["l"].append([t.type == tokenize.NAME, T(t.string), *t.start, *t.end, T(t.line)])
            except Exception as e:
                v["raise"] = [type(e).__name__, "~"]
        c[kind].append([T(x), v])
        return v
    codeop_compile, close, generate = codeop.compile_command, difflib.get_close_matches, tokenize.generate_tokens
    typo_run(c, ask)
    return dict(mod="textlibs", fn="tb.typos", **c)


def segment_case(rng):
    t = expr_of(rng)
    if rng.random() < .15:
        i = rng.randrange(len(t) + 1)
        t = t[:i] + rng.choice(["", "\n", ")", ";", "\x0c", "\u2028", " "]) + t[i + rng.randrange(2):]
    if rng.random() < .5:
        return dict(mod="textlibs", fn="tb.anchors", seg=T(t), parse=parsed(f"(\n{t}\n)"))
    pre, post = rng.choice([("", ""), ("return ", ""), ("return ", ""), ("x = ", ""), ("x = ", ""), ("x = y = ", ""), ("x.y = ", ""), ("  ", " "), ("return ", "  # c"), ("x = ", " + 1"), ("return", ""), ("import ", ""), ("if ", ":")])
    t = "" if rng.random() < .03 else pre + (rng.choice(["f", "g.h", "é"]) + "(" + t + ")" if rng.random() < .6 else t) + post
    lines = t.splitlines() or [t]
    whole = rng.random() < .7
    try:
        v = ast.parse("\n".join(lines)).body[0].value
        start, stop = v.col_offset, v.end_col_offset
    except Exception:
        start, stop = len(pre), len(lines[-1]) - len(post)
    if not whole:
        start, stop = rng.randrange(-3, 12), rng.randrange(-3, 16)
    return dict(mod="textlibs", fn="tb.show", all=[T(l) for l in lines], start=start, stop=stop, anchors=rng.choice([None, None, None, [0, 1, 0, 2]]), parse=parsed("\n".join(lines)))


CHARS = "aab xyz(\u00e9\u0301\u200d\xad\u4e00\u6f22\uff76\u00a1\U0001f600\U0001f468\u1f00\n\f\t\x1a\x1b"


def line_of(rng):
    k = rng.randrange(4)
    r = [ord(rng.choice(CHARS if k else "abc xyz \n")) for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 8, 12]))]
    if rng.random() < .3:
        i = rng.randrange(len(r) + 1)
        r[i:i] = T(rng.choice(["\x1b[31m", "\x1b[m", "\x1b[1;", "\x1b[0;3@@A", "\x1b[\x1b[1m", "\x1b[1\x7f"]))
    return r


def uni(*lines):
    import unicodedata as u
    return [[c, bool(u.combining(chr(c))), u.category(chr(c)), u.east_asian_width(chr(c))] for c in sorted({c for l in lines for c in l or []})]


def syn_of(rng):
    err = lambda: {"raise": [rng.choice(EXCS + ["GeneratorExit"]), "m"]}
    val = lambda: {"truth": err() if rng.random() < .08 else rng.random() < .75, "text": err() if rng.random() < .08 else T(rng.choice(["f.py", "", "a b"]))}
    t = None if rng.random() < .05 else [32] * rng.choice([0, 0, 1, 4]) + line_of(rng) + rng.choice([[], [10], [10, 10]])
    n = len(t or []) + 3
    num = lambda: rng.choice([rng.randrange(-2, n), rng.randrange(1, n), rng.randrange(1, n), rng.randrange(1, n), None if rng.random() < .3 else 1, "x" if rng.random() < .3 else 2])
    return dict(filename=rng.choice([None, val(), val()]), lineno=rng.choice([None, [49], [49], [50]]), end_lineno=rng.choice([None, [49], [49], [50]]), text=t, offset=num(), end_offset=num(), msg=val())


def text_case(rng):
    if rng.random() < .4:
        return segment_case(rng)
    if rng.random() < .4:
        return source_case(rng) if rng.random() < .6 else typo_case(rng)
    f = rng.choice(["byte", "width", "syntax", "syntax"])
    l = line_of(rng)
    if f == "byte":
        if rng.random() < .1:
            l.insert(rng.randrange(len(l) + 1), rng.choice([0xd800, 0xdfff]))
        return dict(mod="textlibs", fn="tb.byte", line=l, offset=rng.choice([None, rng.randrange(-12, 40), rng.randrange(12)]))
    if f == "width":
        import unicodedata
        return dict(mod="textlibs", fn="tb.width", line=l, offset=rng.randrange(-5, 14), uni=uni(l), graphemes=[T(str(g)) for g in unicodedata.iter_graphemes("".join(map(chr, l)))],
                    carets=[[rng.choice([32, 94, 126])] for _ in range(rng.randrange(20))])
    d, e = syn_of(rng), rng.choice([None, None, syn_of(rng)])
    if e and rng.random() < .3:
        e["raise"] = [rng.choice(EXCS + ["SystemExit"]), "m"]
    return dict(mod="textlibs", fn="tb.syntax", **d, typos=e, uni=uni(d["text"], e and e["text"]), stype=T(rng.choice(["SyntaxError", "E"])), color=rng.random() < .5,
                theme=[T(x) for x in rng.choice([["", "", "", "", "", ""], ["<f>", "<l>", "<r>", "<t>", "<m>", "<h>"]])])


def str_enc(k):
    return [3, 4, k]


def run_python(c):
    f = c["fn"][3:]
    if f == "stand":
        t, x = M._shutdown_theme, dec(c["args"][0])
        sh = lambda v: "self" if v is t else T(v) if type(v) is str else [enc(v)]
        return {"ok": [sh(getattr(t, "anything")), sh(t[x]), sh(format(t, "x")), sh(str(t)), sh(t + x), T(repr(M._sentinel))]}
    if f in ("byte", "width", "syntax", "anchors", "show", "frameText", "typos"):
        return run_text(f, c)
    if f == "frameLen":
        return {"ok": FS.__len__(obj(1))}
    if f == "repeat":
        text = {k: REAL.StackSummary.from_list([("f", k, "n", "x")]).format()[0] for k in c["frames"]}
        back = {v: str_enc(k) for k, v in text.items()}
        return {"ok": [back.get(t) or enc(t) for t in REAL.StackSummary.from_list([("f", k, "n", "x") for k in c["frames"]]).format()]}
    if f == "limit":
        frame, limit = sys._getframe(), M.BUILTIN_EXCEPTION_LIMIT if c["limit"] == "b" else c["limit"]
        if c["tb"] is not None:
            sys.tracebacklimit = c["tb"]
        try:
            return {"ok": [x.lineno for x in REAL.StackSummary._extract_from_extended_frame_gen(
                ((frame, (i, i, None, None)) for i in range(c["n"])), limit=REAL.BUILTIN_EXCEPTION_LIMIT if c["limit"] == "b" else limit, lookup_lines=False)]}
        finally:
            if c["tb"] is not None:
                del sys.tracebacklimit
    if f == "lev":
        a, b = ("".join(map(chr, c[k])) for k in "ab")
        d = distance(a, b)
        r = ROOTS["_levenshtein_distance"](a, b, c["max"])
        return {"ok": [r, ROOTS["_substitution_cost"](a[:1] or "\0", b[:1] or "\0"), d if len(a) <= 6 and len(b) <= 6 else 0]}
    LOG.clear(), OBJ.clear(), GEN.clear()
    TAPE[:] = [dict(i) for i in c["tape"]]
    FN[0], base = f, SUGGEST_BASE if f in SUGGEST else TE_BASE if f in TES else BASE
    old = {n: M.__dict__.get(n, common) for n in base}
    M.__dict__.update(base)
    if f in SUGGEST:
        builtins.__import__ = importer
    try:
        r = call(c)
        r = T(r) if f in ("finalLine", "frameRepr") else [enc(x) for x in r] if f == "parse" else None if f in VOID else enc(r)
    except BaseException as e:
        r = [type(e).__name__, str(e)]
    finally:
        FN[0], builtins.__import__ = "", IMPORT
        for n, v in old.items():
            if v is common:
                del M.__dict__[n]
            else:
                setattr(M, n, v)
    return {"ok": [r, [list(x) for x in LOG]]}


VOID = {*TES, "printList", "printTb", "printException", "printExc", "printLast", "printStack", "clear", "print", "frameInit", "setLines", "walkStack", "walkTb", "walkFull", "extract", "ctxInit", "emit", "note", "loadLines"}
EXCS = ["ImportError", "ModuleNotFoundError", "RuntimeError", "RecursionError", "ValueError", "TypeError", "KeyboardInterrupt", "AttributeError"]


def value(rng):
    return rng.choice([[4, rng.randrange(10)]] * 5 + [[0], [1, 0], [1, 1], [2, rng.randrange(-2, 5)], [3], [3, 97, 10], [9, 3]])


def item(rng, raises=.06, values=value):
    if rng.random() < raises:
        return {"raise": [rng.choice(EXCS), "m"]}
    return {"o": values(rng), "b": rng.random() < .6, "t": T(rng.choice(["", "a", "x y", "é\n"])), "stop": rng.random() < .25}


def text(rng):
    return [ord(rng.choice("aAbBcdeé\u0130\u00dfſsK\u212ak_")) for _ in range(rng.choice([0, 1, 2, 3, 3, 4, 5, 6, 6, 9, 12]))]


def some(rng, *vals):
    return rng.choice([[4, rng.randrange(10)]] * 3 + list(vals))


def frame_case(rng):
    f = rng.choice([*FRAME, "setLines", "extractExt", "stackFormat"])
    ob = lambda: [4, rng.randrange(10)]
    maybe = lambda *v: None if rng.random() < .4 else some(rng, *v)
    none, yes, no, num = [0], [1, 1], [1, 0], [2, rng.randrange(-4, 5)]
    args = {
        "frameInit": lambda: [ob(), ob(), some(rng, num), ob(), maybe(yes, no), maybe(none), maybe(none), maybe(none), maybe(), maybe(), maybe()],
        "frameEq": lambda: [ob(), ob()], "teEq": lambda: [ob(), ob()], "frameGetitem": lambda: [ob(), [2, rng.randrange(-6, 6)]], "walkStack": lambda: [some(rng, none)], "walkTb": lambda: [some(rng, none)],
        "walkFull": lambda: [some(rng, none)], "position": lambda: [ob(), some(rng, num, num, [2, -1], [2, 0], [2, 7])], "extract": lambda: [ob(), ob(), maybe(none, num), maybe(yes, no), maybe(yes, no)],
        "extractExt": lambda: [ob(), ob(), maybe(none, num, num, num, [9, 2], [9, 2], [9, 2]), maybe(yes, no), maybe(yes, no)], "stackFormat": lambda: [ob(), maybe(yes)],
        "emit": lambda: [ob(), ob(), maybe(none, [3, 43], [3])], "note": lambda: [ob(), some(rng, [3, 32, 32]), ob()]}.get(f, lambda: [ob()])()
    tape = []
    alike = rng.random() < .7
    for k in range(rng.randrange(40)):
        i = item(rng, .02 if rng.random() < .7 else .1, lambda rng: ob())
        if "o" in i:
            i["c"], i["x"], i["m"] = ob(), ob(), ob()
            i["stop"] = rng.random() < .12
            if f == "frameInit":
                i["x"] = seq(5, ["k%d" % k, obj(3)])
            if f in ("frameEq", "teEq"):
                i["c"] = some(rng, yes, no, yes, none)
            if f in ("frameRepr", "note"):
                i["o"] = some(rng, none, [3, 98], num)
            if f == "setLines":
                i["m"] = none if rng.random() < (.9 if not k else 0 if k in (3, 4) else .2 if k > 2 else .05) else ob()
                i["c"] = ob()
                i["t"] = i["t"] if rng.random() < .5 else []
            if f in ("line", "dedentedLines", "originalLines", "walkStack", "walkTb"):
                i["m"] = some(rng, none) if f != "line" or k != 2 else ob()
            if f == "walkFull":
                i["m"] = some(rng, none)
                i["c"] = seq(5, [rng.choice([None, 1, 2]), 2, rng.choice([None, 3]), 4])
            if f == "extract":
                i["x"] = seq(5, [obj(1), rng.choice([1, None])])
            if f == "extractExt":
                i["m"] = some(rng, none, num, [2, rng.randrange(-3, 4)])
                i["x"] = seq(5, [obj(rng.randrange(9)), tuple(rng.choice([None, 1, 5]) for _ in range(4))])
            if f == "fromList":
                i["x"] = seq(5, [obj(1), rng.choice([1, None]), "a", rng.choice(["x", None])])
            if f == "stackFormat":
                i["c"] = some(rng, *[[3, 97 + k % 26]] * 9, none) if k else ob()
                i["stop"] = rng.random() < .05
                i["o"] = i["m"] = rng.choice([[2, 1]] * (150 if alike else 6) + [[2, 2], [3, 97], none])
            if f in ("excTypeStr", "ctxIndent", "emit"):
                i["o"] = some(rng, [3, 97], [3, *T("builtins")], [3, *T("__main__")]) if f == "excTypeStr" else some(rng, [2, 0], [2, 1], [2, 3])
                i["c"] = some(rng, [3, 32, 32]) if f == "emit" and rng.random() < .3 else ob()
        tape.append(i)
    return dict(mod="textlibs", fn="tb." + f, args=args, tape=tape + [{"raise": ["ValueError", "end"]}])


def gen_case(rng):
    if rng.random() < .04:
        return dict(mod="textlibs", fn="tb.repeat", frames=[k for _ in range(rng.randrange(6)) for k in [rng.randrange(1, 4)] * rng.choice([1, 1, 2, 3, 4, 5, 6, 14, 103])])
    if rng.random() < .04:
        return dict(mod="textlibs", fn="tb.limit", n=rng.randrange(8), tb=rng.choice([None, *range(-2, 18)]), limit=rng.choice([None, "b", "b", *range(-9, 10)]))
    if rng.random() < .2:
        return text_case(rng)
    if rng.random() < .25:
        return te_case(rng)
    if rng.random() < .3:
        return suggest_case(rng)
    if rng.random() < .5:
        return frame_case(rng) if rng.random() < .998 else dict(mod="textlibs", fn="tb.frameLen", args=[[4, 1]])
    k = rng.random()
    if k < .01:
        return dict(mod="textlibs", fn="tb.stand", args=[[4, rng.randrange(9)]])
    if k < .25:
        a, b = text(rng), text(rng)
        if rng.random() < .5:
            b = list(a)
            for _ in range(rng.randrange(4)):
                b[rng.randrange(len(b) + 1):rng.randrange(len(b) + 1)] = text(rng)[:2]
        if rng.random() < .1:
            m = [97] * rng.choice([36, 37, 38, 39, 40, 41])
            i, j = rng.randrange(3), rng.randrange(3)
            a, b = a[:i] + m + a[i:], b[:j] + m + b[j:]
        low = {x: T(chr(x).lower()) for x in a + b}
        return dict(mod="textlibs", fn="tb.lev", a=a, b=b, max=rng.choice([-1, 0, 1, 2, 3, 4, 5, 7, 10, 99]), lower=[[x, l] for x, l in low.items() if l != [x]])
    f = rng.choice(list(KEYS))
    given = value
    if f == "parse":
        given = lambda rng: rng.choice([[9, 3], [9, 3], [0], [4, 1], [4, 2]])
    args = [given(rng) if k in (0, None) or rng.random() < .5 else None for k in KEYS[f]]
    if f in ("parse", "formatOnly", "printException", "formatException", "fromException", "bltin"):
        args[0] = rng.choice([[0], [4, 1], [4, 2], [4, 3]])
    if f == "fromException":
        args[1] = [4, 5]
        rest = [value(rng) for _ in range(rng.randrange(3))]
    if f == "formatOnly" and args[1] is not None:
        args[1] = rng.choice([[4, 2], [4, 3], [0], [9, 3]])
    if f == "print":
        args[0] = [4, 1]
    if f == "clear":
        args[0] = rng.choice([[0], [4, 1], [4, 1], [4, 1]])
    if f in ("printExc", "fromException"):
        args[KEYS[f].index(None) if f == "printExc" else 2] = enc({n: 1 for n in rng.sample(["colorize", "x", "y"], rng.randrange(3))})
    if f == "formatException":
        args[4] = None
    tape = [item(rng) for _ in range(rng.randrange(18))] + [{"raise": ["ValueError", "end"]}]
    c = dict(mod="textlibs", fn="tb." + f, args=args, tape=tape)
    if f == "fromException":
        c["rest"] = rest
    objs = lambda i: i.update(o=[4, rng.randrange(10)]) if "o" in i else None
    names = lambda i: i.update(o=[3] + T(rng.choice(["Foo", "é", ""]))) if "o" in i else None
    if f in ("printException", "formatException") and tape:
        if "o" in tape[0]:
            tape[0]["o"] = seq(5, [None, None]) if rng.random() < .1 else [5, 2, 2, 4, 1, 2, 4, 2]
    if f in ("printException", "formatException", "printStack", "formatStack", "extractStack", "extractTb", "formatTb", "printTb", "formatList", "printList", "print", "formatOnly", "clear"):
        [objs(i) for i in tape[1 if "Exception" in f else 0:]]
    if f == "clear":
        k = 0
        for i in tape:
            if k == 2 and "o" in i and rng.random() < .3:
                i["o"] = [0]
            k = 2 if k < 2 and i.get("raise", [""])[0] in ("RuntimeError", "RecursionError") else (k + 1) % 3
    if f == "parse":
        [names(i) for i in tape if rng.random() < .8]
    if f == "safeString":
        c["what"] = T(rng.choice(["exception", "local", ""]))
        args[0] = [4, 1]
        if args[1] is not None:
            args[1] = rng.choice([[4, 2], [9, 1]])
        [names(i) for i in tape]
    if f == "formatExc":
        for i in tape[1:]:
            if "o" in i:
                i["o"] = seq(6, [rng.choice(["a", "b\n", ""]) for _ in range(rng.randrange(4))])
    if f == "finalLine":
        args[0] = rng.choice([[4, 1], [3, 97], [0]])
        [objs(i) for i in tape[1:]]
        args[1] = rng.choice([[4, 1], [4, 2], [0]])
        if "o" in tape[0]:
            tape[0]["o"] = rng.choice([[3], [3, 98], [3, 98], [4, 4]])
        args[2:] = [rng.choice([None, [1, 0], [1, 1], [4, 7]]) for _ in range(2)]
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
