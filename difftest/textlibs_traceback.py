"""Differential test: Lib/traceback.py against lean/PyLean/TextLibs/Tb.

A body runs in a copy of the module whose globals are fakes. Every step that a fake sees, such as a call, an attribute, the truth of an object or its text,
writes a line to a log and takes what it does from a tape. The model runs over the same tape and must give the same outcome and the same log.

Usage: python3 difftest/textlibs_traceback.py --cases 50000 --seed 1
"""

import functools
import importlib.util
import sys
import traceback as REAL

import common

_spec = importlib.util.spec_from_file_location("traceback_under_test", REAL.__file__)
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)

ROOTS = {n: getattr(M, n) for n in dir(M) if callable(getattr(M, n))}
METHODS = {"format", "print", "clear", "reverse", "format_exception_only"}
LOG, TAPE, OBJ = [], [], {}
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


class Fake(metaclass=Meta):
    def __init__(self, n):
        self.__dict__["n"] = n

    def __getattr__(self, name):
        if name in METHODS:
            return fn("_." + name, self)
        return dec(op("." + name, self)["o"])

    def __setattr__(self, name, v):
        op("." + name + "=", self, v)

    def __bool__(self):
        return op("bool", self)["b"]

    def __format__(self, spec):
        return "".join(map(chr, op("str", self)["t"]))

    def __iter__(self):
        return dec(op("iter(_)", self)["o"])

    def __next__(self):
        i = op("next", self)
        if i["stop"]:
            raise StopIteration
        return dec(i["o"])

    def __call__(self, *a, **k):
        return fn("_", self)(*a, **k)

    def __str__(self):
        return dec(op("_(_)", str, self)["o"])


def obj(n):
    if n not in OBJ:
        OBJ[n] = type.__call__(Meta, "Fake", (Fake,), {})(n)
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
        return i["b"] if field == "b" else None if void else dec(i["o"])
    return f


class Names:
    """A module or class of which each use is a step."""
    def __init__(self, name, calls=(), values=(), **more):
        self.__dict__.update(more)
        self.name, self.calls, self.values = name, calls, values

    def __getattr__(self, a):
        if a in self.calls:
            return fn(f"{self.name}.{a}")
        assert a in self.values, (self.name, a)
        return dec(op(f"{self.name}.{a}")["o"])


SYS = Names("sys", ["exception", "_getframe"], ["stderr", "__stderr__", "last_exc", "last_type", "last_value", "last_traceback"])
SS = Names("StackSummary", ["from_list", "extract", "_extract_from_extended_frame_gen"])
BASE = {
    "_colorize": Names("_colorize", ["get_theme", "can_colorize"]), "sys": SYS, "StackSummary": SS,
    "isinstance": lambda o, c: op(f"isinstance(_, {c.__name__})", o)["b"], "hasattr": lambda o, n: op(f"hasattr(sys, {n!r})")["b"],
    "print": fn("print", void=True), "list": fn("list"),
    **{n: fn(n) for n in ["extract_tb", "print_list", "_walk_tb_with_full_positions", "_parse_value_tb", "TracebackException", "_safe_can_colorize", "print_exception",
                          "format_exception", "_safe_string", "_safe_get_theme", "extract_stack", "format_list", "walk_stack"]},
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


def call(c):
    f, args = c["fn"][3:], c["args"]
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


def run_python(c):
    f = c["fn"][3:]
    if f == "stand":
        t, x = M._shutdown_theme, dec(c["args"][0])
        sh = lambda v: "self" if v is t else T(v) if type(v) is str else [enc(v)]
        return {"ok": [sh(getattr(t, "anything")), sh(t[x]), sh(format(t, "x")), sh(str(t)), sh(t + x), T(repr(M._sentinel))]}
    if f == "lev":
        a, b = ("".join(map(chr, c[k])) for k in "ab")
        d = distance(a, b)
        r = ROOTS["_levenshtein_distance"](a, b, c["max"])
        return {"ok": [r, ROOTS["_substitution_cost"](a[:1] or "\0", b[:1] or "\0"), d if len(a) <= 6 and len(b) <= 6 else 0]}
    LOG.clear(), OBJ.clear()
    TAPE[:] = [dict(i) for i in c["tape"]]
    old = {n: M.__dict__.get(n, common) for n in BASE}
    M.__dict__.update(BASE)
    try:
        r = call(c)
        r = T(r) if f == "finalLine" else [enc(x) for x in r] if f == "parse" else None if f in VOID else enc(r)
    except BaseException as e:
        r = [type(e).__name__, str(e)]
    finally:
        for n, v in old.items():
            if v is common:
                del M.__dict__[n]
            else:
                setattr(M, n, v)
    return {"ok": [r, [list(x) for x in LOG]]}


VOID = {"printList", "printTb", "printException", "printExc", "printLast", "printStack", "clear", "print"}
EXCS = ["ImportError", "ModuleNotFoundError", "RuntimeError", "RecursionError", "ValueError", "TypeError", "KeyboardInterrupt", "AttributeError"]


def value(rng):
    return rng.choice([[4, rng.randrange(10)]] * 5 + [[0], [1, 0], [1, 1], [2, rng.randrange(-2, 5)], [3], [3, 97, 10], [9, 3]])


def item(rng, raises=.06, values=value):
    if rng.random() < raises:
        return {"raise": [rng.choice(EXCS), "m"]}
    return {"o": values(rng), "b": rng.random() < .6, "t": T(rng.choice(["", "a", "x y", "é\n"])), "stop": rng.random() < .25}


def text(rng):
    return [ord(rng.choice("aAbBcdeé\u0130\u00dfſsK\u212ak_")) for _ in range(rng.choice([0, 1, 2, 3, 3, 4, 5, 6, 6, 9, 12]))]


def gen_case(rng):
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
