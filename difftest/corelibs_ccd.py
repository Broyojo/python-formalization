"""The bytes of a code object and what its instructions say, Objects/codeobject.c: lean/PyLean/CoreLibs/Ccd against the C functions.

A case is a new code object, a copy of the code of a function or one with instructions made at random, and things done in a row: the function is called often enough to be specialized, tools of sys.monitoring watch it, and co_code and its
sisters are read. The calls are made while the case is made, since the code as it stands has version numbers that differ from run to run; each step has the code of that moment and what _Py_GetBaseCodeUnit() says of its units."""

import sys
import types
from _opcode_metadata import opmap

import common
from corelibs_cln import build

shim = build("corelibs_cln_shim")
CACHES = shim.caches()
# What an instrumented instruction was: the one with the same name
STRIP = bytearray(256)
for name_, n_ in opmap.items():
    if name_.startswith("INSTRUMENTED_") and n_ < 256:
        STRIP[n_] = opmap.get(name_[13:], 0)
DEOPT = shim.deopt().hex()
COUNT = {}
RESULT = {}
ODD = [0, 0]


def room():
    a = b = 1


ROOM = room.__code__  # with names for *args and **kwargs, which the flags can ask for
SOURCES = [
    "def f(): pass", "def f(): return", "def f(): return None", "def f(): return 1", "def f(): return 'a', None", "def f():\n 'doc'\n return None", "def f():\n 'doc'\n return 7",
    "def f(x=[1]):\n for y in x: len(x)\n", "def f(x=3):\n if x: return x\n return None", "def f(x=0):\n while x < 5: x += 1\n return x", "def f():\n return len([1])", "def f(): return len", "def f():\n return g()",
    "def f():\n g()\n x.a\n return None", "def f(): return x.a", "def f():\n try:\n  return 1 / 0\n except Exception: return\n finally: g()", "def f(): return 300 if g() else None", "f = lambda: None", "f = lambda: 5",
    "def f(): yield 1", "async def f(): return None", "async def f(): yield", "def f():\n import types\n return types.coroutine", "def f(a=1, b=2): return a + b", "def f(a='x', b='y'):\n a + b\n a == b\n return a[0]",
    "def f():\n a, b = 1, 2\n return [a for a in (1, 2)]", "def f():\n with open: pass" , "def f():\n return ...", "def f(x=()):\n for i in x: return None\n return i if x else None", "def f():\n return (yield)",
    "def f(x=1, y=(1, 2)): return x in y", "def f(x=1.5, y=None): return x == y", "def f(x='a', y=b'a'): return x < y", "def f(x=1, y=[1]):\n if y: return x not in y\n return None",
]
FUNCS_AGAIN = 4  # the last ones have a cache entry, the counter, in front of a return
NS = {"g": lambda: 1, "x": types.SimpleNamespace(a=1)}
FUNCS = []
for src in SOURCES:
    ns = {}
    exec(src, ns)
    FUNCS.append(ns["f"])
FUNCS.append(types.FunctionType(FUNCS[0].__code__.replace(co_consts=(None, 1, None)), NS))
# More than 256 constants, so that the argument of LOAD_CONST needs an EXTENDED_ARG
exec("def f(x=0):\n %s\n return 'last'" % "\n ".join("x = 'c%d'" % i for i in range(270)), ns)
LONG = ns["f"]
WHOLE = [c for c in range(1, 233) if c in {c for f in FUNCS for c in f.__code__.co_code[::2]} | {33, 80, 81, 67, 27, 31} and CACHES[c] == 0] + [c for c in range(1, 129) if CACHES[c]]


def made(rng):
    """Instructions at random, each with its cache entries; some entries are not zero. The first one is no return."""
    code = [rng.choice([(27, 0), (80, 7), (81, 0), (128, 0)])]
    code += [(0, 0)] * CACHES[code[0][0]]
    for _ in range(rng.choice([1, 2, 3, 5, 8])):
        r = rng.random()
        if r < 0.5:
            code += [rng.choice([(80, 7), (80, 7), (80, 0), (81, 0), (81, 1), (81, 1), (81, 2), (82, 7), (27, 0)]), (33, 0)]
        elif r < 0.6:
            code += [(67, 1), (81, rng.randrange(3)), (33, 0)]
        else:
            o = rng.choice(WHOLE)
            code += [(o, rng.randrange(256))] + [(0, 0) if rng.random() < 0.7 else rng.choice([(80, 7), (81, 1), (9, 9), (rng.randrange(233, 256), rng.randrange(256))]) for _ in range(CACHES[o])]
            if CACHES[o] and rng.random() < 0.5:
                code += [(33, 0)]
    return bytes(x for u in code for x in u)


def whole(code):
    i = 0
    while i < len(code) // 2:
        i += 1 + CACHES[code[2 * i]]
    return i == len(code) // 2


class Labels:
    def __init__(self):
        self.made = []

    def label(self, b):
        if b is shim.NULL:
            return "-"
        for i, x in enumerate(self.made):
            if x is b:
                return "b%d" % i
        self.made.append(b)
        return "b%d" % (len(self.made) - 1)


def hook(*a):
    pass


M = sys.monitoring
M.use_tool_id(3, "ccd")
for e in (M.events.LINE, M.events.INSTRUCTION, M.events.PY_START, M.events.PY_RETURN, M.events.CALL, M.events.BRANCH_LEFT):
    M.register_callback(3, e, hook)


def play(c, co, f, rng):
    labels, out, last = Labels(), [], None
    c["ops"] = ops = []
    for _ in range(rng.choice([2, 3, 4, 6])):
        k = rng.choice(["run", "watch", "_code", "code", "co_code", "co_code", "co_code", "_co_code_adaptive", "units", "only", "onlyc", "onlyc"])
        if k == "run":
            if f is not None:
                for _ in range(rng.choice([2, 12, 40, 200] if rng.random() < 0.97 else [680])):
                    try:
                        f()
                    except Exception:
                        pass
            continue
        if k == "watch":
            if f is not None:
                M.set_local_events(3, co, rng.choice([0, M.events.LINE, M.events.INSTRUCTION, M.events.PY_RETURN | M.events.CALL, M.events.LINE | M.events.INSTRUCTION | M.events.PY_START, M.events.BRANCH_LEFT]))
                try:
                    f()
                except Exception:
                    pass
            continue
        b, odd = shim.base(co)
        now = shim.raw(co)
        if k in ("only", "onlyc"):
            # No answer: in front of a return stands a cache entry with the number of an instruction whose table this code object does not have. All other numbers are asked.
            if any(b[2 * i + 2:2 * i + 3] == b"!" for i in odd):
                ODD[0] += 1
                continue
            ODD[1] += any(now[j - 2] >= 233 and b[j] == 33 for j in range(2, len(b), 2))
        op = {"op": k, "raw": now.hex(), "base": b.hex(), "how": 0, "lines": None, "per": None}
        if k in ("only", "onlyc", "units"):
            op["lines"], op["per"] = (None if t is None else t.hex() for t in shim.tables(co))
        if k == "units":
            r = " ".join("none" if i in odd else b[2 * i:2 * i + 2].hex() for i in range(len(b) // 2))
        elif k in ("only", "onlyc"):
            r = str(getattr(shim, k)(co))
        else:
            op["how"] = how = rng.choice([0, 0, 0, 0, 1, 2])
            try:
                v = getattr(co, k) if how == 0 and k.lstrip("_").startswith("co_") else shim.call(k, co, how, 0)
                r = labels.label(v) + " " + v.hex()
            except MemoryError as e:
                r = "MemoryError: %s" % e
        n = COUNT.setdefault(k, [0, 0])
        n[0] += 1
        n[1] += not r.startswith("Mem")
        s = shim.cached(co)
        out.append(r + " | " + ("NULL" if s is None else labels.label(s[0])))
        ops.append(op)
    if f is not None:
        M.set_local_events(3, co, 0)
    return out


def gen_case(rng):
    if rng.random() < 0.05:
        flags = sum(1 << rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17]) for _ in range(rng.choice([0, 1, 1, 2, 3])))
        p = rng.choice([None, "-", "old"])
        c = {"mod": "corelibs", "fn": "ccd.pure", "flags": flags, "p": p}
        RESULT[id(c)] = {"ok": list(map(str, shim.pure(ROOM.replace(co_flags=flags), p)))}
        return c
    f = None
    if rng.random() < 0.6:
        old = LONG if rng.random() < 0.02 else rng.choice(FUNCS[-1 - FUNCS_AGAIN:-1]) if rng.random() < 0.15 else rng.choice(FUNCS)
        co = old.__code__.replace()
        f = types.FunctionType(co, NS, "f", old.__defaults__)
    else:
        code = made(rng)
        assert whole(code)
        co = FUNCS[0].__code__.replace(co_code=code, co_consts=tuple(rng.choice([None, None, 1, 0, False, ()]) for _ in range(rng.choice([0, 1, 2, 3]))), co_flags=rng.choice([3, 3, 3, 0x23, 0x83, 0x103, 0x203]))
    if co.co_flags & 0x2a0:
        f = None
    c = {"mod": "corelibs", "fn": "ccd.run", "flags": co.co_flags, "consts": [x is None for x in co.co_consts], "caches": list(CACHES)[:129], "deopt": DEOPT, "strip": STRIP.hex()}
    RESULT[id(c)] = {"ok": play(c, co, f, rng)}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print("not asked", ODD[0], "asked with an entry of 233 or more in front of a return", ODD[1])
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
