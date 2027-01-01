"""What becomes of the frame of a generator that is cleared or closed, Objects/genobject.c and Python/frame.c: lean/PyLean/CoreLibs/Gcl against generators, coroutines and asynchronous generators.

A case makes one or two of them from a recipe (kind, arguments, where the body stands, what it does with an exception that is thrown in) and works on them: close(), clear() of the frame object, taking the frame object
and letting it go. After each call the answer, the exception, what was called, the state, the frame of the frame object with all its places, and the arguments that are still alive are compared. A second kind of case
returns from a function whose frame object is held and looks at f_back. The start state in a case is read from another generator made from the same recipe."""

import gc
import importlib.util
import itertools
import subprocess
import sys
import sysconfig
import tempfile
import types
import warnings
import weakref
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_gcl_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_gcl_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_gcl_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
NULL = shim.NULL
COUNT = {}
# The arguments that have died, in this order
died = []
# What the end of a case finalizes reports its exceptions here.
sys.unraisablehook = lambda u: None
log = []


class ExitSub(GeneratorExit):
    pass


XS = [ValueError("a"), KeyError("b"), ExitSub("c"), KeyboardInterrupt("d")]


class Val:
    def __init__(self, n):
        self.n = n


class It:
    """A sub-iterator without close()"""

    def __init__(self, n, bad):
        self.n, self.bad = n, bad

    def __iter__(self):
        return self

    __await__ = __iter__

    def __next__(self):
        return "k"


class ItC(It):
    def close(self):
        log.append("close it%d" % self.n)
        if self.bad is not None:
            raise XS[self.bad]


def token(o):
    if o is NULL:
        return "NULL"
    if o is None:
        return "None"
    if type(o) is Val:
        return "v%d" % o.n
    if isinstance(o, It):
        return "it%d" % o.n
    if type(o) is types.CellType:
        try:
            return "c:" + token(o.cell_contents)
        except ValueError:
            return "c:NULL"
    if type(o) is types.CodeType:
        return "code"
    if type(o) is dict:
        return "dict"
    return type(o).__name__


REACT = {"raise": "raise", "ret": "return 'r'", "retv": "return a0", "yield": "yield 'y'", "pass": "pass"}
CODE = {}


def function(g):
    key = (g["kind"], g["nargs"], tuple(g["extra"]), g["point"], g["react"], g["patch"])
    if key in CODE:
        return CODE[key]
    head = ["x%d = a%d" % (i, i % g["nargs"]) for i in range(len(g["extra"])) if g["extra"][i] == "set"]
    head += ["del a%d" % (g["nargs"] - 1)] if "del" in g["extra"] else []
    head += ["f = lambda: a0"] if "cell" in g["extra"] else []
    way = {"gen": "yield from it", "coro": "await it", "agen": "await it"}[g["kind"]]
    p, r = g["point"], g["react"]
    react = REACT.get(r) or "raise XS[%s]" % r[1:]
    body = {"plain": ["yield 'k'"], "stack": ["print(it, (yield 'k'), it)"], "try": ["try:", "    yield 'k'", "except BaseException as e:", "    log.append('thrown')", "    " + react], "from": [way],
            "fromtry": ["try:", "    " + way, "except BaseException as e:", "    log.append('thrown')", "    " + react], "lambda": [], "run": ["HOOK[0]()"], "end": ["return"]}[p]
    if g["kind"] == "agen" and p in ("try", "fromtry"):
        body[-1] = "    " + {"ret": "return", "retv": "return"}.get(r, react)
    tail = {"gen": ["yield"], "coro": [], "agen": ["yield"]}[g["kind"]]
    ns = {"log": log, "XS": XS, "HOOK": HOOK}
    src = "%sdef body(%s):\n" % ("" if g["kind"] == "gen" else "async ", ", ".join(["a%d" % i for i in range(g["nargs"])] + ["it"])) + "".join("    %s\n" % l for l in head + body + tail)
    exec(src, ns)
    fun = ns["body"]
    if p == "lambda":
        # The compiler sets the bit 8 for the `yield from` of a lambda expression.
        fun = eval("lambda %s: (yield from it)" % ", ".join(["a%d" % i for i in range(g["nargs"])] + ["it"]))
        fun.__code__ = fun.__code__.replace(co_name="body")
    elif g["patch"]:
        # RESUME behind `yield from` or `await` gets the bit 8, which the compiler does not set there.
        code = bytearray(fun.__code__.co_code)
        for i in range(0, len(code), 2):
            if code[i] == 128 and code[i + 1] in (2, 3):
                code[i + 1] |= 8
        fun.__code__ = fun.__code__.replace(co_code=bytes(code))
    CODE[key] = fun
    return fun


HOOK = [None]


def start(case, action):
    """Make the generators of a case, bring them to their places, and call action(gens, refs), within the one that is running if there is one"""
    vals = [Val(i) for i in range(case["vals"])]
    refs = [weakref.ref(v, lambda r, i=i: died.append("v%d" % i)) for i, v in enumerate(vals)]
    gens, inner = [], None
    for g in case["gens"]:
        it = (ItC if g["closes"] else It)(g["it"], g["bad"])
        o = function(g)(*[vals[i] for i in g["args"]], it)
        gens.append(o)
        if g["started"]:
            if g["point"] == "run":
                inner = o
            else:
                try:
                    o.asend(None).send(None) if g["kind"] == "agen" else o.send(None)
                except (StopIteration, StopAsyncIteration):
                    pass
    del vals, it, o
    if inner is None:
        action(gens, refs)
    else:
        HOOK[0] = lambda: action(gens, refs)
        try:
            inner.asend(None).send(None) if type(inner) is types.AsyncGeneratorType else inner.send(None)
        except (StopIteration, StopAsyncIteration):
            pass
        HOOK[0] = None


def exc(e):
    for i, x in enumerate(XS):
        if x is e:
            return "E%d" % i
    return "%s: %s" % (type(e).__name__, e)


def ifr(d):
    return "%d %s %s %s %s [%s] %d %d %d" % (d[0], token(d[1]), token(d[2]), token(d[3]), token(d[4]), ", ".join(map(token, d[5])), d[6], d[7], d[8])


def hooked(code, *a):
    if code.co_name == "body":
        log.append("unwind")


def frame_of(g):
    return g.gi_frame if type(g) is types.GeneratorType else g.cr_frame if type(g) is types.CoroutineType else g.ag_frame


def play(case, res, gens, refs):
    held = [None] * len(gens)
    lost = [False] * len(gens)
    for op in case["ops"]:
        k = op["g"]
        g = gens[k]
        if lost[k]:
            res.append("skip")
            continue
        shim.setprof(None if op["prof"] is None else gens[op["prof"]])
        seq = shim.getprof(g)[1]
        log.clear()
        n = shim.bare(g)[0]
        mem = shim.raw(g, n)
        whole = op["op"] in ("close", "clear") and shim.genstate(g) != 5 and not (held[k] is not None and shim.own(held[k]))
        died.clear()
        # A generator that runs on when an exception is thrown in is not looked at any more: that is the work of the interpreter.
        slow = op["op"] == "close" and shim.genstate(g) == 2 and not case["gens"][k]["patch"]
        c = COUNT.setdefault("%s of a %s, state %d" % (op["op"], case["gens"][k]["kind"], shim.genstate(g)), [0, 0])
        c[0] += 1
        try:
            if op["op"] == "close":
                r = token2(shim.close(g))
            elif op["op"] == "hold":
                if held[k] is None:
                    held[k] = frame_of(g)
                r = "None" if held[k] is None else "frame"
            elif op["op"] == "drop":
                held[k] = None
                r = "None"
            elif held[k] is not None:
                r = token(held[k].clear())
            else:
                r = "no frame"
            c[1] += 1
        except BaseException as e:
            r = "raise " + exc(e)
        # The exceptions let go of the frames that they went through.
        for x in XS:
            x.__traceback__ = x.__context__ = x.__cause__ = None
        r = str(r)
        called = list(log)
        p = shim.getprof(g)
        shim.setprof(None)
        if slow or "thrown" in called or "unwind" in called:
            lost[k] = True
        out = [r, str(called)]
        if not lost[k]:
            out.append("%s +%d" % ("NULL" if p[0] == 0 else "G%d" % op["prof"], p[1] - seq))
        for i, x in enumerate(gens):
            if lost[i]:
                out.append("lost")
                continue
            s = shim.genstate(x)
            t = "S%d %d " % (s, shim.genexc(x)) + (ifr(shim.genframe(x)) if s != 5 else str(shim.bare(x)))
            f = held[i]
            if f is not None:
                t += " / %d %s %d" % (shim.own(f), token(shim.back(f)), gc.is_tracked(f)) + (" " + ifr(shim.objframe(f)) if shim.own(f) else "")
            out.append(t)
        if not lost[k]:
            out.append("memory %d" % (shim.raw(g, n) == mem))
        if not any(lost):
            out.append("alive " + " ".join("v%d" % i for i, r in enumerate(refs) if r() is not None))
            if whole:
                out.append("died " + " ".join(died))
        res.append(" | ".join(out))
    held = None


def token2(r):
    if type(r) is tuple:
        return "%s left %s" % (token(r[0]), exc(r[1]))
    return "r" if type(r) is str and r == "r" else token(r)


def warned(message, *a, **k):
    log.append("warn " + str(message))


def run_ret(case):
    """Functions that call each other, some of them through sorted(), and the innermost one returns."""
    frames, out = {}, []

    def level(i):
        a, b = Val(0), Val(1)
        if case["object"][i]:
            frames[i] = sys._getframe()
        if i == 0:
            out.append(sys._getframe() if case["held"] else None)
            return 0
        if case["via"][i]:
            sorted([i - 1], key=level)
        else:
            level(i - 1)
        if i == 1 and case["held"]:
            f = out.pop()
            d = shim.objframe(f)
            # In between only the frame objects that were there and the one that f_back needs are known.
            b_ = shim.back(f)
            out.append("%d %d %d [%s] %d back %s %d" % (shim.own(f), d[0], d[8], ", ".join(map(token, d[5])), d[7], "NULL" if b_ is NULL else "F%d" % b_.f_locals["i"], gc.is_tracked(f)))
        return 0

    level(len(case["via"]) - 1)
    return {"ok": [out[0] or "None"]}


def run_python(case):
    gc.disable()
    if case["fn"] == "gcl.ret":
        return run_ret(case)
    res = []
    M = sys.monitoring
    old = warnings.showwarning
    if case["tool"]:
        M.use_tool_id(3, "gcl")
        M.register_callback(3, M.events.PY_UNWIND, hooked)
        M.set_events(3, M.events.PY_UNWIND)
    warnings.simplefilter("always")
    warnings.showwarning = warned
    try:
        start(case, lambda gens, refs: play(case, res, gens, refs))
    finally:
        warnings.showwarning = old
        warnings.simplefilter("ignore")
        if case["tool"]:
            M.set_events(3, 0)
            M.free_tool_id(3)
    return {"ok": res}


def gen_case(rng):
    if rng.random() < 0.1:
        n = rng.choice([2, 2, 3, 4])
        return {"mod": "corelibs", "fn": "gcl.ret", "held": rng.random() < 0.8, "via": [False] + [rng.random() < 0.4 for _ in range(n - 1)], "object": [rng.random() < 0.3 for _ in range(n)],
                "fast": ["int", "v0", "v1", "NULL", "NULL", "NULL", "c:dict", "c:dict", "c:function", "c:list"]}
    nv = rng.choice([1, 2, 3])
    gens = []
    run = False
    for k in range(rng.choice([1, 1, 2])):
        kind = rng.choice(["gen", "gen", "gen", "coro", "coro", "agen"])
        started = rng.random() < 0.6
        point = rng.choice({"gen": ["plain", "plain", "plain", "stack", "stack", "try", "from", "fromtry", "lambda", "lambda", "run", "end"], "coro": ["from", "from", "fromtry", "run", "end"], "agen": ["plain", "plain", "stack", "try", "from", "fromtry", "run"]}[kind])
        if point == "run":
            if run or not started:
                point = "from"
            else:
                run = True
        nargs = rng.choice([1, 1, 2, 3])
        extra = [rng.choice(["set", "set", "del", "cell", "no"]) for _ in range(rng.choice([0, 1, 2]))]
        react = rng.choice(["raise", "raise", "ret", "retv", "yield", "pass", "x%d" % rng.randrange(4)])
        if kind == "coro" and react == "yield" or "del" in extra and react == "retv":
            react = "ret"
        if kind == "agen" and react == "retv":
            react = "ret"
        gens.append({"kind": kind, "started": started, "point": point, "nargs": nargs, "args": [rng.randrange(nv) for _ in range(nargs)], "extra": extra, "react": react, "patch": point == "lambda" or point in ("from", "fromtry") and rng.random() < 0.2,
                     "it": k, "closes": rng.random() < 0.7, "bad": rng.choice([None, None, rng.randrange(4)])})
    ops = []
    for k in range(len(gens)):
        if rng.random() < 0.55:
            ops.append({"op": "hold", "g": k})
    ops += [{"op": rng.choice(["close", "close", "clear", "clear", "hold", "drop"]), "g": rng.randrange(len(gens))} for _ in range(rng.choice([1, 2, 3, 5]))]
    for o in ops:
        o["prof"] = rng.choice([None, None, rng.randrange(len(gens))])
    case = {"mod": "corelibs", "fn": "gcl.run", "vals": nv, "tool": rng.random() < 0.2, "gens": gens, "ops": ops}

    def measure(made, refs):
        for g, o in zip(gens, made):
            d = shim.genframe(o)
            g["state"] = shim.genstate(o)
            g["op"], g["arg"], g["first"] = shim.unit(o)
            # A frame that has ended has given its places back.
            g["fast"] = [] if g["state"] == 5 else list(map(token, d[5]))
            g["rest"] = [d[0], token(d[1]), token(d[2]), token(d[3]), token(d[4]), d[6], d[7], d[8]]

    warnings.simplefilter("ignore")
    try:
        start(case, measure)
    except BaseException as e:
        raise AssertionError(case) from e
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
