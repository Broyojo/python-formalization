"""Python/context.c: lean/PyLean/CoreLibs/Cvar against contextvars, the C functions PyContext_* and PyContextVar_* by ctypes, and the context watchers of _testcapi.

A case is a program. Function 0 runs in a new thread, which has no context at the start; Context.run() calls the others, and one operation runs a function in one more thread. The names and
values are strings, ints, None, variables, contexts and stand-ins that log `__eq__`, `__repr__` and `__hash__`, of which some raise. An object is told by its number, so the same object and a new one
are two answers. The addresses, and hash() and repr() of the strings, are read from the objects and given to the model."""

import _testcapi
import _thread
import contextvars
import ctypes
import re
import sys

import common

O = ctypes.py_object
A = ctypes.pythonapi


def cfun(name, res, *args):
    f = getattr(A, name)
    f.restype, f.argtypes = res, args
    return f


VarNew = cfun("PyContextVar_New", O, ctypes.c_char_p, O)
VarGet = cfun("PyContextVar_Get", ctypes.c_int, O, O, ctypes.POINTER(O))
VarSet = cfun("PyContextVar_Set", O, O, O)
VarReset = cfun("PyContextVar_Reset", ctypes.c_int, O, O)
New = cfun("PyContext_New", O)
Copy = cfun("PyContext_Copy", O, O)
CopyCurrent = cfun("PyContext_CopyCurrent", O)
Enter = cfun("PyContext_Enter", ctypes.c_int, O)
Exit = cfun("PyContext_Exit", ctypes.c_int, O)
Context, ContextVar, Token = contextvars.Context, contextvars.ContextVar, contextvars.Token
MISSING = Token.MISSING


class Boom(Exception):
    pass


class S:
    log, calls, bad, un = [], 0, (), []
    out, keys, vars, toks, ctxs, funs = [], [], [], [], [], []
    ids, read = [-1, -1], [0, 0]
    deep, dropped = False, 0


def call(name, a, b=None):
    S.calls += 1
    S.log.append((name, a, b))
    if S.calls in S.bad:
        raise Boom("#%d" % S.calls)


class Obj:
    def __init__(self, n, h, c):
        self.n, self.h, self.c = n, h, c

    def __eq__(self, other):
        call("eq", self, other)
        return type(other) is Obj and other.c == self.c

    __hash__ = None

    def __repr__(self):
        call("repr", self)
        return "K%d" % self.n


class Name(str):
    def __hash__(self):
        call("hash", self)
        return self.h

    def __repr__(self):
        call("repr", self)
        return "K%d" % self.n


def make(i, h, c, e):
    if not e:
        return Obj(i, h, c)
    r = Name("name")
    r.n, r.h = i, h
    return r


def index(l, v):
    for i, x in enumerate(l):
        if x is v:
            return i
    l.append(v)
    return len(l) - 1


class Fun:
    def __init__(self, n):
        self.n = n

    def __call__(self, *args, **kwds):
        emit("call", [[enc(x) for x in args], [[k, enc(x)] for k, x in kwds.items()]])
        ops, end = S.funs[self.n]
        body(ops)
        if end == "raise":
            raise Boom("f%d" % self.n)
        return dec(end)


def enc(v):
    if v is None or v is NotImplemented:
        return ["n"] if v is None else ["ni"]
    if v is MISSING:
        return ["miss"]
    t = type(v)
    if t is bool:
        return ["b", v]
    if t is int:
        return ["i", str(v)]
    if t is str:
        return ["s", v]
    if t is Obj or t is Name:
        return ["k", v.n]
    if t is ContextVar:
        return ["v", index(S.vars, v)]
    if t is Token:
        return ["t", index(S.toks, v)]
    if t is Context:
        return ["c", index(S.ctxs, v)]
    if t is Fun:
        return ["f", v.n]
    if t is tuple:
        return ["p"] + [enc(x) for x in v]
    return ["?", t.__name__]


def pick(l, n):
    return l[n % len(l)] if l else None


def dec(j):
    k = j[0]
    if k == "n":
        return None
    if k == "miss":
        return MISSING
    if k == "i":
        return int(j[1])
    if k == "s":
        return j[1]
    if k == "k":
        return S.keys[j[1]]
    if k == "f":
        return Fun(j[1])
    if k.endswith("last"):
        l = {"v": S.vars, "t": S.toks, "c": S.ctxs}[k[0]]
        return l[-1] if l else None
    return pick({"v": S.vars, "t": S.toks, "c": S.ctxs}[k], j[1])


def text(t):
    def one(m):
        for i, c in enumerate(S.ctxs):
            if id(c) == int(m[1], 16):
                return "<_contextvars.Context object at C%d>" % i
        return "an unknown context"

    return re.sub(r"<_contextvars\.Context object at 0x([0-9a-f]+)>", one, t)


def unraisable(u):
    m = re.fullmatch(r"(.* callback for )(.*)", u.err_msg)
    S.un.append(["%s: %s" % (type(u.exc_value).__name__, u.exc_value), m[1] + "%R", "C" if m[2].startswith("<_contextvars.Context object at 0x") else m[2]])


def flush():
    log = [[f, enc(a), enc(b)] for f, a, b in S.log]
    sw = []
    for i in (0, 1):
        l = _testcapi.get_context_switches(i)
        sw.append([enc(x) for x in l[S.read[i]:]])
        S.read[i] = len(l)
    un, S.un, S.log = S.un, [], []
    return [log, *sw, un]


def emit(name, r):
    S.out.append([name, r, *flush()])


class Skip(Exception):
    pass


def need(v, t):
    if type(v) is not t:
        raise Skip
    return v


def cget(v, *d):
    r = O()
    VarGet(v, d[0] if d else O(), ctypes.byref(r))
    return ["null"] if not r else enc(r.value)


def watch(kind):
    if kind < 2 and S.ids[kind] != -1:
        raise Skip
    i = _testcapi.add_context_watcher(kind)
    if kind < 2:
        S.ids[kind], S.read[kind] = i, 0
    return i


def unwatch(i):
    _testcapi.clear_context_watcher(int(i))
    for k in (0, 1):
        if S.ids[k] == int(i):
            S.ids[k], S.read[k] = -1, 0


def thread(n):
    lock = _thread.allocate_lock()
    lock.acquire()
    fail = []

    def go():
        try:
            body(S.funs[n][0])
        except BaseException as e:
            fail.append(e)
        finally:
            lock.release()

    _thread.start_new_thread(go, ())
    lock.acquire()
    if fail:
        raise SystemExit(repr(fail))


vals = lambda l: [dec(x) for x in l]
kws = lambda l: {k: dec(x) for k, x in l}
C = lambda j: need(dec(j), Context)
V = lambda j: need(dec(j), ContextVar)
K = lambda j: need(dec(j), Token)
OPS = {
    "var": lambda a, k: enc(ContextVar(*vals(a), **kws(k))),
    "cvar": lambda n, d: enc(VarNew(bytes(n), vals(d)[0] if d else O())),
    "get": lambda v, a: enc(V(v).get(*vals(a))),
    "cget": lambda v, a: cget(dec(v), *vals(a)),
    "set": lambda v, x: enc(V(v).set(dec(x))),
    "cset": lambda v, x: enc(VarSet(dec(v), dec(x))),
    "reset": lambda v, t: enc(V(v).reset(dec(t))),
    "creset": lambda v, t: enc(None if VarReset(dec(v), dec(t)) == 0 else 1),
    "vname": lambda v: enc(V(v).name),
    "hash": lambda v: enc(hash(V(v))),
    "vrepr": lambda v: ["str", text(repr(V(v)))],
    "tnew": lambda a, k: enc(Token(*vals(a), **kws(k))),
    "trepr": lambda t: ["str", text(repr(K(t)))],
    "tvar": lambda t: enc(K(t).var),
    "told": lambda t: enc(K(t).old_value),
    "tenter": lambda t: enc(K(t).__enter__()),
    "texit": lambda t, a, b, c: enc(K(t).__exit__(dec(a), dec(b), dec(c))),
    "miss": lambda: enc(Token.MISSING),
    "mrepr": lambda: ["str", repr(Token.MISSING)],
    "ctx": lambda a, k: enc(Context(*vals(a), **kws(k))),
    "cnew": lambda: enc(New()),
    "current": lambda: enc(contextvars.copy_context()),
    "ccurrent": lambda: enc(CopyCurrent()),
    "copy": lambda c: enc(C(c).copy()),
    "ccopy": lambda c: enc(Copy(dec(c))),
    "item": lambda c, k: enc(C(c)[dec(k)]),
    "has": lambda c, k: enc(dec(k) in C(c)),
    "cxget": lambda c, a: enc(C(c).get(*vals(a))),
    "len": lambda c: enc(len(C(c))),
    "iter": lambda c: [enc(x) for x in list(iter(C(c)))],
    "keys": lambda c: [enc(x) for x in list(C(c).keys())],
    "values": lambda c: [enc(x) for x in list(C(c).values())],
    "items": lambda c: [enc(x) for x in list(C(c).items())],
    "eq": lambda a, b: enc(C(a) == dec(b)),
    "ne": lambda a, b: enc(C(a) != dec(b)),
    "slt": lambda a, b: enc(Context.__lt__(C(a), dec(b))),
    "seq": lambda a, b: enc(Context.__eq__(C(a), dec(b))),
    "sne": lambda a, b: enc(Context.__ne__(C(a), dec(b))),
    "run": lambda c, a, k: enc(C(c).run(*vals(a), **kws(k))),
    "enter": lambda c: enc(None if Enter(dec(c)) == 0 else 1),
    "exit": lambda c: enc(None if Exit(dec(c)) == 0 else 1),
    "watch": lambda k: enc(watch(k)),
    "unwatch": lambda i: enc(unwatch(i)),
    "thread": lambda f: enc(thread(f)),
}
COUNT = {}


def one(name, args):
    try:
        return OPS[name](*args)
    except Skip:
        return ["skip"]
    except RecursionError:
        S.deep = True
        return ["deep"]
    except (LookupError, Boom, TypeError, ValueError, RuntimeError) as e:
        if type(e) in (KeyError, LookupError) and len(e.args) == 1 and type(e.args[0]) is not str:
            return ["arg", type(e).__name__, enc(e.args[0])]
        return ["raise", type(e).__name__, text(str(e))]


def body(ops):
    for name, *args in ops:
        r = one(name, args)
        k = COUNT.setdefault(name, [0, 0])
        k[0] += 1
        k[1] += type(r[0]) is not str or r[0] not in ("skip", "raise", "arg") if r else 1
        emit(name, r)


NAMES = ["x", "y", "", "it's", "\u00e9t\u00e9", "a\nb", "request_id"]
RESULT = {}


def gen_ops(rng, i, nf, nk):
    val = lambda: rng.choice([["i", str(rng.randrange(4))], ["i", str(rng.randrange(4))], ["n"], ["s", rng.choice(NAMES)], ["k", rng.choice(nk[0])] if nk[0] else ["n"], ["v", rng.randrange(6)], ["c", rng.randrange(6)], ["miss"]])
    var = lambda: ["v", rng.randrange(5)]
    ctx = lambda: ["c", rng.randrange(5)]
    odd = lambda f: f() if rng.random() < 0.94 else rng.choice([val, var, ctx, lambda: ["t", rng.randrange(5)]])()
    name = lambda: ["s", rng.choice(NAMES)] if rng.random() < 0.85 or not nk[1] else ["k", rng.choice(nk[1])]
    lots = lambda n, p: [val() for _ in range(n if rng.random() > p else rng.randrange(5))]
    kw = lambda: [[k, val()] for k in rng.sample(["a", "default", "x"], rng.choice([0, 0, 0, 1, 2]))]

    def var_args():
        r = rng.random()
        if r < 0.45:
            return [name()], []
        if r < 0.85:
            return [name()], [["default", val()]]
        if r < 0.9:
            return [odd(val)], [["default", val()]] * rng.randrange(2)
        return [rng.choice([name, val])() for _ in range(rng.randrange(4))], [[k, val()] for k in rng.sample(["default", "defaul", "name", "Default", "zz"], rng.randrange(3))]

    ops = []
    if i == 0:
        for _ in range(rng.randrange(1, 5)):
            ops.append(["var", *var_args()])
        if rng.random() < 0.5:
            ops += [["watch", k] for k in rng.sample([0, 1, 2], rng.randrange(1, 4))]
        ops += [rng.choice([["current"], ["ctx", [], []], ["cnew"], ["ccurrent"]]) for _ in range(rng.randrange(1, 3))]
    names = ["set"] * 9 + ["get"] * 9 + ["reset"] * 4 + ["run"] * (9 if i + 1 < nf else 1) + ["cget", "cset", "creset", "texit", "tenter", "told", "tvar", "trepr", "vrepr", "hash", "vname", "current", "copy", "copy",
        "ccopy", "ccurrent", "cnew", "item", "item", "has", "cxget", "cxget", "len", "iter", "keys", "values", "items", "items", "eq", "eq", "eq", "ne", "seq", "sne", "slt", "enter", "exit", "watch", "unwatch", "ctx", "var", "cvar", "cvar"]
    for _ in range(rng.randrange(3, 14 if i == 0 else 9)):
        o = rng.choice(names) if rng.random() < 0.97 else rng.choice(["tnew", "miss", "mrepr", "watch", "exit"])
        if i + 1 < nf and rng.random() < 0.04:
            ops.append(["thread", rng.randrange(i + 1, nf)])
        elif o == "var":
            ops.append([o, *var_args()])
        elif o == "cvar":
            ops.append([o, list(rng.choice([b"x", b"", b"abc", "\u00e9".encode(), b"\xff"] if rng.random() < 0.3 else [b"x", b"abc"])), lots(rng.randrange(2), 0)[:1]])
        elif o in ("get", "cget"):
            v = var() if o == "get" else odd(var)
            ops.append([o, v, lots(rng.choice([0, 0, 1]), 0.06)[: 1 if o == "cget" else 4]])
        elif o in ("set", "cset"):
            v = odd(var)
            ops.append([o, v, val()])
            if rng.random() < 0.3:
                ops.append(["get", v, []])
            if rng.random() < 0.3:
                ops.append(rng.choice([["reset", v, ["t", -1]], ["creset", v, ["t", -1]], ["texit", ["t", -1], ["n"], ["n"], ["n"]]]))
                ops.append(["get", v, []])
            if rng.random() < 0.2:
                ops += [["current"], [rng.choice(["item", "has", "cxget"]), ["c", -1], v]]
                if ops[-1][0] == "cxget":
                    ops[-1][2] = [v] + lots(rng.choice([0, 1]), 0)
        elif o in ("reset", "creset") and rng.random() < 0.4:
            v = var()
            ops += [["set", v, val()], [o, v, ["t", -1]], ["get", v, []]]
        elif o in ("reset", "creset"):
            ops.append([o, odd(var), ["t", rng.choice([-1, -1, 0, 1, 2, 3])] if rng.random() < 0.93 else val()])
        elif o == "texit":
            ops.append([o, ["t", rng.choice([-1, 0, 1, 2])], val(), val(), val()])
        elif o in ("tenter", "told", "tvar", "trepr"):
            ops.append([o, ["t", rng.randrange(5)]])
        elif o in ("vrepr", "hash", "vname"):
            ops.append([o, var()])
        elif o in ("item", "has") and rng.random() < 0.5:
            v = var()
            ops += [["set", v, val()], ["current"], [o, ["c", -1], v]]
        elif o in ("item", "has"):
            ops.append([o, ctx(), odd(var)])
        elif o == "cxget":
            ops.append([o, ctx(), [odd(var)] + lots(rng.choice([0, 1]), 0.05) if rng.random() < 0.97 else []])
        elif o in ("copy", "ccopy", "len", "iter", "keys", "values", "items", "enter", "exit"):
            if o == "exit" and rng.random() < 0.7:
                ops += [["cnew"], ["enter", ["c", -1]], ["set", var(), val()]]
                ops.append([o, ["c", -1]])
            else:
                ops.append([o, odd(ctx)])
            if o == "copy" and rng.random() < 0.5:
                ops.append(["eq", ["c", rng.randrange(5)], ["c", -1]])
        elif o in ("eq", "ne", "seq", "sne", "slt"):
            ops.append([o, ctx(), odd(ctx)])
        elif o == "run":
            r = rng.random()
            f = ["f", rng.randrange(i + 1, nf)] if i + 1 < nf else val()
            ops.append([o, ctx(), [] if r < 0.04 else [f] + lots(rng.choice([0, 0, 1, 2]), 0), kw() if r > 0.6 else []])
        elif o in ("ctx", "tnew"):
            ops.append([o, lots(0, 0.15), kw() if rng.random() < 0.1 else []])
        elif o == "watch":
            ops += [[o, rng.randrange(3)] for _ in range(1 if rng.random() < 0.9 else 9)]
        elif o == "unwatch" and rng.random() < 0.6:
            ops += [["watch", rng.randrange(2)], ["unwatch", "0"]]
        elif o == "unwatch":
            ops.append([o, str(rng.choice([0, 0, 1, 1, 2, 3, 7, 8, -1, 9]))])
        else:
            ops.append([o])
    return ops


def gen_case(rng):
    n = rng.randrange(1, 7)
    raw = [[str(rng.choice([rng.randrange(-3, 9), rng.randrange(-(2**60), 2**60)])), str(rng.randrange(3)), rng.random() < 0.4] for _ in range(n)]
    nk = ([i for i in range(n) if not raw[i][2]], [i for i in range(n) if raw[i][2]])
    nf = rng.randrange(1, 5)
    end = lambda: "raise" if rng.random() < 0.2 else rng.choice([["n"], ["i", "7"], ["v", 0], ["t", -1], ["c", 1]])
    bad = sorted({rng.randrange(1, 25) for _ in range(rng.choice([1, 2, 5]))}) if rng.random() < 0.3 else []
    funs = [[gen_ops(rng, i, nf, nk), end()] for i in range(nf)]
    if any(o == ["watch", 2] for ops, _ in funs for o in ops):
        # The watcher 2 raises. With an exception pending a watcher must return 0 (Doc/c-api/contextvars.rst:142-146), so here no call of run() raises.
        funs = [[[o for o in ops if o[0] != "run" or not o[2] or o[2][0][0] == "f"], ["n"] if e == "raise" else e] for ops, e in funs]
    for ops, e in funs:
        for l in ops:
            fix(l)
        if e != "raise":
            fix(e)
    S.log, S.calls, S.bad, S.un, S.out = [], 0, (), [], []
    S.vars, S.toks, S.ctxs, S.ids, S.read, S.funs = [], [], [], [-1, -1], [0, 0], funs
    S.keys = [make(i, int(h), int(c), e) for i, (h, c, e) in enumerate(raw)]
    S.bad, S.deep = set(bad), False
    thread(0)
    S.bad = ()
    for i in range(8):
        try:
            _testcapi.clear_context_watcher(i)
        except ValueError:
            pass
    if S.deep:  # a context that has itself as a value, compared: RecursionError, which the entries leave out
        S.dropped += 1
        return None
    c = {"mod": "corelibs", "fn": "cvar.run", "keys": [[str(-2 if int(h) == -1 else int(h)), k, e] for h, k, e in raw], "bad": bad, "funs": funs, "hashes": [[s, str(hash(s))] for s in NAMES + ["abc", "\u00e9"]],
         "reprs": [[s, repr(s)] for s in NAMES + ["abc", "\u00e9"]], "addrv": [str(id(v)) for v in S.vars], "addrt": [str(id(t)) for t in S.toks]}
    RESULT[id(c)] = (c, S.out)
    return c


def fix(l):
    """-1 is the last object, which has a tag of its own."""
    if len(l) == 2 and l[0] in ("t", "c", "v") and type(l[1]) is int:
        if l[1] < 0:
            l[0], l[1] = l[0] + "last", 0
        return
    for x in l:
        if type(x) is list:
            fix(x)


def run_python(c):
    return {"ok": RESULT.pop(id(c))[1]}


if __name__ == "__main__":
    sys.unraisablehook = unraisable
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())}, "left out for RecursionError:", S.dropped)
