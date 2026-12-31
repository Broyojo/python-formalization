"""Objects/weakrefobject.c: lean/PyLean/CoreLibs/Wkr against weakref.ref, a subclass of it, weakref.proxy, and the functions PyWeakref_* and PyObject_ClearWeakRefs() by ctypes.

A case has up to three objects with a class of their own, whose special methods log their call and can raise or delete the name of their object, callbacks that run operations or raise, and a list of
operations. An object goes when its name is deleted. An object is told by its number, so that the same weak reference and a new one are two answers; the addresses in a repr() are replaced."""

import ctypes
import operator
import re
import sys
import weakref

import common

O, P = ctypes.py_object, ctypes.c_void_p
A = ctypes.pythonapi


def cfun(name, res, *args):
    f = getattr(A, name)
    f.restype, f.argtypes = res, args
    return f


NewRef = cfun("PyWeakref_NewRef", O, O, O)
NewProxy = cfun("PyWeakref_NewProxy", O, O, O)
IsDead = cfun("PyWeakref_IsDead", ctypes.c_int, O)
GetRef = cfun("PyWeakref_GetRef", ctypes.c_int, O, ctypes.POINTER(P))
GetObject = cfun("PyWeakref_GetObject", P, O)
ClearNoCb = cfun("PyUnstable_Object_ClearWeakRefsNoCallbacks", None, O)
Clear = cfun("PyObject_ClearWeakRefs", None, O)
DecRef = cfun("Py_DecRef", None, P)
ref = weakref.ref
PROXY = (weakref.ProxyType, weakref.CallableProxyType)


class Boom(Exception):
    pass


class Sub(ref):
    __slots__ = ()


class S:
    pass


class Res:
    def __init__(self, t):
        self.t = t


COUNT = {}


def enc(x):
    t = type(x)
    if x is None:
        return "None"
    if x is NotImplemented:
        return "NI"
    if t in PROXY or t is ref or t is Sub:
        return "r%d" % S.ids[id(x)]
    if t is bool:
        return "true" if x else "false"
    if t is int:
        return "i%d" % x
    if t is str:
        return "s" + x
    if t is Res:
        return "res:" + x.t
    if t is float:
        return "res:float"
    if t is bytes:
        return "res:bytes"
    if t is type(iter([])):
        return "res:iter"
    if t is CB:
        return "cb%d" % x.i
    if issubclass(t, Base):
        return "k%d" % x.i
    return "?" + t.__name__


def act(self, m, *args):
    i = self.i
    S.log.append(" ".join([m, "k%d" % i] + [enc(a) for a in args]))
    c = S.cls[i]
    if c["last"] == m:
        S.objs[i] = None
        COUNT.setdefault("(gone in a method)", [0, 0])[0] += 1
        COUNT["(gone in a method)"][1] += 1
    if m in c["bad"]:
        raise Boom(m)


def ans(m):
    return {"str": "S", "int": 7, "index": 3, "float": 1.5, "bytes": b"x"}.get(m) or Res(m)


UN = {"str": str, "neg": operator.neg, "pos": operator.pos, "abs": abs, "invert": operator.invert, "int": int, "float": float, "index": operator.index}
NUM = {"add": operator.add, "sub": operator.sub, "mul": operator.mul, "floordiv": operator.floordiv, "truediv": operator.truediv, "mod": operator.mod, "divmod": divmod, "lshift": operator.lshift,
       "rshift": operator.rshift, "and": operator.and_, "xor": operator.xor, "or": operator.or_, "matmul": operator.matmul}
INP = {n: getattr(operator, "__%s__" % n) for n in ("iadd", "isub", "imul", "ifloordiv", "itruediv", "imod", "ilshift", "irshift", "iand", "ixor", "ior", "imatmul")}
CMP = ("lt", "le", "eq", "ne", "gt", "ge")


class Base:
    __slots__ = ("i",)

    def __init__(self, i):
        object.__setattr__(self, "i", i)

    def __hash__(self):
        act(self, "hash")
        return S.cls[self.i]["hash"]

    def __bool__(self):
        act(self, "bool")
        return S.cls[self.i]["truth"]

    def __contains__(self, v):
        act(self, "contains", v)
        return S.cls[self.i]["truth"]

    def __len__(self):
        act(self, "len")
        return S.cls[self.i]["len"]

    def __getattr__(self, n):
        act(self, "getattr", n)
        return Res("getattr")

    def __setattr__(self, n, v):
        act(self, "setattr", n, v)

    def __delattr__(self, n):
        act(self, "delattr", n)

    def __getitem__(self, k):
        act(self, "getitem", k)
        return Res("getitem")

    def __setitem__(self, k, v):
        act(self, "setitem", k, v)

    def __delitem__(self, k):
        act(self, "delitem", k)

    def __iter__(self):
        act(self, "iter")
        return iter([])

    def __pow__(self, y, *z):
        act(self, "pow", y, *z)
        return Res("pow")

    def __rpow__(self, y, *z):
        act(self, "rpow", y, *z)
        return Res("rpow")

    def __ipow__(self, y, *z):
        act(self, "ipow", y, *z)
        return Res("ipow")


def method(m, n):
    if n == 1:
        def f(self):
            act(self, m)
            return ans(m)
    else:
        def f(self, y):
            act(self, m, y)
            return ans(m)
    return f


for m in [*UN, "bytes", "reversed"]:
    setattr(Base, "__%s__" % m, method(m, 1))
for m in [*NUM, *INP, *CMP, *("r" + m for m in NUM)]:
    setattr(Base, "__%s__" % m, method(m, 2))


def call(self, *a, **k):
    i = self.i
    S.log.append("call k%d t%s" % (i, list(a)) + (" d" + "".join(" %s=%d" % p for p in k.items()) if k else ""))
    c = S.cls[i]
    if c["last"] == "call":
        S.objs[i] = None
    if "call" in c["bad"]:
        raise Boom("call")
    return Res("call")


def nxt(self):
    act(self, "next")
    i = self.i
    l = S.cls[i]["next"]
    if S.nexts[i] < len(l):
        S.nexts[i] += 1
        return l[S.nexts[i] - 1]
    raise StopIteration(5)


def make(i, c):
    d = {"__slots__": ("__weakref__",) if c["wr"] else (), "__module__": c["mod"]}
    if c["call"]:
        d["__call__"] = call
    if c["iter"]:
        d["__next__"] = nxt
    nm = c["nm"]
    if nm[0] != "no":
        def name(self):
            act(self, "name")
            if nm[0] == "raises":
                raise Boom("name")
            return nm[1] if nm[0] == "str" else 5
        d["__name__"] = property(name)
    return type(c["tp"], (Base,), d)(i)


class CB:
    def __init__(self, i):
        self.i = i

    def __repr__(self):
        return "<cb%d>" % self.i

    def __call__(self, r):
        ops, bad = S.cbs[self.i]
        S.log.append("cb%d %s %s" % (self.i, enc(r), "dead" if IsDead(O(r)) else "live"))
        run(ops)
        if bad:
            raise Boom("cb%d" % self.i)
        return 1


def unraisable(u):
    if u.exc_type is not Boom:
        S.log.append("unexpected " + repr(u))
        return
    S.log.append("unraisable Boom %s" % u.err_msg + ("" if u.object is None else " of " + repr(u.object)))


def alive():
    return sorted(S.refs)


def the(n):
    l = alive()
    return S.refs[l[n % len(l)]] if l else None


def dec(x):
    t = x[0]
    if t == "n":
        return None
    if t in "is":
        return x[1]
    if t == "k":
        return S.objs[x[1]]
    if t == "cb":
        return S.cb[x[1]]
    return the(x[1])


def keep(r):
    if type(r) in PROXY or type(r) is ref or type(r) is Sub:
        n = S.ids.get(id(r))
        if n is None or S.refs.get(n) is not r:
            n = S.made
            S.made += 1
            S.ids[id(r)] = n
            S.refs[n] = r
    return enc(r)


def text(t):
    def one(m):
        a = int(m[0], 16)
        for n, r in S.refs.items():
            if id(r) == a:
                return hex(0xB000 + n)
        for i, o in S.addr.items():
            if o == a:
                return hex(0xA000 + i)
        return m[0]
    return re.sub("0x[0-9a-f]+", one, t)


NULL = O()
KNOWN = ("weakly-referenced", "weakref()", "weakref expected", "expected a weakref", "Weakref proxy", "weak object has", "create weak reference", "ref() takes", "__new__ expected", "__init__ expected", "bad argument to internal")


def opt(x):
    return NULL if x is None else O(dec(x))  # in a py_object: ctypes asks a bare proxy for its class


class Skip(Exception):
    pass


def plain(n):
    r = the(n)
    if r is None or type(r) in PROXY:
        raise Skip
    return r


def prox(n):
    r = the(n)
    if r is None or type(r) not in PROXY:
        raise Skip
    return r


def obj(i):
    if S.objs[i] is None:
        raise Skip
    return S.objs[i]


def b(v):
    return "true" if v else "false"


def do(o):
    k, a = o[0], o[1:]
    if k == "mk":
        how, x, cb = a[0], obj(a[1]), a[2]
        if how in ("cref", "cproxy"):
            return keep((NewRef if how == "cref" else NewProxy)(x, opt(cb)))
        return keep({"ref": ref, "sub": Sub, "proxy": weakref.proxy}[how](x, *([] if cb is None else [dec(cb)])))
    if k == "new":
        return keep((Sub if a[0] else ref)(*[dec(x) for x in a[1]], **({"callback": None} if a[2] else {})))
    if k == "bad":
        return keep((weakref.proxy if a[0] == "proxy" else ref)(dec(a[1])))
    if k == "callr":
        return enc(plain(a[0])(*[dec(x) for x in a[1]], **({"a": None} if a[2] else {})))
    if k == "hash":
        return str(hash(plain(a[0])))
    if k == "repr":
        r = the(a[0])
        if r is None:
            raise Skip
        return text(repr(r))
    if k == "cmp":
        r = plain(a[0])
        return enc(getattr(ref, "__%s__" % a[2])(r, dec(a[1])))
    if k == "count":
        return str(weakref.getweakrefcount(obj(a[0])))
    if k == "list":
        return " ".join(enc(r) for r in weakref.getweakrefs(obj(a[0])))
    if k == "cbof":
        return enc(plain(a[0]).__callback__)
    if k == "isdead":
        return b(IsDead(opt(a[0])))
    if k == "getref":
        p = P(1)
        try:
            n = GetRef(opt(a[0]), ctypes.byref(p))
        except (SystemError, TypeError):
            assert not p.value
            raise
        if not n:
            return "0 " + ("NULL" if p.value is None else "?")
        t = "%d k%d" % (n, next(i for i, x in enumerate(S.objs) if x is not None and id(x) == p.value))
        DecRef(p)
        return t
    if k == "getobj":
        p = GetObject(opt(a[0]))
        return "None" if p == id(None) else "k%d" % next(i for i, x in enumerate(S.objs) if x is not None and id(x) == p)
    if k == "nocb":
        ClearNoCb(obj(a[0]))
        return "None"
    if k == "clearbad":
        Clear(NULL if a[0] is None else obj(a[0]))
        return "None"
    if k == "delref":
        l = alive()
        if not l:
            raise Skip
        del S.refs[l[a[0] % len(l)]]
        return "None"
    if k == "delobj":
        if S.objs[a[0]] is None:
            raise Skip
        S.objs[a[0]] = None
        return "None"
    if k in ("rbin", "rpow"):
        y, p = dec(a[0]), prox(a[1])
        return enc(NUM[a[2]](y, p) if k == "rbin" else pow(y, p))
    p = prox(a[0])
    if k == "un":
        return enc(UN[a[1]](p))
    if k == "bin":
        y = dec(a[1])
        if a[2] == "getattr":
            return enc(getattr(p, y))
        if a[2] == "getitem":
            return enc(p[y])
        return enc((NUM.get(a[2]) or INP[a[2]])(p, y))
    if k == "pow":
        return enc(pow(p, dec(a[1]), dec(a[2])))
    if k == "ipow":
        return enc(operator.ipow(p, dec(a[1])))
    if k == "call":
        return enc(p(*a[1], **dict(a[2] or [])))
    if k == "met":
        if type(p) is not weakref.ProxyType:
            raise Skip  # the callable type has no such methods
        return enc((bytes if a[1] == "bytes" else reversed)(p))
    if k == "setattr":
        if a[2] is None:
            delattr(p, dec(a[1]))
        else:
            setattr(p, dec(a[1]), dec(a[2]))
        return "None"
    if k == "pcmp":
        return enc(getattr(operator, a[2])(p, dec(a[1])))
    if k == "bool":
        return b(bool(p))
    if k == "in":
        return b(dec(a[1]) in p)
    if k == "len":
        return str(len(p))
    if k == "setitem":
        if a[2] is None:
            del p[dec(a[1])]
        else:
            p[dec(a[1])] = dec(a[2])
        return "None"
    if k == "iter":
        return enc(iter(p))
    if k == "next":
        try:
            return enc(next(p))
        except StopIteration as e:
            assert e.value is None
            return "stop"
    raise AssertionError(k)


def run(ops):
    for o in ops:
        n = COUNT.setdefault(o[0], [0, 0])
        n[0] += 1
        try:
            t = "-> " + do(o)
            n[1] += 1
        except Skip:
            t = "skip"
            n[0] -= 1
        except Boom as e:
            t = "-> !Boom: %s" % e
        except Exception as e:
            m = str(e)
            m = m[m.find("Objects/"):] if "Objects/" in m else m
            t = "-> !%s: %s" % (type(e).__name__, m if any(x in m for x in KNOWN) else "?")
        S.log.append(o[0] + " " + t)


NAMES = ["K", "Node", "é" * 130, "N" * 250]
ALL = ["hash", "bool", "contains", "len", "getattr", "setattr", "delattr", "getitem", "setitem", "delitem", "iter", "next", "pow", "rpow", "ipow", "call", "name", *UN, "bytes", "reversed", *NUM, *INP, *CMP, *("r" + m for m in NUM)]
KINDS = ["mk"] * 6 + ["new", "bad", "callr", "callr", "hash", "hash", "repr", "repr", "repr", "cmp", "cmp", "cmp", "count", "list", "list", "cbof", "isdead", "getref", "getobj", "nocb", "clearbad", "delref", "delref", "delobj", "delobj"] + \
    ["un", "un", "bin", "bin", "bin", "bin", "rbin", "rbin", "pow", "rpow", "ipow", "call", "met", "setattr", "pcmp", "pcmp", "bool", "in", "len", "setitem", "iter", "next"]


def gen_ops(rng, n, no, ncb, die, k):
    def idx():
        return rng.randrange(8)

    def small():
        return rng.choice([["i", rng.randrange(-2, 5)], ["i", 5], ["n"], ["s", "x"], ["s", "y"]])

    def val():
        r = rng.random()
        return ["r", idx()] if r < 0.5 else ["k", rng.randrange(no)] if k and r < 0.65 else small()

    def cb():
        r = rng.random()
        return ["cb", rng.randrange(ncb)] if ncb and r < 0.5 else ["n"] if r < 0.65 else None

    def maybe(p, x):
        return None if rng.random() < p else x

    ops = []
    for _ in range(n):
        o = rng.choice(KINDS)
        i = rng.randrange(no)
        if o in ("delref", "delobj") and not die:
            continue
        if o == "mk":
            ops.append([o, rng.choice(["ref", "ref", "sub", "proxy", "proxy", "proxy", "cref", "cproxy"]), i, cb()])
        elif o == "new":
            ops.append([o, rng.random() < 0.4, [["k", i], ["n"], ["i", 3], ["i", 4]][:rng.choice([0, 1, 1, 1, 2, 2, 2, 3, 4])], rng.random() < 0.2])
        elif o == "bad":
            ops.append([o, rng.choice(["ref", "proxy"]), val() if rng.random() < 0.5 else ["k", i]])
        elif o == "callr":
            ops.append([o, idx(), [small() for _ in range(rng.choice([0, 0, 0, 0, 1, 2]))], rng.random() < 0.1])
        elif o in ("cmp", "pcmp"):
            ops.append([o, idx(), val(), rng.choice(CMP if o == "pcmp" else CMP + ("eq", "ne") * 4)])
        elif o in ("count", "list", "delobj", "nocb"):
            ops.append([o, i])
        elif o == "clearbad":
            ops.append([o, maybe(0.3, i)])
        elif o in ("isdead", "getref", "getobj"):
            ops.append([o, maybe(0.1, val() if rng.random() < 0.3 else ["r", idx()])])
        elif o == "un":
            ops.append([o, idx(), rng.choice(list(UN))])
        elif o == "bin":
            f = rng.choice([*NUM, *INP, "getattr", "getitem"])
            ops.append([o, idx(), ["s", rng.choice(["x", "é", "zz"])] if f == "getattr" else val(), f])
        elif o == "rbin":
            ops.append([o, ["i", rng.randrange(5)], idx(), rng.choice(list(NUM))])
        elif o == "pow":
            ops.append([o, idx(), val(), val()])
        elif o == "rpow":
            ops.append([o, ["i", rng.randrange(5)], idx()])
        elif o == "ipow":
            ops.append([o, idx(), val()])
        elif o == "call":
            ops.append([o, idx(), [rng.randrange(4) for _ in range(rng.randrange(3))], maybe(0.6, [["a", 1], ["b", 2]][:rng.randrange(1, 3)])])
        elif o == "met":
            ops.append([o, idx(), rng.choice(["bytes", "reversed"])])
        elif o == "setattr":
            ops.append([o, idx(), ["s", "x"], maybe(0.4, val())])
        elif o == "in":
            ops.append([o, idx(), val()])
        elif o == "setitem":
            ops.append([o, idx(), val(), maybe(0.4, val())])
        else:
            ops.append([o, idx()])
    return ops


RESULT = {}


def gen_case(rng):
    no, ncb = rng.randrange(1, 4), rng.randrange(0, 4)
    die = rng.random() < 0.7  # else one method deletes the name of its object, and nothing else does
    cls = []
    for i in range(no):
        tp, mod = rng.choice(NAMES), rng.choice(["m", "a.b", "builtins", "__main__"])
        cls.append({"wr": rng.random() < 0.93, "call": rng.random() < 0.55, "iter": rng.random() < 0.6, "tp": tp, "mod": mod, "full": tp if mod in ("builtins", "__main__") else mod + "." + tp,
                    "nm": rng.choice([["no"], ["no"], ["str", "foo"], ["str", "é"], ["int"], ["raises"]]), "hash": rng.choice([0, 5, -1, -2, 77]), "bad": rng.sample(ALL, 6) if rng.random() < 0.4 else [],
                    "last": "", "truth": rng.random() < 0.5, "len": rng.choice([0, 1, 3, -1]), "next": [4, 6][:rng.randrange(3)]})
    if not die:
        cls[0]["last"], cls[0]["bad"], cls[0]["wr"] = rng.choice(ALL), [], True
        if cls[0]["nm"] == ["raises"]:
            cls[0]["nm"] = ["no"]
    cbs = [[gen_ops(rng, rng.choice([0, 1, 1, 3]), no, ncb, die, die), rng.random() < 0.3] for _ in range(ncb)]
    ops = [["mk", rng.choice(["ref", "proxy", "sub"]), rng.randrange(no), ["cb", rng.randrange(ncb)] if ncb and rng.random() < 0.5 else None] for _ in range(rng.randrange(1, 6))]
    ops += gen_ops(rng, rng.randrange(4, 25), no, ncb, die, die)
    if not die:  # the method that deletes the name is called often
        m = cls[0]["last"]
        ops += [["un", rng.randrange(8), m]] if m in UN else [["bin", rng.randrange(8), ["i", 1], m]] if m in NUM or m in INP or m == "getitem" else [["hash", rng.randrange(8)], ["cmp", rng.randrange(8), ["r", 0], "eq"], ["next", 1], ["bool", 0]]
    else:
        ops.append(["delobj", rng.randrange(no)])
    ops += [["count", i] for i in range(no)] + [["repr", i] for i in range(6)]
    S.cls, S.cbs, S.log, S.nexts = cls, cbs, [], [0] * no
    S.refs, S.ids, S.made = {}, {}, 0
    S.cb = [CB(i) for i in range(ncb)]
    S.objs = [make(i, c) for i, c in enumerate(cls)]
    S.addr = {i: id(o) for i, o in enumerate(S.objs)}
    run(ops)
    out = S.log
    S.log = []
    S.cbs = [[[], False]] * ncb
    S.objs, S.refs = [], {}
    c = {"mod": "corelibs", "fn": "wkr.run", "classes": cls, "cbs": cbs, "ops": ops}
    RESULT[id(c)] = out
    return c


def run_python(c):
    return {"ok": RESULT.pop(id(c))}


if __name__ == "__main__":
    sys.unraisablehook = unraisable
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
