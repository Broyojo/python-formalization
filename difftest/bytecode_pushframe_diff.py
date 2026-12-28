"""Differential test of the instructions that push a frame without a call: SEND_GEN, FOR_ITER_GEN,
LOAD_ATTR_PROPERTY, LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN and CALL_ALLOC_AND_ENTER_INIT.

Each case is a program with one site per instruction, warmed on one object and then fed others:
generators and coroutines that are fresh, suspended, running, finished or that raise, iterators that are no
generators, classes whose `__init__` takes more or fewer arguments, has defaults, raises or returns something,
getters and `__getattribute__` that raise, are replaced or are deleted. The machine is the one of
`bytecode_diff.py`; `quick` cases run on the specialized forms.

Not generated (`refcount-finalizer-order` of `bytecode_diff.py`): a `finally` that prints in a generator that is
dropped while suspended, `def g(): try: yield 1 finally: print('fin')` after one `next`; the machine has no
reference counts and runs no finalizer.
"""

import bytecode_diff as bd
from common import main


def values(r):
    return r.choice(["1", "None", "'s'", "(1, 2)", "-7", "[]", "2.5"])


def gens(r):
    body = ["    got = []"]
    for _ in range(r.randrange(1, 5)):
        body.append("    " + r.choice([
            f"got.append((yield {values(r)}))", f"yield {values(r)}", "yield got", f"x = yield {values(r)}\n    print('x', x)",
            "try:\n        yield 'try'\n    finally:\n        x = 'fin'",
            "try:\n        raise KeyError(1)\n    except KeyError as k:\n        yield repr(k)",
            f"raise ValueError({values(r)})" if r.random() < 0.4 else "yield 'more'",
            "yield from inner(got)", f"return {values(r)}" if r.random() < 0.4 else "yield len(got)"]))
    body.append(f"    return {values(r)}")
    src = "def inner(l):\n    a = yield len(l)\n    print('inner', a)\n    return a\ndef g():\n" + "\n".join(body) + "\n"
    src += "def d(s):\n    r = yield from s\n    print('r', r)\n    yield ('end', r)\n"
    src += "def f(s):\n    out = []\n    for v in s:\n        out.append(v)\n    return out\n"
    src += "def half(s):\n    for v in s:\n        return v\n"
    src += ("def drive(x, vals):\n    out = [next(x)]\n    for v in vals:\n        try:\n            out.append(x.send(v))\n"
            "        except StopIteration as e:\n            out.append(('stop', e.value))\n            break\n    return out\n")
    src += "class It:\n    def __init__(self):\n        self.n = 0\n    def __iter__(self):\n        return self\n"
    src += "    def __next__(self):\n        self.n += 1\n        if self.n > 2:\n            raise StopIteration(self.n)\n        return self.n\n"
    src += "async def co(a):\n    print('co', a)\n    return a\nasync def outer(a):\n    r = await co(a)\n    s = await co([r])\n    return (r, s)\n"
    src += "def run(c):\n    try:\n        c.send(None)\n    except StopIteration as e:\n        return e.value\n"
    src += "def me():\n    for v in x_me:\n        yield v\n"
    for _ in range(r.randrange(4, 8)):
        src += bd.guarded(r.choice([
            "print(f(g()))", "print(list(d(g())))", f"print(drive(d(g()), [{values(r)}, {values(r)}, {values(r)}]))", "print(f(It()))",
            "print(list(d(It())))", "print(f([1, 2]))", "print(list(d((3, 4))))", "x = g()\nprint(half(x))\nprint(f(x))\nprint(f(x))",
            f"print(run(outer({values(r)})))", "print(run(outer(1)))\nprint(run(outer(2)))", "x_me = me()\nprint(f(x_me))",
            "x = d(g())\nprint(next(x))\nx.close()\nprint(list(x))", "print(list(d(d(g()))))", "print(f(d(g())))",
            "x = g()\nprint(half(x))\nprint(list(d(x)))"])) + "\n"
    return src


def attrs(r):
    getter = r.choice(["return self.v", "return (self.v, k)", "raise AttributeError('no')", "raise ValueError(self.v)", "print('get')\n        return [self.v]",
                       "a = self.v\n        b = [a, a]\n        return b", "return self.q"])
    ga = r.choice(["return 'ga:' + n", "return (n, object.__getattribute__(self, 'v'))", "raise AttributeError(n)", "print(n)\n        return n",
                   "return object.__getattribute__(self, n)", "raise KeyError(n)", "x = n\n        return [x, n]"])
    src = f"k = 5\nclass P:\n    def __init__(self, v):\n        self.v = v\n    @property\n    def p(self):\n        {getter}\n"
    src += "    @property\n    def q(self):\n        return ('q', self.v)\n"
    src += r.choice(["", "", "    def __getattr__(self, n):\n        return 'dyn ' + n\n"])
    src += f"class Q:\n    def __init__(self, v):\n        self.v = v\n    def __getattribute__(self, n):\n        {ga}\n"
    src += r.choice(["", "", "    def __getattr__(self, n):\n        return 'dyn ' + n\n"])
    src += "class R(P):\n    pass\nclass S:\n    p = 'cls p'\n    q = 'cls q'\n"
    src += "def f(o):\n    return o.p\ndef h(o):\n    return [o.p, o.q]\n"
    src += "def w(fn, o):\n    out = []\n    for i in range(3):\n        try:\n            out.append(fn(o))\n        except Exception as e:\n            out.append((type(e).__name__, str(e)))\n    return out\n"
    for _ in range(r.randrange(3, 7)):
        src += bd.guarded(r.choice([
            f"print(w({r.choice('fh')}, {r.choice('PQR')}({values(r)})))", f"print(w({r.choice('fh')}, {r.choice('PQ')}({values(r)})))", "print(w(f, S()))",
            "P.p = property(lambda self: 'new')", "P.p = 'plain'", "del P.p", "Q.__getattribute__ = lambda self, n: 'new ' + n", "del Q.__getattribute__",
            "P.p = property(lambda self, a=3: a)", "R.p = property(lambda self: 'R')", "Q.__getattribute__ = lambda self, n, m=2: (n, m)", "print(w(f, 5))"])) + "\n"
    return src


def inits(r):
    n = r.randrange(0, 4)
    ps = ["a", "b", "c"][:n]
    sig = ", ".join(["self"] + ps)
    kind = r.choice(["plain", "plain", "plain", "default", "star", "kwonly"])
    if kind == "default":
        sig += ", d=4"
    if kind == "star":
        sig += ", *d"
    if kind == "kwonly":
        sig += ", *, d=4"
    d = ", self.d" if kind != "plain" else ""
    body = [f"self.{p} = {p}" for p in ps] + (["self.d = d"] if kind != "plain" else [])
    body.append(r.choice(["pass", "pass", "print('init', type(self).__name__)", "raise ValueError('bad')", "return 5", "return None", "self.z = C2(1).y"]))
    src = "class C2:\n    def __init__(self, y):\n        self.y = y\n"
    src += "class C:\n    " + r.choice(["", "__slots__ = ('a', 'b', 'c', 'd', 'z')\n    "]) + f"def __init__({sig}):\n        " + "\n        ".join(body) + "\n"
    src += "    def show(self):\n        return (" + "".join(f"self.{p}, " for p in ps) + d.lstrip(", ") + ")\n"
    src += "class D(C):\n    pass\nclass N:\n    def show(self):\n        return 'N'\nclass W:\n    def __new__(cls, *a):\n        return N()\n"
    m = n if r.random() < 0.8 else r.randrange(0, 5)
    args = ", ".join(values(r) for _ in range(m))
    src += f"def f(c):\n    return c({args}).show()\ndef two(c):\n    return [c({args}).show(), c({args}).show()]\n"
    src += "def w(fn, c):\n    out = []\n    for i in range(3):\n        try:\n            out.append(fn(c))\n        except Exception as e:\n            out.append((type(e).__name__, str(e)))\n    return out\n"
    for _ in range(r.randrange(3, 7)):
        src += bd.guarded(r.choice([
            "print(w(f, C))", "print(w(f, C))", "print(w(two, C))", "print(w(f, D))", "print(w(f, N))", "print(w(f, W))", "C.x = 1", "print(w(f, C2))",
            "C.__init__ = lambda self, *a: print('patched', a)", "D.__init__ = lambda self, *a: None", "print(w(f, lambda *a: C2(a)))"])) + "\n"
    return src


bd.FAMILIES = [gens, attrs, inits]


def gen_case(rng):
    src = rng.choice(bd.FAMILIES)
    fam = src
    text = fam(rng)
    co = bd.mark_iterable_coroutines(compile(text, "<prog>", "exec"))
    table = []
    idx = bd.dump(co, table)
    return dict(mod="bytecode", fn="quick" if rng.random() < 0.75 else "run", codes=table, main=idx, src=text, family=fam.__name__)


if __name__ == "__main__":
    main(gen_case, bd.run_python)
