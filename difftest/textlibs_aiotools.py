"""Differential test of Lib/asyncio/tools.py.

    python3 difftest/textlibs_aiotools.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiowire.py. What a RemoteUnwinder would give (AwaitedInfo, TaskInfo, CoroInfo, FrameInfo) is made here of the classes of _remote_debugging; no process is attached to. The functions that work on these run as they are, and what they give is turned into tuples. print(), sys.exit(), RemoteUnwinder and the other functions of the module that a function calls are stand-ins that write down the call.
"""

import _remote_debugging as R
import asyncio.tools as M
import sys

import common
import textlibs_aiowire as Y
from textlibs_cpprocess import Mod
from textlibs_aiowire import F, NS, Patch, T, U, X, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
ORDER = []


# ---- the data, as tuples and as the objects of _remote_debugging
def frame(f):
    return f if isinstance(f, str) else R.FrameInfo((f[0], None if f[1] is None else R.LocationInfo((f[1][0], 5, 0, 0)), f[2], None))


def coro(c):
    return R.CoroInfo(([frame(f) for f in c[0]], c[1]))


def task(t):
    return R.TaskInfo((t[0], t[1], [coro(c) for c in t[2]], [coro(c) for c in t[3]]))


def result(r):
    return [R.AwaitedInfo((i, [task(t) for t in l])) for i, l in r]


node = lambda n: (n[0].name, n[1])
back = lambda n: (M.NodeType[n[0]], n[1] if n[0] == "TASK" else "c%d" % n[1])
pairs = lambda d, f=lambda k: k, g=lambda v: v: tuple((f(k), g(v)) for k, v in d.items())
key = lambda k: (isinstance(k, str), k)
texts = lambda l: tuple(l)
nodes = lambda l: tuple(node(n) for n in l)

text = r_("f", "f", "g", "main", "é", "", "a b", "TaskGroup.__aexit__", "x\ny")
file = r_("a.py", "a.py", "", "", "~", "~", "/lib/é.py", "<string>")
line = r_(None, None, (0,), (0,), (1,), (1,), (35,), (-1,), (None,), (10 ** 20,))
name = r_("t", "t", "main", "Task-1", "é", "")


def elem(w, texty=.1):
    return text(w) if w.rng.random() < texty else (file(w), line(w), text(w))


def stack(w, pool, texty):
    """Frames that other stacks have too, so that ways are shared"""
    return tuple(w.rng.choice(pool) if w.rng.random() < .7 else elem(w, texty) for _ in range(w.rng.choice([0, 1, 1, 2, 2, 3])))


def threads(w, strs=.05):
    r = w.rng
    texty = r.choice([0, 0, 0, .15])
    pool = [elem(w, texty) for _ in range(3)]
    ids = [r.choice([i, i, i + 1, 2 ** 47 + i, -i]) if r.random() > strs else r.choice(["", "a", "é"]) for i in range(1, r.choice([2, 3, 4, 5, 6, 7]))]
    mode = r.choice(["down", "down", "down", "any", "other"])
    out = []
    for n, i in enumerate(ids):
        above = ids[:n] if mode == "down" else ids if mode == "any" else [*ids[:n], 99, "x"]
        waits = tuple((stack(w, pool, texty), r.choice(above)) for _ in range(r.choice([0, 1, 1, 1, 2, 3])) if above)
        out.append((i, name(w), tuple((stack(w, pool, texty), r.choice([i, 0, "x"])) for _ in range(r.choice([0, 1, 1, 1, 2]))), waits))
    if r.random() < .5:
        r.shuffle(out)
    if out and r.random() < .1:
        out.append((r.choice(out)[0], name(w), (), ()))
    cut = r.randrange(len(out) + 1)
    return r.choice([((1, tuple(out)),), ((1, tuple(out)), (0, ())), ((7, tuple(out[:cut])), (-2, tuple(out[cut:])), (2 ** 40, ())), ()] + [((1, tuple(out)),)] * 4)


def order(t):
    """The order in which the sets of _task_graph() give their members: a set that is made in the same way gives them in the same order."""
    return tuple((k, tuple(s)) for k, s in M._task_graph(M._index(result(t))[1]).items())


def graph(w):
    r = w.rng
    ids = [1, 2, 3, 4, "a", 5][:r.randrange(1, 7)]
    far = r.random() < .5
    return tuple((i, tuple(dict.fromkeys(r.choice(ids[:n] if far and n else ids) for _ in range(r.randrange(4))))) for n, i in enumerate(ids) if r.random() < .85)


def data(name, f, *fixed, weight=1):
    def outside(w):
        w.op, Y.NOW[0] = name, w
        return Patch()
    F.op(name, f, *fixed, outside=outside, bad=(0,), weight=weight)


def shown(f):
    def g(*a, **k):
        try:
            l = f(*a, **k)
        except M.CycleFoundException as e:
            assert e.args == (e.cycles, e.id2name)
            return "cycle", tuple(map(tuple, e.cycles)), pairs(e.id2name)
        assert type(l) is list and all(type(t) is list for t in l)
        return "trees", tuple(map(tuple, l))
    return g


def tree(n, a, s):
    l, c = M._build_tree(dict(n), [(p, list(t), k) for p, t, k in a], {k: list(v) for k, v in s})
    return pairs(l, node), pairs({k: v for k, v in c.items()}, node, nodes)


ix = lambda t: (lambda n, a, s: (pairs(n), tuple((p, tuple(t), c) for p, t, c in a), pairs(s, g=texts)))(*M._index(result(t)))


class Sign:
    """An object that is no text, with the text that format() gives for it"""
    def __init__(self, t):
        self.t = t

    def __format__(self, spec):
        assert spec == ""
        return self.t


sign = r_((), (), ("T",), ("",), ("\U0001f9f5",), ("(T)",), (None,), (None,), (0,), (True,), (False,), (-7,), (10 ** 20,), (("[1]",),), (("",),))
unsign = lambda e: Sign(e[0]) if isinstance(e, tuple) else e
data("artEntry", lambda e: M._format_stack_entry(frame(e)), lambda w: elem(w, .2))
data("artIndex", ix, threads, weight=3)
data("artGraph", lambda a: pairs(M._task_graph(list(a)), g=lambda s: tuple(sorted(s, key=key))), lambda w: ix(threads(w))[1], weight=2)
data("artFind", lambda g: tuple(map(tuple, M._find_cycles({k: list(v) for k, v in g}))), graph, weight=4)
data("artRows", lambda t: tuple(map(tuple, M.build_task_table(result(t)))), lambda w: threads(w, .02), weight=4)
label_node = lambda w: w.rng.choice([("TASK", w.rng.choice([1, 2, "a"])), ("COROUTINE", w.rng.randrange(1, 4))])


def some_labels(w):
    return tuple({label_node(w): text(w) for _ in range(w.rng.randrange(6))}.items())


data("artRoots", lambda l, k: tuple((n[0].name, n[1] if n[0] is M.NodeType.TASK else n[1]) for n in M._roots({back(n): t for n, t in l}, {back(n): [back(c) for c in v] for n, v in k})), some_labels, lambda w: tuple({label_node(w): tuple(label_node(w) for _ in range(w.rng.randrange(3))) for _ in range(w.rng.randrange(4))}.items()), weight=2)


def spread(name, f, make, weight):
    """An op whose arguments are made together"""
    def run_op(w):
        args = make(w)
        data(name + "_", f, *[(lambda a: lambda w: a)(a) for a in args])
        made = F.OPS.pop(name + "_")
        F.WEIGHTS.pop(name + "_")
        r = made(w)
        w.op = name
        return r
    F.OPS[name], F.WEIGHTS[name] = run_op, weight


def async_args(w):
    t = threads(w)
    return t, sign(w), sign(w), order(t)


def build_args(w):
    n, a, s = ix(threads(w))
    return [n, a, s]


def async_tree(t, te, ce, o):
    k = {**({"task_emoji": unsign(te[0])} if te else {}), **({"cor_emoji": unsign(ce[0])} if ce else {})}
    return shown(M.build_async_tree)(result(t), **k)


spread("artBuild", tree, build_args, 4)
spread("artAsync", async_tree, async_args, 8)

# ---- what is asked, printed or ended
LOOKS = [PermissionError, PermissionError, ProcessLookupError, ProcessLookupError, RuntimeError, RuntimeError, RuntimeError, OSError, UnicodeDecodeError, MemoryError, ValueError, NotImplementedError, KeyboardInterrupt]


def often(w, chance, name, give, exc, told=None):
    """A function of the outside that raises as often as chance says"""
    def f(*a, **k):
        old, w.bad = w.bad, chance
        try:
            return w.call(name, a, {**k, **({"sys.exception()": sys.exception()} if sys.exception() is not None else {})}, give, exc)
        except BaseException as e:
            n = w.rng.randrange(4)
            if told and n and type(e) is not KeyError and not isinstance(e, UnicodeDecodeError):
                e.args = ("m%d" % n,)
                w.script[-1][1][1] = str(e)
                for i in reversed(range(n)):
                    c = RuntimeError("c%d" % i)
                    e_, e.__context__ = e, c
                    e = c
                raise
            raise
        finally:
            w.bad = old
    return f


def out(w):
    sys_ = Mod(w, "sys", {"stderr": some})
    sys_.__dict__["held"] = {"exit": often(w, .9, "sys.exit", None, [SystemExit])}
    answer = r_(*[lambda w: known([X(w)])] * 3, X)
    return Patch((M, "sys", sys_), (M, "print", w.fn("print", None, [OSError, ValueError])), (M, "RemoteUnwinder", w.fn("RemoteUnwinder", lambda w: X(w, {"get_all_awaited_by": meth(answer, LOOKS)}), LOOKS)))


def fun(name, f, *fixed, weight=1, more=lambda w: (), **k):
    def outside(w):
        w.op, Y.NOW[0] = name, w
        p = out(w)
        p.what = (*p.what, *more(w))
        return p
    F.op(name, f, *fixed, outside=outside, bad=(0, 0, 0, .02, .08), weight=weight, **k)


pid = r_(1, 1234, 1234, 1234, 0, -1, None, "12", True, X)
retries = dict(left=("retries",), some={"retries": r_(0, 0, 0, 1, 1, 2, 3, 5, True, False, -1, -7, None, "2", 2.0)})
asked = lambda w: ((M, "get_all_awaited_by", often(w, w.rng.choice([0, .5, .95, .95]), "get_all_awaited_by", r_(lambda w: known([X(w)]), None, X), LOOKS, True)), (M, "exit_with_permission_help_text", often(w, .8, "exit_with_permission_help_text", None, [SystemExit])))
cell = r_("f", "", "main -> g", "é", "x" * 60, 0, 12, -3, 2 ** 47, True)


def row(w):
    r = w.rng
    l = [r.choice([1, 2 ** 40, 140000000000000]), *(r.choice(["f", "", "main -> g", "é", "x" * 60, "0x1f", "Unknown", "y" * 20]) for _ in range(6))]
    if r.random() < .2:
        l[r.randrange(7)] = r.choice([cell(w), None])
    return known(l[:r.choice([7] * 12 + [6, 0])])


table = r_(*[lambda w: known([row(w) for _ in range(w.rng.randrange(4))])] * 6, None)
display = lambda w: ((M, "_get_awaited_by_tasks", w.fn("_get_awaited_by_tasks", r_(X, None), [SystemExit])), (M, "build_task_table", w.fn("build_task_table", table, [AttributeError, TypeError])))
lines = r_(*[lambda w: known([text(w) for _ in range(w.rng.randrange(4))])] * 8, None, ("a", 5), "ab")
CYCLE = M.CycleFoundException


def cyclic(w):
    """build_async_tree(), which finds a cycle in a third of its calls"""
    return often(w, w.rng.choice([0, 0, .9]), "build_async_tree", lambda w: known([lines(w) for _ in range(w.rng.randrange(4))]), [CYCLE])


fun("artAll", M.get_all_awaited_by, pid, weight=.5)
fun("artHelp", M.exit_with_permission_help_text, weight=.3)
fun("artAsk", M._get_awaited_by_tasks, pid, weight=10, more=asked, **retries)
fun("artTable", M.display_awaited_by_tasks_table, pid, weight=5, more=display, **retries)
fun("artTree", M.display_awaited_by_tasks_tree, pid, weight=5, more=lambda w: (*display(w), (M, "build_async_tree", cyclic(w)), (M, "_print_cycle_exception", w.fn("_print_cycle_exception", None, [OSError]))), **retries)


def tell_args(w):
    r = w.rng
    ids = [1, 2, 31, 2 ** 47, -5] + ["a"] * (r.random() < .1)
    return tuple(tuple(r.choice(ids) for _ in range(r.randrange(5))) for _ in range(r.randrange(4))), tuple((i, name(w)) for i in ids if r.random() < .7)


fun("artTell_", lambda c, n: M._print_cycle_exception(CYCLE([list(l) for l in c], dict(n))), lambda w: w.cycle[0], lambda w: w.cycle[1])
told_, _ = F.OPS.pop("artTell_"), F.WEIGHTS.pop("artTell_")


def tell_op(w):
    w.cycle = tell_args(w)
    return told_(w)


F.OPS["artTell"], F.WEIGHTS["artTell"] = tell_op, 2


def cycle_init(o, c, n):
    """__init__ runs with self as an object of the outside."""
    return CYCLE.__init__(o, c, n)


fun("artCycle", cycle_init, some, some, self_=lambda w, gives={}: X(w, {}), weight=.5, more=lambda w: ((M, "super", lambda *a: NS(__init__=w.fn("super().__init__", None, [TypeError]))),))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
