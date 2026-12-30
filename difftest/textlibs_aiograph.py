"""Differential test of Lib/asyncio/graph.py.

    python3 difftest/textlibs_aiograph.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiosmall.py. Futures, coroutines, frames and graphs are objects that write down what is asked of them; there is no event loop and nothing is printed.
"""

import asyncio.graph as M
import sys

import common
import textlibs_aiosmall as SM
import textlibs_aiotransports as A
from textlibs_aiosmall import F, T, U, boolish, file, frame, line, may, named, opt, some, word
from textlibs_aiotransports import BAD, X, flt, known, meth, r_

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
SM.FILES.add(M.__file__)
SMALL = SM.out


class Lim(A.Size):
    """A limit that is an object"""
    __mul__ = lambda self, o: self.w.call("*", (self, o), {}, limit, [TypeError])
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, boolish, [TypeError])
    __hash__ = object.__hash__


Lim.__name__ = Lim.__qualname__ = "AnObject"
limit = lambda w: w.rng.choice([None, None, None, 0, 1, 1, 2, 3, -1, -2, -5, 10 ** 5000, True, False]) if w.rng.random() < .85 else w.rng.choice([Lim(w), Lim(w), flt(w, 1.5), flt(w, 0.0), flt(w, -2.0), flt(w, float("nan")), "a", "", b"x", bytearray(b"y"), (1,), ()])
depth = lambda w: w.rng.choice([0, 1, 2, 7, True]) if w.rng.random() < .9 else w.rng.choice([Lim(w), None, "a", flt(w, 1.5)])


def coro(w, d=0):
    """A coroutine that waits for one that waits ..., or what is no coroutine"""
    if d > 6 or w.rng.random() < .2:
        return None if w.rng.random() < .5 else X(w, {"cr_await": SM.gone, "ag_await": SM.gone})
    old = w.rng.random() < .2
    return X(w, {"cr_await": SM.gone if old else lambda w: coro(w, d + 1), "ag_await": lambda w: coro(w, d + 1), "cr_frame": may(frame, .1)})


def deep(w, d=0):
    """A frame, each with a generator or without"""
    return X(w, {"f_back": lambda w: None if d > 5 or w.rng.random() < .2 else deep(w, d + 1), "f_generator": lambda w: None if w.rng.random() < .5 else gen(w), "f_lineno": line, "f_code": code})


code = lambda w: X(w, {"co_filename": file, "co_qualname": word})


def gen(w):
    k = w.rng.choice(["cr", "ag", "gi"])
    give = {}
    for p in ("cr", "ag", "gi"):
        there = p == k if w.rng.random() < .97 else w.rng.random() < .5
        give[p + "_frame"] = deep if there else SM.gone
        give[p + "_code"] = code if there else SM.gone
    return X(w, give)


waiting = lambda w: None if w.rng.random() < .4 else known([X(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .5 else A.Rows(w, X)
future = lambda w: X(w, {"get_coro": may(lambda w: meth(coro, [RuntimeError])(w) if w.rng.random() < .9 else None, .2), "_asyncio_awaited_by": waiting}) if w.rng.random() < .95 else w.rng.choice([5, "a", True, None])
task = lambda w: X(w, {"get_name": meth(lambda w: w.rng.choice(["Task-1", "é", "a'b", 5, None, X(w)]), [RuntimeError])})
entry = lambda w: X(w, {"frame": deep})


def graph(w, d=0):
    more = lambda w: None if d > 2 or w.rng.random() < .5 else known([graph(w, d + 1) for _ in range(w.rng.randrange(1, 3))]) if w.rng.random() < .6 else A.Rows(w, lambda w: graph(w, d + 1))
    return X(w, {"future": task, "call_stack": lambda w: known([entry(w) for _ in range(w.rng.randrange(3))]) if w.rng.random() < .8 else A.Rows(w, entry), "awaited_by": more})


def current(w):
    """The task that runs"""
    if "now_" not in w.__dict__:
        w.now_ = None if w.rng.random() < .08 else future(w)
    return w.now_


def out(w):
    patch = SMALL(w)
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    Named, NS = SM.Named, SM.NS
    isa = lambda x, c: w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < (.3 if type(c) is tuple else .5 if w.op == "agrFormat" else .95), [TypeError])
    new = [(M, "isinstance", isa), (M, "futures", NS(Future=Named(w, "futures.Future"))), (M, "tasks", NS(Task=Named(w, "tasks.Task"), current_task=fn("tasks.current_task", current, [RuntimeError]))),
           (M, "events", NS(_get_running_loop=fn("events._get_running_loop", lambda w: X(w) if w.rng.random() < .85 else None, []))), (M, "sys", NS(_getframe=fn("sys._getframe", deep, [ValueError, TypeError]))),
           (M, "types", NS(CoroutineType=Named(w, "types.CoroutineType"), AsyncGeneratorType=Named(w, "types.AsyncGeneratorType"))), (M, "FrameCallGraphEntry", fn("FrameCallGraphEntry", X, [])), (M, "FutureCallGraph", fn("FutureCallGraph", X, [])),
           (M, "id", fn("id", r_(0, 255, 0x7f0012345678), [])), (M, "print", fn("print", None, [OSError])), (M, "_build_graph_for_future", fn("_build_graph_for_future", X, [TypeError])),
           (M, "capture_call_graph", fn("capture_call_graph", lambda w: graph(w) if w.rng.random() < .93 else None, [RuntimeError])), (M, "format_call_graph", fn("format_call_graph", lambda w: w.rng.choice(["", "a\n", X(w)]), [RuntimeError]))]
    return SM.Patch(*new)


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .01, .04), **k):
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"outside": out_, "bad": bad, "weight": weight, "self_": None, **k})


def place(f, *names):
    """f with its first parameter by place, as it has to be, and the others by name"""
    def g(*a, **k):
        first = a[:1] or ((k.pop("future"),) if "future" in k else ())
        return f(*first, **dict(zip(names, a[1:])), **k)
    return g


mine = lambda w: current(w) if w.rng.random() < .6 else None if w.rng.random() < .3 else future(w)
fun("agrBuild", named(M._build_graph_for_future, 1, "limit"), future, weight=5, **opt(limit=limit))
fun("agrCapture", place(M.capture_call_graph, "depth", "limit"), weight=8, **opt(future=mine, depth=depth, limit=limit))
fun("agrFormat", place(M.format_call_graph, "depth", "limit"), weight=8, **opt(future=mine, depth=depth, limit=limit))
fun("agrPrint", place(M.print_call_graph, "depth", "limit", "file"), weight=1, **opt(future=mine, depth=depth, limit=limit, file=r_(None, X)))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
