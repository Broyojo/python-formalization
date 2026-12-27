"""Lib/concurrent/futures/_base.py and thread.py: each function and method, run on scripted steps; no lock, no thread and no queue is made. See corelibs_threading.py; new here:

* the names of the states and of `return_when` are the texts that the module gives them.
* `yield x` and `yield from x` are steps: what the caller sends is not used by these bodies, but he can throw an exception in, or close the generator.
* a comprehension, also the generator that `set`, `sum` or `deque` is called with, is run to its end first, and its list is given to the call; `any(...)` asks for one item after the other.
* `raise x` for an `x` of the outside: an exception is raised as it is, anything else is the TypeError of `raise`. (A class, which `raise` would call, is not made here.)
* `'{}: {!r}'.format(a, b)` and `%#x` of `id(...)`: all values first, then their texts in order; the text of the number is the step `format(_, '#x')`.
* the function that `_adjust_thread_count` makes has the queue as a value that it keeps, as its default argument is evaluated when it is made; `end_time` in `map` is None as long as it is not set.
"""

import ast
import concurrent.futures._base as base
import concurrent.futures.thread as pool

import common
import corelibs_subprocess_steps as Q
import corelibs_threading as T
import steplib as L
from corelibs_subprocess_steps import LEFT, S, args_, call, const, exn, flag, maybe, none, ns, obj, rnd

for n, b in [("CancelledError", "Exception"), ("InvalidStateError", "Exception"), ("queue.Empty", "Exception"), ("GeneratorExit", "BaseException")]:
    if n not in Q.X:
        L.xclass(n, b)
NAMES = ("PENDING", "RUNNING", "CANCELLED", "CANCELLED_AND_NOTIFIED", "FINISHED", "FIRST_COMPLETED", "FIRST_EXCEPTION", "ALL_COMPLETED", "_AS_COMPLETED")
assert all(getattr(base, n) == n for n in NAMES)


class Names(ast.NodeTransformer):
    def visit_Name(self, n):
        return const(n.id) if n.id in NAMES else n


class Steps(T.Steps):
    def visit_FunctionDef(self, n):
        if not getattr(self, "local", None):
            n = Names().visit(n)
            body = []
            for x in n.body:
                if isinstance(x, ast.FunctionDef) and x.args.defaults:
                    a, d = x.args.args.pop(), x.args.defaults.pop()
                    body.append(ast.Assign([ast.Name(a.arg, ast.Store())], d))
                body.append(x)
            unset = {y.id for x in n.body if isinstance(x, ast.If) and not x.orelse for z in x.body for y in ast.walk(z) if isinstance(y, ast.Name) and isinstance(y.ctx, ast.Store)} & {"end_time"} if n.name == "map" else ()
            n.body = body[:1] + [ast.Assign([ast.Name(v, ast.Store())], const(None)) for v in unset] + body[1:]     # after the docstring
        return super().visit_FunctionDef(n)

    def visit_With(self, n):
        if len(n.items) > 1:
            n = ast.With(n.items[:1], [ast.With(n.items[1:], n.body)])
        return super().visit_With(n)

    def visit_Yield(self, n):
        return call("_quiet", const("yield _"), self.visit(n.value))

    def visit_YieldFrom(self, n):
        return call("_quiet", const("yield from _"), self.visit(n.value))

    def visit_SetComp(self, n):
        return call("_step", const("set(_)"), self.visit(ast.ListComp(n.elt, n.generators)))

    def visit_BinOp(self, n):
        if isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Constant):
            t, r = n.left.value, n.right
            if "%d" in t and not isinstance(r, ast.Tuple):
                n = ast.BinOp(n.left, n.op, ast.Tuple([r], ast.Load()))
            if "%#x" in t:
                hexed = lambda x: call("_step", const("format(_, '#x')"), self.visit(x))
                return call("_pctd", const(t.replace("%#x", "%s")), *[hexed(x) if ast.unparse(x) == "id(self)" else self.visit(x) for x in r.elts])
        return super().visit_BinOp(n)

    def visit_Raise(self, n):
        n = super().visit_Raise(n)
        if isinstance(n.exc, ast.Call) and isinstance(n.exc.func, ast.Name) and n.exc.func.id in ("_attr", "_step"):
            n.exc = call("_raising", n.exc)
        return n

    def visit_Call(self, n):
        f = n.func
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Constant) and f.attr == "format":
            return call("_pctd", const(f.value.value.replace("{!r}", "%r").replace("{}", "%s")), *[self.visit(a) for a in n.args])
        if ast.unparse(f) not in ("any", "tuple"):
            n.args = [ast.ListComp(a.elt, a.generators) if isinstance(a, ast.GeneratorExp) else a for a in n.args]
        if isinstance(f, ast.Attribute) and f.attr == "join":       # of a thread
            return call("_step", const("_.join()"), self.visit(f.value))
        return super().visit_Call(n)


raising = lambda x: x if isinstance(x, BaseException) else L.X["TypeError"]("exceptions must derive from BaseException")
OPTS = dict(steps=Steps, globs=["_shutdown"], given=dict(_raising=raising), fresh=("__init__", "as_completed"), plain=("sum", "zip", "next", "reversed"))
ba = T.load(base, **OPTS)
po = T.load(pool, **OPTS)
STATES = ["PENDING", "RUNNING", "CANCELLED", "CANCELLED_AND_NOTIFIED", "FINISHED"]
state = lambda: rnd(*STATES, *STATES, obj(), obj())
bit = lambda: rnd(True, False, obj(), obj())
num = lambda: rnd(0, 1, 2, 3, -1, obj(), obj())
time = lambda: rnd(LEFT, None, 0, 5, -1, obj(), obj())


def queued():
    """An item of the queue, or None; after many steps an exception that ends each of the loops"""
    if len(S.log) > S.rng.choice([6, 12, 20, 45]):
        e = exn("ValueError" if S.cfg is po.main["_worker"][2] else "queue.Empty")
        S.tape.append({"r": L.enc(e)})
        raise e
    return none()


some = {"_ == _": lambda: rnd(True, False, obj()), "._state": state, "._exception": lambda: rnd(None, None, exn(), exn("KeyboardInterrupt"), obj()), "._result": none, "_.exception()": none, "_.cancelled()": bit, ".stop_on_exception": bit, ".num_pending_calls": num, "_ -= _": num, "sum(_)": num, "_ - _": lambda: rnd(0, 1, -1, 7, obj(), obj()), "_ + _": num,
        "_.acquire(timeout=_)": bit, "_()": none, "_shutdown": lambda: rnd(True, False, False, obj()), "._shutdown": bit, "._broken": lambda: rnd(False, False, False, "gone", obj()), "_.BROKEN(_)": lambda: rnd(exn("RuntimeError"), exn("RuntimeError"), obj()), "_.get_nowait()": queued, "_.get(block=_)": none, "_.set_running_or_notify_cancel()": bit, "._thread_name_prefix": lambda: rnd("", "a", obj()), "._max_workers": num,
        "os.process_cpu_count()": lambda: rnd(None, 0, 1, 7, 64, obj()), "min(_, _)": num, "_._counter()": lambda: rnd(0, 1, 7), "callable(_)": bit, ".initializer": none, "next(_, _)": lambda: rnd(None, (obj(),), (obj(), obj()), obj()), "_[_]": lambda: rnd("pending", "finished", obj()), ".__name__": lambda: rnd("Future", "int", obj())}


def on(m):
    def case(name, args, w=1, **c):
        m.case(name, args, weight=w, **{**c, "kinds": {**some, **c.get("kinds", {})}})
    return case


one, two, three = ns(1), ns(2), ns(3)
empty = ["queue.Empty"] * 4 + ["ValueError", "GeneratorExit"]
yields = ["GeneratorExit", "ValueError", "KeyboardInterrupt"]
case = on(ba)
for c in "_Waiter _AsCompletedWaiter _FirstCompletedWaiter _AllCompletedWaiter".split():
    for f in "add_result add_exception add_cancelled".split():
        case(f"{c}.{f}", two)
case("_Waiter.__init__", one)
case("_AsCompletedWaiter.__init__", one)
case("_AllCompletedWaiter.__init__", lambda: [obj(), num(), bit()])
case("_AllCompletedWaiter._decrement_pending_calls", one, 2)
case("_AcquireFutures.__init__", two)
case("_AcquireFutures.__enter__", one, 2)
case("_AcquireFutures.__exit__", lambda: [obj(), args_()], 2)
when = lambda: rnd("FIRST_COMPLETED", "FIRST_EXCEPTION", "ALL_COMPLETED", "_AS_COMPLETED", "no", None, obj(), obj())
case("_create_and_install_waiters", lambda: [obj(), when()], 8, odds={"_ == _": .4})
case("_yield_finished_futures", three, 6, odds={"truth": .7}, raises=yields)
case("as_completed", ns(1, time), 12, odds={"truth": .7, "_ == _": .4, "_ < _": .2}, raises=yields, kinds={"_ - _": lambda: rnd(0, obj(), obj(), obj(), obj())})
case("wait", lambda: [obj(), time(), rnd(LEFT, when(), when())], 14, odds={"_ == _": .4, "truth": .6}, ints={"len(_)": [0, 1, 1, 2]})
case("_result_or_cancel", ns(1, time), 3)
P = "Future."
case(P + "__init__", one)
case(P + "_invoke_callbacks", one, 4, raises=["ValueError", "KeyboardInterrupt", "GeneratorExit"])
case(P + "__repr__", one, 5, odds={"_ == _": .6})
for f in "cancel cancelled running done".split():
    case(P + f, one, 3)
case(P + "__get_result", one, 3)
case(P + "add_done_callback", two, 5, raises=["ValueError", "KeyboardInterrupt"])
case(P + "result", ns(1, time), 6, odds={"_ == _": .3})
case(P + "exception", ns(1, time), 6, odds={"_ == _": .3})
case(P + "set_running_or_notify_cancel", one, 5)
case(P + "set_result", ns(1, none), 5, odds={"_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}": .3})
case(P + "set_exception", ns(1, none), 5, odds={"_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}": .3})
case(P + "_get_snapshot", one, 4, odds={"_ == _": .4})
kw = lambda: rnd(obj(), obj())
case("Executor.submit", lambda: [obj(), obj(), args_(), kw()])
case("Executor.map", lambda: [obj(), obj(), args_(), time(), rnd(LEFT, 0, 1, 7, obj()), rnd(LEFT, None, 0, 1, 2, -1, obj(), obj())], 9, odds={"isinstance(_, int)": .8, "_ < _": .2, "truth": .5})
case("Executor.map.result_iterator", lambda: [obj(), rnd(None, 5, obj()), rnd(None, 0, 1, 2, obj()), rnd(None, 7, obj()), obj(), obj(), obj()], 10, odds={"truth": .75}, raises=yields)
case("Executor.shutdown", lambda: [obj(), rnd(LEFT, True, False, obj()), rnd(LEFT, True, False, obj())])
case("Executor.__enter__", one)
case("Executor.__exit__", ns(4))
case = on(po)
case("_python_exit", ns(0), 4)
case("WorkerContext.prepare", lambda: [obj(), none(), obj()], 2)
case("WorkerContext.prepare.create_context", three)
case("WorkerContext.prepare.resolve_task", three)
case("WorkerContext.__init__", three)
case("WorkerContext.initialize", one)
case("WorkerContext.finalize", one)
case("WorkerContext.run", lambda: [obj(), rnd((obj(), args_(), obj()), (obj(), args_(), obj()), (obj(),), (1, 2, 3, 4), obj())], 3, kinds={"items": lambda: tuple(obj() for _ in range(rnd(3, 3, 3, 2, 4)))})
case("_WorkItem.__init__", three)
case("_WorkItem.run", two, 4, odds={"truth": .8}, raises=["KeyboardInterrupt", "GeneratorExit"])
case("_worker", three, 14, raises=empty, odds={"truth": .3})
P = "ThreadPoolExecutor."
case(P + "prepare_context", three)
case(P + "__init__", lambda: [obj(), rnd(LEFT, None, 0, 1, 7, -1, obj()), rnd(LEFT, "", "a", obj()), rnd(LEFT, None, obj()), rnd(LEFT, args_()), obj()], 8, odds={"_ <= _": .1})
case(P + "submit", lambda: [obj(), obj(), args_(), kw()], 6, odds={"truth": .25})
case(P + "_adjust_thread_count", one, 8, odds={"truth": .3, "_ < _": .7}, ints={"len(_)": [0, 1, 2, 7]})
case(P + "_adjust_thread_count.weakref_cb", two)
case(P + "_initializer_failed", one, 5, raises=empty)
case(P + "shutdown", lambda: [obj(), rnd(LEFT, True, False, obj()), rnd(LEFT, True, False, obj())], 7, raises=empty)
for m in (ba, po):
    assert set(m.main) == set(m.fns), set(m.main) ^ set(m.fns)
gen_case = Q.make(key="futmod", ba=ba, po=po)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
