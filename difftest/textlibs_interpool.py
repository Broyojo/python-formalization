"""Differential test of Lib/concurrent/futures/interpreter.py.

    python3 difftest/textlibs_interpool.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the queue of the results, the interpreter, the function of a task, `interpreters`, print(), traceback.print_exception(), WorkerContext.prepare() and super().__init__() are stand-ins that write down what is asked of them and give or raise something made at random.
"""

import sys

import concurrent.futures.interpreter as M

import common
import textlibs_aioproactor as Q
import textlibs_lzbfiles as L
from textlibs_site import Mod
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"interpreters.create": .1, "interpreters.create_queue": .15, "WorkerContext.prepare": .1, "super().__init__": .15, "": .4, "call": .5, "put": .4, "run": .3, "print": .05, "traceback.print_exception": .05}
BAD = [TypeError, ValueError, KeyboardInterrupt]


class NotShareableError(ValueError):
    """Stands for interpreters.NotShareableError"""


class ExecutionFailed(Exception):
    """Stands for interpreters.ExecutionFailed"""


K, E = M.WorkerContext, M.InterpreterPoolExecutor
U.ERR.extend([NotShareableError, ExecutionFailed])


def out(w):
    """The str() of the interpreter in the AssertionError of initialize() is asked when the exception is shown; one that raises is no case."""
    Y.NOW[0] = C.LAST[0] = w
    call = w.call

    def asked(n, *l, **k):
        if n != "str":
            return call(n, *l, **k)
        try:
            return call(n, *l, **k)
        except BaseException:
            raise U.P.Shape from None
    w.call = asked
    L.N_NAMES.clear()
    T.NAMES = ()
    L.N_NAMES[id(M.do_call)] = "do_call", M.do_call
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    nothing = lambda w: None
    new = [(M, "sys", Mod(w, "sys", {"stderr": X})), (M, "interpreters", NS(create=fn("interpreters.create"), create_queue=fn("interpreters.create_queue"), NotShareableError=NotShareableError, ExecutionFailed=ExecutionFailed)),
           (M, "print", fn("print", nothing)), (M, "traceback", NS(print_exception=fn("traceback.print_exception", nothing)))]
    if w.op == "IE.context":
        new += [(M, "WorkerContext", NS(prepare=fn("WorkerContext.prepare")))]
    if w.op == "IE.pool":
        new += [(M, "super", lambda: NS(__init__=fn("super().__init__", nothing)))]
    return V.Both(P.out(w), Patch(*new))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


def prepare(cls, initializer, initargs):
    """The two functions; create_context with the class and the initdata that it holds"""
    create_context, resolve_task = K.prepare.__func__(cls, initializer, initargs)
    for f in (create_context, resolve_task):
        L.N_NAMES[id(f)] = f.__name__, f
    held = dict(zip(create_context.__code__.co_freevars, [c.cell_contents for c in create_context.__closure__]))
    assert set(held) == {"cls", "initdata"} and resolve_task.__closure__ is None
    return (create_context, held["cls"], held["initdata"]), resolve_task


def create(cls, initializer, initargs):
    create_context, _ = K.prepare.__func__(cls, initializer, initargs)
    return create_context(), create_context()


def task(cls, fn, args, kwargs):
    return K.prepare.__func__(cls, None, ())[1](fn, args, kwargs)


def run(self, task):
    """`raise a from b` is written down, with both exceptions."""
    try:
        return K.run(self, task)
    except BaseException as e:
        if e.__cause__ is not None:
            C.LAST[0].log.append(["raise from", [U.val(e), U.val(e.__cause__)], []])
            C.LAST[0].script.append(["ok", None, []])
        raise


args = r_((), (1,), ("a", None), (X,), (1, 2, 3))
queue = lambda w: X(w, {"put": meth(lambda w: None, [NotShareableError, NotShareableError, ValueError, KeyboardInterrupt]), "get": meth(r_(None, Q.an_error, Q.an_error), BAD)})
func = meth(some, [ValueError, NotShareableError, KeyboardInterrupt, ExecutionFailed])
add("IE.call", M.do_call, queue, func, args, r_({}, {"k": 1}, {"a": None, "b": "x"}), weight=3)
first = r_(None, None, X, X, X, "print()", "")
add("IE.prepare", prepare, X, first, args)
add("IE.create", create, X, first, args)
add("IE.task", task, X, r_(X, X, X, X, "x = 1", "", None, 5, b"x"), r_(args, None), r_({}, {"k": 1}, None))
add("IE.make", K.__init__, X, r_(None, X, (1, (), {})))
add("IE.del", K.__del__, lambda w: X(w, {"interp": r_(None, X, X), "finalize": meth(lambda w: None, BAD)}))
add("IE.start", K.initialize, lambda w: X(w, {"interp": r_(None, None, None, None, X, 3), "initdata": r_(None, (1, (), {}), X, ()), "run": meth(some, [ValueError, ExecutionFailed, KeyboardInterrupt]), "finalize": meth(lambda w: None, BAD)}), weight=3)
add("IE.end", K.finalize, lambda w: X(w, {"interp": r_(None, lambda w: X(w, {"close": meth(lambda w: None, BAD)}), lambda w: X(w, {"close": meth(lambda w: None, BAD)})), "results": r_(None, X)}))
add("IE.run", run, lambda w: X(w, {"interp": lambda w: X(w, {"call": meth(some, [ExecutionFailed, ExecutionFailed, ExecutionFailed, ValueError])}), "results": queue}), args, weight=3)
add("IE.context", E.prepare_context.__func__, X, r_(None, X), args)
add("IE.pool", E.__init__, lambda w: X(w, {"_counter": meth(r_(0, 1, 7), BAD)}), **opt(max_workers=r_(None, 1, 4, 0), thread_name_prefix=r_("", "p", None), initializer=r_(None, X), initargs=args), weight=2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
