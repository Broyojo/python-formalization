"""`asyncio.futures._PyFuture` on actual values, with code of the user that is called and calls back.

    python3 difftest/asyncio_future_diff.py --cases 20000 --seed 1

A case is a future made by `__new__` and a list of calls of `__init__`, `set_result`,
`set_exception` (an exception, a class, None, another object), `cancel`, `result`, `add_done_callback`,
`remove_done_callback`, `__await__` and its resumption. Everything that a method calls
(`get_event_loop`, `get_debug`, `call_soon`, the `!=` of a callback, the exception class, the repr of
the future) takes the next script: it makes the calls in it, on the same future, and then returns
what the script says or raises. After each call everything is compared: each call out with its
arguments (the context too), each result and exception object, all attributes of the future, and
class, args, cause, context and traceback of all exception objects. Tracebacks are compared up to the
frames that raising adds in front.
"""

import contextvars
import types
from asyncio import events, futures

from common import main
from mend_operator_diff import class_name

CV = contextvars.ContextVar("cv", default=0)


class MyStop(StopIteration):
    pass


def other(rng):
    """An object that is no exception: [type name, is it a class, its __traceback__ or "no"]."""
    if rng.random() < .2:
        return rng.choice([["int", False, "no"], ["str", False, "no"], ["types.SimpleNamespace", False, "no"]])
    return [class_name(rng), False, rng.choice(["no", "no", None, 0, 1, 2])]


def other_class(rng):
    return [class_name(rng), True, rng.choice(["no", "no", None, 0, 1, 2])] if rng.random() < .5 else other(rng)


CLS = {c.__name__: c for c in (ValueError, StopIteration, MyStop, TimeoutError, KeyboardInterrupt)}


def script(rng, depth=0):
    j = {"acts": [call(rng, 1) for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]}
    r = rng.random()
    if r < 0.15:
        j["raise"] = rng.randrange(4)
    j["l"] = rng.randrange(3)
    j["b"] = rng.choice([True, False, None])
    j["o"] = rng.choice([0, 1, 2, 3, 2, 1, other_class(rng), None])
    j["t"] = rng.choice(["<F>", "", "é x"])
    return j


def call(rng, inner=0):
    r = rng.random()
    fn = rng.randrange(4)
    if r < 0.03:
        return ["init", rng.choice([None, 0, 1, 2])]
    if r < 0.12:
        return ["set_result", rng.choice([None, 0, 1, -5, 2**70])]
    if r < 0.22:
        return ["set_exception", rng.choice([0, 1, 2, 3, other(rng), other(rng), None, None] if rng.random() < 0.3 else [0, 1, 2, 3])]
    if r < 0.28:
        return ["set_class", rng.randrange(3)]
    if r < 0.33:
        return ["cancel", rng.choice([None, "", "msg"])]
    if r < 0.45:
        return ["result"]
    if r < 0.65:
        return ["add", fn, rng.choice([None, None, 0, 1])]
    if r < 0.77:
        return ["remove", fn]
    if r < 0.84:
        return ["await"]
    if r < 0.91:
        return ["resume", rng.choice([None, None, 0, 1, 2, 3])]
    if r < 0.95:
        return ["cur", rng.randint(-3, 3)]
    if r < 0.98:
        return ["tb", rng.randrange(4), rng.choice([None, 0, 1, 2])]
    return ["saved", rng.choice([None, 0, 3, 1])]


def gen(rng):
    calls = [["init", rng.choice([None, 0, 1, 2])]] if rng.random() < 0.96 else []
    for _ in range(rng.choice([0, 0, 2, 4])):
        calls.append(["add", rng.randrange(4), rng.choice([None, None, 0, 1])])
    calls += [call(rng) for _ in range(rng.randint(1, 8))]
    exns = [[c, rng.choice([None, "", "x"]), rng.choice([None, 0, 1])]
            for c in ("ValueError", "StopIteration", "MyStop", rng.choice(["TimeoutError", "KeyboardInterrupt"]))]
    quiet = rng.random() < 0.4
    # the first script would be taken by get_event_loop or get_debug: a quiet one keeps the future usable
    scripts = [] if quiet else [{"acts": [], "l": rng.randrange(3), "b": rng.random() < 0.3, "o": 0, "t": ""}
                                for _ in range(rng.choice([0, 1, 1, 2]))] + [script(rng) for _ in range(rng.randint(0, 6))]
    return {"mod": "asynciofut", "fn": "futval", "exns": exns, "scripts": scripts, "calls": calls}


def frame():
    import sys
    return sys._getframe()


class World:
    def __init__(self, c):
        self.scripts, self.log = list(c["scripts"]), []
        fr = frame()
        self.tbs = [types.TracebackType(None, fr, 0, i + 1) for i in range(3)]
        self.exns, self.others = [], []
        for cls, arg, tb in c["exns"]:
            e = CLS[cls](*([] if arg is None else [arg]))
            e.__traceback__ = None if tb is None else self.tbs[tb]
            self.exns.append(e)
        self.ctxs = [contextvars.Context(), contextvars.Context()]
        w = self

        class Loop:
            def __init__(self, i):
                self.i = i

            def __bool__(self):
                return self.i != 0

            def get_debug(self):
                return w.callout(["debug", self.i], False, lambda j: j.get("b") is True)

            def call_soon(self, cb, *args, context="missing"):
                assert len(args) == 1 and args[0] is w.fut
                return w.callout(["soon", cb.i, w.ctx(context)], None, lambda j: None)

            def call_exception_handler(self, ctx):
                pass

        class Fn:
            def __init__(self, i):
                self.i = i

            def __ne__(self, other):
                d = self.i != other.i
                return w.callout(["ne", self.i, other.i], d, lambda j: d if j.get("b") is None else j["b"])

            __hash__ = None

        class Meta(type):
            def __call__(cls):
                return w.callout(["make", cls.i], w.exns[0], lambda j: w.obj(j["o"]))

        class Future(futures._PyFuture):
            def __repr__(self):
                return w.callout(["repr"], "<F>", lambda j: j["t"])

        self.loops = [Loop(i) for i in range(3)]
        self.fns = [Fn(i) for i in range(4)]
        self.classes = [Meta(f"C{i}", (Exception,), {"i": i}) for i in range(3)]
        self.fut = Future.__new__(Future)
        self.gen = None

    def obj(self, o):
        if o is None or isinstance(o, int):
            return None if o is None else self.exns[o]
        name, cls, tb = o
        ns = {} if tb == "no" else {"__traceback__": None if tb is None else self.tbs[tb]}
        if name in ("int", "str", "types.SimpleNamespace"):
            x = {"int": 0, "str": "s", "types.SimpleNamespace": types.SimpleNamespace()}[name]
        elif cls:
            x = type(name, (), ns)
        else:
            x = type(name, (), {})()
            x.__dict__.update(ns)
        self.others.append((x, o))
        return x

    def ctx(self, c):
        if c is None:
            return None
        for i, d in enumerate(self.ctxs):
            if c is d:
                return ["obj", i]
        return ["copy", c.get(CV, 0)]

    def index(self, e):
        for i, x in enumerate(self.exns):
            if x is e:
                return i
        self.exns.append(e)
        return len(self.exns) - 1

    def sync(self):
        """Gives a number to an exception object that a method made and stored."""
        if isinstance(self.fut._exception, BaseException):
            self.index(self.fut._exception)

    def callout(self, what, dflt, val):
        self.sync()
        self.log.append(what)
        if not self.scripts:
            return dflt
        j = self.scripts.pop(0)
        for a in j["acts"]:
            self.call(a)
        if j.get("raise") is not None:
            raise self.exns[j["raise"]]
        return val(j)

    def logged(self, thunk, enc=lambda v: v):
        try:
            r = thunk()
        except BaseException as e:
            r, exc = None, e
        else:
            exc = None
        self.sync()
        if exc is not None:
            self.log.append(["exc", self.index(exc)])
        else:
            self.log.append(["ret", enc(r)])

    def step(self, thunk):
        """A step of the generator: `yield`, or its value, or its exception."""
        try:
            r = thunk()
        except StopIteration as e:
            # the end of the generator: a StopIteration that it raised would be a RuntimeError
            return [e.value]
        assert r is self.fut
        return "yield"

    def call(self, a):
        f = self.fut
        match a:
            case ["init", l]:
                self.logged(lambda: f.__init__(loop=None if l is None else self.loops[l]))
            case ["set_result", v]:
                self.logged(lambda: f.set_result(v))
            case ["set_exception", o]:
                self.logged(lambda: f.set_exception(self.obj(o)))
            case ["set_class", c]:
                self.logged(lambda: f.set_exception(self.classes[c]))
            case ["cancel", m]:
                self.logged(lambda: f.cancel(m))
            case ["result"]:
                self.logged(f.result)
            case ["add", fn, ctx]:
                self.logged(lambda: f.add_done_callback(self.fns[fn], context=None if ctx is None else self.ctxs[ctx]))
            case ["remove", fn]:
                self.logged(lambda: f.remove_done_callback(self.fns[fn]))
            case ["await"]:
                g = f.__await__()
                def go():
                    r = self.step(lambda: next(g))
                    if r == "yield":
                        self.gen = g
                    return r
                self.logged(go)
            case ["resume", e]:
                g, self.gen = self.gen, None
                if g is None:
                    self.log.append(["gone"])
                elif e is None:
                    self.logged(lambda: self.step(lambda: g.send(None)))
                else:
                    self.logged(lambda: self.step(lambda: g.throw(self.exns[e])))
            case ["cur", v]:
                CV.set(v)
            case ["tb", i, t]:
                self.exns[i].__traceback__ = None if t is None else self.tbs[t]
            case ["saved", i]:
                f._cancelled_exc = None if i is None else self.exns[i]
            case _:
                raise AssertionError(a)

    def tb(self, t):
        if t is None:
            return None
        while t.tb_next is not None:
            t = t.tb_next
        return next((i for i, u in enumerate(self.tbs) if u is t), None)

    def dump(self):
        f, ix = self.fut, lambda e: None if e is None else self.index(e)
        x = f._exception
        cbs = getattr(f, "_callbacks", None)
        fut = [f._state, f._result, ix(x) if x is None or isinstance(x, BaseException) else next(o for y, o in self.others if y is x),
               self.tb(getattr(f, "_exception_tb", None)), None if f._loop is None else f._loop.i,
               None if cbs is None else [[cb.i, self.ctx(c)] for cb, c in cbs], f._source_traceback is not None,
               f._cancel_message, ix(f._cancelled_exc), f._asyncio_future_blocking, f._log_traceback]
        exns = [[type(e).__name__, list(e.args), ix(e.__cause__), ix(e.__context__), e.__suppress_context__,
                 self.tb(e.__traceback__)] for e in self.exns]
        log, self.log = self.log, []
        return [fut, exns, log]


def run(c):
    w = World(c)
    old = events.get_event_loop
    events.get_event_loop = lambda: w.callout(["loop"], w.loops[1], lambda j: w.loops[j["l"]])
    try:
        out = []
        for a in c["calls"]:
            w.call(a)
            out.append(w.dump())
        return {"ok": out}
    finally:
        events.get_event_loop = old
        w.scripts, w.fut._loop = [], w.fut._loop or w.loops[1]
        w.fut._log_traceback = False


def run_python(c):
    return contextvars.Context().run(run, c)


if __name__ == "__main__":
    main(gen, run_python)
