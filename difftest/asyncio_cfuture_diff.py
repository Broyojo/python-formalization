"""`_asyncio.Future` (Modules/_asynciomodule.c) on actual values, with code of the user that is called and calls back.

    python3 difftest/asyncio_cfuture_diff.py --cases 20000 --seed 1

The twin of asyncio_future_diff.py for the C class: the same worlds and scripts. A case is a future made by `__new__` and a list of calls of its
methods, its iterator and its setters. What a method calls (the event loop policy, `get_debug`, `call_soon`, the `==` of a callback, the
exception class, `bool()`) takes the next script: it makes the calls in it, on the same future, and then returns what the script says or raises.
After each call everything is compared: each call out with its arguments, each result and exception object, all attributes by their getters (with
their errors, for a future without `__init__`), and all exception objects.
"""

import contextvars
import types
from asyncio import events, futures

import asyncio_future_diff as A
from common import main

NAMES = ["_state", "_result", "_exception", "get_loop", "_callbacks", "_source_traceback", "_cancel_message", "_asyncio_future_blocking",
         "_log_traceback", "done", "cancelled", "_loop"]


def call(rng, inner=0):
    r = rng.random()
    if r < 0.08:
        return ["exception"]
    if r < 0.11:
        return ["iter"]
    if r < 0.2:
        return [rng.choice(["next", "next", "amsend"])]
    if r < 0.21:
        return ["close"]
    if r < 0.24:
        return [rng.choice(["set_blocking", "set_logtb"])]
    if r < 0.25:
        return ["set_msg", rng.choice([None, "", "m"])]
    if r < 0.26:
        return ["make_cancelled"]
    c = A.call(rng, inner)
    if c[0] in ("await", "resume"):
        return ["result"]
    if c[0] == "saved":
        return ["remove", rng.randrange(4)]
    if c[0] == "add":
        c[2] = rng.choice(["no", "no", None, 0, 1])
    return c


def script(rng):
    j = A.script(rng)
    j["acts"] = [call(rng, 1) for _ in j["acts"]]
    return j


def gen(rng):
    calls = [["init", rng.choice([None, 0, 1, 2])]] if rng.random() < 0.96 else []
    for _ in range(rng.choice([0, 0, 1, 2, 4])):
        calls.append(["add", rng.randrange(4), rng.choice(["no", "no", None, 0, 1])])
    if rng.random() < 0.3:
        calls.append(["iter"])
    calls += [call(rng) for _ in range(rng.randint(1, 8))]
    c = A.gen(rng)
    c.update(fn="cfutval", calls=calls)
    c["scripts"] = [{**j, "acts": [call(rng, 1) for _ in j["acts"]]} for j in c["scripts"]]
    return c


class World(A.World):
    def __init__(self, c):
        super().__init__(c)
        self.fut = futures._CFuture.__new__(futures._CFuture)
        self.iter, self.keep = None, []
        w = self

        class Loop:
            def __init__(self, i):
                self.i = i

            def get_debug(self):
                return w.callout(["debug", self.i], False, lambda j: j.get("b") is True)

            def call_soon(self, cb, *args, context="missing"):
                assert len(args) == 1 and args[0] is w.fut
                return w.callout(["soon", self.i, cb.i, w.ctx(context)], None, lambda j: None)

            def call_exception_handler(self, ctx):
                pass

        class Fn:
            def __init__(self, i):
                self.i = i

            def __eq__(self, other):
                d = self.i == other.i
                return w.callout(["eq", self.i, other.i], d, lambda j: d if j.get("b") is None else j["b"])

            __hash__ = None

        class Value:
            def __bool__(self):
                return w.callout(["truth"], False, lambda j: j.get("b") is True)

        self.loops = [Loop(i) for i in range(3)]
        self.fns = [Fn(i) for i in range(4)]
        self.value = Value()

    def sync(self):
        try:
            e = self.fut._exception
        except RuntimeError:
            return
        if e is not None:
            self.index(e)

    def call(self, a):
        f = self.fut
        match a:
            case ["exception"]:
                self.logged(f.exception, lambda e: None if e is None else self.index(e))
            case ["make_cancelled"]:
                self.logged(f._make_cancelled_error, self.index)
            case ["add", fn, "no"]:
                self.logged(lambda: f.add_done_callback(self.fns[fn]))
            case ["iter"]:
                def go():
                    self.iter = f.__iter__()
                self.logged(go)
            case ["next"] | ["amsend"] | ["close"] if self.iter is None:
                self.log.append(["gone"])
            case ["next"]:
                it = self.iter
                # an exception StopIteration() of an iterator without a future has no args, one with a value has it there
                def step():
                    try:
                        r = next(it) if len(self.log) % 2 else it.send(self)
                    except StopIteration as e:
                        if not e.args:
                            raise
                        return [e.value]
                    assert r is f
                    return "yield"
                self.logged(step)
            case ["amsend"]:
                it = self.iter
                if self.closed:
                    self.log.append(["gone"])
                    return
                def through():
                    return (yield from it)
                g = through()
                self.keep.append(g)  # the end of g would close the iterator
                self.logged(lambda: self.step(lambda: next(g)))
            case ["close"]:
                self.closed = True
                self.logged(self.iter.close)
            case ["set_blocking"]:
                self.logged(lambda: setattr(f, "_asyncio_future_blocking", self.value))
            case ["set_msg", v]:
                self.logged(lambda: setattr(f, "_cancel_message", v))
            case ["set_logtb"]:
                self.logged(lambda: setattr(f, "_log_traceback", self.value))
            case _:
                super().call(a)
        if a == ["iter"] and self.log[-1][0] == "ret":
            self.closed = False

    def attr(self, name):
        try:
            v = getattr(self.fut, name)
            if name in ("get_loop", "done", "cancelled"):
                v = v()
        except Exception as e:
            return ["raises", type(e).__name__, *e.args]
        if name == "_exception":
            return None if v is None else self.index(v)
        if name in ("get_loop", "_loop"):
            return None if v is None else v.i
        if name == "_callbacks":
            return None if v is None else [[cb.i, self.ctx(c)] for cb, c in v]
        if name == "_source_traceback":
            return v is not None
        return v

    def dump(self):
        ix = lambda e: None if e is None else self.index(e)
        fut = [self.attr(n) for n in NAMES]
        exns = [[type(e).__name__, list(e.args), ix(e.__cause__), ix(e.__context__), e.__suppress_context__,
                 self.tb(e.__traceback__)] for e in self.exns]
        log, self.log = self.log, []
        return [fut, exns, log]


def run(c):
    w = World(c)
    old = events._event_loop_policy
    events._event_loop_policy = types.SimpleNamespace(get_event_loop=lambda: w.callout(["loop"], w.loops[1], lambda j: w.loops[j["l"]]))
    try:
        out = []
        for a in c["calls"]:
            w.call(a)
            out.append(w.dump())
        return {"ok": out}
    finally:
        events._event_loop_policy = old
        w.scripts = []
        w.fut._log_traceback = False


def run_python(c):
    return contextvars.Context().run(run, c)


if __name__ == "__main__":
    main(gen, run_python)
