"""`_asyncio.Task` (Modules/_asynciomodule.c) with code of the user that is called and calls back.

    python3 difftest/asyncio_ctask_diff.py --cases 20000 --seed 1

A case is a task made by `__new__`, three futures and a list of calls. What the C code calls (the coroutine's `send` and `throw`, `call_soon`,
`get_debug`, `is_running`, `iscoroutine`, `extract_stack`, the reprs, the attributes and methods of an object like a future, `str()`, `bool()`)
takes the next script: it makes the calls in it, on the same task and futures, and then returns what the script says or raises. The callbacks
that `call_soon` got are kept, and a call can run one: so steps run inside of steps too. After each call everything is compared: each call out
with its arguments, each result and exception object, all attributes of the task and of the futures, whether the task is registered (read from
its memory, no attribute shows it for a finished one), the current task, and all exception objects.

The module is a second instance of `_asyncio`, made here, whose functions from other modules (:4309-4330) are the scripted ones.

Objects: the task is ["f", 0]; ["f", 1] and ["f", 2] are futures, ["f", 3] one of a subclass; ["o", 20] and ["o", 21] have scripted
attributes, ["o", 22] is a generator, ["o", 23] the str 's'. Coroutines: 10 is a native one, 11 to 14 are objects of three classes.
"""

import collections.abc
import contextvars
import ctypes
import gc
import importlib.util
import re
import sys
import traceback
import types
from asyncio import base_futures, base_tasks, coroutines, events, exceptions

from common import main

W = []


class CancelledError(exceptions.CancelledError):
    """The class that the module makes its errors of: each one gets its number when it is made, for the model numbers one that is dropped too."""

    def __init__(self, *args):
        super().__init__(*args)
        if W and type(self) is CancelledError:
            W[-1].index(self)


class InvalidStateError(exceptions.InvalidStateError):
    def __init__(self, *args):
        super().__init__(*args)
        if W:
            W[-1].index(self)


PATCH = [(base_futures, "_future_repr", lambda f: W[-1].repr(f)), (base_tasks, "_task_repr", lambda t: W[-1].repr(t)),
         (base_tasks, "_task_get_stack", lambda *a: W[-1].getstack("getstack", *a)),
         (base_tasks, "_task_print_stack", lambda *a: W[-1].getstack("printstack", *a)),
         (coroutines, "iscoroutine", lambda c: W[-1].iscoroutine(c)), (traceback, "extract_stack", lambda: W[-1].stack()),
         (exceptions, "CancelledError", CancelledError),
         (exceptions, "InvalidStateError", InvalidStateError), (events, "_get_event_loop_policy", lambda: W[-1])]
_old = [getattr(mod, name) for mod, name, _ in PATCH]
for _mod, _name, _f in PATCH:
    setattr(_mod, _name, _f)
_spec = importlib.util.find_spec("_asyncio")
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)
for (_mod, _name, _), _f in zip(PATCH, _old):
    setattr(_mod, _name, _f)

CV = contextvars.ContextVar("cv", default=0)


class MyStop(StopIteration):
    pass


class MyCancelled(CancelledError):
    pass


class MyExit(SystemExit):
    pass


CLS = {c.__name__: c for c in (ValueError, StopIteration, MyStop, KeyboardInterrupt, SystemExit, CancelledError, MyCancelled, MyExit,
                               GeneratorExit)}
FIRST = ["ValueError", "StopIteration", "CancelledError"]
VALUES = [None, ["f", 0], ["f", 1], ["f", 1], ["f", 2], ["f", 2], ["f", 3], ["f", 3], ["o", 20], ["o", 20], ["o", 21], ["o", 22], ["o", 23]]


def value(rng):
    return rng.choice(VALUES)


def script(rng, inner=1):
    j = {"acts": [call(rng, inner) for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]}
    if rng.random() < 0.13:
        j["raise"] = rng.randrange(4)
    j["l"] = rng.choice([None, 0, 1, 1, 1])
    j["b"] = rng.choice([True, True, False, None])
    j["v"] = value(rng)
    j["ret"] = rng.random() < 0.25
    j["t"] = rng.choice(["<F>", "", "é x"])
    return j


def call(rng, inner=0):
    r = rng.random()
    if r < 0.01:
        return ["run", rng.choice([0, 0, 1]), rng.randrange(2), rng.randrange(2)]
    if r < 0.27:
        return ["run", rng.choice([0, 0, 1, 1, 2, 3, 4])]
    if r < 0.28:
        return ["tdel"]
    if r < 0.29:
        return ["fdel", rng.choice([1, 2, 3])]
    if r < 0.30:
        return rng.choice([["trepr"], ["frepr", rng.randrange(4)], ["getstack", rng.choice([None, 3])],
                           ["printstack"] + rng.choice([[None, None], [3, None], [3, 20]]), ["mkexc", rng.randrange(4)]])
    if r < 0.46:
        return ["tcancel", rng.choice([None, "", "msg", "m2"])]
    if r < 0.52:
        return ["uncancel"]
    if r < 0.57:
        return ["fset", rng.choice([1, 1, 2, 3]), value(rng)]
    if r < 0.60:
        return ["fexc", rng.choice([1, 1, 2, 3]), rng.randrange(4)]
    if r < 0.63:
        return ["fcancel", rng.choice([1, 1, 2, 3]), rng.choice([None, "x"])]
    if r < 0.70:
        return ["fblock", rng.choice([1, 1, 2, 3]), rng.random() < .7]
    if r < 0.72:
        return ["fadd", rng.choice([1, 2]), rng.randrange(60, 63), rng.choice([None, 0, 1])]
    if r < 0.73:
        return ["aw", rng.choice([1, 1, 2]), rng.choice([1, 2, 3])]
    if r < 0.76:
        return [rng.choice(["tresult", "texception", "tset", "tsetexc"])]
    if r < 0.79:
        return ["setloop", rng.choice([None, 0, 1, 1, 1])]
    if r < 0.82:
        return ["current", rng.choice([None, None, ["f", 0], ["f", 1], ["o", 21]])]
    if r < 0.83:
        return ["enter"]
    if r < 0.87:
        return ["now"]
    if r < 0.90:
        return [rng.choice(["reg", "unreg"])]
    if r < 0.92:
        return ["get_name"]
    if r < 0.94:
        return ["set_name", name(rng)]
    if r < 0.95:
        return ["logdestroy"]
    if r < 0.97 and not inner:
        return ["cur", rng.randint(-3, 3)]
    if inner:
        return ["now"]
    return tinit(rng)


def name(rng):
    return rng.choice([None, "n", "", ["o", 20], ["o", 23], ["f", 1]])


def tinit(rng):
    return ["tinit", rng.choice([10, 11, 11, 11, 11, 12, 13, 14]), rng.choice([None, 1, 1, 1, 1, 0]), rng.choice([None, None, name(rng)]),
            rng.choice([None, None, None, 0, 1, "bad"] if rng.random() < .4 else [None, 0]), rng.random() < .4]


def gen(rng):
    exns = [[c, rng.choice([None, "", "x", "it's"]), rng.choice([None, 0, 1])] for c in
            [rng.choice(["ValueError", "ValueError", "GeneratorExit"]), rng.choice(["StopIteration", "MyStop"]),
             rng.choice(["CancelledError", "MyCancelled"]), rng.choice(["KeyboardInterrupt", "SystemExit", "MyExit", "ValueError"])]]
    if rng.random() < .5:
        exns[1][1] = rng.choice(VALUES[1:])
    first = tinit(rng)
    if rng.random() < .8:  # a task that can run
        first[1], first[2], first[4] = 11, 1, rng.choice([None, 0])
        # get_debug, iscoroutine, then is_running or call_soon
        quiet = [{"acts": [], "b": b, "l": 1, "v": None, "ret": False, "t": ""} for b in (False, True, True)]
    else:
        quiet = []
    if rng.random() < .15:
        first = ["within", rng.choice([0, 1]), first]
    calls = [first] if rng.random() < .97 else []
    for _ in range(rng.choice([0, 0, 1])):
        calls.append(["fblock", rng.choice([1, 1, 2, 3]), True])
    n = 0
    for _ in range(rng.randint(1, 7)):
        if rng.random() < .5:
            calls.append(["run", n])
            n += rng.random() < .8
        else:
            calls.append(call(rng))
    scripts = quiet + [script(rng) for _ in range(rng.choice([0, 2, 4, 8, 12]))]
    if rng.random() < .4:
        for j in scripts:
            j["acts"] = []
            j.pop("raise", None)
    return {"mod": "asynciofut", "fn": "ctask", "exns": exns, "loops": [rng.choice([1, 1, 1, 0]) for _ in range(3)],
            "loop": rng.choice([1, 1, 1, 1, 1, 1, 0, None]), "scripts": scripts, "calls": calls}


class Falsy:
    def __init__(self, w):
        self.w = w

    def __bool__(self):
        return self.w.callout(["truth", 30], False, lambda j: j["b"] is True)


class World:
    def __init__(self, c):
        self.scripts, self.log, self.handles, self.keep = [], [], [], []
        w = self
        fr = sys._getframe()
        self.tbs = [types.TracebackType(None, fr, 0, i + 1) for i in range(3)]

        class Loop:
            def __init__(self, i):
                self.i = i

            def __repr__(self):
                return w.callout(["repr", ["o", self.i]], "<R>", lambda j: j["t"])

            def get_debug(self):
                return w.callout(["debug", self.i], False, lambda j: j["b"] is True)

            def is_running(self):
                return w.callout(["running", self.i], True, lambda j: 1 if j["b"] is False else True)

            def call_soon(self, cb, *args, context):
                w.handles.append((cb, args))
                assert len(args) < 2
                return w.callout(["soon", self.i, w.cb(cb), w.enc(args[0]) if args else None, w.ctx(context)], None, lambda j: None)

            @property
            def call_exception_handler(self):
                if w.quiet:
                    return lambda ctx: None
                w.callout(["handler", self.i], None, lambda j: None)
                return lambda ctx: w.callout(["handle", [[k, v if type(v) is str and v != "s" else w.index(v) if issubclass(type(v), BaseException)
                                                          else w.enc(v)] for k, v in ctx.items()]], None, lambda j: None)

        class Attrs:
            """The attributes that `task_step_handle_result_impl` looks at."""
            @property
            def _asyncio_future_blocking(self):
                r = w.callout(["battr", w.enc(self)], w, lambda j: w if j["b"] is None else w.falsy)
                if r is w:
                    if len(w.log) % 2:
                        raise AttributeError
                    return None
                return r

            @_asyncio_future_blocking.setter
            def _asyncio_future_blocking(self, v):
                assert v is False
                w.callout(["clear", w.enc(self)], None, lambda j: None)

            @property
            def get_loop(self):
                if w.callout(["getloop", w.enc(self)], False, lambda j: j["b"] is True):
                    return lambda: w.callout(["call", 40], None, lambda j: w.loop(j["l"]))
                raise AttributeError

            @property
            def _loop(self):
                return w.callout(["loopattr", w.enc(self)], None, lambda j: w.loop(j["l"]))

            def add_done_callback(self, cb, *, context):
                w.handles.append((cb, (self,)))
                w.callout(["add", w.enc(self), w.cb(cb), w.ctx(context)], None, lambda j: None)

            def cancel(self, msg):
                return w.callout(["cancel", w.enc(self), msg], False, lambda j: j["b"] is True)

            def result(self):
                return w.callout(["result", w.enc(self)], None, lambda j: w.obj(j["v"]))

            @property
            def __class__(self):
                if w.quiet:
                    return type(self)
                return w.callout(["class", w.enc(self)], int, lambda j: types.GeneratorType if j["b"] is True else int)

        class Obj(Attrs):
            def __repr__(self):
                return w.callout(["repr", w.enc(self)], "<R>", lambda j: j["t"])

            def __str__(self):
                return w.callout(["str", w.enc(self)], "n", lambda j: w.strobj if j["b"] is True else j["t"])

        class Sub(Attrs, C.Future):
            __str__ = Obj.__str__

        class Name(str):
            pass

        class Coro:
            def __repr__(self):
                return w.callout(["repr", ["o", self.i]], "<R>", lambda j: j["t"])

            def send(self, v):
                assert v is None
                return w.answer(["send", self.i])

            def throw(self, e):
                return w.answer(["throw", self.i, w.index(e)])

        self.futs, self.exns = [], []
        self.quiet, self.strobj, self.falsy = False, Name("n"), Falsy(self)
        self.loops = [Loop(i) for i in range(3)]
        self.task = C.Task.__new__(C.Task)
        self.futs = [self.task] + [cls(loop=self.loops[l]) for cls, l in zip((C.Future, C.Future, Sub), c["loops"])]
        self.objs = {20: Obj(), 21: Obj(), 22: (x for x in ()), 23: "s"}
        kinds = [type("Coro", (Coro,), {}) for _ in range(3)]
        async def native():
            pass
        self.coros = {10: native()}
        for i in range(11, 15):
            self.coros[i] = kinds[i % 3]()
            self.coros[i].i = i
        self.ctxs = []
        for i in range(2):
            x = contextvars.Context()
            x.run(CV.set, 100 + i)
            self.ctxs.append(x)
        self.entered = []
        exns = []
        for cls, arg, tb in c["exns"]:
            e = CLS[cls](*([] if arg is None else [arg if isinstance(arg, str) else self.obj(arg)]))
            e.__traceback__ = None if tb is None else self.tbs[tb]
            exns.append(e)
        self.exns = exns
        self.scripts, self.log = list(c["scripts"]), []

    # -- encodings
    def loop(self, i):
        return None if i is None else self.loops[i]

    def obj(self, v):
        return None if v is None else self.futs[v[1]] if v[0] == "f" else self.objs[v[1]]

    def enc(self, x):
        if x is None:
            return None
        for i, f in enumerate(self.futs):
            if f is x:
                return ["f", i]
        # the text in a StopIteration of the case is 99
        return next((["o", i] for i, o in self.objs.items() if o is x), ["o", 99] if type(x) is str else x)

    def cb(self, cb):
        if type(cb).__name__ == "TaskStepMethWrapper":
            r = gc.get_referents(cb)[1:]
            assert r[0] is self.task is cb.__self__ and len(r) < 3
            return ["step", 0, self.index(r[1]) if len(r) == 2 else None]
        if type(cb) is types.BuiltinFunctionType:
            assert cb.__self__ is self.task and cb.__name__ == "task_wakeup"
            return ["wakeup", 0]
        return ["user", cb]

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
        for f in self.futs:
            try:
                e = f._exception
            except RuntimeError:
                continue
            if e is not None:
                self.index(e)

    # -- calls out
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

    def answer(self, what):
        r = self.callout(what, [None], lambda j: [self.obj(j["v"])] if j["ret"] else (self.obj(j["v"]),))
        if type(r) is tuple:
            return r[0]
        e = StopIteration(*([] if r[0] is None else r))
        self.index(e)
        raise e

    def getstack(self, name, t, *a):
        return self.callout([name, self.enc(t), *a], None, lambda j: self.obj(j["v"]))

    def repr(self, x):
        return self.callout(["repr", self.enc(x)], "<R>", lambda j: j["t"])

    def iscoroutine(self, c):
        i = next(i for i, x in self.coros.items() if x is c)
        return self.callout(["iscoro", i], True, lambda j: j["b"] is not False)

    def stack(self):
        return self.callout(["stack"], None, lambda j: self.obj(j["v"]))

    def get_event_loop(self):
        return self.callout(["loop"], self.loops[1], lambda j: self.loops[1 if j["l"] is None else j["l"]])

    def logged(self, thunk, enc=lambda v: v):
        try:
            r = thunk()
        except BaseException as e:
            r, exc = None, e
        else:
            exc = None
        self.sync()
        if exc is not None:
            if exc.__context__ is not None:
                self.index(exc.__context__)  # it was made first
            self.log.append(["exc", self.index(exc)])
        else:
            self.log.append(["ret", enc(r)])

    def name(self, v):
        return self.obj(v) if isinstance(v, list) else v

    def exact_name(self, v):
        assert v is None or type(v) is str or v is self.strobj
        return 50 if v is self.strobj else v

    def call(self, a):
        t, f = self.task, self.futs[a[1]] if a[0][0] in "fa" else None
        match a:
            case ["tinit", coro, loop, name, ctx, eager]:
                ctx = None if ctx is None else "s" if ctx == "bad" else self.ctxs[ctx]
                self.logged(lambda: t.__init__(self.coros[coro], loop=self.loop(loop), name=self.name(name), context=ctx, eager_start=eager))
            case ["within", c, b]:
                if any(c == x for x in self.entered) or self.inside(self.ctxs[c]):
                    self.log.append(["entered"])
                    return
                self.entered.append(c)
                self.ctxs[c].run(self.call, b)
                self.entered.pop()
            case ["tcancel", m]:
                self.logged(lambda: t.cancel(m))
            case ["uncancel"]:
                self.logged(t.uncancel)
            case ["run", k, nargs, nkw] if k < len(self.handles) and type(self.handles[k][0]).__name__ == "TaskStepMethWrapper":
                self.logged(lambda: self.handles[k][0](*[1] * nargs, **dict.fromkeys("a"[:nkw])))
            case ["run", k, *_]:
                if k >= len(self.handles):
                    self.log.append(["gone"])
                    return
                cb, args = self.handles[k]
                if type(cb) is int:
                    self.log.append(["user"])
                    return
                self.logged(lambda: cb(*args))
            case ["fset", _, v]:
                self.logged(lambda: C.Future.set_result(f, self.obj(v)))
            case ["fexc", _, e]:
                self.logged(lambda: C.Future.set_exception(f, self.exns[e]))
            case ["fcancel", _, m]:
                self.logged(lambda: C.Future.cancel(f, m))
            case ["fblock", _, b]:
                self.logged(lambda: C.Future._asyncio_future_blocking.__set__(f, b))
            case ["fadd", _, u, c]:
                self.logged(lambda: C.Future.add_done_callback(f, u, context=None if c is None else self.ctxs[c]))
            case ["aw", _, i]:
                self.logged(lambda: C.future_add_to_awaited_by(f, self.futs[i]))
            case ["tresult"]:
                self.logged(t.result, self.enc)
            case ["texception"]:
                self.logged(t.exception, lambda e: None if e is None else self.index(e))
            case ["tset"]:
                self.logged(lambda: t.set_result(self))
            case ["tsetexc"]:
                self.logged(lambda: t.set_exception(self))
            case ["tdel"]:  # not for a task without a loop: see the note of the entry
                if C.Future._loop.__get__(t) is not None:
                    self.logged(lambda: C.Task.__del__(t))
            case ["fdel", _]:
                self.logged(lambda: C.Future.__del__(f))
            case ["trepr"]:
                self.logged(lambda: C.Task.__repr__(t))
            case ["frepr", _]:
                self.logged(lambda: C.Future.__repr__(f))
            case ["getstack", l]:
                self.logged(lambda: t.get_stack() if l is None else t.get_stack(limit=l), self.enc)
            case ["printstack", l, o]:
                self.logged(lambda: t.print_stack() if l is None else t.print_stack(limit=l, file=o), self.enc)
            case ["mkexc", i]:
                self.logged(self.futs[i]._make_cancelled_error, self.index)
            case ["setloop", l]:
                C._set_running_loop(self.loop(l))
            case ["current", v]:
                l = C._get_running_loop()
                if l is not None:
                    C._swap_current_task(l, self.obj(v))
            case ["enter"]:
                l = C._get_running_loop()
                self.logged(lambda: None if l is None else C._enter_task(l, None))
            case ["now"]:
                self.log.append(["now", self.current()])
            case ["reg"]:
                C._register_task(t)
            case ["unreg"]:
                C._unregister_task(t)
            case ["get_name"]:
                self.logged(t.get_name, self.exact_name)
            case ["set_name", v]:
                self.logged(lambda: t.set_name(self.name(v)))
            case ["logdestroy"]:
                self.logged(lambda: setattr(t, "_log_destroy_pending", self.falsy))
            case ["cur", v]:
                CV.set(v)
            case _:
                raise AssertionError(a)

    def inside(self, c):
        try:
            c.run(lambda: None)
        except RuntimeError:
            return True
        return False

    def current(self):
        l = C._get_running_loop()
        C._set_running_loop(self.loops[0])
        r = self.enc(C.current_task(self.loops[0]))
        C._set_running_loop(l)
        return r

    # -- the state
    def tb(self, t):
        if t is None:
            return None
        while t.tb_next is not None:
            t = t.tb_next
        return next((i for i, u in enumerate(self.tbs) if u is t), None)

    def val(self, v):
        return next((1000 + i for i, f in enumerate(self.futs) if f is v), None) or next((2000 + i for i, o in self.objs.items() if o is v), None)

    def args(self, e):
        if isinstance(e, StopIteration) and e.args and (type(e.args[0]) is not str or e.args[0] == "s"):
            return [self.val(e.args[0])]
        return [re.sub("<_contextvars.Context object at 0x[0-9a-f]*>", "<ctx>", re.sub("<generator object [^ ]* at 0x[0-9a-f]*>", "<gen>", x)) if type(x) is str else x for x in e.args]

    def fut(self, i, f):
        F, ix = C.Future, lambda e: None if e is None else self.index(e)
        if F._loop.__get__(f) is None:
            return "uninit"
        aw = F._asyncio_awaited_by.__get__(f)
        return [F._state.__get__(f), self.enc(F._result.__get__(f)), ix(F._exception.__get__(f)), F._loop.__get__(f).i,
                [[self.cb(cb), self.ctx(c)] for cb, c in F._callbacks.__get__(f) or ()], self.enc(F._source_traceback.__get__(f)),
                None if aw is None else sorted(self.enc(x)[1] for x in aw), F._cancel_message.__get__(f),
                F._asyncio_future_blocking.__get__(f), F._log_traceback.__get__(f), i]

    def registered(self):
        a = ctypes.cast(id(self.task) + C.Task.__basicsize__ - 16, ctypes.POINTER(ctypes.c_void_p))
        assert (a[0] is None) == (a[1] is None)
        return a[0] is not None

    def dump(self):
        t, ix = self.task, lambda e: None if e is None else self.index(e)
        c = t.get_coro()
        assert c is t._coro
        task = [None if c is None else next(i for i, x in self.coros.items() if x is c), None if t.get_context() is None else self.ctx(t.get_context()),
                self.enc(t._fut_waiter), t._must_cancel, t._log_destroy_pending, t.cancelling(), self.registered(), self.current()]
        futs = [self.fut(i, f) for i, f in enumerate(self.futs)]
        exns = [[type(e).__name__, self.args(e), ix(e.__cause__), ix(e.__context__), e.__suppress_context__,
                 self.tb(e.__traceback__)] for e in self.exns]
        log, self.log = self.log, []
        return [futs[0], task, futs[1:], exns, log]


def unraisable(u):
    assert u.object is None and u.err_msg.startswith("Exception ignored while calling asyncio function <function World"), u
    W[-1].log.append(["unraisable", W[-1].index(u.exc_value)])


def counter():
    """How many tasks the module instance has given a number to."""
    w = types.SimpleNamespace(repr=lambda t: "", iscoroutine=lambda c: True, stack=lambda: None)
    W.append(w)
    l = types.SimpleNamespace(get_debug=lambda: False, call_soon=lambda *a, context: None, call_exception_handler=lambda c: None)
    t = C.Task(w, loop=l)
    t._log_destroy_pending = False
    W.pop()
    return int(t.get_name()[5:])


def run(c):
    n0 = counter()
    W.append(types.SimpleNamespace(index=lambda e: None))
    w = World(c)
    W[-1] = w
    CV.set(0)
    C._set_running_loop(w.loop(c["loop"]))
    try:
        out, names = [], []
        for a in c["calls"]:
            w.call(a)
            d = w.dump()
            for x in d[4]:
                if x[0] == "ret" and isinstance(x[1], str) and x[1].startswith("Task-"):
                    x[1] = f"Task-{int(x[1][5:]) - n0}"
            out.append(d)
        return {"ok": out}
    finally:
        w.scripts = []
        w.quiet = True
        w.task._log_destroy_pending = False
        C._set_running_loop(w.loops[0])
        C._swap_current_task(w.loops[0], None)
        C._set_running_loop(None)
        C._unregister_task(w.task)
        for f in w.futs:
            if C.Future._loop.__get__(f) is not None:
                C.Future._log_traceback.__set__(f, False)
        w.coros[10].close()
        KEEP.append(w)
        del KEEP[:-1]
        W.pop()


KEEP = []  # the last world: nothing of it goes away while it runs


def run_python(c):
    old, sys.unraisablehook = sys.unraisablehook, unraisable
    try:
        return contextvars.Context().run(run, c)
    finally:
        sys.unraisablehook = old


if __name__ == "__main__":
    main(gen, run_python)
