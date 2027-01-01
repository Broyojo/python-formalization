"""Differential test of Lib/asyncio/staggered.py and Lib/asyncio/trsock.py.

    python3 difftest/textlibs_aiostag.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiobase.py. The loop, the tasks, the events and the socket are stand-ins that write down what is asked of them: nothing is waited for, and no socket is opened.
staggered_race() itself runs from its call to its end. The functions that it makes are run alone too, from its own code, with cells of the test for the variables that they share. What a cell holds is changed by the calls now and then, as the other
tasks would do it; the model gets such a change with the answer of the call.
"""

import asyncio.staggered as M
import asyncio.trsock as TR
import copy
import socket
import sys
import types

import common
import textlibs_aiobase as B
from textlibs_pdbout import LEFT
from textlibs_aiobase import A, Aw, C, CANCEL, EXIT, F, Named, NS, Patch, T, Text, U, X, boolish, finished, flt, known, meth, no, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
NAMES = ["loop", "delay", "parent_task", "enum_coro_fns", "winner_result", "winner_index", "unhandled_exceptions", "exceptions", "running_tasks", "on_completed_fut"]
CODE = {c.co_name: c for c in M.staggered_race.__code__.co_consts if isinstance(c, types.CodeType)}
CASE = []
C.SILENT.add("exc.args")


class Canc(CANCEL):
    """A CancelledError that is asked for its arguments by the module"""

    @property
    def args(self):
        if sys._getframe(1).f_code.co_filename != M.__file__:
            return BaseException.args.__get__(self)
        w = CASE[0]
        old, w.bad = w.bad, 0
        try:
            return w.call("exc.args", (self,), {}, lambda w: tuple(some(w) for _ in range(w.rng.choice([0, 0, 1, 1, 2]))), [])
        finally:
            w.bad = old

    @args.setter
    def args(self, v):
        BaseException.args.__set__(self, v)


Canc.__name__ = Canc.__qualname__ = "CancelledError"
for l in (U.P.EXC, U.ERR, EXIT):
    l[:] = [Canc if e is CANCEL else e for e in l]
U.ERR.append(Canc)


class Tasks(set):
    """The set of the running tasks: the order in which they came in is kept beside it, and its own order is written down where it is gone through."""
    __hash__ = None

    def __init__(self):
        super().__init__()
        self.order = []
        CASE[0].tasks = self

    def add(self, x):
        if x not in self:
            self.order.append(x)
        super().add(x)

    def discard(self, x):
        if x in self:
            self.order = [v for v in self.order if v is not x]
        super().discard(x)

    def __iter__(self):
        w = CASE[0]
        w.going = True
        w.log.append(["the order of a set", [[U.val(v) for v in self.order]], []])
        w.script.append(["ok", [U.val(v) for v in set.__iter__(self)], []])
        return set.__iter__(self)


def rest(e):
    """An enumerate object: the next number, and what is left of a list or the iterator of an object"""
    _, (i, k) = e.__reduce__()
    return [U.val(k), U.val(i) if isinstance(i, X) else [U.val(v) for v in copy.copy(i)]]


COROS = {}
plain_coroutine, plain_function = T.VALUES[types.CoroutineType], T.VALUES[types.FunctionType]


def coroutine(c):
    if c.__name__ != "run_one_coro":
        return plain_coroutine(c)
    if id(c) not in COROS:
        v = c.cr_frame.f_locals
        COROS[id(c)] = c, [{"m": c.__name__}, U.val(v["ok_to_start"]), U.val(v["previous_failed"])]
        c.close()
    return COROS[id(c)][1]


T.VALUES[types.CoroutineType] = coroutine
T.VALUES[types.FunctionType] = lambda f: {"m": "task_done"} if f.__code__ is CODE["task_done"] else plain_function(f)
T.VALUES[Tasks] = lambda s: [U.val(v) for v in s.order]
T.VALUES[enumerate] = rest


class Cells:
    """The shared variables, by name"""

    def __init__(self, cells):
        object.__setattr__(self, "cells", cells)

    @property
    def __dict__(self):
        d = {}
        for n in NAMES:
            try:
                d[n] = self.cells[n].cell_contents
            except (KeyError, ValueError):
                pass
        return d


class World(U.World):
    """Behind a call the shared variables are changed now and then."""
    cells = tasks = going = change = None

    def call(self, name, args=(), kw={}, give=None, exc=None):
        self.look()
        if name in ("create_future", "await"):
            self.going = False
        n = len(self.script)
        try:
            return super().call(name, args, kw, give, [Canc if c is CANCEL else c for c in exc] if exc else exc)
        finally:
            if len(self.script) > n and self.cells and self.change:
                self.script[-1][2].extend([k, U.val(self.cells[k].cell_contents) if v else {"m": "DELETED"}] for k, v in self.change(self, name))

    def look(self):
        """The cells of staggered_race(), when it has made its functions"""
        f = getattr(self, "frame", None)
        if f is not None and self.cells is None and "on_completed_fut" in f.f_locals:
            self.cells = {}
            for n in ("task_done", "run_one_coro"):
                g = f.f_locals[n]
                self.cells.update(zip(g.__code__.co_freevars, g.__closure__))
            name(self.cells)


U.World = World


def name(cells):
    """The two lists are known by numbers."""
    for k, n in (1, "exceptions"), (2, "unhandled_exceptions"):
        try:
            l = cells[n].cell_contents
        except (KeyError, ValueError):
            continue
        U.NEW[id(l)] = 0, k, l


an_error = lambda w: U.P.make(w.rng.choice([ValueError, OSError, KeyError, RuntimeError, TimeoutError, Canc, KeyboardInterrupt, SystemExit, StopIteration]), w.rng.choice(["", "m", "é"]))
event = lambda w: X(w, {"wait": meth(waits, [RuntimeError]), "set": meth(None, [RuntimeError])}) if w.rng.random() < .985 else None
task = lambda w: X(w, {"add_done_callback": meth(None, [RuntimeError]), "cancel": meth(r_(True, True, False, X), [RuntimeError, TypeError]), "cancelled": meth(no, [RuntimeError]), "exception": meth(lambda w: None if w.rng.random() < .5 else an_error(w), [Canc, RuntimeError])}) if w.rng.random() < .99 else None


class Wait(Aw):
    """What is awaited, with the exceptions that it may raise, and how often it does"""

    def __await__(self):
        yield from ()
        w, old = self.w, list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        bad, w.bad = w.bad, max(w.bad, self.__dict__["often"])
        try:
            return w.call("await", (self,), {}, some, self.__dict__["exc"])
        finally:
            U.P.EXC[:], w.bad = old, bad


Wait.__name__ = Wait.__qualname__ = "AnObject"


def wait(often, *exc):
    def f(w):
        if w.rng.random() > .99:
            return w.rng.choice([None, 5, "a"])
        a = Wait(w, {"done": meth(no, [RuntimeError]), "set_result": meth(None, [RuntimeError])})
        a.__dict__.update(often=often, exc=list(exc))
        return a
    return f


waits = wait(.02, Canc)
future = wait(.3, *[Canc] * 8, KeyboardInterrupt)
timed = wait(.5, *[TimeoutError] * 8, Canc, OSError)
coro_fn = lambda w: X(w, ret=wait(.45, OSError, OSError, ValueError, Canc, Canc, SystemExit, KeyboardInterrupt)) if w.rng.random() < .97 else w.rng.choice([None, 5, "a"])
a_loop = lambda w: X(w, {"create_task": meth(task, [RuntimeError]), "create_future": meth(future, [RuntimeError])})
delay = r_(None, lambda w: flt(w, 0.25), lambda w: flt(w, 0.25), 0, 1, True, X, "a")


def fns(w):
    if w.rng.random() < .15:
        return A.Rows(w, coro_fn)
    l = [coro_fn(w) for _ in range(w.rng.choice([0, 1, 2, 2, 3, 4]))]
    return w.rng.choice([known(l), known(l), tuple(l)]) if w.rng.random() < .96 else w.rng.choice([None, 5, "ab", known({"a": 1, "b": 2}), b"ab", ()])


def put(w, n, v):
    w.cells[n].cell_contents = v
    return [(n, True)]


def has(w, n):
    return n in vars(Cells(w.cells))


def fewer(w, n=1):
    """Some tasks are done."""
    for x in w.rng.sample(w.tasks.order, min(n, len(w.tasks.order))):
        w.tasks.discard(x)
    return [("running_tasks", True)]


def more(w):
    w.tasks.add(task(w))
    return [("running_tasks", True)]


def push(w, n, v):
    if has(w, n):
        w.cells[n].cell_contents.append(v)
        return [(n, True)]
    return []


def while_racing(w, what):
    """What the tasks do while staggered_race() waits"""
    r = w.rng
    if w.going:         # the set is gone through: it only grows
        return more(w) if r.random() < .004 else []
    if what != "await":
        return more(w) if r.random() < .01 else []
    l = []
    if r.random() < .5:
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            l += push(w, "exceptions", an_error(w))
    if r.random() < .5 and w.cells["winner_index"].cell_contents is None:
        l += put(w, "winner_index", len(w.cells["exceptions"].cell_contents)) + put(w, "winner_result", some(w)) + push(w, "exceptions", None)
    if r.random() < .12:
        l += push(w, "unhandled_exceptions", an_error(w))
    for _ in range(r.choice([0, 0, 1, 2])):
        l += more(w)
    return l + fewer(w, 99 if r.random() < .6 or len(w.log) > 80 else r.choice([0, 1, 2]))


def while_one(w, what):
    """What the other tasks and the end of staggered_race() do to the variables that a function uses"""
    r = w.rng
    if w.going:
        return more(w) if r.random() < .02 else []
    if r.random() > (.35 if what == "await" else .03):
        return []
    k = r.choice(["few", "few", "more", "won", "push", "fut", "gone", "unhandled"])
    if k == "few":
        return fewer(w, r.choice([1, 2, 99]))
    if k == "more":
        return more(w)
    if k == "won":
        return put(w, "winner_index", r.choice([0, 1, None]))
    if k == "push":
        return push(w, "exceptions", an_error(w))
    if k == "unhandled":
        return push(w, "unhandled_exceptions", an_error(w))
    if k == "fut":
        return put(w, "on_completed_fut", None if r.random() < .5 else future(w))
    return gone(w) if r.random() < .3 else []


def gone(w):
    l = [n for n in ("exceptions", "unhandled_exceptions", "parent_task") if has(w, n)]
    for n in l:
        del w.cells[n].cell_contents
    return [(n, False) for n in l]


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    group = type("ExceptionGroup", (Exception,), {"known": True})
    now = lambda w: w.rng.choice(w.tasks.order) if w.tasks and w.tasks.order and w.rng.random() < .7 else task(w)
    new = [("events", NS(get_running_loop=fn("events.get_running_loop", a_loop))), ("locks", NS(Event=fn("locks.Event", event))), ("set", Tasks), ("ExceptionGroup", fn("ExceptionGroup", lambda w: U.P.make(group, "staggered race failed (1 sub-exception)") if w.rng.random() < .97 else w.rng.choice([None, X(w)]), [TypeError])),
           ("tasks", NS(current_task=fn("tasks.current_task", now), wait_for=fn("tasks.wait_for", timed, [RuntimeError, TimeoutError]))),
           ("futures", NS(future_add_to_awaited_by=fn("futures.future_add_to_awaited_by", None), future_discard_from_awaited_by=fn("futures.future_discard_from_awaited_by", None)))]
    return V(B.out(w), Patch(*[(M, n, f) for n, f in new]))


class V:
    def __init__(self, *l):
        self.l = l

    def __enter__(self):
        for p in self.l:
            p.__enter__()

    def __exit__(self, *e):
        for p in reversed(self.l):
            p.__exit__(*e)


def start(w, n, bad):
    w.op, w.pool, w.bad = n, None, w.rng.choice(bad)
    CASE[:] = [w]
    COROS.clear()


def shared(w):
    """Cells for the functions that staggered_race() makes"""
    r = w.rng
    done = r.choice([0, 0, 1, 2, 3])
    left = lambda: enumerate([coro_fn(w) for _ in range(r.choice([0, 1, 2, 3]))] if r.random() < .8 else A.Rows(w, coro_fn), done)
    tasks_ = Tasks()
    for _ in range(r.choice([0, 1, 1, 2, 3])):
        tasks_.add(task(w))
    old = w.bad
    w.bad = 0
    e = left()
    w.bad = old
    w.log.clear(), w.script.clear()
    v = {"loop": a_loop(w), "delay": delay(w), "parent_task": r.choice([None, task(w)]), "enum_coro_fns": e, "winner_result": None, "winner_index": None if r.random() < .9 else 0, "unhandled_exceptions": [an_error(w) for _ in range(r.choice([0, 0, 1]))],
         "exceptions": [an_error(w) for _ in range(done if r.random() < .95 else r.randrange(4))], "running_tasks": tasks_, "on_completed_fut": None if r.random() < .25 else future(w)}
    w.cells = {n: types.CellType(x) for n, x in v.items()}
    if r.random() < .04:
        gone(w)
    name(w.cells)
    w.change = while_one
    return v


def made(w, n):
    """The function n of staggered_race(), with the cells of the test"""
    code = CODE[n]
    cells = {**w.cells, "task_done": types.CellType(), "run_one_coro": types.CellType()}
    for k in ("task_done", "run_one_coro"):
        c = CODE[k]
        cells[k].cell_contents = types.FunctionType(c, M.__dict__, k, None, tuple(cells[x] for x in c.co_freevars))
    return cells[n].cell_contents


def case(n, args, left, run, w):
    attrs = [[k, U.val(v)] for k, v in vars(Cells(w.cells)).items()] if w.cells else []
    cells = Cells(w.cells or {})
    w.seen_cells = cells

    def run_():
        with out(w):
            try:
                return w.born(run())
            finally:
                object.__setattr__(cells, "cells", w.cells or {})
    return F.Left([*args], *left), None, [], run_, attrs, [("", cells, k) for k in NAMES]


def op_done(w):
    start(w, "stgDone", (0, 0, .02, .1))
    shared(w)
    t = w.rng.choice(w.tasks.order) if w.tasks.order and w.rng.random() < .85 else task(w)
    return case("stgDone", [t], [], lambda: made(w, "task_done")(t), w)


def op_one(w):
    start(w, "stgOne", (0, 0, 0, .02, .06))
    shared(w)
    k, p, b = event(w), None if w.rng.random() < .3 else event(w), w.rng.random() < .97
    return case("stgOne", [b, k, p], [], lambda: finished(made(w, "run_one_coro")(k, p), b), w)


def op_race(w):
    start(w, "stgRace", (0, 0, 0, .01, .04))
    f, d, b = fns(w), delay(w), w.rng.random() < .97
    l = [] if w.rng.random() < .4 else [w.rng.choice([None, a_loop(w), a_loop(w), a_loop(w)]) if w.rng.random() < .97 else some(w)]
    w.change = while_racing

    def run():
        c = M.staggered_race(f, d, **({"loop": l[0]} if l else {}))
        w.frame = c.cr_frame
        try:
            return finished(c, b)
        finally:
            w.look()
    return case("stgRace", [b, f, d], [l[0] if l else LEFT], run, w)


for n, f, k in ("stgDone", op_done, 3), ("stgOne", op_one, 5), ("stgRace", op_race, 6):
    U.OPS[n], U.WEIGHTS[n] = f, k

# ---- trsock.py
TS = TR.TransportSocket


class Me(A.Me, TS):
    """self, an instance of a subclass"""


Me.__name__ = Me.__qualname__ = "AnObject"
T.VALUES[socket.AddressFamily] = T.VALUES[socket.SocketKind] = lambda x: U.val(int(x))
OSE = [OSError] * 4 + [RuntimeError, AttributeError]
number = r_(5, 7, 0, -1, -1, True, X, None, 10 ** 5000, lambda w: flt(w, -1.0))
address = r_(("1.2.3.4", 80), ("1.2.3.4", 80), ("::1", 80, 0, 0), "", "/run/x", "é'", None, (), X, b"\0x", b"", lambda w: known([1]), 0, lambda w: flt(w, 1.5), Text("p"))
family = r_(socket.AF_INET, socket.AF_INET6, socket.AF_UNIX, 2, 99, X, None, Text("f"))
kind = r_(socket.SOCK_STREAM, socket.SOCK_DGRAM, 1, 2049, X, None)
proto = r_(0, 6, 17, -1, True, X, None, Text("q"))
sock = lambda w: X(w, {**{n: meth(some, [OSError]) for n in ("dup", "get_inheritable", "getsockopt", "getsockbyname")}, **{n: meth(None, [OSError, TypeError]) for n in ("shutdown", "setsockopt")}, "fileno": meth(number, [OSError]), "getsockname": meth(address, OSE), "getpeername": meth(address, OSE), "family": family, "type": kind, "proto": proto}) if w.rng.random() < .98 else w.rng.choice([None, 5])
ME = {"_sock": sock, "fileno": meth(number, [OSError]), "getsockname": meth(address, OSE), "getpeername": meth(address, OSE), "family": family, "type": kind, "proto": proto}
self_ = lambda w, gives={}: Me(w, ME)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        CASE[:] = [w]
        return B.out(w)
    F.op(n, f, *fixed, **{"self_": self_, "outside": outside, "bad": (0, 0, .02, .1), "weight": .5, **k})


add("trsInit", TS.__init__, some)
for n in "family", "type", "proto":
    add("trsRead" + n, vars(TS)[n].fget)
for n in "fileno", "dup", "get_inheritable", "getpeername", "getsockname", "getsockbyname":
    add("trsAsk" + n, getattr(TS, n))
add("trsShut", TS.shutdown, r_(0, 1, 2, None, X, "a"))
more_args = lambda w: tuple(some(w) for _ in range(w.rng.randrange(4)))
names = lambda w: known({k: some(w) for k in ("level", "optname", "buflen", "é") if w.rng.random() < .3})
add("trsGetOpt", lambda o, a, k: TS.getsockopt(o, *a, **k), more_args, names)
add("trsSetOpt", lambda o, a, k: TS.setsockopt(o, *a, **k), more_args, names)
add("trsState", TS.__getstate__)
add("trsGetTime", TS.gettimeout)
add("trsSetTime", TS.settimeout, r_(0, 0, lambda w: flt(w, 0.0), lambda w: flt(w, -0.0), False, True, 1, None, lambda w: flt(w, 5.5), lambda w: flt(w, float("nan")), "0", "", (), 10 ** 5000, X, X, b"", lambda w: known([0])), weight=1)
add("trsBlock", TS.setblocking, boolish, weight=1)
add("trsRepr", TS.__repr__, weight=6, bad=(0, 0, .02, .05))


U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()


def gen_case(r):
    c = T.gen_case(r)
    for c_, _ in COROS.values():
        c_.close()
    return c


if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
