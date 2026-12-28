"""One step of the methods of asyncio's Lock, Event, Semaphore, BoundedSemaphore and Queue.

    python3 difftest/asyncio_step_diff.py --cases 20000 --seed 1

A case makes one lock, one event, one semaphore and one queue with futures of any state in their
deques, and runs a list of actions: coroutines are started, and resumed by `send(None)` or
`throw(exc)` at any moment, methods are called, futures are completed, cancelled or given a
callback, and the state of the objects is set again (so that a coroutine wakes up in a state that
no schedule makes). After each action everything is compared: the result, or the exception with
its type and text; each future's state and callbacks; the handles given to `loop.call_soon`, in
order, with the future that is their argument; every field and every deque.
The futures are those of C or those of Python (`"py"`).
"""

import asyncio
import collections
import heapq
from asyncio import events, futures, locks, queues

from common import main

KINDS = {"fifo": asyncio.Queue, "lifo": asyncio.LifoQueue, "prio": asyncio.PriorityQueue}
EXCS = {c.__name__: c for c in (asyncio.CancelledError, ValueError, KeyError, RuntimeError, TimeoutError,
                                KeyboardInterrupt)}


class Loop:
    """An event loop that writes down what it is asked to call."""

    def __init__(self, cls):
        self.cls, self.futs, self.ready = cls, [], []

    def get_debug(self):
        return False

    def call_exception_handler(self, ctx):
        pass

    def create_future(self):
        f = self.cls(loop=self)
        self.futs.append(f)
        return f

    def call_soon(self, cb, *args, context=None):
        assert len(args) == 1
        self.ready.append([cb.t, self.index(args[0])])

    def index(self, f):
        return next(i for i, g in enumerate(self.futs) if g is f)


class Wakeup:
    def __init__(self, t):
        self.t = t

    def __call__(self, fut):
        raise AssertionError("not run")


def gen_state(rng, n, coros):
    """`n` futures exist; a deque holds some of them, each once (mostly), in any order."""
    def deque_(always=()):
        xs = [i for i in range(n) if rng.random() < 0.45]
        rng.shuffle(xs)
        if xs and rng.random() < 0.05:
            xs.append(rng.choice(xs))
        return xs
    kind = rng.choice(["fifo", "lifo", "prio"])
    items = [rng.randint(-3, 6) for _ in range(rng.choice([0, 0, 1, 2, 3, 5]))]
    if kind == "prio" and rng.random() < 0.8:
        heapq.heapify(items)
    v = rng.choice([0, 0, 1, 1, 2, 3, -1])
    return {"lock": [rng.random() < 0.5, deque_()],
            "event": [rng.random() < 0.4, deque_()],
            "sem": [v, deque_(), rng.choice([None, v, v + 1, 2, 0])],
            "queue": [kind, rng.choice([0, -1, 1, len(items), len(items), len(items) + 1, 2]), items, deque_(), deque_(),
                      rng.choice([0, 1, 1, 2, len(items)]), rng.random() < 0.3, deque_(), rng.random() < 0.2]}


def gen_exc(rng):
    r = rng.random()
    if r < 0.5:
        return None
    if r < 0.85:
        return ["CancelledError", ""]
    c = rng.choice(["ValueError", "RuntimeError", "TimeoutError", "KeyboardInterrupt"])
    return [c, rng.choice(["", "x", "boom é"])]


def gen(rng):
    if rng.random() < 0.02:
        return {"mod": "asynciolocks", "fn": "step", "binit": rng.choice([0, 1, 2, -1, -5, 2**70, -2**70, rng.randint(-9, 9)])}
    n = rng.randint(0, 5)
    futs = []
    for i in range(n):
        r = rng.random()
        if r < 0.55:
            futs.append(["pending", [rng.randint(0, 9) for _ in range(rng.choice([0, 1, 1, 2]))]])
        elif r < 0.75:
            futs.append(["cancelled", []])
        else:
            futs.append([[rng.choice([None, True, False, 3])], []])
    focus = rng.choice(["qPut", "qGet", "qJoin", "lAcq", "eWait", "sAcq", None, None])
    state = gen_state(rng, n, 0)
    acts, k = [], 0
    m = n  # an upper bound of the number of futures; actions on others are left out by both sides
    for _ in range(rng.randint(1, 9)):
        r = rng.random()
        if r < 0.33 or k == 0 and r < 0.6:
            op = focus or rng.choice(["qPut", "qGet", "qJoin", "lAcq", "eWait", "sAcq"])
            acts.append(["start", k, op] + ([rng.randint(-3, 6)] if op == "qPut" else []))
            k += 1
        elif r < 0.65 and k:
            acts.append(["resume", rng.randrange(k), gen_exc(rng)])
        elif r < 0.80:
            name = rng.choice(["put_nowait", "get_nowait", "task_done", "shutdown", "l_release", "e_set", "e_clear",
                               "s_release", "s_release", "_wake_up_next", "put_nowait", "get_nowait"])
            acts.append(["call", name] + ([rng.randint(-3, 6)] if name == "put_nowait" else
                                          [rng.random() < 0.4] if name == "shutdown" else []))
        elif r < 0.90 and k + n:
            # the futures of the coroutines have the numbers from n on; a number that is not there yet is skipped
            acts.append([rng.choice(["fres", "fcancel", "fcb"]), rng.randrange(n + k), rng.randint(0, 9)])
        elif r < 0.95:
            acts.append(["poke"])
    # run it in Python once to know which futures exist, so that `set` and the future actions are valid
    return {"mod": "asynciolocks", "fn": "step", "py": rng.random() < 0.5, "futs": futs, "state": state,
            "acts": resolve(rng, futs, state, acts)}


def resolve(rng, futs, state, acts):
    """Replaces `poke` by a new state over the futures that exist, in which every waiting coroutine
    has its future in its deque with probability 0.8, and drops actions on futures that do not exist."""
    case = {"py": True, "futs": futs, "state": state}
    w = PyWorld(case)
    out = []
    try:
        for a in acts:
            n = len(w.loop.futs)
            if a[0] == "poke":
                st = gen_state(rng, n, 0)
                # the class of the queue cannot change
                st["queue"][0] = state["queue"][0]
                for op, f in w.waiting.values():
                    if rng.random() < 0.8:
                        d = {"qPut": st["queue"][4], "qGet": st["queue"][3], "qJoin": st["queue"][7],
                             "lAcq": st["lock"][1], "eWait": st["event"][1], "sAcq": st["sem"][1]}[op]
                        if f not in d:
                            d.insert(rng.randint(0, len(d)), f)
                a = ["set", st]
            elif a[0] in ("fres", "fcancel", "fcb"):
                if a[1] >= n:
                    continue
            w.act(a)
            out.append(a)
    finally:
        w.close()
    return out


class PyWorld:
    def __init__(self, c):
        self.loop = Loop(futures._PyFuture if c["py"] else asyncio.Future)
        events._set_running_loop(self.loop)
        for st, cbs in c["futs"]:
            f = self.loop.create_future()
            for t in cbs:
                f.add_done_callback(Wakeup(t))
            if st == "cancelled":
                f.cancel()
            elif st != "pending":
                f.set_result(st[0])
        s = c["state"]
        self.lock, self.event = asyncio.Lock(), asyncio.Event()
        self.sem = asyncio.Semaphore() if s["sem"][2] is None else asyncio.BoundedSemaphore()
        self.queue = KINDS[s["queue"][0]]()
        self.coros, self.waiting = {}, {}
        self.set(s)

    def set(self, s):
        fs = self.loop.futs
        dq = lambda xs: collections.deque(fs[i] for i in xs)
        self.lock._locked, self.lock._waiters = s["lock"][0], dq(s["lock"][1])
        self.event._value, self.event._waiters = s["event"][0], dq(s["event"][1])
        self.sem._value, self.sem._waiters = s["sem"][0], dq(s["sem"][1])
        # a semaphore stays bounded or not: `bounded` is an attribute of its class
        if isinstance(self.sem, asyncio.BoundedSemaphore) and s["sem"][2] is None:
            s["sem"][2] = 1
        elif not isinstance(self.sem, asyncio.BoundedSemaphore):
            s["sem"][2] = None
        if s["sem"][2] is not None:
            self.sem._bound_value = s["sem"][2]
        q, (kind, q._maxsize, items, g, p, q._unfinished_tasks, fin, fw, q._is_shutdown) = self.queue, s["queue"]
        q._queue = collections.deque(items) if kind == "fifo" else list(items)
        q._getters, q._putters = dq(g), dq(p)
        q._finished._value, q._finished._waiters = fin, dq(fw)

    def step(self, k, op, thunk):
        self.waiting.pop(k, None)
        try:
            f = thunk()
        except StopIteration as e:
            self.coros.pop(k)
            return ["ret", e.value]
        except BaseException as e:
            self.coros.pop(k)
            return self.enc(e)
        self.waiting[k] = (op, self.loop.index(f))
        return ["wait", self.loop.index(f)]

    @staticmethod
    def enc(e):
        assert len(e.args) <= 1
        return ["exc", type(e).__name__, str(e)]

    def act(self, a):
        q = self.queue
        try:
            match a:
                case ["start", k, op, *x]:
                    m = {"qPut": q.put, "qGet": q.get, "qJoin": q.join, "lAcq": self.lock.acquire,
                         "eWait": self.event.wait, "sAcq": self.sem.acquire}[op]
                    c = self.coros[k] = m(*x)
                    self.waiting[k] = (op, None)
                    return self.step(k, op, lambda: c.send(None))
                case ["resume", k, exc]:
                    if k not in self.coros:
                        return "gone"
                    c, op = self.coros[k], self.waiting[k][0]
                    if exc is None:
                        return self.step(k, op, lambda: c.send(None))
                    e = EXCS[exc[0]](*([exc[1]] if exc[1] else []))
                    return self.step(k, op, lambda: c.throw(e))
                case ["call", name, *x]:
                    m = {"put_nowait": q.put_nowait, "get_nowait": q.get_nowait, "task_done": q.task_done,
                         "shutdown": q.shutdown, "l_release": self.lock.release, "e_set": self.event.set,
                         "e_clear": self.event.clear, "s_release": self.sem.release,
                         "_wake_up_next": self.sem._wake_up_next}[name]
                    return ["ret", m(*x)]
                case ["fres", f, v]:
                    if not self.loop.futs[f].done():
                        self.loop.futs[f].set_result(v)
                    return ["ret", None]
                case ["fcancel", f, _]:
                    self.loop.futs[f].cancel()
                    return ["ret", None]
                case ["fcb", f, t]:
                    self.loop.futs[f].add_done_callback(Wakeup(t))
                    return ["ret", None]
                case ["set", s]:
                    self.set(s)
                    return None
        except (Exception, asyncio.CancelledError) as e:
            return self.enc(e)
        raise AssertionError(a)

    def dump(self):
        ix = lambda d: [self.loop.index(f) for f in d]
        def fut(f):
            st = "cancelled" if f.cancelled() else [f.result()] if f.done() else "pending"
            return [st, [cb.t for cb, _ in f._callbacks or ()]]
        q = self.queue
        return [[fut(f) for f in self.loop.futs], [list(r) for r in self.loop.ready],
                [self.lock._locked, ix(self.lock._waiters)], [self.event._value, ix(self.event._waiters)],
                [self.sem._value, ix(self.sem._waiters), getattr(self.sem, "_bound_value", None)],
                [q._maxsize, list(q._queue), ix(q._getters), ix(q._putters), q._unfinished_tasks,
                 q._finished._value, ix(q._finished._waiters), q._is_shutdown]]

    def close(self):
        events._set_running_loop(None)
        for c in self.coros.values():
            try:
                c.throw(GeneratorExit)
            except BaseException:
                pass


def run_python(c):
    if "binit" in c:
        s = asyncio.BoundedSemaphore.__new__(asyncio.BoundedSemaphore)
        try:
            r = s.__init__(c["binit"])
        except ValueError as e:
            r = ["exc", type(e).__name__, str(e)]
        d = vars(s)
        return {"ok": [d.get("_bound_value"), d.get("_value"), d.get("_waiters", "unset"), r]}
    w = PyWorld(c)
    try:
        return {"ok": [[w.act(a), w.dump()] for a in c["acts"]]}
    finally:
        w.close()


if __name__ == "__main__":
    main(gen, run_python)
