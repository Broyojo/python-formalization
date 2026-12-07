"""Differential test: threading's Condition/Semaphore/Event/Barrier (lean/PyLean/ThreadingPrims)
against CPython's Lib/threading.py, run by real threads under a forced schedule.

Every `_thread.lock` the primitives use is a `GLock`: a real `_thread.lock` plus a hook. A
worker thread *parks* (blocks on its own gate and hands control to the driver) exactly at the
model's park points:

* before each program operation;
* before each blocking `acquire()` (except the first `waiter.acquire()` on the fresh lock
  `Condition.wait` allocates, which no other thread can see);
* before `waiter.acquire(False)` in `Condition.wait` with `timeout <= 0`.

Only one thread runs at a time; between two park points it runs the real `threading.py` code.
The driver computes the threads that can run (parked before an operation or a non-blocking
acquire, or before a blocking acquire of an unlocked lock), runs
`enabled[choices[i % len] % len(enabled)]`, and stops when none can run. A granted blocking
acquire is done with `acquire(False)` on the real lock, which the driver just saw unlocked.

The outcome compared is the log (thread, op index, value or exception) in completion order,
each thread's end state (done / blocked / oos), the number of steps and the final state of
every object. `oos` is the model's out-of-scope case: `wait`/`notify` on a user condition
whose lock another thread holds; the harness detects it the same way (ghost holder) and stops
the thread without running the call.
"""

import _thread
import random
import sys
import threading

from common import main

FUEL = 2000
_real_lock_type = threading.Lock
_real_alloc = threading._allocate_lock


class Kill(BaseException):
    pass


class Ctx:
    def __init__(self):
        self.parked = _thread.allocate_lock()
        self.parked.acquire()
        self.workers = {}
        self.kill = False


CTX = None


class Worker:
    __slots__ = ("gate", "park", "status", "done")

    def __init__(self):
        self.gate = _thread.allocate_lock()
        self.gate.acquire()
        self.park = None
        self.status = "run"
        self.done = _thread.allocate_lock()
        self.done.acquire()


def park(kind, lk=None):
    ctx = CTX
    w = ctx.workers.get(_thread.get_ident()) if ctx else None
    if w is None:
        return
    if ctx.kill:
        raise Kill
    w.park = (kind, lk)
    ctx.parked.release()
    w.gate.acquire()
    if ctx.kill:
        raise Kill


class GLock:
    __slots__ = ("_l", "holder", "waiter", "fresh")

    def __init__(self, waiter=False):
        self._l = _thread.allocate_lock()
        self.holder = None
        self.waiter = waiter
        self.fresh = waiter

    def acquire(self, blocking=True, timeout=-1):
        assert timeout == -1
        if blocking:
            if self.fresh:
                self.fresh = False
            else:
                park("acq", self)
            ok = self._l.acquire(False)
            if not ok:
                raise AssertionError("harness: granted acquire of a locked lock")
        else:
            if self.waiter:
                park("try", self)
            ok = self._l.acquire(False)
        if ok:
            self.holder = _thread.get_ident()
        return ok

    def release(self):
        self._l.release()
        self.holder = None

    def locked(self):
        return self._l.locked()

    def __enter__(self):
        return self.acquire()

    def __exit__(self, *a):
        self.release()


def alloc_lock():
    ctx = CTX
    if ctx and _thread.get_ident() in ctx.workers:
        return GLock(waiter=True)
    return _real_alloc()


ACTS = ["none", "ok", "raise"]


def gen_op(rng, theme, n):
    nc, ns, ne, nb = n
    choices = []
    if nc and theme in ("cond", "mix"):
        c = rng.randrange(nc)
        choices += ([("cAcq", c)] * 4 + [("cRel", c)] * 3 + [("cWait", c, rng.random() < 0.3)] * 4
                    + [("cNotify", c, rng.choice([-1, 0, 1, 1, 2, 5]))] * 2 + [("cNotifyAll", c)])
    if ns and theme in ("sem", "mix"):
        s = rng.randrange(ns)
        choices += ([("sAcq", s, rng.random() < 0.8, rng.random() < 0.25)] * 4
                    + [("sRel", s, rng.choice([0, 1, 1, 1, 1, 2, 3]))] * 3)
    if ne and theme in ("event", "mix"):
        e = rng.randrange(ne)
        choices += ([("eWait", e, rng.random() < 0.25)] * 3 + [("eSet", e)] * 2
                    + [("eClear", e), ("eIsSet", e)])
    if nb and theme in ("bar", "mix"):
        b = rng.randrange(nb)
        choices += ([("bWait", b)] * 6 + [("bReset", b), ("bAbort", b)]
                    + [("bNWaiting", b), ("bBroken", b)])
    op = list(rng.choice(choices))
    # `with c: c.wait()` / `with c: c.notify(n)` shapes, so conditions are used correctly often.
    if op[0] in ("cWait", "cNotify", "cNotifyAll") and rng.random() < 0.7:
        return [["cAcq", op[1]], op, ["cRel", op[1]]]
    return [op]


def gen_case(rng):
    theme = rng.choice(["cond", "cond", "sem", "sem", "event", "bar", "bar", "mix"])
    nl = rng.randint(1, 2)
    conds = [rng.randrange(nl) for _ in range(rng.randint(1, 2))]
    sems = [[-1 if rng.random() < 0.02 else rng.choice([0, 0, 1, 1, 2, 3]), rng.random() < 0.5]
            for _ in range(rng.randint(1, 2))]
    ne = rng.randint(1, 2)
    bars = [[0 if rng.random() < 0.02 else rng.choice([1, 2, 2, 3, 3]),
             rng.choice(ACTS[:2] * 4 + ["raise"])] for _ in range(rng.randint(1, 2))]
    nt = rng.randint(1, 4)
    n = (len(conds), len(sems), ne, len(bars))
    threads = []
    for _ in range(nt):
        ops = []
        for _ in range(rng.randint(0, 6)):
            ops += gen_op(rng, theme, n)
        threads.append(ops)
    choices = [rng.randrange(1000) for _ in range(rng.choice([1, 3, 17, 64]))]
    return {"mod": "threadingprims", "fn": "run", "locks": nl, "conds": conds, "sems": sems,
            "events": ne, "bars": bars, "threads": threads, "choices": choices}


def out(thunk):
    try:
        return {"ok": thunk()}
    except Kill:
        raise
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def run_python(c):
    global CTX
    ctx = Ctx()
    threading.Lock = GLock
    try:
        locks = [GLock() for _ in range(c["locks"])]
        conds = [threading.Condition(locks[i]) for i in c["conds"]]
        try:
            sems = [(threading.BoundedSemaphore if b else threading.Semaphore)(v) for v, b in c["sems"]]
            evs = [threading.Event() for _ in range(c["events"])]
            acts = {"none": None, "ok": (lambda: None), "raise": (lambda: 1 / 0)}
            bars = [threading.Barrier(p, acts[a]) for p, a in c["bars"]]
        except Exception as e:
            return {"exc": type(e).__name__, "msg": str(e)}
    finally:
        threading.Lock = _real_lock_type
    log = []

    def do(op):
        k, a = op[0], op[1:]
        if k == "cAcq": return conds[a[0]].acquire()
        if k == "cRel": return conds[a[0]].release()
        if k == "cWait": return conds[a[0]].wait(0 if a[1] else None)
        if k == "cNotify": return conds[a[0]].notify(a[1])
        if k == "cNotifyAll": return conds[a[0]].notify_all()
        if k == "sAcq": return sems[a[0]].acquire(a[1], 0 if a[2] else None)
        if k == "sRel": return sems[a[0]].release(a[1])
        if k == "eSet": return evs[a[0]].set()
        if k == "eClear": return evs[a[0]].clear()
        if k == "eWait": return evs[a[0]].wait(0 if a[1] else None)
        if k == "eIsSet": return evs[a[0]].is_set()
        if k == "bWait": return bars[a[0]].wait()
        if k == "bReset": return bars[a[0]].reset()
        if k == "bAbort": return bars[a[0]].abort()
        if k == "bNWaiting": return bars[a[0]].n_waiting
        if k == "bBroken": return bars[a[0]].broken
        raise AssertionError(k)

    def body(i, w, ops):
        ctx.workers[_thread.get_ident()] = w
        try:
            for k, op in enumerate(ops):
                park("next")
                if op[0] in ("cWait", "cNotify", "cNotifyAll"):
                    lk = conds[op[1]]._lock
                    if lk.locked() and lk.holder != _thread.get_ident():
                        w.status = "oos"
                        ctx.parked.release()
                        return
                r = out(lambda: do(op))
                if ctx.kill:
                    return
                log.append([i, k, r])
            w.status = "done"
            ctx.parked.release()
        except Kill:
            pass
        finally:
            w.done.release()

    threading._allocate_lock = alloc_lock
    CTX = ctx
    workers = []
    try:
        for i, ops in enumerate(c["threads"]):
            w = Worker()
            workers.append(w)
            _thread.start_new_thread(body, (i, w, ops))
            ctx.parked.acquire()
        choices = c["choices"]
        steps = 0
        while True:
            if steps == FUEL:
                return {"exc": "<model fuel exhausted>", "msg": ""}
            en = []
            for i, w in enumerate(workers):
                if w.status != "run":
                    continue
                kind, lk = w.park
                if kind == "acq" and lk.locked():
                    continue
                en.append(i)
            if not en:
                break
            ch = choices[steps % len(choices)]
            w = workers[en[ch % len(en)]]
            steps += 1
            w.park = None
            w.gate.release()
            ctx.parked.acquire()
        res = {
            "log": log,
            "threads": ["blocked" if w.status == "run" else w.status for w in workers],
            "steps": steps,
            "locks": [l.locked() for l in locks],
            "conds": [len(cd._waiters) for cd in conds],
            "sems": [[s._value, len(s._cond._waiters)] for s in sems],
            "events": [[e._flag, len(e._cond._waiters)] for e in evs],
            "bars": [[b._state, b._count, len(b._cond._waiters)] for b in bars],
        }
        return {"ok": res}
    finally:
        ctx.kill = True
        for w in workers:
            if w.status == "run":
                w.gate.release()
        for w in workers:
            w.done.acquire()
        CTX = None
        threading._allocate_lock = _real_alloc


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=50000)
