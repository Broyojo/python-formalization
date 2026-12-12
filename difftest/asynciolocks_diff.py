"""Differential test: asyncio locks and queues (lean/PyLean/AsyncioLocks) vs CPython's asyncio.

A case creates Locks, Events, Conditions (each on one of the Locks), Semaphores or
BoundedSemaphores, and Queue/LifoQueue/PriorityQueues, then one task per program. Each task runs
its operations in order; an operation's value or exception is logged and the program continues:

    for k, op in enumerate(ops):
        try: r = await do(op)
        except BaseException as e: log (i, k, e)
        else: log (i, k, r)

The loop is driven by hand (`loop._run_once()` while `loop._ready` is non-empty), which runs
ready handles in FIFO order exactly like `run_forever`; `sleep(0)` yields one iteration. The
outcome compared is the full log in completion order, each task's end state (ok / cancelled /
pending) and the final state of every primitive (lock flag and waiter count, event flag,
semaphore value, queue contents, getters, putters, unfinished count, shutdown, join event).
"""

import asyncio
import sys
from asyncio import events

from common import main

sys.unraisablehook = lambda *a: None  # pending coroutines closed at GC time

KINDS = {"fifo": asyncio.Queue, "lifo": asyncio.LifoQueue, "prio": asyncio.PriorityQueue}
LIMIT = 100000


def gen_op(rng, theme, n):
    nl, ne, nc, ns, nq, nt, nb = n
    choices = [("sleep0",)] * 3 + [("cancel", rng.randrange(nt))] * 2
    if nl and theme in ("lock", "cond", "mix"):
        l = rng.randrange(nl)
        choices += [("lAcq", l)] * 4 + [("lRel", l)] * 3 + [("lLocked", l), ("lEnter", l), ("lExit", l)]
    if ne and theme in ("event", "mix"):
        e = rng.randrange(ne)
        choices += [("eWait", e)] * 3 + [("eSet", e)] * 2 + [("eClear", e), ("eIsSet", e)]
    if nc and theme in ("cond", "mix"):
        c = rng.randrange(nc)
        choices += ([("cWait", c)] * 3 + [("cAcq", c)] * 3 + [("cRel", c)] * 2
                    + [("cNotify", c, rng.choice([-1, 0, 1, 1, 2, 5])), ("cNotifyAll", c), ("cLocked", c)]
                    + [("cEnter", c)] * 2 + [("cExit", c)] * 2)
    if ns and theme in ("sem", "mix"):
        s = rng.randrange(ns)
        choices += ([("sAcq", s)] * 4 + [("sRel", s)] * 3 + [("sLocked", s)]
                    + [("sEnter", s)] * 3 + [("sExit", s)] * 3)
    if nc and theme in ("cond", "mix", "waitfor"):
        c = rng.randrange(nc)
        pred = rng.choice([["evIsSet", rng.randrange(ne)]] * 3 + [["qSize", rng.randrange(nq)]] * 2 + [["boom"]])
        choices += [("cWaitFor", c, pred)] * (4 if theme == "waitfor" else 1)
        if theme == "waitfor":
            choices += [("cAcq", c)] * 3 + [("cRel", c)] * 2 + [("cNotifyAll", c)] * 2 + [("cNotify", c, 1)]
            choices += [("eSet", rng.randrange(ne)), ("eClear", rng.randrange(ne)),
                        ("qPutNw", rng.randrange(nq), 1), ("qGetNw", rng.randrange(nq))]
    if nb and theme in ("barrier", "mix"):
        b = rng.randrange(nb)
        choices += ([("bWait", b)] * 5 + [("bEnter", b)] * 2 + [("bReset", b)] * 2 + [("bAbort", b)]
                    + [("bNWaiting", b), ("bBroken", b)])
    if nq and theme in ("queue", "mix"):
        q = rng.randrange(nq)
        x = rng.choice([0, 1, 2, 3, -5, 7, 2**64])
        choices += ([("qPut", q, x)] * 3 + [("qGet", q)] * 3 + [("qPutNw", q, x), ("qGetNw", q)]
                    + [("qDone", q)] * 2 + [("qJoin", q), ("qShutdown", q, rng.random() < 0.5)]
                    + [("qSize", q), ("qFull", q), ("qEmpty", q)])
    return list(rng.choice(choices))


def gen_case(rng):
    theme = rng.choice(["lock", "lock", "event", "cond", "cond", "sem", "sem", "queue", "queue", "mix",
                        "waitfor", "waitfor", "barrier", "barrier", "barrier"])
    nl = rng.randint(1, 2)
    ne = rng.randint(1, 2)
    nc = rng.randint(1, 2)
    conds = [rng.randrange(nl) for _ in range(nc)]
    sems = [[-1 if rng.random() < 0.02 else rng.choice([0, 1, 1, 2, 3]), rng.random() < 0.5] for _ in range(rng.randint(1, 2))]
    queues = [[rng.choice(list(KINDS)), rng.choice([-1, 0, 1, 1, 2, 3])] for _ in range(rng.randint(1, 2))]
    nt = rng.randint(1, 5)
    bars = [rng.choice([1, 2, 2, 3, 3, 4]) for _ in range(rng.randint(1, 2))]
    n = (nl, ne, nc, len(sems), len(queues), nt, len(bars))
    tasks = [[gen_op(rng, theme, n) for _ in range(rng.randint(0, 8))] for _ in range(nt)]
    return {"mod": "asynciolocks", "fn": "run", "locks": nl, "events": ne, "conds": conds,
            "sems": sems, "queues": queues, "bars": bars, "tasks": tasks}


STATES = ["filling", "draining", "resetting", "broken"]


def gen_barrier(rng):
    p = rng.choice([-(2**64), -2, -1, 0, 0, 1, 1, 2, 3, 7, 2**63, 2**64 + 1])
    return {"mod": "asynciolocks", "fn": "barrier", "parties": p, "state": rng.choice(STATES),
            "count": rng.choice([-1, 0, 0, 1, 2, 3, 2**64])}


RECVS = ["Lock", "Semaphore", "BoundedSemaphore", "Condition"]


def gen_val(rng):
    return rng.choice([None, True, False, 0, 1, 7, -3, 2**64])


def gen_mixin(rng):
    meth = rng.choice(["aenter", "aenter", "aexit", "baenter"])
    recv = "Barrier" if meth == "baenter" else rng.choice(RECVS)
    final = ["ok", gen_val(rng)] if rng.random() < 0.7 else ["raise", rng.choice(["f", "g"])]
    script = {"n": rng.choice([0, 1, 1, 2, 3]), "catch": rng.random() < 0.5, "final": final,
              "callErr": "c" if rng.random() < 0.15 else None}
    rel = rng.choice([["ok", gen_val(rng)], ["raise", "r"], ["async"]])
    inputs = [rng.choice([None, None, None, ["cancel"], ["raise", "t"]]) for _ in range(rng.randint(0, 6))]
    return {"mod": "asynciolocks", "fn": "mixin", "recv": recv, "meth": meth, "script": script,
            "rel": rel, "inputs": inputs}


def gen(rng):
    x = rng.random()
    if x < 0.15:
        return gen_mixin(rng)
    return gen_barrier(rng) if x < 0.28 else gen_case(rng)


class _Y:
    def __init__(self, t):
        self.t = t

    def __await__(self):
        return (yield self.t)


def run_mixin(c):
    import types
    import warnings
    log = []
    sc = c["script"]

    def call(self):
        log.append("call")
        if sc["callErr"] is not None:
            raise LookupError(sc["callErr"])

        async def body():
            for j in range(sc["n"]):
                try:
                    await _Y(j)
                except BaseException as e:
                    log.append("caught " + type(e).__name__)
                    if not sc["catch"]:
                        raise
            log.append("end")
            if sc["final"][0] == "raise":
                raise LookupError(sc["final"][1])
            return sc["final"][1]
        return body()

    rel = c["rel"]
    if rel[0] == "async":
        async def release(self):
            log.append("release body")
    else:
        def release(self):
            log.append("release")
            if rel[0] == "raise":
                raise LookupError(rel[1])
            return rel[1]

    r = c["recv"]
    if r == "Barrier":
        o = type("B", (asyncio.Barrier,), {"wait": call})(1)
    elif r == "Condition":
        o = asyncio.Condition()
        o.acquire = types.MethodType(call, o)
        o.release = types.MethodType(release, o)
    else:
        base = getattr(asyncio, r)
        o = type("S", (base,), {"acquire": call, "release": release})()
    if c["meth"] == "aexit":
        coro = o.__aexit__(None, None, None)
    else:
        coro = o.__aenter__()
    ys, out = [], None
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        inputs = c["inputs"] if c["meth"] != "aexit" else c["inputs"][:1] or [None]
        for x in inputs:
            try:
                if x is None:
                    y = coro.send(None)
                elif x[0] == "cancel":
                    y = coro.throw(asyncio.CancelledError())
                else:
                    y = coro.throw(ValueError(x[1]))
            except StopIteration as e:
                out = {"ok": e.value}
                break
            except BaseException as e:
                out = {"exc": type(e).__name__, "msg": str(e)}
                break
            ys.append(y)
        snapshot = list(log)
        try:
            coro.close()
        except BaseException:
            pass
    return {"ok": {"log": snapshot, "ys": ys, "out": out}}


def objrepr(o):
    return repr(o).replace(object.__repr__(o)[1:-1], "OBJ", 1)


def run_barrier(c):
    try:
        b = asyncio.Barrier(c["parties"])
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    b._state = asyncio.locks._BarrierState(c["state"])
    b._count = c["count"]
    return {"ok": {"repr": objrepr(b), "n_waiting": b.n_waiting, "broken": b.broken,
                   "parties": b.parties, "locks": 1, "conds": 1,
                   "lock_locked": b._cond._lock.locked()}}


def run_python(c):
    if c["fn"] == "barrier":
        return run_barrier(c)
    if c["fn"] == "mixin":
        return run_mixin(c)
    try:
        sems = [(asyncio.BoundedSemaphore if b else asyncio.Semaphore)(v) for v, b in c["sems"]]
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    locks = [asyncio.Lock() for _ in range(c["locks"])]
    evs = [asyncio.Event() for _ in range(c["events"])]
    conds = [asyncio.Condition(locks[i]) for i in c["conds"]]
    queues = [KINDS[k](m) for k, m in c["queues"]]
    bars = [asyncio.Barrier(p) for p in c["bars"]]
    tasks = []
    log = []

    def pred(p):
        if p[0] == "evIsSet": return lambda: evs[p[1]].is_set()
        if p[0] == "qSize": return lambda: queues[p[1]].qsize()
        if p[0] == "boom": return lambda: 1 / 0
        raise AssertionError(p)

    async def do(op):
        k, a = op[0], op[1:]
        if k == "lAcq": return await locks[a[0]].acquire()
        if k == "lRel": return locks[a[0]].release()
        if k == "lLocked": return locks[a[0]].locked()
        if k == "lEnter": return await locks[a[0]].__aenter__()
        if k == "lExit": return await locks[a[0]].__aexit__(None, None, None)
        if k == "eWait": return await evs[a[0]].wait()
        if k == "eSet": return evs[a[0]].set()
        if k == "eClear": return evs[a[0]].clear()
        if k == "eIsSet": return evs[a[0]].is_set()
        if k == "cWait": return await conds[a[0]].wait()
        if k == "cNotify": return conds[a[0]].notify(a[1])
        if k == "cNotifyAll": return conds[a[0]].notify_all()
        if k == "cAcq": return await conds[a[0]].acquire()
        if k == "cRel": return conds[a[0]].release()
        if k == "cLocked": return conds[a[0]].locked()
        if k == "sAcq": return await sems[a[0]].acquire()
        if k == "sRel": return sems[a[0]].release()
        if k == "sLocked": return sems[a[0]].locked()
        if k == "sEnter": return await sems[a[0]].__aenter__()
        if k == "sExit": return await sems[a[0]].__aexit__(None, None, None)
        if k == "cEnter": return await conds[a[0]].__aenter__()
        if k == "cExit": return await conds[a[0]].__aexit__(None, None, None)
        if k == "qPut": return await queues[a[0]].put(a[1])
        if k == "qGet": return await queues[a[0]].get()
        if k == "qPutNw": return queues[a[0]].put_nowait(a[1])
        if k == "qGetNw": return queues[a[0]].get_nowait()
        if k == "qDone": return queues[a[0]].task_done()
        if k == "qJoin": return await queues[a[0]].join()
        if k == "qShutdown": return queues[a[0]].shutdown(a[1])
        if k == "qSize": return queues[a[0]].qsize()
        if k == "qFull": return queues[a[0]].full()
        if k == "qEmpty": return queues[a[0]].empty()
        if k == "sleep0": return await asyncio.sleep(0)
        if k == "cancel": return tasks[a[0]].cancel()
        if k == "cWaitFor": return await conds[a[0]].wait_for(pred(a[1]))
        if k == "bWait": return await bars[a[0]].wait()
        if k == "bEnter": return await bars[a[0]].__aenter__()
        if k == "bReset": return await bars[a[0]].reset()
        if k == "bAbort": return await bars[a[0]].abort()
        if k == "bNWaiting": return bars[a[0]].n_waiting
        if k == "bBroken": return bars[a[0]].broken
        raise AssertionError(k)

    async def prog(i, ops):
        for k, op in enumerate(ops):
            try:
                r = await do(op)
            except GeneratorExit:
                raise
            except BaseException as e:
                log.append([i, k, {"exc": type(e).__name__, "msg": str(e)}])
            else:
                log.append([i, k, {"ok": r}])

    loop = asyncio.new_event_loop()
    events._set_running_loop(loop)
    try:
        for i, p in enumerate(c["tasks"]):
            tasks.append(loop.create_task(prog(i, p)))
        n = 0
        while loop._ready:
            n += 1
            if n > LIMIT:
                return {"exc": "<model fuel exhausted>", "msg": ""}
            loop._run_once()
        all_locks = locks + [b._cond._lock for b in bars]
        all_conds = conds + [b._cond for b in bars]
        out = {
            "log": [list(e) for e in log],
            "tasks": [("cancelled" if t.cancelled() else "ok") if t.done() else "pending" for t in tasks],
            "locks": [[l._locked, len(l._waiters or ())] for l in all_locks],
            "events": [[e._value, len(e._waiters)] for e in evs],
            "conds": [len(cd._waiters) for cd in all_conds],
            "sems": [[s._value, len(s._waiters or ())] for s in sems],
            "queues": [[list(q._queue), len(q._getters), len(q._putters), q._unfinished_tasks,
                        q._is_shutdown, q._finished._value, len(q._finished._waiters)] for q in queues],
            "bars": [[b._state.value, b._count] for b in bars],
            "reprs": [objrepr(o) for o in all_locks + evs + all_conds + sems],
        }
        return {"ok": out}
    finally:
        events._set_running_loop(None)
        for t in tasks:
            t._log_destroy_pending = False
        loop.close()


if __name__ == "__main__":
    main(gen, run_python, default_cases=50000)
