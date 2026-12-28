"""Direct test of the law of `Future` that is proven in lean/PyLean/CoreLibs/FutMod/FutThm.lean; corelibs_laws.py runs it. No model is used.

The class is the real one with the real `Condition` and the RLock in Python, in real threads, of which one runs at a time in a random schedule: see corelibs_threading_laws.py, from which the schedule comes. A thread stops at each lock step, at each read of the clock and at each read and change of `_state`, `_result` and `_exception`."""

import logging
import threading
from concurrent.futures import _base
from unittest import mock

from corelibs_threading_laws import Out, Sched, raw, watched, world

ERRORS = [ValueError("a"), KeyError("b"), KeyboardInterrupt("c"), None, 5]


def outcome(f):
    st = raw(f, "_state")
    if st in ("CANCELLED", "CANCELLED_AND_NOTIFIED"):
        return ("cancelled",)
    if st == "FINISHED":
        e = raw(f, "_exception")
        return ("value", raw(f, "_result")) if e is None else ("raised", e)


def fits(out, call, a, r):
    """the answer `r` of a call that has ended belongs to the outcome"""
    kind, v = r
    if call in ("set_result", "set_exception"):
        if kind == "ok":
            return v is None and out == (("value", a[0]) if call == "set_result" or a[0] is None else ("raised", a[0]))
        return out is not None and type(v) is _base.InvalidStateError
    if call == "cancel":
        return kind == "ok" and (v is False or v is True and out == ("cancelled",))
    if call == "set_running_or_notify_cancel":
        return v is True or v is False and out == ("cancelled",) if kind == "ok" else type(v) is RuntimeError and v.args == ("Future in unexpected state",)
    if kind == "error" and type(v) is TimeoutError and out != ("raised", v):
        return a not in ((), (None,))
    if out is None:
        return False
    if out[0] == "cancelled":
        return kind == "error" and type(v) is _base.CancelledError
    if out[0] == "value":
        return kind == "ok" and v is out[1]
    return kind == "error" and (v is out[1] if isinstance(out[1], BaseException) else type(v) is TypeError)


def law_future(rng, deep=False):
    s, log = Sched(rng), []
    with world(s), mock.patch.object(threading, "RLock", lambda: threading._RLock()):
        f = watched(_base.Future, s, ("_state", "_result", "_exception"))()

        def body():
            for _ in range(rng.randint(1, 3)):
                c = rng.choice(["set_result", "set_exception", "cancel", "set_running_or_notify_cancel", "result", "result", "result"])
                a = {"set_result": lambda: (rng.choice([None, 1, "x", ERRORS[0]]),), "set_exception": lambda: (rng.choice(ERRORS),), "result": lambda: rng.choice([(), (None,), (0,), (3,), (-1,)])}.get(c, tuple)()
                try:
                    r = ("ok", getattr(f, c)(*a))
                except Out:
                    raise
                except BaseException as e:
                    r = ("error", e)
                log.append((c, a, r))
        for _ in range(rng.randint(1, 5)):
            s.spawn(body)
        seen = [None]

        def look():
            out = outcome(f)
            assert seen[0] is None or out == seen[0], (seen, out)
            seen[0] = out
            for c, a, r in log:
                assert fits(out, c, a, r), (out, c, a, r)
            if deep:        # a waiter that sleeps is in the deque with its lock held
                c = raw(f, "_condition")
                assert c._lock._block.held or out is None or not [w for w in c._waiters if w.held], log
            assert sum(c in ("set_result", "set_exception") and r[0] == "ok" for c, _, r in log) <= 1, log
        waiting = s.run(look)
        assert not waiting or outcome(f) is None, (log, outcome(f))


def law_future_condition(rng):
    law_future(rng, True)


def law_callbacks(rng):
    """futures-callback-law, which is open: each callback is called once, whenever it is added, and only when the future is done"""
    s, added, called = Sched(rng), [], []
    with world(s), mock.patch.object(threading, "RLock", lambda: threading._RLock()):
        f = watched(_base.Future, s, ("_state", "_result", "_exception", "_done_callbacks"))()

        def callback(i, bad):
            def g(x):
                assert x is f and outcome(f) is not None and i not in called, (i, called)
                called.append(i)
                s.pause()
                if bad:
                    raise bad
            return g

        def body(t):
            for k in range(rng.randint(1, 4)):
                c = rng.choice(["add", "add", "add", "set_result", "set_exception", "cancel", "set_running_or_notify_cancel"])
                a = {"set_result": (1,), "set_exception": (ERRORS[0],)}.get(c, ())
                if c == "add":
                    assert f.add_done_callback(callback((t, k), rng.choice([None, None, ValueError(), _base.CancelledError()]))) is None
                    added.append((t, k))
                    continue
                try:
                    getattr(f, c)(*a)
                except (_base.InvalidStateError, RuntimeError):
                    pass
        for t in range(rng.randint(1, 5)):
            s.spawn(lambda t=t: body(t))
        assert not s.run(lambda: None)
    assert sorted(called) == (sorted(added) if outcome(f) is not None else []), (added, called)


logging.getLogger("concurrent.futures").disabled = True
LAWS = {"futures-future-law": (law_future, 1), "futures-future-condition": (law_future_condition, 1), "futures-callback-unproved": (law_callbacks, 1)}
if __name__ == "__main__":
    import lawtest
    lawtest.main(LAWS)
