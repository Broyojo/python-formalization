"""Differential test: asyncio Future/Task, C (`_CFuture`/`_CTask`) and pure-Python
(`_PyFuture`/`_PyTask`) twins, against the Lean model (`lean/PyLean/AsyncioFut`).

A case is a program of operations on futures/tasks bound to two fake event loops, a script of
user-hook actions (consumed in order by every `__eq__` of a callback object, `loop.call_soon`,
user exception constructors and done callbacks run by the loop), each task coroutine's scripted
answers, and the `__eq__` groups of the callback objects. Hook actions run nested operations
(logged) and then answer. Results are the full log, getter probes of every object, the ready
queues and the current tasks; exception messages the model renders as `~prefix|suffix` match on
prefix and suffix only.
"""

import argparse
import collections.abc
import copy
import json
import re
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import subprocess  # noqa: E402
from common import PYDIFF  # noqa: E402


def run_lean(cases):
    """common.run_lean, splitting the output on newlines only: the texts of suite h hold
    U+2028, U+0085 and other characters that str.splitlines also breaks on (JSON leaves them raw)."""
    proc = subprocess.run([str(PYDIFF)], input="".join(json.dumps(c) + "\n" for c in cases),
                          capture_output=True, text=True, check=True)
    out = [json.loads(line) for line in proc.stdout.split("\n") if line]
    assert len(out) == len(cases), (len(out), len(cases))
    return out

import asyncio  # noqa: E402
from asyncio import events, futures, tasks  # noqa: E402
import weakref  # noqa: E402

CF, PF = futures._CFuture, futures._PyFuture
CT, PT = tasks._CTask, tasks._PyTask
assert CF is not PF and CT is not PT

S = {}  # per-case state


class FakeLoop:
    def __init__(self, lid):
        self.lid = lid

    def get_debug(self):
        return False

    def call_soon(self, cb, *args, context=None):
        hook_simple()
        S["ready"].append((self.lid, cb, args))

    def call_exception_handler(self, context):
        pass

    def __repr__(self):
        return f"<FakeLoop {self.lid}>"


LOOPS = [FakeLoop(0), FakeLoop(1)]


class CB:
    def __init__(self, k):
        self.k = k

    def __call__(self, fut):
        hook_simple()

    def __eq__(self, other):
        out = run_hook()
        if out == "dflt":
            return isinstance(other, CB) and S["grp"][self.k] == S["grp"][other.k]
        if "ret" in out:
            return out["ret"]
        raise mk_exc(out["raise"])

    __hash__ = object.__hash__

    def __repr__(self):
        return f"CB({self.k})"


class UBase(Exception):
    def __init__(self, *a):
        hook_simple()
        super().__init__(*a)


UCLS = {f"U{n}": type(f"U{n}", (UBase,), {}) for n in range(4)}
CLASSES = {
    "CancelledError": asyncio.CancelledError,
    "InvalidStateError": asyncio.InvalidStateError,
    "RuntimeError": RuntimeError,
    "TypeError": TypeError,
    "AttributeError": AttributeError,
    "KeyError": KeyError,
    "StopIteration": StopIteration,
    "ValueError": ValueError,
    "KeyboardInterrupt": KeyboardInterrupt,
    "int": int,
    **UCLS,
}


class Coro(collections.abc.Coroutine):
    def __init__(self, c):
        self.c = c

    def _resume(self, exc):
        S["log"].append({"recv": [self.c, enc_exc(exc) if exc is not None else None]})
        acts = S["coros"][self.c]
        a = acts.pop(0) if acts else {"ops": [], "resp": {"ret": None}}
        run_list(a["ops"])
        r = a["resp"]
        if "yld" in r:
            return dec(r["yld"])
        if "ret" in r:
            raise StopIteration(dec(r["ret"]))
        raise mk_exc(r["raise"])

    def send(self, value):
        return self._resume(None)

    def throw(self, typ, val=None, tb=None):
        return self._resume(typ)

    def close(self):
        pass

    def __await__(self):
        return iter(())


class Stop:
    def __init__(self, v):
        self.v = v


def mk_exc(e):
    cls = CLASSES[e["cls"]]
    args = [e["msg"]] if e["msg"] else []
    if issubclass(cls, UBase):
        inst = cls.__new__(cls, *args)
        Exception.__init__(inst, *args)
    else:
        inst = cls(*args)
    if e.get("tag") is not None:
        inst.tag = e["tag"]
    return inst


def enc_exc(e):
    tag = getattr(e, "tag", None)
    return {"cls": type(e).__name__, "msg": str(e),
            "tag": tag if isinstance(tag, int) else None,
            "cause": type(e.__cause__).__name__ if e.__cause__ is not None else None}


def idx(o):
    for i, x in enumerate(S["objs"]):
        if x is o:
            return i
    return None


def is_wakeup(fn):
    return getattr(fn, "__name__", "") in ("task_wakeup", "__wakeup")


def enc_fn(fn):
    if isinstance(fn, CB):
        return {"cb": fn.k}
    if is_wakeup(fn):
        return {"wakeup": idx(fn.__self__)}
    return {"other": repr(fn)}


def enc(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return v
    if isinstance(v, int):
        return v
    if isinstance(v, str):
        return {"s": v}
    if isinstance(v, CB):
        return {"cb": v.k}
    if isinstance(v, Stop):
        return {"stop": enc(v.v)}
    if isinstance(v, FakeLoop):
        return {"loop": v.lid}
    if isinstance(v, BaseException):
        return {"exc": enc_exc(v)}
    if isinstance(v, type):
        return {"cls": v.__name__}
    if isinstance(v, list):
        return {"list": [enc_fn(t[0]) for t in v]}
    i = idx(v)
    if i is not None:
        return {"fut": i}
    for j, it in enumerate(S["iters"]):
        if it is v:
            return {"it": j}
    if is_wakeup(v):
        return {"wakeup": idx(v.__self__)}
    return {"other": repr(v)}


def dec(j):
    if j is None or isinstance(j, (bool, int)):
        return j
    if j == "gen":
        return (x for x in ())
    if "s" in j:
        return j["s"]
    if "cb" in j:
        return S["cbs"][j["cb"]]
    if "fut" in j:
        return S["objs"][j["fut"]]
    if "exc" in j:
        return mk_exc(j["exc"])
    if "cls" in j:
        return CLASSES[j["cls"]]
    if "loop" in j:
        return LOOPS[j["loop"]]
    raise ValueError(j)


def run_hook():
    if not S["script"]:
        return "dflt"
    a = S["script"].pop(0)
    run_list(a["ops"])
    return a["out"]


def hook_simple():
    out = run_hook()
    if isinstance(out, dict) and "raise" in out:
        raise mk_exc(out["raise"])


def set_running(lid):
    events._set_running_loop(LOOPS[lid])
    S["running"] = lid


def run_one(l):
    ready = S["ready"]
    for i, h in enumerate(ready):
        if h[0] == l:
            break
    else:
        return False
    lid, cb, args = ready.pop(i)
    prev = S["running"]
    set_running(l)
    try:
        cb(*args)
    except BaseException as e:
        S["log"].append({"handler": enc_exc(e)})
    finally:
        set_running(prev)
    return True


def kls(fl):
    return CF if fl == "c" else PF


def tkls(fl):
    return CT if fl == "c" else PT


def run_op(op):
    name, a = op[0], op[1:]
    objs = S["objs"]
    if name == "new":
        f = kls(a[0]).__new__(kls(a[0]))
        objs.append(f)
        f.__init__(loop=LOOPS[a[1]])
        return f
    if name == "newUninit":
        f = kls(a[0]).__new__(kls(a[0]))
        objs.append(f)
        return f
    if name == "newTask":
        t = tkls(a[0]).__new__(tkls(a[0]))
        objs.append(t)
        t.__init__(Coro(a[1]), loop=LOOPS[a[2]])
        return t
    if name in ("enterTask", "leaveTask", "swapTask"):
        fn = {"enterTask": "enter_task", "leaveTask": "leave_task", "swapTask": "swap_current_task"}[name]
        return getattr(tasks, f"_{a[0]}_{fn}")(LOOPS[a[1]], dec(a[2]))
    if name == "currentTask":
        return getattr(tasks, f"_{a[0]}_current_task")(LOOPS[a[1]])
    if name == "runOne":
        return run_one(a[0])
    if name in ("iterNext", "iterThrow", "iterClose"):
        it = S["iters"][a[0]]
        if name == "iterNext":
            try:
                return next(it)
            except StopIteration as e:
                return Stop(e.value)
        if name == "iterThrow":
            return it.throw(mk_exc(a[1]))
        return it.close()
    f = objs[a[0]]
    if name == "init":
        return f.__init__(loop=LOOPS[a[1]])
    if name == "result":
        return f.result()
    if name == "exception":
        return f.exception()
    if name == "setResult":
        return f.set_result(dec(a[1]))
    if name == "setException":
        return f.set_exception(dec(a[1]))
    if name == "cancel":
        return f.cancel(dec(a[1]))
    if name == "cancelled":
        return f.cancelled()
    if name == "done":
        return f.done()
    if name == "addCb":
        return f.add_done_callback(S["cbs"][a[1]])
    if name == "removeCb":
        return f.remove_done_callback(S["cbs"][a[1]])
    if name == "getLoop":
        return f.get_loop()
    if name == "makeCancelledError":
        return f._make_cancelled_error()
    if name == "getBlocking":
        return f._asyncio_future_blocking
    if name == "setBlocking":
        f._asyncio_future_blocking = dec(a[1])
        return None
    if name == "getCallbacks":
        return f._callbacks
    if name == "getState":
        return f._state
    if name == "getLogTb":
        return f._log_traceback
    if name == "setLogTb":
        f._log_traceback = dec(a[1])
        return None
    if name == "getCancelMsg":
        return f._cancel_message
    if name == "setCancelMsg":
        f._cancel_message = dec(a[1])
        return None
    if name == "getResultAttr":
        return f._result
    if name == "getExcAttr":
        return f._exception
    if name == "iter":
        it = f.__await__()
        S["iters"].append(it)
        return it
    if name == "cancelling":
        return f.cancelling()
    if name == "uncancel":
        return f.uncancel()
    if name == "getMustCancel":
        return f._must_cancel
    if name == "getFutWaiter":
        return f._fut_waiter
    raise ValueError(name)


def outcome(op):
    try:
        return {"ok": enc(run_op(op))}
    except BaseException as e:
        return {"err": enc_exc(e)}


def run_list(ops):
    for op in ops:
        S["log"].append({"op": outcome(op)})


def enc_handle(h):
    lid, cb, args = h
    if isinstance(cb, CB):
        return [lid, "cb", cb.k, idx(args[0])]
    if is_wakeup(cb):
        return [lid, "wakeup", idx(cb.__self__), idx(args[0])]
    if type(cb).__name__ == "TaskStepMethWrapper" or getattr(cb, "__name__", "") == "__step":
        return [lid, "step", idx(cb.__self__)]
    return [lid, "other", repr(cb)]


def reset_current():
    set_running(0)
    tasks._current_tasks.clear()
    tasks._c_swap_current_task(LOOPS[0], None)


def run_python(case):
    S.clear()
    S.update(objs=[], iters=[], ready=[], log=[], running=0,
             script=copy.deepcopy(case["script"]), coros=copy.deepcopy(case["coros"]),
             grp=case["grp"], cbs=[CB(k) for k in range(len(case["grp"]))])
    reset_current()
    try:
        run_list(case["ops"])
        objs = []
        for i, o in enumerate(S["objs"]):
            base = [["getState", i], ["getResultAttr", i], ["getExcAttr", i], ["getCallbacks", i],
                    ["getLogTb", i], ["getBlocking", i], ["getCancelMsg", i], ["done", i],
                    ["cancelled", i]]
            if isinstance(o, (CT, PT)):
                base += [["cancelling", i], ["getMustCancel", i], ["getFutWaiter", i]]
            objs.append([outcome(op) for op in base])
        cur = [outcome(["currentTask", "c", 0]), outcome(["currentTask", "py", 0]),
               outcome(["currentTask", "py", 1])]
        return {"ok": {"log": S["log"], "objs": objs,
                       "ready": [enc_handle(h) for h in S["ready"]], "cur": cur}}
    finally:
        reset_current()
        events._set_running_loop(None)


# ---------------------------------------------------------------- comparison

FUEL = "<model fuel exhausted>"


def msg_ok(py, lean):
    if not lean.startswith("~"):
        return py == lean
    pre, _, suf = lean[1:].partition("|")
    return py.startswith(pre) and py.endswith(suf)


def same(py, lean):
    if isinstance(py, dict) and isinstance(lean, dict):
        if set(py) != set(lean):
            return False
        if "cls" in py and "msg" in py and "tag" in py:
            return (py["cls"] == lean["cls"] and py["tag"] == lean["tag"]
                    and py["cause"] == lean["cause"] and msg_ok(py["msg"], lean["msg"]))
        return all(same(py[k], lean[k]) for k in py)
    if isinstance(py, list) and isinstance(lean, list):
        return len(py) == len(lean) and all(same(a, b) for a, b in zip(py, lean))
    return py == lean


def first_diff(py, lean, path="$"):
    if isinstance(py, dict) and isinstance(lean, dict):
        if set(py) != set(lean):
            return path, py, lean
        if "cls" in py and "msg" in py and "tag" in py:
            return None if same(py, lean) else (path, py, lean)
        for k in py:
            d = first_diff(py[k], lean[k], f"{path}.{k}")
            if d:
                return d
        return None
    if isinstance(py, list) and isinstance(lean, list):
        for i, (a, b) in enumerate(zip(py, lean)):
            d = first_diff(a, b, f"{path}[{i}]")
            if d:
                return d
        return None if len(py) == len(lean) else (path + ".len", len(py), len(lean))
    return None if py == lean else (path, py, lean)


# ---------------------------------------------------------------- generation

def gen_case(rng):
    ncb = rng.randint(1, 4)
    grp = [rng.randint(0, 2) for _ in range(ncb)]
    nf = 0          # objects created so far (always appended)
    alive = []      # indices known initialised (iter allowed)
    taskids = []
    iters = 0
    ncoro = 0
    tag = [0]

    def exc(kinds=("U0", "U1", "CancelledError", "RuntimeError", "StopIteration", "ValueError")):
        tag[0] += 1
        return {"cls": rng.choice(kinds), "msg": rng.choice(["", "", "m"]), "tag": tag[0], "cause": None}

    def obj_val():
        return rng.choice([None, 0, 1, rng.randint(-3, 9), True, {"s": "x"}])

    def f_ix():
        return rng.randrange(nf) if nf else 0

    def exc_arg():
        r = rng.random()
        if r < 0.45:
            return {"exc": exc()}
        if r < 0.8:
            return {"cls": rng.choice(["U0", "U1", "StopIteration", "RuntimeError", "CancelledError", "int"])}
        return rng.choice([42, None, {"s": "e"}])

    def fut_op(nested):
        if nf == 0:
            return ["done", 0]
        f = f_ix()
        k = rng.randrange(ncb)
        ops = [
            (6, lambda: ["addCb", f, k]),
            (6, lambda: ["removeCb", f, k]),
            (3, lambda: ["setResult", f, obj_val()]),
            (3, lambda: ["setException", f, exc_arg()]),
            (3, lambda: ["cancel", f, rng.choice([None, {"s": "msg"}, 7])]),
            (3, lambda: ["result", f]),
            (2, lambda: ["exception", f]),
            (1, lambda: ["cancelled", f]),
            (1, lambda: ["done", f]),
            (1, lambda: ["getLoop", f]),
            (1, lambda: ["makeCancelledError", f]),
            (1, lambda: ["getBlocking", f]),
            (2, lambda: ["setBlocking", f, rng.choice([True, False, 0, 5, None])]),
            (2, lambda: ["getCallbacks", f]),
            (1, lambda: ["getState", f]),
            (1, lambda: ["getLogTb", f]),
            (1, lambda: ["setLogTb", f, rng.choice([False, True, 0])]),
            (1, lambda: ["getCancelMsg", f]),
            (1, lambda: ["setCancelMsg", f, obj_val()]),
            (1, lambda: ["getResultAttr", f]),
            (1, lambda: ["getExcAttr", f]),
        ]
        if iters:
            i = rng.randrange(iters)
            ops += [(3, lambda: ["iterNext", i]), (1, lambda: ["iterThrow", i, exc()]),
                    (1, lambda: ["iterClose", i])]
        if taskids:
            t = rng.choice(taskids)
            ops += [(3, lambda: ["cancel", t, rng.choice([None, {"s": "tm"}])]),
                    (2, lambda: ["uncancel", t]), (1, lambda: ["cancelling", t]),
                    (1, lambda: ["getMustCancel", t]), (1, lambda: ["getFutWaiter", t])]
        fl = rng.choice(["c", "py"])
        lo = rng.choice([0, 0, 1])
        o = rng.choice([None, {"fut": f}] + ([{"fut": rng.choice(taskids)}] if taskids else []))
        ops += [(1, lambda: ["enterTask", fl, lo, o]), (1, lambda: ["leaveTask", fl, lo, o]),
                (1, lambda: ["swapTask", fl, lo, o]), (1, lambda: ["currentTask", fl, lo])]
        if not nested:
            ops += [(6, lambda: ["runOne", rng.choice([0, 0, 0, 1])])]
        tot = sum(w for w, _ in ops)
        r = rng.uniform(0, tot)
        for w, g in ops:
            r -= w
            if r <= 0:
                return g()
        return ops[-1][1]()

    def nested_ops():
        n = rng.choice([0, 0, 0, 1, 1, 2])
        return [fut_op(True) for _ in range(n)]

    def act():
        r = rng.random()
        if r < 0.55:
            out = "dflt"
        elif r < 0.8:
            out = {"ret": rng.random() < 0.5}
        else:
            out = {"raise": exc(("U0", "RuntimeError", "ValueError", "CancelledError"))}
        return {"ops": nested_ops(), "out": out}

    ops = []
    coros = []
    # creation prefix
    for _ in range(rng.randint(1, 3)):
        r = rng.random()
        if r < 0.75:
            ops.append(["new", rng.choice(["c", "py"]), rng.choice([0, 0, 0, 1])])
            alive.append(nf)
        else:
            ops.append(["newUninit", rng.choice(["c", "py"])])
        nf += 1
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        ops.append(["newTask", rng.choice(["c", "py"]), ncoro, rng.choice([0, 0, 0, 1])])
        taskids.append(nf)
        alive.append(nf)
        nf += 1
        ncoro += 1
        coros.append(None)
    for _ in range(rng.randint(1, 4) if rng.random() < 0.4 and alive else 0):
        ops.append(["iter", rng.choice(alive)])
        iters += 1
    for _ in range(rng.randint(3, 22)):
        r = rng.random()
        if r < 0.03:
            ops.append(["init", rng.choice([i for i in range(nf) if i not in taskids] or [0]),
                        rng.choice([0, 1])])
        elif r < 0.05 and alive:
            ops.append(["iter", rng.choice(alive)])
            iters += 1
        else:
            ops.append(fut_op(False))
    # coroutines
    for c in range(ncoro):
        acts = []
        for _ in range(rng.randint(0, 5)):
            pre = nested_ops()
            r = rng.random()
            if r < 0.35 and nf:
                g = f_ix()
                pre = pre + ([["setBlocking", g, True]] if rng.random() < 0.8 else [])
                resp = {"yld": {"fut": g}}
            elif r < 0.55:
                resp = {"yld": None}
            elif r < 0.62:
                resp = {"yld": rng.choice([5, "gen", {"s": "y"}])}
            elif r < 0.67 and taskids:
                resp = {"yld": {"fut": taskids[c]}}
            elif r < 0.82:
                resp = {"ret": obj_val()}
            else:
                resp = {"raise": exc(("CancelledError", "U0", "ValueError", "KeyboardInterrupt", "StopIteration"))}
            acts.append({"ops": pre, "resp": resp})
        coros[c] = acts
    script = [act() for _ in range(rng.randint(0, 10))]
    return {"mod": "asynciofut", "fn": "run", "ops": ops, "script": script, "coros": coros,
            "grp": grp}


# ---------------------------------------------------------------- suite h
# The rest of futures.py (HModel.lean): Future accessors, __repr__/__del__, _log_traceback,
# _asyncio_awaited_by and the module helpers, on _PyFuture and concurrent.futures.Future.

import contextlib  # noqa: E402
import contextvars  # noqa: E402
import logging  # noqa: E402
import reprlib  # noqa: E402
import types  # noqa: E402
from concurrent.futures import _base as cfb  # noqa: E402

H = {}
FUT_FILE = futures.__file__


class HLoopBase:
    """A loop whose class has no call_soon_threadsafe (named HLoop too)."""

    def __init__(self):
        self.closed = False
        self.ready = []
        self.handled = []

    def get_debug(self):
        return False

    def _check_closed(self):
        if self.closed:
            raise RuntimeError('Event loop is closed')

    def call_soon(self, callback, *args, context=None):
        self._check_closed()
        self.ready.append((callback, args, context, False))

    def is_closed(self):
        return self.closed

    def create_future(self):
        f = PF(loop=self)
        H["afs"].append(f)
        return f

    def call_exception_handler(self, context):
        self.handled.append(context)

    def __repr__(self):
        return "<HLoop>"


HLoopBase.__name__ = HLoopBase.__qualname__ = "HLoop"


class HLoop(HLoopBase):
    def call_soon_threadsafe(self, callback, *args, context=None):
        self._check_closed()
        self.ready.append((callback, args, context, True))


class Duck:
    """A duck-typed future (isfuture) bound to loop k, with no cancel/cancelled/done."""
    _asyncio_future_blocking = False

    def __init__(self, k):
        self.k = k

    def get_loop(self):
        return H["loops"][self.k]

    def add_done_callback(self, fn):
        return None


@contextlib.contextmanager
def no_int_limit():
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        yield
    finally:
        sys.set_int_max_str_digits(old)


def big_digits(v):
    with no_int_limit():
        return len(str(abs(v)))


def enc_int(v):
    if big_digits(v) > 4000:
        with no_int_limit():
            return {"big": str(v)}
    return v


A_REPR0 = {k: getattr(reprlib.aRepr, k) for k in ("maxlevel", "maxstring", "maxlong", "maxother",
                                                   "fillvalue")}


class HCB:
    def __init__(self, k):
        self.k = k

    def __call__(self, x):
        H["calls"].append((self.k, x))
        c = H["raisers"].get(self.k)
        if c is not None:
            raise c()

    def __repr__(self):
        return f"CB({self.k})"

    def __getattr__(self, name):
        # format_helpers._format_callback asks hasattr(cb, '__qualname__'); an instance has
        # none, so this runs: the hook set by a "mut" op acts on a future's _callbacks
        # (in place, or on the attribute), then the lookup fails (HModel.lean CbMut)
        if name == "__qualname__":
            m = H["muts"].get(self.k)
            if m is not None:
                f = H["afs"][m[0]]
                if m[1] == "clear":
                    f._callbacks.clear()
                elif m[1] == "pop":
                    f._callbacks.pop()
                elif m[1] == "del":
                    del f._callbacks
                else:
                    f._callbacks = []
        raise AttributeError(f"'{type(self).__name__}' object has no attribute '{name}'")


HCB.__name__ = HCB.__qualname__ = "CB"


class _Count(logging.Handler):
    def emit(self, record):
        H["logged"] += 1


cfb.LOGGER.addHandler(_Count())
cfb.LOGGER.propagate = False

HCLS = {"CancelledError": asyncio.CancelledError, "InvalidStateError": asyncio.InvalidStateError,
        "RuntimeError": RuntimeError, "ValueError": ValueError, "AttributeError": AttributeError,
        "TypeError": TypeError, "AssertionError": AssertionError, "IndexError": IndexError,
        "cf.CancelledError": cfb.CancelledError, "cf.InvalidStateError": cfb.InvalidStateError,
        "StopIteration": StopIteration, "KeyError": KeyError, "CancelledErrorSub": type("CancelledErrorSub", (cfb.CancelledError,), {}),
        "U0": type("U0", (Exception,), {}),
        "U1": type("U1", (Exception,), {})}
HKEY = {v: k for k, v in HCLS.items()}


def hnorm(s):
    import re
    return re.sub(r" at 0x[0-9a-f]+>", " at 0x?>", s.replace(FUT_FILE, "futures.py"))


def hidx(lst, o):
    for i, x in enumerate(lst):
        if x is o:
            return i
    raise KeyError(o)


def henc(v, d=6):
    if d == 0:
        return "deep"
    if v is None or isinstance(v, bool):
        return v
    if isinstance(v, int):
        return enc_int(v)
    if isinstance(v, str):
        return {"s": hnorm(v)}
    if isinstance(v, Duck):
        return {"duck": v.k}
    if isinstance(v, PF):
        return {"af": hidx(H["afs"], v)}
    if isinstance(v, cfb.Future):
        return {"cf": hidx(H["cfs"], v)}
    if isinstance(v, HLoopBase):
        return {"loop": hidx(H["loops"], v)}
    if isinstance(v, BaseException):
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [henc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    if isinstance(v, frozenset):
        return {"fset": sorted(hidx(H["afs"], x) for x in v)}
    if isinstance(v, set):
        return {"set": sorted(hidx(H["afs"], x) for x in v)}
    if isinstance(v, contextvars.Context):
        return "ctx"
    if isinstance(v, HCB):
        return {"cb": v.k}
    if isinstance(v, types.FunctionType):
        fv = dict(zip(v.__code__.co_freevars, [c.cell_contents for c in v.__closure__ or ()]))
        if v.__name__ == "_call_check_cancel":
            return {"checkCancel": [henc(fv["source"], d - 1), henc(fv["source_loop"], d - 1)]}
        if v.__name__ == "_call_set_state":
            return {"callSetState": [henc(fv["destination"], d - 1), henc(fv["dest_loop"], d - 1)]}
        if v.__name__ == "_set_state":
            return "setState"
    if isinstance(v, types.MethodType):
        return {"bound": [henc(v.__self__, d - 1), v.__name__]}
    if isinstance(v, dict):
        tb = v.get("source_traceback")
        return {"ehctx": [hnorm(v["message"]), henc(v["exception"], d - 1), henc(v["future"], d - 1),
                          None if tb is None else [[a, b] for a, b in tb]]}
    raise TypeError(f"cannot encode {v!r}")


def harg(j):
    if isinstance(j, dict):
        if "s" in j:
            return j["s"]
        if "big" in j:
            with no_int_limit():
                return int(j["big"])
        if "duck" in j:
            return Duck(j["duck"])
        if "af" in j:
            return H["afs"][j["af"]]
        if "cf" in j:
            return H["cfs"][j["cf"]]
        if "loop" in j:
            return H["loops"][j["loop"]]
        if "cb" in j:
            return H["cbs"][j["cb"]]
        if "newExc" in j:
            c, m, tag = j["newExc"]
            e = HCLS[c]() if m is None else HCLS[c](harg(m))
            e.tag = tag
            return e
    return j


def hrun(op):
    k = op[0]
    a = [harg(x) for x in op[1:]] if k not in ("af", "cf", "setSrcTb") else None
    if k == "newLoop":
        lp = HLoopBase() if len(op) > 1 and op[1] else HLoop()
        H["loops"].append(lp)
        return lp
    if k == "setMaxDigits":
        sys.set_int_max_str_digits(op[1])
        return None
    if k == "setARepr":
        for name, v in zip(("maxlevel", "maxstring", "maxlong", "maxother", "fillvalue"), op[1:]):
            setattr(reprlib.aRepr, name, v)
        return None
    if k == "newAF":
        f = PF(loop=H["loops"][op[1]])
        H["afs"].append(f)
        return f
    if k == "newUninit":
        f = PF.__new__(PF)
        H["afs"].append(f)
        return f
    if k == "newCF":
        c = cfb.Future()
        H["cfs"].append(c)
        return c
    if k == "setRunning":
        events._set_running_loop(None if op[1] is None else H["loops"][op[1]])
        return None
    if k == "closeLoop":
        H["loops"][op[1]].closed = True
        return None
    if k == "raiser":
        H["raisers"][op[1]] = HCLS[op[2]]
        return None
    if k == "mut":
        H["muts"][op[1]] = (op[2], op[3])
        return None
    if k in ("af", "cf"):
        obj = H["afs" if k == "af" else "cfs"][op[1]]
        return getattr(obj, op[2])(*[harg(x) for x in op[3]])
    if k == "setLogTb":
        H["afs"][op[1]]._log_traceback = a[1]
        return None
    if k == "del":
        return H["afs"][op[1]].__del__()
    if k == "awaitedBy":
        return H["afs"][op[1]]._asyncio_awaited_by
    if k == "repr":
        return repr(H["afs"][op[1]])
    if k == "setCancelledExc":
        H["afs"][op[1]]._cancelled_exc = a[1]
        return None
    if k == "setSrcTb":
        H["afs"][op[1]]._source_traceback = [tuple(x) for x in op[2]]
        return None
    fn = {"getLoopH": futures._get_loop, "srUnless": futures._set_result_unless_cancelled,
          "convert": futures._convert_future_exc, "setConc": futures._set_concurrent_future_state,
          "copyState": futures._copy_future_state, "chain": futures._chain_future,
          "addAw": futures._py_future_add_to_awaited_by,
          "discAw": futures._py_future_discard_from_awaited_by}.get(k)
    if fn is not None:
        return fn(*a)
    if k == "wrap":
        return futures.wrap_future(a[0], loop=a[1])
    if k == "runOne":
        lp = H["loops"][op[1]]
        if not lp.ready:
            return None
        cb, args, ctx, _ = lp.ready.pop(0)
        prev = events._get_running_loop()
        events._set_running_loop(lp)
        try:
            if ctx is not None:
                ctx.run(cb, *args)
            else:
                cb(*args)
        finally:
            events._set_running_loop(prev)
        return None
    raise ValueError(op)


def run_python_h(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)])
    events._set_running_loop(None)
    log = []
    try:
        for op in case["ops"]:
            try:
                r = hrun(op)
                log.append({"ok": henc(r)})
            except BaseException as e:  # noqa: B902
                log.append({"err": henc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            afs.append([f._state, henc(f._result), henc(f._exception), henc(f._cancel_message),
                        henc(f._cancelled_exc), f._Future__log_traceback,
                        None if cbs is None else [henc(fn) for fn, _ in cbs],
                        henc(f._Future__asyncio_awaited_by), henc(f._loop)])
        cfs = [[c._state, henc(c._result), henc(c._exception), [henc(fn) for fn in c._done_callbacks]]
               for c in H["cfs"]]
        loops = [[lp.closed, [[henc(cb), [henc(x) for x in args], ts] for cb, args, _, ts in lp.ready],
                  [henc(c) for c in lp.handled]] for lp in H["loops"]]
        return {"ok": {"log": log, "afs": afs, "cfs": cfs, "loops": loops,
                       "calls": [[k, henc(x)] for k, x in H["calls"]], "logged": H["logged"]}}
    finally:
        events._set_running_loop(None)
        sys.set_int_max_str_digits(4300)
        for name, v in A_REPR0.items():
            setattr(reprlib.aRepr, name, v)


def same_h(py, lean):
    if isinstance(py, dict) and isinstance(lean, dict):
        if set(py) != set(lean):
            return False
        if set(py) == {"s"} and isinstance(lean["s"], str) and lean["s"].startswith("~"):
            return msg_ok(py["s"], lean["s"])
        return all(same_h(py[k], lean[k]) for k in py)
    if isinstance(py, list) and isinstance(lean, list):
        return len(py) == len(lean) and all(same_h(a, b) for a, b in zip(py, lean))
    return py == lean


def first_diff_h(py, lean, path="$"):
    if same_h(py, lean):
        return None
    if isinstance(py, dict) and isinstance(lean, dict) and set(py) == set(lean):
        for k in py:
            d = first_diff_h(py[k], lean[k], f"{path}.{k}")
            if d:
                return d
    if isinstance(py, list) and isinstance(lean, list) and len(py) == len(lean):
        for i, (a, b) in enumerate(zip(py, lean)):
            d = first_diff_h(a, b, f"{path}[{i}]")
            if d:
                return d
    return path, py, lean


def gen_case_h(rng):
    ops = []
    tag = [100]
    nl = rng.randint(1, 2)
    ops += [["newLoop", rng.random() < 0.25] for _ in range(nl)]
    bigmode = rng.random() < 0.2
    window = rng.random() < 0.05
    bigmode = bigmode or window
    if rng.random() < (0.5 if bigmode else 0.1):
        ops.append(["setMaxDigits", rng.choice([0, 640, 641, 999, 4300, 4301, 5000, 10000])])
    if rng.random() < 0.2:
        # maxother stays <= 30: a longer kept tail of a nested future's repr would include the
        # absolute futures.py path that hnorm shortens only in uncut text
        ops.append(["setARepr", rng.choice([6, 0, 1, -1]), rng.choice([30, 0, 3, 5, 10, -2, 100]),
                    rng.choice([40, 0, 3, 10, -5, 5000]), rng.choice([30, 0, 4, -3, 20]),
                    rng.choice(["...", "", "#", "<>"])])
    naf = rng.randint(1, 3)
    af_loop = []
    for _ in range(naf):
        af_loop.append(rng.randrange(nl))
        ops.append(["newAF", af_loop[-1]])
    ninit = naf  # futures 0..ninit-1 are initialised
    if rng.random() < 0.15:
        ops.append(["newUninit"])
        naf += 1
    ncf = rng.randint(0, 2)
    ops += [["newCF"] for _ in range(ncf)]
    if rng.random() < 0.3:
        ops.append(["raiser", rng.randrange(4), rng.choice(["U0", "CancelledError", "RuntimeError"])])
    if rng.random() < 0.4:
        ops.append(["setRunning", rng.randrange(nl)])
    if rng.random() < 0.15:
        ops.append(["closeLoop", rng.randrange(nl)])

    def exc_spec(kinds=("U0", "U1", "cf.CancelledError", "cf.InvalidStateError", "CancelledErrorSub", "CancelledError",
                        "InvalidStateError", "StopIteration", "RuntimeError")):
        tag[0] += 1
        m = rng.choice([None, "m", "msg"])
        r = rng.random()
        if r < 0.1:
            m = rng.choice(["x" * 31, "abcdefghijklmnopqrstuvwxyzABCDEFGH"])
        elif r < 0.4:
            # str.__repr__'s quote choice and escapes inside BaseException.__repr__
            m = {"s": qstr()}
        elif r < 0.5:
            # an int argument: repr(exc) raises past the digit limit (big ints only in bigmode,
            # where no future is another future's result: a nested future's cut repr would keep
            # part of an id() that hnorm cannot normalise)
            m = big() if bigmode and rng.random() >= 0.5 else rng.choice([0, -3, 10 ** 20])
        return {"newExc": [rng.choice(kinds), m, tag[0]]}

    def qstr():
        pieces = ["'", '"', "\\", "it's", 'say "hi"', "a'b\"c", "\t", "\n", "\r", "\x00", "\x1f", "\x7f",
                  "\x80", "\xa0", "\xe9", "͸", "​", " ", "퟿", "\U0001f600", "\U000e0001",
                  "abc", " ", "x"]
        return "".join(rng.choice(pieces) for _ in range(rng.randint(0, 5)))

    def af():
        return {"af": rng.randrange(naf)}

    def cf():
        return {"cf": rng.randrange(ncf)} if ncf else af()

    def fut():
        return af() if rng.random() < 0.55 or not ncf else cf()

    def big():
        sign = rng.choice(["", "-"])
        if rng.random() < 0.5:
            # near a power of ten: repr_int's k = 1 + int(math.log10(abs(x))) is a binary64 estimate
            d = rng.choice([308, 309, 640, 641, 642, 1000, 4300, 4301, 5000, 9999, 10000, 10001, 12000])
            off = rng.choice([-1, 0, 1, -(10 ** rng.randint(1, 30)), 10 ** rng.randint(1, 30)])
            with no_int_limit():
                return {"big": sign + str(10 ** d + off)}
        d = rng.choice([641, 1000, 4300, 4301, 5000, 9100, 10051, 12000])
        s = str(rng.randint(1, 9)) + "".join(rng.choice("0123456789") for _ in range(d - 1))
        return {"big": sign + s}

    def value():
        r = rng.random()
        if bigmode and r < 0.4:
            return big()
        if r < 0.25:
            return rng.choice([0, 1, -7, 42, 10 ** rng.randint(35, 50) + 7, -(10 ** 45)])
        if r < 0.4:
            if rng.random() < 0.3:
                return {"s": qstr()}
            return {"s": "".join(rng.choice("abcxyz") for _ in range(rng.choice([0, 1, 5, 28, 29, 30, 40])))}
        if r < 0.55:
            return None
        if r < 0.65:
            return {"cb": rng.randrange(4)}
        if r < 0.8 and not bigmode:
            # not the uninitialised future: reprlib's fallback for a raising repr embeds id()
            # (and no future results in bigmode: a cut repr would keep part of an id())
            return {"af": rng.randrange(ninit)}
        if r < 0.8:
            return None
        if r < 0.9:
            return exc_spec()
        return rng.choice([True, False])

    def duck():
        return {"duck": rng.randrange(nl)}

    def anything():
        r = rng.random()
        if r < 0.05:
            return duck()
        if r < 0.35:
            return fut()
        if r < 0.5:
            return {"loop": rng.randrange(nl)}
        return value()

    def one():
        r = rng.random()
        if r < 0.30:
            i = rng.randrange(naf)
            m = rng.choice(["cancel", "cancel", "cancelled", "done", "exception", "result",
                            "set_result", "set_exception", "add_done_callback", "get_loop",
                            "_make_cancelled_error"])
            args = {"cancel": lambda: rng.choice([[], [value()]]),
                    "set_result": lambda: [value()],
                    "set_exception": lambda: [exc_spec() if rng.random() < 0.85 else value()],
                    "add_done_callback": lambda: [{"cb": rng.randrange(4)}]}.get(m, lambda: [])()
            return ["af", i, m, args]
        if r < 0.42 and ncf:
            j = rng.randrange(ncf)
            m = rng.choice(["cancel", "set_running_or_notify_cancel", "set_result", "set_exception",
                            "add_done_callback"])
            args = {"set_result": lambda: [value()],
                    "set_exception": lambda: [exc_spec()],
                    "add_done_callback": lambda: [{"cb": rng.randrange(4)}]}.get(m, lambda: [])()
            return ["cf", j, m, args]
        if r < 0.50:
            k = rng.choice(["setLogTb", "del", "awaitedBy", "repr", "repr", "setCancelledExc", "setSrcTb"])
            i = rng.randrange(naf)
            if k == "setLogTb":
                return [k, i, rng.choice([False, 0, None, {"s": ""}, True, 1, {"s": "a"}, value()])]
            if k == "setCancelledExc":
                return [k, i, rng.choice([exc_spec(), None, 5])]
            if k == "setSrcTb":
                return [k, i, [[rng.choice(["a.py", "b.py", "/x/y z.py"]), rng.randint(1, 999)]
                               for _ in range(rng.randint(0, 4))]]
            return [k, i]
        if r < 0.56:
            return ["getLoopH", anything()]
        if r < 0.62:
            return ["srUnless", fut() if rng.random() < 0.9 else anything(), value()]
        if r < 0.66:
            return ["convert", exc_spec() if rng.random() < 0.85 else value()]
        if r < 0.72:
            return ["setConc", cf() if rng.random() < 0.85 else anything(), fut()]
        if r < 0.78:
            return ["copyState", cf() if rng.random() < 0.85 else anything(), fut()]
        if r < 0.88:
            a = fut() if rng.random() < 0.8 else rng.choice([anything(), duck()])
            b = fut() if rng.random() < 0.9 else rng.choice([anything(), duck()])
            return ["chain", a, b]
        if r < 0.92:
            return ["wrap", cf() if rng.random() < 0.8 else anything(),
                    rng.choice([None, {"loop": rng.randrange(nl)}, {"loop": rng.randrange(nl)}, 3])]
        if r < 0.96:
            return [rng.choice(["addAw", "discAw"]), af() if rng.random() < 0.9 else anything(),
                    af() if rng.random() < 0.9 else anything()]
        return ["runOne", rng.randrange(nl)]

    if window:
        # int.__repr__ above the digit limit but past the pre-check, on the _pylong path
        i = rng.randrange(ninit)
        d = rng.choice([10051, 10090, 10200])
        ops.append(["setMaxDigits", 10000])
        ops.append(["af", i, "set_result", [{"big": str(rng.randint(2, 8)) + "".join(
            rng.choice("0123456789") for _ in range(d - 1))}]])
        ops.append(["repr", i])
    if bigmode and rng.random() < 0.3:
        # repr_int's estimate just below a power of ten, where it overstates the digit count
        # (bigmode: no future is another future's result, whose cut repr would keep part of an id)
        i = rng.randrange(ninit)
        d = rng.choice([641, 642, 1000, 4301, 5000, 9999, 10000, 12000])
        ops.append(["setMaxDigits", rng.choice([640, 641, 999, 4300, 5000])])
        with no_int_limit():
            v = str(10 ** d - rng.choice([1, 1, 2, 10 ** rng.randint(1, 20)]))
        ops.append(["af", i, "set_result", [{"big": rng.choice(["", "-"]) + v}]])
        ops.append(["repr", i])
    if rng.random() < 0.2:
        # _call_check_cancel with a duck-typed source (no `cancel`) whose loop is not running,
        # possibly a loop without call_soon_threadsafe: which lookup fails first
        i = rng.randrange(ninit)
        ops.append(["chain", {"duck": rng.randrange(nl)}, {"af": i}])
        ops.append(["af", i, "cancel", []])
        ops.append(["runOne", af_loop[i]])
    if rng.random() < 0.3:
        # several callbacks on one future, so that repr shows 2, 3 or more of them
        i = rng.randrange(ninit)
        ks = [rng.randrange(4) for _ in range(rng.randint(2, 6))]
        for k in ks:
            ops.append(["af", i, "add_done_callback", [{"cb": k}]])
        if rng.random() < 0.5:
            # _format_callbacks holds the list object: the first callback's __qualname__
            # lookup empties or shortens it in place, or deletes/rebinds the attribute
            ops.append(["mut", ks[0] if rng.random() < 0.8 else rng.randrange(4),
                        i if rng.random() < 0.8 else rng.randrange(naf),
                        rng.choice(["clear", "pop", "del", "rebind"])])
        if rng.random() < 0.5:
            ops.append(["setSrcTb", i, [[rng.choice(["a.py", "b.py"]), rng.randint(1, 99)]
                                        for _ in range(rng.randint(1, 3))]])
        ops.append(["repr", i])
    if rng.random() < 0.05:
        ops.append(["mut", rng.randrange(4), rng.randrange(naf), rng.choice(["clear", "pop", "del", "rebind"])])
    for _ in range(rng.randint(3, 12)):
        ops.append(one())
        if rng.random() < 0.3:
            ops.append(["runOne", rng.randrange(nl)])
        if rng.random() < 0.05:
            ops.append(["setRunning", rng.choice([None, rng.randrange(nl)])])
    for _ in range(rng.randint(0, 4)):
        ops.append(["runOne", rng.randrange(nl)])
    if rng.random() < 0.5:
        ops.append(["repr", rng.randrange(naf)])
    return {"mod": "asynciofut", "fn": "h", "ops": ops}


def main_h(args):
    rng = random.Random(args.seed)
    cases = [gen_case_h(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = 0
    for n, (c, lo) in enumerate(zip(cases, leans)):
        py = run_python_h(c)
        if "harness_error" in lo or not same_h(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite h seed {args.seed}: {len(cases) - bad}/{len(cases)} agree")
    return bad


# ---------------------------------------------------------------- suite t
# The pure-Python Task (TaskModel.lean): tasks._PyTask through a subclass T whose only override
# is __repr__ (and an allocation hook in __new__), scripted coroutines Co(k), and the module
# functions current_task/all_tasks/create_task/_register_*/_unregister_* (the _py_ versions).

import itertools  # noqa: E402


def _hcb_str(self):
    c = H["raisers"].get(self.k)
    if c is not None:
        raise c()
    return f"CB({self.k})"


HCB.__str__ = _hcb_str
HCLS.update({"KeyboardInterrupt": KeyboardInterrupt, "SystemExit": SystemExit})
HKEY.update({KeyboardInterrupt: "KeyboardInterrupt", SystemExit: "SystemExit"})


class TLoop(HLoop):
    def is_running(self):
        return events._get_running_loop() is self

    def create_task(self, coro, **kw):
        return T(coro, loop=self, **kw)


TLoop.__name__ = TLoop.__qualname__ = "HLoop"


class T(PT):
    def __new__(cls, *a, **k):
        o = object.__new__(cls)
        H["afs"].append(o)
        return o

    def __repr__(self):
        return f"<T{hidx(H['afs'], self)}>"


class Co(collections.abc.Coroutine):
    def __init__(self, k):
        self.k = k

    def _resume(self, exc):
        script = H["cos"][self.k]
        if not script:
            raise StopIteration
        return co_run(script.pop(0), exc)

    def send(self, value):
        return self._resume(None)

    def throw(self, typ, val=None, tb=None):
        return self._resume(typ)

    def close(self):
        # recorded for suite g2 (ensure_future closes the coroutine when create_task fails)
        H.setdefault("closed", []).append(self)

    def __await__(self):
        return iter(())

    def __repr__(self):
        return f"Co({self.k})"

    def __str__(self):
        return self.k


def g():
    yield


class K:
    """A key with a user __hash__ and __eq__ (spec per case: case["keys"][k] = [hash, eq]); its
    __eq__ calls are logged."""
    def __init__(self, k):
        self.k = k

    def __hash__(self):
        s = H["keys"][self.k][0]
        if isinstance(s, int):
            return s
        if s[0] == "raise":
            raise HCLS[s[1]](s[2])
        if s[0] == "nonint":
            return "x"
        return hash(targ(s[1]))

    def __eq__(self, other):
        if H.get("probing"):
            return NotImplemented
        H["eqlog"].append([self.k, tenc(other)])
        s = H["keys"][self.k][1]
        if s[0] == "ret":
            return targ(s[1])
        if s[0] == "raise":
            raise HCLS[s[1]]()
        if s[0] == "seq":
            i = sum(1 for e in H["eqlog"][:-1] if e[0] == self.k)
            rs = s[1]
            return targ(rs[i]) if i < len(rs) else (targ(rs[-1]) if rs else False)
        if s[0] == "setCur":
            if any(x is self for x in tasks._current_tasks):
                tasks._current_tasks[self] = targ(s[1])
            return targ(s[2])
        return self is other

    def __repr__(self):
        return f"K({self.k})"


# The layout of the registries. The model takes the sequence of slots a lookup of a given hash
# visits as a world parameter (CW.pseq t lay h, each slot named by its entry (v, n), the n-th entry
# whose key is v), which changes only at an insertion or a deletion (CW.lay counts both, over the
# four tables). After every insertion and deletion the harness observes, for each table and each hash its entries
# have, the slots a failed lookup visits, with a probe key of that hash whose __eq__ records what
# it is compared with (each entry's own __eq__ returns NotImplemented to it, so the reflected call
# runs). A sequence may visit an entry twice (LINEAR_PROBES runs and perturbed jumps overlap). The
# hash is sent as a representative entry, whose hash the model computes (its str and identity
# hashes are not CPython's). A sequence of at most one visit is what the model does by default.

def bump():
    H["lay"] = H.get("lay", 0) + 1
    if "pord" in H and "afs" in H:  # suite t only
        record_layout()


class CSet(set):
    def add(self, x):
        n = len(self)
        super().add(x)
        if len(self) > n:
            bump()

    def discard(self, x):
        n = len(self)
        super().discard(x)
        if len(self) < n:
            bump()


class CWS(weakref.WeakSet):
    def add(self, x):
        n = len(self.data)
        super().add(x)
        if len(self.data) > n:
            bump()

    def discard(self, x):
        n = len(self.data)
        super().discard(x)
        if len(self.data) < n:
            bump()


class CDict(dict):
    def __setitem__(self, k, v):
        n = len(self)
        super().__setitem__(k, v)
        if len(self) > n:
            bump()

    def __delitem__(self, k):
        super().__delitem__(k)
        bump()


class Probe:
    def __init__(self, h):
        self.h = h
        self.seen = []

    def __hash__(self):
        return self.h

    def __eq__(self, other):
        self.seen.append(other)
        return False


def record_layout():
    H["probing"] = True
    try:
        for tbl in ("cur", "sched", "eager"):
            if tbl == "cur":
                es = list(dict.keys(tasks._current_tasks))
            elif tbl == "sched":
                es = [r() for r in set.copy(tasks._scheduled_tasks.data)]
                es = [e for e in es if e is not None]
            else:
                es = list(set.__iter__(tasks._eager_tasks))
            reps = {}
            for e in es:
                reps.setdefault(hash(e), e)
            for h, rep in reps.items():
                pr = Probe(h)
                if tbl == "cur":
                    _ = pr in tasks._current_tasks
                elif tbl == "sched":
                    _ = weakref.ref(pr) in tasks._scheduled_tasks.data
                else:
                    _ = pr in tasks._eager_tasks
                if len(pr.seen) > 1:
                    seq, occ = [], {}
                    for o in pr.seen:
                        copies = sum(1 for e in es if e is o) or 1
                        j = occ.get(id(o), 0)
                        occ[id(o)] = j + 1
                        seq.append([tenc(o), j % copies])
                    H["pord"].append([tbl, H["lay"], tenc(rep), seq])
    finally:
        H["probing"] = False


tasks._eager_tasks = CSet()
tasks._scheduled_tasks = CWS()
tasks._current_tasks = CDict()


def all_counted(a):
    """tasks._py_all_tasks(a), counting the insertions into the result set (CW.lay)."""
    rec = []
    orig = futures._get_loop

    def gl(t):
        rec.append(t)
        return orig(t)

    futures._get_loop = gl
    try:
        r = tasks._py_all_tasks(a)
    except BaseException:  # noqa: B902
        futures._get_loop = orig
        loop = events._get_running_loop() if a is None else a
        added = []
        for t in rec[:-1]:
            if orig(t) is loop and not t.done() and not any(t is u for u in added):
                added.append(t)
        for _ in added:
            bump()
        raise
    finally:
        futures._get_loop = orig
    for _ in r:
        bump()
    return r


def targ(j):
    if isinstance(j, dict):
        if "coro" in j:
            return H["coros"][j["coro"]]
        if "gen" in j:
            return H["gens"][j["gen"]]
        if "ctxOf" in j:
            return H["afs"][j["ctxOf"]]._context
        if "newSet" in j:
            return set()
        if "newCtx" in j:
            return contextvars.copy_context()
        if "k" in j:
            return H["Ks"][j["k"]]
        if "fs" in j:
            return H["fsets"][j["fs"]]
        if "ni" in j:
            return NotImplemented
        if "tup" in j:
            return tuple(targ(x) for x in j["tup"])
        if "setOf" in j:
            return set(targ(x) for x in j["setOf"])
    return harg(j)


def co_run(step, exc):
    k = step[0]
    if k == "y":
        return targ(step[1])
    if k == "yb":
        v = targ(step[1])
        v._asyncio_future_blocking = True
        return v
    if k == "r":
        raise StopIteration(targ(step[1]))
    if k == "x":
        raise HCLS[step[1]]()
    if k == "rt":
        if exc is not None:
            raise exc
        return None
    o = targ(step[1])
    getattr(o, step[2])(*[targ(x) for x in step[3]])
    return co_run(step[4], exc)


def tenc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, K):
        return {"k": v.k}
    if v is NotImplemented:
        return "NI"
    if isinstance(v, frozenset):
        for i, f in enumerate(H.get("fsets", [])):
            if f is v:
                return {"fs": i}
    if isinstance(v, tuple) and len(v) == 4:
        return {"tup": [tenc(x, d - 1) for x in v]}
    if isinstance(v, set):
        return {"set": [tenc(x, d - 1) for x in v]}
    if isinstance(v, Co):
        return {"coro": v.k}
    if isinstance(v, types.GeneratorType):
        return {"gen": hidx(H["gens"], v)}
    if isinstance(v, types.MethodType) and isinstance(v.__self__, PT) and v.__name__ in ("__step", "__wakeup"):
        return {"bound": [tenc(v.__self__, d - 1), "_Task" + v.__name__]}
    if isinstance(v, dict) and "task" in v:
        tb = v.get("source_traceback")
        return {"tdctx": [tenc(v["task"], d - 1), None if tb is None else [[a, b] for a, b in tb]]}
    if isinstance(v, BaseException) and d > 0:
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [tenc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    return henc(v, d)


def trun(op):
    k = op[0]
    if k == "newLoop":
        lp = TLoop()
        H["loops"].append(lp)
        return lp
    if k == "setRunning":
        events._set_running_loop(None if op[1] is None else H["loops"][op[1]])
        return None
    if k == "closeLoop":
        H["loops"][op[1]].closed = True
        return None
    if k == "raiser":
        H["raisers"][op[1]] = HCLS[op[2]]
        return None
    if k == "newAF":
        f = PF(loop=H["loops"][op[1]])
        H["afs"].append(f)
        return f
    if k == "newTask":
        c, lp, nm, cx, e = [targ(x) for x in op[1:6]]
        return T(c, loop=lp, name=nm, context=cx, eager_start=e)
    if k == "call":
        o = H["afs"][op[1]]
        return getattr(o, op[2])(*[targ(x) for x in op[3]])
    if k == "setName":
        return H["afs"][op[1]].set_name(targ(op[2]))
    if k == "tdel":
        return H["afs"][op[1]].__del__()
    if k == "runOne":
        lp = H["loops"][op[1]]
        if not lp.ready:
            return None
        cb, args, ctx, _ = lp.ready.pop(0)
        prev = events._get_running_loop()
        events._set_running_loop(lp)
        try:
            if ctx is not None:
                ctx.run(cb, *args)
            else:
                cb(*args)
        finally:
            events._set_running_loop(prev)
        return None
    if k == "current":
        return tasks._py_current_task(targ(op[1]))
    if k == "all":
        a = targ(op[1])
        if a is not None or events._get_running_loop() is not None:
            # the iteration orders of list(_eager_tasks) and of the WeakSet's copy, which the
            # model takes as world parameters (CW.irank, one stamp each)
            H["ords"].append(list(tasks._eager_tasks))
            H["ords"].append([r() for r in tasks._scheduled_tasks.data.copy()])
        return all_counted(a)
    if k == "create":
        return tasks.create_task(targ(op[1]), **{a: targ(b) for a, b in op[2]})
    if k == "reg":
        f = {"reg": tasks._py_register_task, "unreg": tasks._py_unregister_task,
             "regE": tasks._py_register_eager_task}.get(op[1], tasks._py_unregister_eager_task)
        return f(targ(op[2]))
    if k == "curPut":
        tasks._current_tasks[targ(op[1])] = targ(op[2])
        return None
    raise ValueError(op)


def run_python_t(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=case.get("keys", []), eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False)
    H["Ks"] = [K(k) for k in range(len(H["keys"]))]
    H["fsets"] = [frozenset(targ(x) for x in m) for m in case.get("fsets", [])]
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        for op in case["ops"]:
            try:
                r = trun(op)
                log.append({"ok": tenc(r)})
            except RecursionError:
                log.append({"err": "recursion"})
            except BaseException as e:  # noqa: B902
                log.append({"err": tenc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, tenc(f._result), tenc(f._exception), tenc(f._cancel_message),
                   tenc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[tenc(fn), tenc(c)] for fn, c in cbs],
                   tenc(f._loop), tenc(f._asyncio_future_blocking)]
            if isinstance(f, T):
                row += [tenc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), tenc(getattr(f, "_fut_waiter", None)),
                        tenc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
        loops = [[lp.closed, [[tenc(cb), [tenc(x) for x in args], tenc(c)] for cb, args, c, _ in lp.ready],
                  [tenc(c) for c in lp.handled]] for lp in H["loops"]]
        # the final iteration orders are two more stamps
        eager_f = list(tasks._eager_tasks)
        sched_f = list(tasks._scheduled_tasks)
        H["ords"] += [eager_f, sched_f]
        case["ords"] = [[tenc(x) for x in o] for o in H["ords"]]
        case["pord"] = H["pord"]
        return {"ok": {"log": log, "afs": afs, "loops": loops,
                       "cur": [[tenc(a), tenc(b)] for a, b in tasks._current_tasks.items()],
                       "sched": [tenc(x) for x in sched_f],
                       "eager": [tenc(x) for x in eager_f], "ctxOn": 0, "eqlog": H["eqlog"]}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False


def norm_t(r):
    """A `set` value (an all_tasks result, a set argument) is compared as a set of members."""
    if isinstance(r, dict):
        if set(r) == {"set"} and isinstance(r["set"], list):
            return {"set": sorted((norm_t(x) for x in r["set"]), key=json.dumps)}
        return {k: norm_t(x) for k, x in r.items()}
    if isinstance(r, list):
        return [norm_t(x) for x in r]
    return r


def gen_case_t(rng):
    ops = []
    tag = [100]
    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    nco = rng.randint(4, 6)
    naf = 0
    tasks_ = []
    futs = []
    # keys with a user __hash__/__eq__, and frozenset constants (members distinct by value)
    def simple():
        return rng.choice([0, 1, 5, 7, True, False, None, {"s": "z"}])

    keys = []
    # Colliding hashes of every sign and size: the probe sequence may visit an entry more than
    # once (CW.pseq), at small hashes too (ten keys of hash 0 fill slots 0-9 of a 32-slot set).
    eqs = [["ret", True], ["ret", False], ["ret", {"ni": 1}], ["ret", 0], ["ret", {"s": "y"}],
           ["raise", rng.choice(["U0", "RuntimeError"])], ["ident"], ["ident"],
           ["seq", [False, True]], ["seq", [{"ni": 1}, False, True]],
           ["setCur", rng.choice([7, {"s": "t2"}, None]), rng.choice([True, False, 1])]]
    for _ in range(rng.randint(0, 4)):
        hs = rng.choice([5, 5, 5, 1, 0, 7, -2, -5, 2 ** 62, -2 ** 62, 2 ** 64,
                         ["raise", rng.choice(["TypeError", "U0"]), "hm"], ["nonint"],
                         ["of", rng.choice([5, True, 0, {"s": "z"}])]])
        keys.append([hs, rng.choice(eqs)])
    collide = rng.random() < 0.25
    if collide:
        # a crowd of keys of one hash, enough to make the linear runs overlap
        h = rng.choice([0, 0, 1, -2, 5, 2 ** 62, -7, ["of", {"s": "z"}]])
        k0 = len(keys)
        for _ in range(rng.randint(8, 13)):
            keys.append([h, rng.choice([["ret", False], ["ret", False], ["ident"], ["seq", [False, True]],
                                        ["seq", [False, False, True]], ["ret", {"ni": 1}],
                                        ["setCur", 7, False]])])
    fsets = []
    for _ in range(rng.randint(1, 3)):
        m = []
        for cls in rng.sample([[1, True], [0, False], [5], [None], [{"s": "z"}], [7]], rng.randint(0, 3)):
            m.append(rng.choice(cls))
        fsets.append(m)
    for hk in keys:
        if isinstance(hk[0], list) and hk[0][0] == "of" and hk[0][1] == {"fs": 0} and not fsets:
            hk[0] = 5

    def kval():
        r = rng.random()
        if r < 0.4 and keys:
            return {"k": rng.randrange(len(keys))}
        if r < 0.55:
            return {"fs": rng.randrange(len(fsets))}
        if r < 0.65:
            return {"tup": [simple() for _ in range(4)]}
        if r < 0.72:
            return {"setOf": [rng.choice([1, True, 5, 0, None])]}
        if r < 0.85:
            return rng.choice([5, 1, True])
        return simple()

    def exc_spec(kinds=("U0", "CancelledError", "RuntimeError", "StopIteration", "KeyboardInterrupt",
                        "SystemExit", "InvalidStateError")):
        tag[0] += 1
        return {"newExc": [rng.choice(kinds), rng.choice([None, "m", 3]), tag[0]]}

    def loop():
        return {"loop": rng.randrange(nl)}

    def val(early=False, nogen=False):
        r = rng.random()
        if r < 0.3:
            return rng.choice([None, 0, 1, 7, True, {"s": "x"}])
        if r < 0.55 and futs:
            return {"af": rng.choice(futs)}
        if r < 0.7 and tasks_ and not early:
            return {"af": rng.choice(tasks_)}
        if r < 0.8 and not nogen:
            return {"gen": rng.randrange(2)}
        if r < 0.9:
            return {"coro": rng.randrange(nco)}
        return loop()

    def step(depth=0, early=False):
        # early: a coroutine's first step, which may run during an eager T(...) call, before
        # later tasks exist, so it names only the plain futures
        pool = futs if early else futs + tasks_
        r = rng.random()
        if r < 0.3:
            return ["y", rng.choice([None, None, val(early)])]
        if r < 0.5:
            return ["yb", {"af": rng.choice(pool)}]
        if r < 0.65:
            return ["r", val(early, nogen=True)]
        if r < 0.75:
            return ["x", rng.choice(["U0", "CancelledError", "KeyboardInterrupt", "StopIteration"])]
        if r < 0.85:
            return ["rt"]
        if depth < 2:
            o = rng.choice(pool)
            m = rng.choice(["cancel", "set_result", "uncancel", "done"])
            args = {"cancel": rng.choice([[], [{"s": "c"}]]), "set_result": [val(early, nogen=True)]}.get(m, [])
            if m == "uncancel" and o not in tasks_:
                m, args = "done", []
            return ["a", {"af": o}, m, args, step(depth + 1, early)]
        return ["y", None]

    if rng.random() < 0.5:
        ops.append(["setRunning", rng.randrange(nl)])
    for _ in range(rng.randint(1, 2)):
        ops.append(["newAF", rng.randrange(nl)])
        futs.append(naf)
        naf += 1
    # Task specs first. A task whose __init__ fails before it sets its attributes (a
    # non-coroutine, a failing str(name), a bad context, no loop) is "doomed": the model's scope
    # excludes later operations on it, so nothing else names it.
    ntask = rng.randint(1, 4)
    specs = []
    good = []
    for n in range(ntask):
        i = naf + n
        r = rng.random()
        eager = rng.choice([False, False, True, 1, 0])
        # an eager task runs its coroutine's first step at once: give each its own coroutine
        coro = {"coro": n % nco if eager else rng.randrange(nco)} if r < 0.85 or n == 0 else \
            rng.choice([3, {"gen": 0}, {"cb": 1}, None])
        name = rng.choice([None, None, {"s": "nm"}, 5, {"cb": rng.randrange(4)}] + ([{"coro": 0}] if n else []))
        ctx = rng.choice([None, None, None, {"newCtx": 1}] + ([5, {"newSet": 1}] if n else []) +
                         ([{"ctxOf": rng.choice(good)}] if good else []))
        lp = loop() if rng.random() < 0.95 or n == 0 else None
        doomed = not (isinstance(coro, dict) and "coro" in coro) or name == {"coro": 0} or \
            ctx in (5, {"newSet": 1}) or lp is None
        specs.append(["newTask", coro, lp, name, ctx, eager])
        if not doomed:
            good.append(i)
    tasks_ = good
    naf += ntask
    cos = [[step(early=(n == 0)) for n in range(rng.randint(0, 4))] for _ in range(nco)]
    ops += specs
    if rng.random() < 0.3:
        ops.append(["raiser", rng.randrange(4), rng.choice(["U0", "RuntimeError"])])

    def one():
        r = rng.random()
        if r < 0.35:
            i = rng.choice(tasks_)
            m = rng.choice(["cancel", "cancel", "uncancel", "cancelling", "set_result", "set_exception",
                            "done", "result", "_Task__step", "_Task__wakeup"])
            args = {"cancel": rng.choice([[], [{"s": "m"}], [None]]), "set_result": [val(nogen=True)],
                    "set_exception": [exc_spec()],
                    "_Task__step": rng.choice([[], [exc_spec()], [None]]),
                    "_Task__wakeup": [{"af": rng.choice(futs + tasks_)}]}.get(m, [])
            return ["call", i, m, args]
        if r < 0.45:
            i = rng.choice(futs)
            m = rng.choice(["set_result", "cancel", "set_exception"])
            args = {"set_result": [val(nogen=True)], "set_exception": [exc_spec()], "cancel": []}[m]
            return ["call", i, m, args]
        if r < 0.5:
            return ["setName", rng.choice(tasks_),
                    rng.choice([{"s": "a"}, 3, {"cb": rng.randrange(4)}, {"coro": 0}, None])]
        if r < 0.53:
            return ["tdel", rng.choice(tasks_)]
        if r < 0.58:
            return ["current", rng.choice([None, loop(), loop(), {"newSet": 1}, 4, kval(), kval()])]
        if r < 0.63:
            return ["all", rng.choice([None, loop(), loop()])]
        if r < 0.67:
            return ["create", {"coro": rng.randrange(nco)} if rng.random() < 0.9 else 3,
                    rng.choice([[], [["name", {"s": "c"}]], [["eager_start", True]]])]
        if r < 0.78:
            kind = rng.choice(["reg", "unreg", "regE", "unregE"])
            arg = rng.choice([{"af": rng.choice(tasks_)}, {"af": rng.choice(tasks_)}, 3, {"newSet": 1},
                              {"coro": 0}, None, {"s": "z"}, kval(), kval(), kval()])
            return ["reg", kind, arg]
        if r < 0.81:
            return ["setRunning", rng.choice([None, rng.randrange(nl)])]
        return ["runOne", rng.randrange(nl)]

    for _ in range(rng.randint(4, 16)):
        ops.append(one())
    if collide:
        kind = rng.choice(["regE", "reg"])
        for k in range(k0, len(keys)):
            ops.append(["reg", kind, {"k": k}])
        for _ in range(rng.randint(1, 3)):
            ops.append(["curPut", {"k": rng.randrange(k0, len(keys))}, rng.choice([7, {"s": "t"}, None])])
        for _ in range(rng.randint(2, 8)):
            r = rng.random()
            k = {"k": rng.randrange(len(keys))}
            if r < 0.6:
                ops.append(["reg", rng.choice(["regE", "unregE", "reg", "unreg"]), k])
            else:
                ops.append(["current", k])
    # a burst on the registries and lookups with keys of equal hash (user __eq__ calls)
    for _ in range(rng.randint(0, 8)):
        r = rng.random()
        if r < 0.7:
            ops.append(["reg", rng.choice(["regE", "regE", "unregE", "reg", "unreg"]), kval()])
        elif r < 0.78:
            ops.append(["current", rng.choice([kval(), loop()])])
        elif r < 0.85:
            ops.append(["curPut", kval(), rng.choice([7, {"s": "t"}, None])])
        else:
            ops.append(["all", rng.choice([None, loop()])])
    for _ in range(rng.randint(0, 4)):
        ops.append(["runOne", rng.randrange(nl)])
    return {"mod": "asynciofut", "fn": "t", "ops": ops, "cos": cos, "keys": keys, "fsets": fsets}


def main_t(args):
    rng = random.Random(args.seed)
    cases = [gen_case_t(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    # Python first: each run records the iteration orders it saw (case["ords"]) for the model
    pys = [run_python_t(c) for c in cases]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        # one object referenced twice in the WeakSet (a K whose __eq__ is False) has one iteration
        # rank in the model (stated scope limit): compare that final list as a multiset
        for r in (py, lo):
            sch = r.get("ok", {}).get("sched") if isinstance(r.get("ok"), dict) else None
            if sch is not None and len({json.dumps(x) for x in sch}) < len(sch):
                r["ok"]["sched"] = sorted(sch, key=json.dumps)
        if "harness_error" in lo or not same_h(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite t seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g2
# tasks.py group 2, synchronous functions (TaskG2Model.lean): _release_waiter, ensure_future,
# _GatheringFuture.__init__/cancel (tasks.py's class body compiled over _PyFuture, the base it has
# without _asyncio) and _discard_awaited_by (with the C helper, as imported, and with the Python
# helper futures._py_future_discard_from_awaited_by).

import inspect as _inspect  # noqa: E402
import warnings  # noqa: E402

_gf_src = _inspect.getsource(tasks._GatheringFuture)
assert "class _GatheringFuture(futures.Future):" in _gf_src
_gf_ns = dict(vars(tasks))
exec(_gf_src.replace("(futures.Future)", "(futures._PyFuture)", 1), _gf_ns)
PGF = _gf_ns["_GatheringFuture"]


class G(PGF):
    def __new__(cls, *a, **k):
        o = object.__new__(cls)
        H["afs"].append(o)
        return o


G.__name__ = G.__qualname__ = "_GatheringFuture"

_disc_py = types.FunctionType(
    tasks._discard_awaited_by.__code__,
    {**vars(tasks), "futures": types.SimpleNamespace(
        future_discard_from_awaited_by=futures._py_future_discard_from_awaited_by)})


class Aw:
    def __init__(self, k):
        self.k = k

    def __await__(self):
        return iter(())

    def __repr__(self):
        return f"Aw({self.k})"


def garg(j):
    if isinstance(j, dict):
        if "lst" in j:
            return H["lists"][j["lst"]]
        if "aw" in j:
            return H["aws"][j["aw"]]
    return targ(j)


def genc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, list):
        for i, x in enumerate(H["lists"]):
            if x is v:
                return {"lst": i}
    if isinstance(v, Aw):
        return {"aw": v.k}
    if isinstance(v, types.CoroutineType) and v.cr_code.co_name == "_wrap_awaitable":
        return {"wrap": genc(v.cr_frame.f_locals["awaitable"], d - 1)}
    if isinstance(v, BaseException) and d > 0:
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [genc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    return tenc(v, d)


def grun(op):
    k = op[0]
    if k == "newList":
        lst = [garg(x) for x in op[1]]
        H["lists"].append(lst)
        return lst
    if k == "newGF":
        return G(garg(op[1]), loop=garg(op[2]))
    if k == "gfInit":
        return H["afs"][op[1]].__init__(garg(op[2]), loop=garg(op[3]))
    if k == "release":
        return tasks._release_waiter(garg(op[1]), *[garg(x) for x in op[2]])
    if k == "ensure":
        return tasks.ensure_future(garg(op[1]), loop=garg(op[2]))
    if k == "discard":
        f = _disc_py if op[1] == "py" else tasks._discard_awaited_by
        return f(garg(op[2]), garg(op[3]))
    if k == "addAw":
        return futures._py_future_add_to_awaited_by(garg(op[1]), garg(op[2]))
    if k == "call":
        o = H["afs"][op[1]]
        return getattr(o, op[2])(*[garg(x) for x in op[3]])
    return trun(op)


def run_python_g2(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[])
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = grun(op)
                    log.append({"ok": genc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": genc(e)})
        afs, g2 = [], []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, genc(f._result), genc(f._exception), genc(f._cancel_message),
                   genc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[genc(fn), genc(c)] for fn, c in cbs],
                   genc(f._loop), genc(f._asyncio_future_blocking)]
            if isinstance(f, T):
                row += [genc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), genc(getattr(f, "_fut_waiter", None)),
                        genc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
            g2.append([genc(f._Future__asyncio_awaited_by),
                       [genc(f.__dict__.get("_children")), f.__dict__.get("_cancel_requested", False)]
                       if isinstance(f, G) else None])
        loops = [[lp.closed, [[genc(cb), [genc(x) for x in args], genc(c)] for cb, args, c, _ in lp.ready],
                  [genc(c) for c in lp.handled]] for lp in H["loops"]]
        return {"ok": {"log": log, "afs": afs, "loops": loops,
                       "cur": [[genc(a), genc(b)] for a, b in tasks._current_tasks.items()],
                       "sched": [genc(x) for x in tasks._scheduled_tasks],
                       "eager": [genc(x) for x in tasks._eager_tasks],
                       "ctxOn": 0, "eqlog": [],
                       "g2": g2, "lists": [[genc(x) for x in lst] for lst in H["lists"]],
                       "closed": [genc(x) for x in H["closed"]]}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False


def gen_case_g2(rng):
    ops = []
    tag = [100]
    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    nco = rng.randint(2, 4)
    objs = []   # indices into H["afs"] of the objects made so far by newAF/newTask/newGF
    gfs = []
    wrapped = [False]
    nlists = [0]
    cos = []
    for _ in range(nco):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)

    def loop():
        return {"loop": rng.randrange(nl)}

    def exc_spec():
        tag[0] += 1
        return {"newExc": [rng.choice(["U0", "CancelledError", "RuntimeError"]), rng.choice([None, "m"]), tag[0]]}

    def obj():
        return {"af": rng.choice(objs)}

    def anyval():
        r = rng.random()
        if r < 0.35:
            return obj()
        if r < 0.5:
            return {"coro": rng.randrange(nco)}
        if r < 0.6:
            return {"aw": rng.randrange(2)}
        if r < 0.67:
            return {"duck": rng.randrange(nl)}
        if r < 0.72:
            return {"gen": rng.randrange(2)}
        if r < 0.8 and nlists[0]:
            return {"lst": rng.randrange(nlists[0])}
        return rng.choice([None, 0, 5, True, {"s": "x"}, loop()])

    def iterarg():
        # a non-list children argument: only objects that are not iterable (an iterable whose
        # __next__ runs code, a future or a generator, is outside the model, TaskG2Model.lean)
        return rng.choice([None, 5, True, loop(), {"duck": rng.randrange(nl)}, {"coro": 0}, {"aw": 0}])

    def new_list():
        xs = []
        for _ in range(rng.randint(0, 4)):
            xs.append(obj() if objs and rng.random() < 0.85 else rng.choice([None, 5, {"coro": 0}]))
        ops.append(["newList", xs])
        nlists[0] += 1
        return {"lst": nlists[0] - 1}

    if rng.random() < 0.3:
        ops.append(["setRunning", rng.randrange(nl)])
    for _ in range(rng.randint(1, 4)):
        ops.append(["newAF", rng.randrange(nl)])
        objs.append(len(objs))
    for _ in range(rng.randint(0, 2)):
        ops.append(["newTask", {"coro": rng.randrange(nco)}, loop(), None, None, False])
        objs.append(len(objs))
    for _ in range(rng.randint(1, 2)):
        ch = new_list()
        ops.append(["newGF", ch, loop() if rng.random() < 0.93 else None])
        objs.append(len(objs))
        gfs.append(objs[-1])
    if rng.random() < 0.15:
        ops.append(["closeLoop", rng.randrange(nl)])
    for _ in range(rng.randint(3, 12)):
        r = rng.random()
        if r < 0.2:
            ops.append(["call", rng.choice(objs), "cancel", rng.choice([[], [{"s": "m"}], [None]])])
        elif r < 0.3:
            ops.append(["call", rng.choice(objs), rng.choice(["set_result", "set_exception"]),
                        [rng.choice([None, 1]) if rng.random() < 0.5 else exc_spec()]])
        elif r < 0.37:
            ops.append(["gfInit", rng.choice(gfs), new_list() if rng.random() < 0.5 else iterarg(),
                        loop() if rng.random() < 0.6 else None])
        elif r < 0.5:
            ops.append(["release", anyval() if rng.random() < 0.3 else obj(),
                        [anyval() for _ in range(rng.randint(0, 2))]])
        elif r < 0.68:
            ops.append(["ensure", anyval(), loop() if rng.random() < 0.5 else None])
            if isinstance(ops[-1][1], dict) and "aw" in ops[-1][1]:
                # the task would run _wrap_awaitable's body, which is not modelled (no row)
                wrapped[0] = True
        elif r < 0.78:
            ops.append(["addAw", obj(), obj()])
        elif r < 0.88:
            ops.append(["discard", rng.choice(["py", "c"]), new_list() if rng.random() < 0.3 else
                        ({"lst": rng.randrange(nlists[0])} if rng.random() < 0.9 else iterarg()), obj()])
        elif r < 0.92:
            ops.append(["closeLoop", rng.randrange(nl)])
        elif r < 0.95:
            ops.append(["setRunning", rng.choice([None, rng.randrange(nl)])])
        elif not wrapped[0]:
            ops.append(["runOne", rng.randrange(nl)])
    return {"mod": "asynciofut", "fn": "g2", "ops": ops, "cos": cos}


def norm_g2(r):
    """norm_t, and the WeakSet/set iteration orders (not modelled in this suite) as sorted lists."""
    r = norm_t(r)
    ok = r.get("ok") if isinstance(r, dict) else None
    if isinstance(ok, dict):
        for key in ("sched", "eager"):
            if isinstance(ok.get(key), list):
                ok[key] = sorted(ok[key], key=json.dumps)
    return r


def main_g2(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g2(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo) in enumerate(zip(cases, leans)):
        py = run_python_g2(c)
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_g2(py), norm_g2(lo)
        if "harness_error" in lo or not same_h(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g2 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g3
# tasks.py group 3, coroutines (TaskG3Model.lean): __sleep0, sleep and _cancel_and_wait (with the
# Python helpers _py_current_task/_py_future_add_to_awaited_by/_py_future_discard_from_awaited_by),
# driven by send/throw directly or by a T task, on a loop with a fake clock whose call_later/call_at/
# _timer_handle_cancelled are BaseEventLoop's.

import functools  # noqa: E402
import struct  # noqa: E402
from asyncio import base_events  # noqa: E402

HCLS.update({"OverflowError": OverflowError})
HKEY.update({OverflowError: "OverflowError"})


def _bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def _flt(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


class G3Loop(TLoop):
    def __init__(self):
        super().__init__()
        self._scheduled = []
        self._timer_cancelled_count = 0
        self._debug = False

    def time(self):
        return H["clock"]

    call_later = base_events.BaseEventLoop.call_later
    _timer_handle_cancelled = base_events.BaseEventLoop._timer_handle_cancelled

    def call_at(self, *a, **k):
        t = base_events.BaseEventLoop.call_at(self, *a, **k)
        H["timers"].append(t)
        return t


G3Loop.__name__ = G3Loop.__qualname__ = "HLoop"

_caw = types.FunctionType(
    tasks._cancel_and_wait.__code__,
    {**vars(tasks), "current_task": tasks._py_current_task, "futures": types.SimpleNamespace(
        future_add_to_awaited_by=futures._py_future_add_to_awaited_by,
        future_discard_from_awaited_by=futures._py_future_discard_from_awaited_by)})


def g3arg(j):
    if isinstance(j, dict):
        if "flt" in j:
            return _flt(j["flt"])
        if "frame" in j:
            return H["frames"][j["frame"]]
        if "timer" in j:
            return H["timers"][j["timer"]]
    if j == "srUnless":
        return futures._set_result_unless_cancelled
    return garg(j)


def g3enc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, (types.CoroutineType, types.GeneratorType)) and not any(v is x for x in H["gens"]):
        for i, f in enumerate(H["frames"]):
            if f is v:
                return {"frame": i}
        return "inner"
    if isinstance(v, functools.partial) and v.func is tasks._release_waiter:
        return {"partial": [g3enc(v.args[0], d - 1)]}
    if v is futures._set_result_unless_cancelled:
        return "srUnless"
    if type(v) is float:
        return {"flt": _bits(v)}
    if isinstance(v, events.TimerHandle):
        return {"timer": hidx(H["timers"], v)}
    if isinstance(v, BaseException):
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [g3enc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    return genc(v, d)


def g3run(op):
    k = op[0]
    if k == "newLoop":
        lp = G3Loop()
        H["loops"].append(lp)
        return lp
    if k == "sleep":
        c = tasks.sleep(g3arg(op[1]), g3arg(op[2]))
        H["frames"].append(c)
        return c
    if k == "caw":
        c = _caw(g3arg(op[1]))
        H["frames"].append(c)
        return c
    if k == "send":
        return H["frames"][op[1]].send(g3arg(op[2]))
    if k == "throw":
        return H["frames"][op[1]].throw(g3arg(op[2]))
    if k == "fire":
        if op[1] >= len(H["timers"]):
            return None
        t = H["timers"][op[1]]
        t._scheduled = False
        return None if t._cancelled else t._callback(*t._args)
    if k == "tcancel":
        if op[1] >= len(H["timers"]):
            return None
        return H["timers"][op[1]].cancel()
    if k == "clock":
        H["clock"] = _flt(op[1])
        return None
    if k == "rdc":
        return H["afs"][op[1]].remove_done_callback(g3arg(op[2]))
    if k == "task":
        return T(g3arg(op[1]), loop=g3arg(op[2]))
    if k == "callAf":
        if op[1] >= len(H["afs"]):
            return None
        return getattr(H["afs"][op[1]], op[2])(*[g3arg(x) for x in op[3]])
    return grun(op)


def _fstate(c):
    if isinstance(c, types.CoroutineType):
        return _inspect.getcoroutinestate(c)[5:]
    return _inspect.getgeneratorstate(c)[4:]


def run_python_g3(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[], frames=[], timers=[], clock=0.0)
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = g3run(op)
                    log.append({"ok": g3enc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": g3enc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, g3enc(f._result), g3enc(f._exception), g3enc(f._cancel_message),
                   g3enc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[g3enc(fn), g3enc(c)] for fn, c in cbs],
                   g3enc(f._loop), g3enc(f._asyncio_future_blocking)]
            if isinstance(f, T):
                row += [g3enc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), g3enc(getattr(f, "_fut_waiter", None)),
                        g3enc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
        loops = [[lp.closed, [[g3enc(cb), [g3enc(x) for x in args], g3enc(c)] for cb, args, c, _ in lp.ready],
                  [g3enc(c) for c in lp.handled], lp._timer_cancelled_count] for lp in H["loops"]]
        tms = [[g3enc(t._when), g3enc(t._callback), None if t._args is None else [g3enc(a) for a in t._args],
                t._cancelled, t._scheduled, g3enc(t._loop)] for t in H["timers"]]
        return {"ok": {"log": log, "afs": afs, "loops": loops, "timers": tms,
                       "frames": [_fstate(c) for c in H["frames"]],
                       "cur": [[g3enc(a), g3enc(b)] for a, b in tasks._current_tasks.items()]}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for c in H.get("frames", []):
                try:
                    c.close()
                except BaseException:  # noqa: B902
                    pass


_NAN = 0x7ff8000000000000


def _g3_delay(rng):
    return rng.choice([
        0, 1, -1, 2, 10 ** 400, -(10 ** 400), 2 ** 63, True, False, None, {"s": "x"},
        {"flt": _bits(0.0)}, {"flt": _bits(-0.0)}, {"flt": _bits(1.5)}, {"flt": _bits(-2.5)},
        {"flt": _NAN}, {"flt": _bits(float("inf"))}, {"flt": _bits(float("-inf"))},
        {"flt": _bits(1e308)}, {"flt": _bits(5e-324)}, {"flt": 0xfff8000000000001}])


def gen_case_g3(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "StopIteration", "RuntimeError", "U0"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    ops.append(["clock", _bits(rng.choice([0.0, 1.0, 1e9, 0.5, -3.0, 1e308, -0.0]))])
    if rng.random() < 0.9:
        ops.append(["setRunning", 0])
    if rng.random() < 0.08:
        ops.append(["closeLoop", 0])
    cos = []
    for _ in range(rng.randint(1, 2)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    nobj = 0
    targets = []
    for _ in range(rng.randint(0, 2)):
        ops.append(["newAF", rng.randrange(nl)])
        targets.append({"af": nobj})
        nobj += 1
    if rng.random() < 0.4:
        ops.append(["newTask", {"coro": 0}, {"loop": 0}, None, None, False])
        targets.append({"af": nobj})
        nobj += 1
    nfr = 0
    for _ in range(rng.randint(1, 3)):
        if rng.random() < 0.7 or not targets:
            ops.append(["sleep", _g3_delay(rng), val()])
        else:
            ops.append(["caw", rng.choice(targets + [5])])
        nfr += 1
    if rng.random() < 0.3:
        ops.append(["task", {"frame": rng.randrange(nfr)}, {"loop": 0}])
    for _ in range(rng.randint(4, 16)):
        r = rng.random()
        k = rng.randrange(nfr)
        if r < 0.3:
            ops.append(["send", k, None if rng.random() < 0.85 else 1])
        elif r < 0.45:
            ops.append(["throw", k, exc() if rng.random() < 0.9 else 5])
        elif r < 0.55:
            ops.append(["fire", rng.randrange(4)])
        elif r < 0.6:
            ops.append(["tcancel", rng.randrange(4)])
        elif r < 0.75:
            m = rng.choice(["set_result", "cancel", "set_exception", "done"])
            args = [val()] if m == "set_result" else [exc()] if m == "set_exception" else []
            ops.append(["callAf", rng.randrange(nobj + 4), m, args])
        elif r < 0.9:
            ops.append(["runOne", 0])
        elif r < 0.95:
            ops.append(["setRunning", rng.choice([0, None])])
        else:
            ops.append(["clock", _bits(rng.choice([2.0, 100.0, float("inf")]))])
    return {"mod": "asynciofut", "fn": "g3", "ops": ops, "cos": cos}


def main_g3(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g3(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo) in enumerate(zip(cases, leans)):
        py = run_python_g3(c)
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        if "harness_error" in lo or not same_h(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g3 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g4
# tasks.py group 4, coroutines (TaskG4Model.lean): wait and _wait (with _on_completion), copies
# whose module globals use the Python helpers (_py_current_task, _py_future_add_to_awaited_by,
# _py_future_discard_from_awaited_by), on the G3Loop with its fake clock. The set wait builds is
# recorded in its iteration order (case["ords"]) for the model's CW.irank.

_g4_glob = {**vars(tasks), "current_task": tasks._py_current_task, "futures": types.SimpleNamespace(
    isfuture=futures.isfuture,
    future_add_to_awaited_by=futures._py_future_add_to_awaited_by,
    future_discard_from_awaited_by=futures._py_future_discard_from_awaited_by)}


def _set_rec(*a):
    # wait's set(fs): record the new set's iteration order; _wait's set() calls record nothing
    s = set(*a)
    if a:
        H["ords"].append(list(s))
    return s


_g4_glob["set"] = _set_rec
_wait_py = types.FunctionType(tasks._wait.__code__, _g4_glob, "_wait")
_g4_glob["_wait"] = _wait_py
_wait_cp = types.FunctionType(tasks.wait.__code__, _g4_glob, "wait", tasks.wait.__defaults__)
_wait_cp.__kwdefaults__ = dict(tasks.wait.__kwdefaults__)


def _cells(fn):
    return dict(zip(fn.__code__.co_freevars, (c.cell_contents for c in fn.__closure__)))


def g4enc(v, d=6):
    if d == 0:
        return "deep"
    if v is tasks._release_waiter:
        return "releaseWaiter"
    if isinstance(v, types.FunctionType) and v.__name__ == "_on_completion":
        return {"onCompl": g4enc(_cells(v)["waiter"], d - 1)}
    if isinstance(v, tuple) and len(v) == 2:
        return {"tup": [g4enc(x, d - 1) for x in v]}
    if isinstance(v, set):
        return {"set": [g4enc(x, d - 1) for x in v]}
    if isinstance(v, BaseException):
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [g4enc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    return g3enc(v, d)


def g4run(op):
    if op[0] == "wait":
        c = _wait_cp(g3arg(op[1]), timeout=g3arg(op[2]), return_when=g3arg(op[3]))
        H["frames"].append(c)
        return c
    return g3run(op)


def run_python_g4(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[], frames=[], timers=[], clock=0.0)
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = g4run(op)
                    log.append({"ok": g4enc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": g4enc(e)})
        case["ords"] = [[g4enc(x) for x in o] for o in H["ords"]]
        afs, g4 = [], []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, g4enc(f._result), g4enc(f._exception), g4enc(f._cancel_message),
                   g4enc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[g4enc(fn), g4enc(c)] for fn, c in cbs],
                   g4enc(f._loop), g4enc(f._asyncio_future_blocking)]
            if isinstance(f, T):
                row += [g4enc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), g4enc(getattr(f, "_fut_waiter", None)),
                        g4enc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
            g4.append([g4enc(f._Future__asyncio_awaited_by),
                       None if cbs is None else [[g4enc(fn), g4enc(c)] for fn, c in cbs]])
        loops = [[lp.closed, [[g4enc(cb), [g4enc(x) for x in args], g4enc(c)] for cb, args, c, _ in lp.ready],
                  [g4enc(c) for c in lp.handled], lp._timer_cancelled_count] for lp in H["loops"]]
        ready4 = [[[g4enc(cb), [g4enc(x) for x in args]] for cb, args, c, _ in lp.ready] for lp in H["loops"]]
        tms = [[g4enc(t._when), g4enc(t._callback), None if t._args is None else [g4enc(a) for a in t._args],
                t._cancelled, t._scheduled, g4enc(t._loop)] for t in H["timers"]]
        return {"ok": {"log": log, "afs": afs, "loops": loops, "timers": tms,
                       "frames": [_fstate(c) for c in H["frames"]],
                       "cur": [[g4enc(a), g4enc(b)] for a, b in tasks._current_tasks.items()],
                       "g4": g4, "ready4": ready4}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for c in H.get("frames", []):
                try:
                    c.close()
                except BaseException:  # noqa: B902
                    pass


def gen_case_g4(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "StopIteration", "RuntimeError", "U0"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    ops.append(["clock", _bits(rng.choice([0.0, 1.0, 0.5, -3.0]))])
    if rng.random() < 0.92:
        ops.append(["setRunning", 0])
    if rng.random() < 0.04:
        ops.append(["closeLoop", 0])
    cos = []
    for _ in range(rng.randint(1, 2)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    nobj = 0
    futs = []
    for _ in range(rng.randint(1, 4)):
        ops.append(["newAF", 0 if rng.random() < 0.85 else rng.randrange(nl)])
        futs.append({"af": nobj})
        nobj += 1
    if rng.random() < 0.3:
        ops.append(["newTask", {"coro": 0}, {"loop": 0}, None, None, False])
        futs.append({"af": nobj})
        nobj += 1
    for f in futs:
        r = rng.random()
        if r < 0.15:
            ops.append(["callAf", f["af"], "set_result", [val()]])
        elif r < 0.25:
            ops.append(["callAf", f["af"], "cancel", []])
        elif r < 0.32:
            ops.append(["callAf", f["af"], "set_exception", [exc()]])
    nlist = [0]

    def member():
        r = rng.random()
        if r < 0.8:
            return rng.choice(futs)
        if r < 0.86:
            return rng.choice([5, None, {"s": "q"}])
        if r < 0.93:
            return {"coro": 0}
        return {"lst": 0} if nlist[0] else rng.choice(futs)

    nfr = 0
    for _ in range(rng.randint(1, 2)):
        r = rng.random()
        if r < 0.75:
            ops.append(["newList", [member() for _ in range(rng.choice([0, 1, 2, 2, 3, 3, 4]))]])
            fs = {"lst": nlist[0]}
            nlist[0] += 1
        elif r < 0.85:
            fs = {"setOf": rng.sample(futs, rng.randint(1, len(futs)))}
        else:
            fs = rng.choice([futs[0], {"coro": 0}, None, 5, {"s": ""}, {"s": "ab"}])
        t = rng.choice([None, None, None, 0, 1, 2, {"flt": _bits(2.5)}, -1, {"s": "x"},
                        {"flt": _bits(float("inf"))}, True])
        rw = rng.choice([{"s": "ALL_COMPLETED"}, {"s": "FIRST_COMPLETED"}, {"s": "FIRST_EXCEPTION"},
                         {"s": "ALL_COMPLETED"}, {"s": "FIRST_COMPLETED"}, {"s": "FIRST_EXCEPTION"},
                         {"s": "bogus"}, None, 3])
        ops.append(["wait", fs, t, rw])
        nfr += 1
    if rng.random() < 0.6:
        ops.append(["task", {"frame": rng.randrange(nfr)}, {"loop": 0}])
    for _ in range(rng.randint(4, 18)):
        r = rng.random()
        k = rng.randrange(nfr)
        if r < 0.2:
            ops.append(["send", k, None if rng.random() < 0.9 else 1])
        elif r < 0.3:
            ops.append(["throw", k, exc() if rng.random() < 0.92 else 5])
        elif r < 0.4:
            ops.append(["fire", rng.randrange(3)])
        elif r < 0.43:
            ops.append(["tcancel", rng.randrange(3)])
        elif r < 0.65:
            m = rng.choice(["set_result", "cancel", "set_exception", "done", "set_result"])
            args = [val()] if m == "set_result" else [exc()] if m == "set_exception" else []
            ops.append(["callAf", rng.randrange(nobj + 3), m, args])
        elif r < 0.95:
            ops.append(["runOne", 0])
        elif r < 0.97:
            ops.append(["setRunning", rng.choice([0, None])])
        else:
            ops.append(["clock", _bits(rng.choice([2.0, 100.0]))])
    return {"mod": "asynciofut", "fn": "g4", "ops": ops, "cos": cos}


def main_g4(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g4(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    # Python first: each run records the iteration order of the set wait builds (case["ords"])
    pys = [run_python_g4(c) for c in cases]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        if "harness_error" in lo or not same_h(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g4 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g5
# tasks.py group 5 (TaskG5Model.lean): shield and gather (with their closures), copies whose module
# globals use the Python helpers (_py_current_task, _py_future_add_to_awaited_by,
# _py_future_discard_from_awaited_by) and _GatheringFuture compiled over _PyFuture (G), on the
# G3Loop. Lists are encoded by their contents; closures by their cells.

_g5_glob = {**vars(tasks), "current_task": tasks._py_current_task, "_GatheringFuture": G,
            "futures": types.SimpleNamespace(
                _get_loop=futures._get_loop,
                future_add_to_awaited_by=futures._py_future_add_to_awaited_by,
                future_discard_from_awaited_by=futures._py_future_discard_from_awaited_by)}
_g5_glob["_discard_awaited_by"] = types.FunctionType(tasks._discard_awaited_by.__code__, _g5_glob,
                                                     "_discard_awaited_by")
_shield_cp = types.FunctionType(tasks.shield.__code__, _g5_glob, "shield")
_gather_cp = types.FunctionType(tasks.gather.__code__, _g5_glob, "gather")
_gather_cp.__kwdefaults__ = dict(tasks.gather.__kwdefaults__)
_G5_CLOS = ("_inner_done_callback", "_outer_done_callback", "_clear_awaited_by_callback", "_done_callback")


def g5enc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, list):
        return {"list": [g5enc(x, d - 1) for x in v]}
    if isinstance(v, types.FunctionType) and v.__name__ in _G5_CLOS:
        nm = v.__name__
        c = _cells(v)
        if nm == "_inner_done_callback":
            return {"shInner": g5enc(c["outer"], d - 1)}
        if nm == "_outer_done_callback":
            return {"shOuter": g5enc(c["inner"], d - 1)}
        if nm == "_clear_awaited_by_callback":
            return {"shClear": g5enc(c["cur_task"], d - 1)}
        return {"gDone": [g5enc(c["outer"], d - 1), g5enc(c["children"], d - 1)]}
    if isinstance(v, BaseException):
        c = v.__cause__
        return {"exc": {"cls": HKEY[type(v)], "args": [g5enc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)]}}
    if isinstance(v, set):
        return {"set": [g5enc(x, d - 1) for x in v]}
    return g4enc(v, d)


def g5run(op):
    if op[0] == "shield":
        return _shield_cp(g3arg(op[1]))
    if op[0] == "gather":
        return _gather_cp(*[g3arg(x) for x in op[1]], return_exceptions=g3arg(op[2]))
    return g4run(op)


def run_python_g5(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[], frames=[], timers=[], clock=0.0)
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = g5run(op)
                    log.append({"ok": g5enc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": g5enc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, g5enc(f._result), g5enc(f._exception), g5enc(f._cancel_message),
                   g5enc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[g5enc(fn), g5enc(c)] for fn, c in cbs],
                   g5enc(f._loop), g5enc(f._asyncio_future_blocking), g5enc(f._Future__asyncio_awaited_by)]
            if isinstance(f, T):
                row += [g5enc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), g5enc(getattr(f, "_fut_waiter", None)),
                        g5enc(getattr(f, "_coro", None)), f._log_destroy_pending]
            if isinstance(f, G):
                row += [g5enc(f.__dict__.get("_children")), f.__dict__.get("_cancel_requested", False)]
            afs.append(row)
        loops = [[lp.closed, [[g5enc(cb), [g5enc(x) for x in args], g5enc(c)] for cb, args, c, _ in lp.ready],
                  [g5enc(c) for c in lp.handled]] for lp in H["loops"]]
        return {"ok": {"log": log, "afs": afs, "loops": loops,
                       "cur": [[g5enc(a), g5enc(b)] for a, b in tasks._current_tasks.items()],
                       "closed": [g5enc(x) for x in H["closed"]]}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False


def gen_case_g5(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "RuntimeError", "U0"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    if rng.random() < 0.85:
        ops.append(["setRunning", 0])
    if rng.random() < 0.04:
        ops.append(["closeLoop", 0])
    cos = []
    for _ in range(rng.randint(1, 3)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    nobj = 0
    futs = []
    for _ in range(rng.randint(1, 4)):
        ops.append(["newAF", 0 if rng.random() < 0.85 else rng.randrange(nl)])
        futs.append({"af": nobj})
        nobj += 1
    if rng.random() < 0.3:
        ops.append(["newTask", {"coro": 0}, {"loop": 0}, None, None, False])
        futs.append({"af": nobj})
        nobj += 1
    if rng.random() < 0.3:
        ops.append(["curPut", {"loop": 0}, rng.choice(futs)])
    for f in futs:
        r = rng.random()
        if r < 0.15:
            ops.append(["callAf", f["af"], "set_result", [val()]])
        elif r < 0.25:
            ops.append(["callAf", f["af"], "cancel", [rng.choice([None, {"s": "why"}])]])
        elif r < 0.32:
            ops.append(["callAf", f["af"], "set_exception", [exc()]])
    ncos = len(cos)

    def arg():
        r = rng.random()
        if r < 0.7:
            return rng.choice(futs)
        if r < 0.9:
            return {"coro": rng.randrange(ncos)}
        return rng.choice([5, None, {"s": "q"}])

    def gat(lo, hi):
        return ["gather", [arg() for _ in range(rng.randint(lo, hi))],
                rng.choice([False, False, True, 0, 1, None])]

    for _ in range(rng.randint(1, 3)):
        ops.append(["shield", arg()] if rng.random() < 0.45 else gat(0, 4))
    for _ in range(rng.randint(4, 18)):
        r = rng.random()
        if r < 0.35:
            m = rng.choice(["set_result", "cancel", "set_exception", "done", "set_result", "cancel"])
            if m == "set_result":
                args = [val()]
            elif m == "set_exception":
                args = [exc()]
            elif m == "cancel" and rng.random() < 0.5:
                args = [rng.choice([None, {"s": "why"}])]
            else:
                args = []
            ops.append(["callAf", rng.randrange(nobj + 6), m, args])
        elif r < 0.9:
            ops.append(["runOne", rng.randrange(nl)])
        elif r < 0.95:
            ops.append(["setRunning", rng.choice([0, None])])
        else:
            ops.append(["shield", arg()] if rng.random() < 0.5 else gat(0, 3))
    return {"mod": "asynciofut", "fn": "g5", "ops": ops, "cos": cos}


def same_g5(py, lean):
    """same_h, where each `~` inside a model message stands for text the model does not render
    (reprlib of a `list` result, the install path in a callback's source location): the texts
    around them must match."""
    if isinstance(py, dict) and isinstance(lean, dict):
        if set(py) != set(lean):
            return False
        if set(py) == {"s"} and isinstance(py["s"], str) and isinstance(lean["s"], str) \
                and "~" in lean["s"][1:]:
            pat = ".*".join(re.escape(x) for x in lean["s"].split("~"))
            return re.fullmatch(pat, py["s"], re.S) is not None
        return all(same_g5(py[k], lean[k]) for k in py) if set(py) != {"s"} else same_h(py, lean)
    if isinstance(py, list) and isinstance(lean, list):
        return len(py) == len(lean) and all(same_g5(a, b) for a, b in zip(py, lean))
    return py == lean


def main_g5(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g5(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    pys = [run_python_g5(c) for c in cases]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        if "harness_error" in lo or not same_g5(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g5 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g6
# tasks.py group 6 (TaskG6Model.lean): wait_for with timeouts.Timeout. A copy of timeouts.py whose
# `tasks.current_task` is _py_current_task (its Timeout objects recorded in H["tmos"]), and a copy of
# wait_for over it, with the Python _cancel_and_wait copy (_caw), on the G3Loop with its fake clock.

import asyncio.timeouts as _tmo_mod  # noqa: E402

_g6_tns = {"__name__": "asyncio._g6_timeouts", "__package__": "asyncio"}
with open(_tmo_mod.__file__) as _f:
    exec(compile(_f.read(), _tmo_mod.__file__, "exec"), _g6_tns)
_g6_tns["tasks"] = types.SimpleNamespace(current_task=tasks._py_current_task)
_G6TO = _g6_tns["Timeout"]
_g6_to_init = _G6TO.__init__


def _g6_init(self, when):
    H["tmos"].append(self)
    _g6_to_init(self, when)


_G6TO.__init__ = _g6_init
_g6_glob = {**vars(tasks), "timeouts": types.SimpleNamespace(timeout=_g6_tns["timeout"]),
            "_cancel_and_wait": _caw}
_wf_cp = types.FunctionType(tasks.wait_for.__code__, _g6_glob, "wait_for")
HCLS.update({"TimeoutError": TimeoutError})
HKEY.update({TimeoutError: "TimeoutError"})


def g6enc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, _G6TO):
        return {"tmo": hidx(H["tmos"], v)}
    if isinstance(v, types.MethodType) and isinstance(v.__self__, _G6TO):
        return {"bound": [{"tmo": hidx(H["tmos"], v.__self__)}, v.__name__]}
    if isinstance(v, BaseException):
        c = v.__cause__
        x = v.__context__
        return {"exc": {"cls": HKEY[type(v)], "args": [g5enc(a, d - 1) for a in v.args],
                        "tag": getattr(v, "tag", None),
                        "cause": None if c is None else HKEY[type(c)],
                        "ctx": None if x is None or type(v) is not TimeoutError else HKEY[type(x)]}}
    return g5enc(v, d)


def g6run(op):
    if op[0] == "waitFor":
        c = _wf_cp(g3arg(op[1]), g3arg(op[2]))
        H["frames"].append(c)
        return c
    return g5run(op)


def run_python_g6(case):
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[HCB(k) for k in range(4)], cos=copy.deepcopy(case["cos"]),
             coros=[Co(k) for k in range(len(case["cos"]))], gens=[g() for _ in range(2)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[], frames=[], timers=[], clock=0.0,
             tmos=[])
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = g6run(op)
                    log.append({"ok": g6enc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": g6enc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, g6enc(f._result), g6enc(f._exception), g6enc(f._cancel_message),
                   g6enc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[g6enc(fn), g6enc(c)] for fn, c in cbs],
                   g6enc(f._loop), g6enc(f._asyncio_future_blocking), g6enc(f._Future__asyncio_awaited_by)]
            if isinstance(f, T):
                row += [g6enc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), g6enc(getattr(f, "_fut_waiter", None)),
                        g6enc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
        loops = [[lp.closed, [[g6enc(cb), [g6enc(x) for x in args], g6enc(c)] for cb, args, c, _ in lp.ready],
                  [g6enc(c) for c in lp.handled], lp._timer_cancelled_count] for lp in H["loops"]]
        tms = [[g6enc(t._when), g6enc(t._callback), None if t._args is None else [g6enc(a) for a in t._args],
                t._cancelled, t._scheduled, g6enc(t._loop)] for t in H["timers"]]
        tos = [[t._state.value, g6enc(t._timeout_handler), g6enc(t._task), g6enc(t._when),
                g6enc(t._cancelling) if "_cancelling" in t.__dict__ else "missing"] for t in H["tmos"]]
        return {"ok": {"log": log, "afs": afs, "loops": loops, "timers": tms, "tmos": tos,
                       "frames": [_fstate(c) for c in H["frames"]],
                       "cur": [[g6enc(a), g6enc(b)] for a, b in tasks._current_tasks.items()]}}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for c in H.get("frames", []):
                try:
                    c.close()
                except BaseException:  # noqa: B902
                    pass


def _g6_timeout(rng):
    return rng.choice([
        None, None, None, 0, 1, -1, 2, True, False, 10 ** 400, {"s": "x"},
        {"flt": _bits(0.0)}, {"flt": _bits(-0.0)}, {"flt": _bits(1.5)}, {"flt": _bits(-2.5)},
        {"flt": _NAN}, {"flt": _bits(float("inf"))}, {"flt": _bits(5e-324)}, {"flt": _bits(3.0)}])


def gen_case_g6(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "RuntimeError", "U0", "CancelledError"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    ops.append(["clock", _bits(rng.choice([0.0, 1.0, 0.5, -3.0, 1e308]))])
    if rng.random() < 0.92:
        ops.append(["setRunning", 0])
    if rng.random() < 0.03:
        ops.append(["closeLoop", 0])
    cos = []
    for _ in range(rng.randint(1, 2)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    nobj = 0
    futs = []
    for _ in range(rng.randint(1, 3)):
        ops.append(["newAF", 0 if rng.random() < 0.9 else rng.randrange(nl)])
        futs.append({"af": nobj})
        nobj += 1
    for f in futs:
        r = rng.random()
        if r < 0.12:
            ops.append(["callAf", f["af"], "set_result", [val()]])
        elif r < 0.2:
            ops.append(["callAf", f["af"], "cancel", []])
        elif r < 0.26:
            ops.append(["callAf", f["af"], "set_exception", [exc()]])
    nfr = 0
    if rng.random() < 0.35:
        ops.append(["sleep", rng.choice([0, 1, {"flt": _bits(0.5)}]), val()])
        nfr += 1
    tasks_made = []
    for _ in range(rng.randint(1, 2)):
        r = rng.random()
        if r < 0.65:
            f = rng.choice(futs)
        elif r < 0.8 and nfr and ["closeLoop", 0] not in ops:
            # (ensure_future closes a coroutine when create_task fails: close() is not modelled)
            f = {"frame": rng.randrange(nfr)}
        elif r < 0.9:
            f = rng.choice([5, None, {"s": "q"}])
        else:
            f = {"coro": 0}
        t = _g6_timeout(rng)
        if f == {"coro": 0}:
            t = rng.choice([0, -1, {"flt": _bits(-0.0)}])
        ops.append(["waitFor", f, t])
        nfr += 1
        if rng.random() < 0.85:
            ops.append(["task", {"frame": nfr - 1}, {"loop": 0}])
            tasks_made.append(nobj)
            nobj += 1
    for _ in range(rng.randint(4, 20)):
        r = rng.random()
        if r < 0.12:
            ops.append(["send", rng.randrange(nfr), None if rng.random() < 0.9 else 1])
        elif r < 0.18:
            ops.append(["throw", rng.randrange(nfr), exc() if rng.random() < 0.92 else 5])
        elif r < 0.3:
            ops.append(["fire", rng.randrange(3)])
        elif r < 0.33:
            ops.append(["tcancel", rng.randrange(3)])
        elif r < 0.5:
            m = rng.choice(["set_result", "cancel", "set_exception", "set_result", "cancel"])
            args = [val()] if m == "set_result" else [exc()] if m == "set_exception" else []
            ops.append(["callAf", rng.randrange(nobj + 2), m, args])
        elif r < 0.55 and tasks_made:
            ops.append(["callAf", rng.choice(tasks_made), rng.choice(["cancel", "uncancel"]), []])
        elif r < 0.93:
            ops.append(["runOne", 0])
        elif r < 0.96:
            ops.append(["setRunning", rng.choice([0, None])])
        else:
            ops.append(["clock", _bits(rng.choice([2.0, 100.0, 1.0]))])
    return {"mod": "asynciofut", "fn": "g6", "ops": ops, "cos": cos}


def main_g6(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g6(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    pys = [run_python_g6(c) for c in cases]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        if "harness_error" in lo or not same_g5(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g6 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g7
# tasks.py group 7 (TaskG7Model.lean): run_coroutine_threadsafe (its concurrent.futures.Future
# recorded in H["cfs"]) and create_eager_task_factory, copies over tasks' globals, on the G3Loop.


def _g7_cf():
    c = cfb.Future()
    H["cfs"].append(c)
    return c


_g7_glob = {**vars(tasks), "concurrent": types.SimpleNamespace(futures=types.SimpleNamespace(Future=_g7_cf))}
_rcts_cp = types.FunctionType(tasks.run_coroutine_threadsafe.__code__, _g7_glob, "run_coroutine_threadsafe")
_eager_cp = types.FunctionType(tasks.create_eager_task_factory.__code__, _g7_glob, "create_eager_task_factory")


class CtorCB(HCB):
    """CB(k) as a task constructor: called with keywords, it raises when k is a raiser, else
    returns [*args, *kw, *kw.values()]."""
    def __call__(self, *a, **kw):
        c = H["raisers"].get(self.k)
        if c is not None:
            raise c()
        return [*a, *kw, *kw.values()]


CtorCB.__name__ = CtorCB.__qualname__ = "CB"


def g7enc(v, d=6):
    if d == 0:
        return "deep"
    if isinstance(v, types.FunctionType) and v.__name__ == "callback" and v.__code__.co_freevars:
        c = _cells(v)
        return {"rctsCb": [g7enc(c["coro"], d - 1), g7enc(c["future"], d - 1)]}
    if isinstance(v, types.FunctionType) and v.__name__ == "factory":
        return {"eagerFac": g7enc(_cells(v)["custom_task_constructor"], d - 1)}
    if isinstance(v, list):
        return {"list": [g7enc(x, d - 1) for x in v]}
    if isinstance(v, ACI):
        return {"aci": hidx(H["acis"], v)}
    if isinstance(v, types.MethodType) and isinstance(v.__self__, ACI):
        return {"bound": [{"aci": hidx(H["acis"], v.__self__)}, v.__name__]}
    return g6enc(v, d)


def g7run(op):
    k = op[0]
    if k == "rcts":
        return _rcts_cp(g3arg(op[1]), g3arg(op[2]))
    if k == "eagerNew":
        f = _eager_cp(g3arg(op[1]))
        H["facs"].append(f)
        return f
    if k == "eagerCall":
        if op[1] >= len(H["facs"]):
            return None
        return H["facs"][op[1]](*[g3arg(x) for x in op[2]], **{n: g3arg(x) for n, x in op[3]})
    if k == "newCF":
        return _g7_cf()
    if k == "asc":
        return _asc_cp(g3arg(op[1]), timeout=g3arg(op[2]))
    if k in ("acNext", "acAnext"):
        if op[1] >= len(H["acis"]):
            return None
        a = H["acis"][op[1]]
        c = a.__next__() if k == "acNext" else a.__anext__()
        H["frames"].append(c)
        return c
    if k == "cfCall":
        if op[1] >= len(H["cfs"]):
            return None
        return getattr(H["cfs"][op[1]], op[2])(*[g3arg(x) for x in op[3]])
    if k in ("send", "throw") and op[1] >= len(H["frames"]):
        return None
    if k == "task" and isinstance(op[1], dict) and "frame" in op[1] and op[1]["frame"] >= len(H["frames"]):
        return None
    return g6run(op)


def _g7_reset():
    H.clear()
    H.update(afs=[], cfs=[], loops=[], calls=[], raisers={}, muts={}, logged=0,
             cbs=[CtorCB(k) for k in range(4)],
             keys=[], eqlog=[], ords=[], fsets=[], lay=0, pord=[], probing=False,
             lists=[], aws=[Aw(k) for k in range(2)], closed=[], frames=[], timers=[], clock=0.0,
             tmos=[], facs=[], acis=[])
    H["Ks"] = []
    events._set_running_loop(None)
    tasks._current_tasks.clear()
    tasks._scheduled_tasks.clear()
    tasks._eager_tasks.clear()
    tasks._task_name_counter = itertools.count(1).__next__


def run_python_g7(case):
    _g7_reset()
    H.update(cos=copy.deepcopy(case["cos"]), coros=[Co(k) for k in range(len(case["cos"]))],
             gens=[g() for _ in range(2)])
    log = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for op in case["ops"]:
                try:
                    r = g7run(op)
                    log.append({"ok": g7enc(r)})
                except RecursionError:
                    log.append({"err": "recursion"})
                except BaseException as e:  # noqa: B902
                    log.append({"err": g7enc(e)})
        afs = []
        for f in H["afs"]:
            cbs = f.__dict__.get("_callbacks")
            row = [f._state, g7enc(f._result), g7enc(f._exception), g7enc(f._cancel_message),
                   g7enc(f._cancelled_exc), f._Future__log_traceback,
                   None if cbs is None else [[g7enc(fn), g7enc(c)] for fn, c in cbs],
                   g7enc(f._loop), g7enc(f._asyncio_future_blocking), g7enc(f._Future__asyncio_awaited_by)]
            if isinstance(f, T):
                row += [g7enc(getattr(f, "_name", None)), getattr(f, "_num_cancels_requested", 0),
                        getattr(f, "_must_cancel", False), g7enc(getattr(f, "_fut_waiter", None)),
                        g7enc(getattr(f, "_coro", None)), f._log_destroy_pending]
            afs.append(row)
        cfs = [[c._state, g7enc(c._result), g7enc(c._exception), [g7enc(fn) for fn in c._done_callbacks]]
               for c in H["cfs"]]
        loops = [[lp.closed, [[g7enc(cb), [g7enc(x) for x in args], g7enc(c)] for cb, args, c, _ in lp.ready],
                  [g7enc(c) for c in lp.handled], lp._timer_cancelled_count] for lp in H["loops"]]
        tms = [[g7enc(t._when), g7enc(t._callback), None if t._args is None else [g7enc(a) for a in t._args],
                t._cancelled, t._scheduled, g7enc(t._loop)] for t in H["timers"]]
        out = {"log": log, "afs": afs, "cfs": cfs, "loops": loops, "timers": tms,
               "frames": [_fstate(c) for c in H["frames"]],
               "cur": [[g7enc(a), g7enc(b)] for a, b in tasks._current_tasks.items()],
               "closed": [g7enc(x) for x in H["closed"]], "logged": H["logged"]}
        if H["acis"]:
            out["acis"] = [g7aci(a) for a in H["acis"]]
        case["ords"] = [[g7enc(x) for x in o] for o in H["ords"]]
        return {"ok": out}
    finally:
        events._set_running_loop(None)
        tasks._current_tasks.clear()
        tasks._scheduled_tasks.clear()
        tasks._eager_tasks.clear()
        for f in H.get("afs", []):
            if isinstance(f, PT):
                f._log_destroy_pending = False
            f._Future__log_traceback = False
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            for c in H.get("frames", []):
                try:
                    c.close()
                except BaseException:  # noqa: B902
                    pass


# as_completed and _AsCompletedIterator: copies over tasks' globals with the Python helpers
# (_py_current_task, _py_future_add_to_awaited_by, _py_future_discard_from_awaited_by). The set
# set(aws) records its iteration order (case["ords"]); the order of the set comprehension `todo` is
# that of a set built by adding the same ensure_future results in the same order (a set's iteration
# order is a function of its insertion history and the hashes).

def _g7_set(*a):
    s = set(*a)
    if a:
        H["ords"].append(list(s))
        H["setlen"] = len(s)
    return s


def _g7_ensure(aw, *, loop=None):
    f = tasks.ensure_future(aw, loop=loop)
    H["ef"].append(f)
    return f


_g7ac_glob = {**vars(tasks), "current_task": tasks._py_current_task, "set": _g7_set,
              "ensure_future": _g7_ensure, "futures": types.SimpleNamespace(
                  future_add_to_awaited_by=futures._py_future_add_to_awaited_by,
                  future_discard_from_awaited_by=futures._py_future_discard_from_awaited_by)}
_aci_ns = {}
for _k, _v in tasks._AsCompletedIterator.__dict__.items():
    if _k in ("__dict__", "__weakref__"):
        continue
    if isinstance(_v, types.FunctionType):
        _f = types.FunctionType(_v.__code__, _g7ac_glob, _v.__name__, _v.__defaults__, _v.__closure__)
        _f.__qualname__ = _v.__qualname__
        _v = _f
    _aci_ns[_k] = _v
ACI = type("_AsCompletedIterator", (), _aci_ns)
_aci_init0 = ACI.__init__


def _aci_init(self, aws, timeout):
    H["acis"].append(self)
    H["ef"] = []
    H["setlen"] = None
    try:
        _aci_init0(self, aws, timeout)
    finally:
        if H["setlen"] is not None and len(H["ef"]) == H["setlen"]:
            tmp = set()
            for f in H["ef"]:
                tmp.add(f)
            H["ords"].append(list(tmp))


ACI.__init__ = _aci_init
_g7ac_glob["_AsCompletedIterator"] = ACI
_asc_cp = types.FunctionType(tasks.as_completed.__code__, _g7ac_glob, "as_completed")
_asc_cp.__kwdefaults__ = dict(tasks.as_completed.__kwdefaults__)
HCLS.update({"StopAsyncIteration": StopAsyncIteration})
HKEY.update({StopAsyncIteration: "StopAsyncIteration"})


def g7aci(a):
    q = a._done
    return [[g7enc(x) for x in q._queue], [g7enc(x) for x in q._getters], q._unfinished_tasks,
            q._finished.is_set(), g7enc(q._loop), g7enc(a._timeout_handle), g7enc(getattr(a, "_cur_task", None)),
            [g7enc(x) for x in a._todo] if "_todo" in a.__dict__ else "missing",
            a.__dict__.get("_todo_left", "missing")]


def gen_case_g7(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "RuntimeError", "U0"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    if rng.random() < 0.85:
        ops.append(["setRunning", 0])
    if rng.random() < 0.08:
        ops.append(["closeLoop", rng.randrange(nl)])
    cos = []
    for _ in range(rng.randint(1, 3)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    ncos = len(cos)
    nobj = 0
    for _ in range(rng.randint(0, 2)):
        ops.append(["newAF", rng.randrange(nl)])
        nobj += 1
    for _ in range(rng.randint(0, 2)):
        ops.append(["raiser", rng.randrange(4), rng.choice(["U0", "RuntimeError", "CancelledError"])])
    ncf = 0
    if rng.random() < 0.2:
        ops.append(["newCF"])
        ncf += 1
    nfac = 0
    names = ["loop", "coro", "eager_start", "name", "context", "x"]
    for _ in range(rng.randint(1, 8)):
        r = rng.random()
        if r < 0.3:
            c = {"coro": rng.randrange(ncos)} if rng.random() < 0.8 else rng.choice(
                [5, None, {"af": 0} if nobj else 6, {"s": "c"}])
            lp = rng.choice([{"loop": 0}, {"loop": nl - 1}, {"loop": 0}, None, 5])
            ops.append(["rcts", c, lp])
            ncf += 1
        elif r < 0.4:
            ops.append(["eagerNew", {"cb": rng.randrange(4)}])
            nfac += 1
        elif r < 0.55 and nfac:
            npos = rng.choice([0, 1, 2, 2, 2, 3])
            pos = [rng.choice([{"loop": 0}, {"coro": 0}, 7, None]) for _ in range(npos)]
            kws = [[n, rng.choice([{"loop": 0}, True, False, None, {"s": "nm"}, 3])]
                   for n in rng.sample(names, rng.choice([0, 0, 1, 1, 2, 3]))]
            ops.append(["eagerCall", rng.randrange(nfac + 1), pos, kws])
        elif r < 0.65 and ncf:
            m = rng.choice(["cancel", "set_result", "set_exception", "set_running_or_notify_cancel", "done"])
            args = [val()] if m == "set_result" else [exc()] if m == "set_exception" else []
            ops.append(["cfCall", rng.randrange(ncf + 1), m, args])
        elif r < 0.95:
            ops.append(["runOne", rng.randrange(nl)])
        else:
            ops.append(["setRunning", rng.choice([0, None])])
    for _ in range(rng.randint(0, 6)):
        ops.append(["runOne", rng.randrange(nl)])
    return {"mod": "asynciofut", "fn": "g7", "ops": ops, "cos": cos}


def gen_case_g7ac(rng):
    ops = []
    tag = [100]

    def exc():
        tag[0] += 1
        c = rng.choice(["CancelledError", "ValueError", "RuntimeError", "U0"])
        return {"newExc": [c, rng.choice([None, "m", 3]), tag[0]]}

    def val():
        return rng.choice([None, 7, {"s": "r"}, -4])

    nl = rng.randint(1, 2)
    ops += [["newLoop"] for _ in range(nl)]
    ops.append(["clock", _bits(rng.choice([0.0, 1.0, 0.5]))])
    if rng.random() < 0.9:
        ops.append(["setRunning", 0])
    if rng.random() < 0.04:
        ops.append(["closeLoop", 0])
    cos = []
    for _ in range(rng.randint(1, 3)):
        sc = []
        for _ in range(rng.randint(0, 3)):
            sc.append(rng.choice([["y", None], ["r", rng.choice([None, 3])],
                                  ["x", rng.choice(["U0", "RuntimeError"])], ["rt"]]))
        cos.append(sc)
    ncos = len(cos)
    nobj = 0
    futs = []
    for _ in range(rng.randint(0, 4)):
        ops.append(["newAF", 0 if rng.random() < 0.9 else rng.randrange(nl)])
        futs.append({"af": nobj})
        nobj += 1
    if rng.random() < 0.25:
        ops.append(["newTask", {"coro": 0}, {"loop": 0}, None, None, False])
        futs.append({"af": nobj})
        nobj += 1
    for f in futs:
        r = rng.random()
        if r < 0.15:
            ops.append(["callAf", f["af"], "set_result", [val()]])
        elif r < 0.22:
            ops.append(["callAf", f["af"], "cancel", []])
        elif r < 0.28:
            ops.append(["callAf", f["af"], "set_exception", [exc()]])

    def elem():
        r = rng.random()
        if r < 0.7 and futs:
            return rng.choice(futs)
        if r < 0.85:
            return {"coro": rng.randrange(ncos)}
        if r < 0.92:
            return {"coro": rng.randrange(ncos)}
        return rng.choice([5, {"s": "q"}])

    nlists = 0
    nacis = 0
    nfr = 0
    for _ in range(rng.randint(1, 2)):
        r = rng.random()
        if r < 0.8:
            ops.append(["newList", [elem() for _ in range(rng.randint(0, 4))]])
            fs = {"lst": nlists}
            nlists += 1
        elif r < 0.9:
            fs = {"setOf": [x for x in [elem() for _ in range(rng.randint(0, 3))] if isinstance(x, dict) and "af" in x]}
        else:
            fs = rng.choice(futs + [{"coro": 0}, 5, None])
        t = rng.choice([None, None, None, 1, {"flt": _bits(0.5)}, 0, -1, {"flt": _bits(2.0)}])
        ops.append(["asc", fs, t])
        if not (isinstance(fs, dict) and ("af" in fs or "coro" in fs)):
            nacis += 1
    tasks_made = []
    for _ in range(rng.randint(4, 20)):
        r = rng.random()
        if r < 0.14:
            k = rng.randrange(nacis + 1)
            ops.append([rng.choice(["acNext", "acAnext"]), k])
            if k >= nacis:
                continue
            nfr += 1
            if rng.random() < 0.4:
                ops.append(["task", {"frame": nfr - 1}, {"loop": 0}])
                tasks_made.append(nobj)
                nobj += 1
        elif r < 0.26 and nfr:
            ops.append(["send", rng.randrange(nfr), None if rng.random() < 0.9 else 1])
        elif r < 0.31 and nfr:
            ops.append(["throw", rng.randrange(nfr), exc() if rng.random() < 0.92 else 5])
        elif r < 0.38:
            ops.append(["fire", rng.randrange(3)])
        elif r < 0.55:
            m = rng.choice(["set_result", "cancel", "set_exception", "set_result"])
            args = [val()] if m == "set_result" else [exc()] if m == "set_exception" else []
            ops.append(["callAf", rng.randrange(nobj + 3), m, args])
        elif r < 0.93:
            ops.append(["runOne", 0])
        elif r < 0.96:
            ops.append(["setRunning", rng.choice([0, None, nl - 1])])
        else:
            ops.append(["clock", _bits(rng.choice([2.0, 100.0]))])
    return {"mod": "asynciofut", "fn": "g7", "ops": ops, "cos": cos}


def main_g7(args):
    warnings.filterwarnings("ignore", category=RuntimeWarning)
    rng = random.Random(args.seed)
    cases = [gen_case_g7(rng) if rng.random() < 0.3 else gen_case_g7ac(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    pys = [run_python_g7(c) for c in cases]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        py, lo = norm_t(py), norm_t(lo)
        if "harness_error" in lo or not same_g5(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g7 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


# ---------------------------------------------------------------- suite g8
# Task.__repr__, get_stack and print_stack (TaskG8Model.lean) on T8, a _PyTask subclass named Task
# with no override, built with __new__ and its attributes set directly. Coroutine stand-ins are
# scripted objects (C8, a collections.abc.Coroutine, and the plain O8) whose every __getattr__
# answers from a table and is logged; real generator frames, their code objects and globals, and
# tracebacks built with types.TracebackType are handed to the model as unlogged table objects.
# linecache.checkcache/getline are replaced by logged table functions (the world's file system,
# a scope limit of the model); sys.stdout/sys.stderr are FileW objects or None.

import linecache  # noqa: E402

G8 = {}
G8CLS = {"RuntimeError": RuntimeError, "ValueError": ValueError, "TypeError": TypeError,
         "AttributeError": AttributeError, "AssertionError": AssertionError, "KeyError": KeyError,
         "CancelledError": asyncio.CancelledError, "InvalidStateError": asyncio.InvalidStateError,
         "U0": HCLS["U0"], "U1": HCLS["U1"]}
G8KEY = {v: k for k, v in G8CLS.items()}


class T8(PT):
    pass


T8.__name__ = T8.__qualname__ = "Task"


class O8:
    def __init__(self, k):
        self._k = k

    def __getattr__(self, name):
        k = self.__dict__["_k"]
        cnt = sum(1 for x in G8["galog"] if x == [k, name])
        G8["galog"].append([k, name])
        ans = dict(G8["o8"][k]["attrs"]).get(name)
        if not ans:
            raise AttributeError(f"'{type(self).__name__}' object has no attribute '{name}'")
        a = ans[min(cnt, len(ans) - 1)]
        if "v" in a:
            return g8dec(a["v"])
        raise G8CLS[a["e"]]()

    def __repr__(self):
        return f"{type(self).__name__}({self.__dict__['_k']})"


class C8(O8, collections.abc.Coroutine):
    def send(self, v):
        raise StopIteration

    def throw(self, *a):
        raise StopIteration

    def __await__(self):
        return iter(())


class FileW:
    def __init__(self, k, fail):
        self.k = k
        self.fail = fail

    def write(self, s):
        if self.fail is not None and sum(1 for x in G8["wlog"] if x[0] == self.k) >= self.fail[0]:
            raise G8CLS[self.fail[1]]()
        G8["wlog"].append([self.k, s])

    def __repr__(self):
        return f"FileW({self.k})"


def _g8a():
    yield


def _g8b():
    yield 1


def _g8c():
    x = yield 2
    return x


G8GENS = [_g8a, _g8b, _g8c]


def g8dec(j):
    if j is None or isinstance(j, (bool, int)):
        return j
    if "s" in j:
        return j["s"]
    if "af" in j:
        return G8["tasks"][j["af"]]
    if "o8" in j:
        return G8["objs"][j["o8"]]
    if "fobj" in j:
        return G8["files"][j["fobj"]]
    if "cb" in j:
        return H["cbs"][j["cb"]]
    if "exc" in j:
        return G8["excs"][j["exc"]]
    if "flt" in j:
        return _flt(j["flt"])
    if "tup" in j:
        return tuple(g8dec(x) for x in j["tup"])
    raise ValueError(j)


def g8enc(v, d=8):
    if d == 0:
        return "deep"
    if v is None or isinstance(v, bool):
        return v
    if isinstance(v, int):
        return v
    if isinstance(v, str):
        return {"s": v}
    if isinstance(v, float):
        return {"flt": _bits(v)}
    i = G8["ids"].get(id(v))
    if i is not None:
        return {"o8": i}
    if isinstance(v, O8):
        return {"o8": v.__dict__["_k"]}
    if isinstance(v, T8):
        return {"af": hidx(G8["tasks"], v)}
    if isinstance(v, FileW):
        return {"fobj": v.k}
    if isinstance(v, HCB):
        return {"cb": v.k}
    if isinstance(v, BaseException):
        return {"exc": {"cls": G8KEY[type(v)], "args": [g8enc(a, d - 1) for a in v.args]}}
    if isinstance(v, list):
        return {"list": [g8enc(x, d - 1) for x in v]}
    if isinstance(v, tuple) and len(v) == 2:
        return {"tup": [g8enc(x, d - 1) for x in v]}
    raise TypeError(f"cannot encode {v!r}")


def _subst_real(j, rmap):
    if isinstance(j, list):
        return [_subst_real(x, rmap) for x in j]
    if isinstance(j, dict):
        if set(j) == {"real"}:
            return {"o8": rmap[j["real"]]}
        return {k: _subst_real(v, rmap) for k, v in j.items()}
    return j


def _lc_checkcache(filename=None):
    G8["lclog"].append([g8enc(filename)])
    e = g8enc(filename)
    for fn, c in G8["case"].get("chk", []):
        if fn == e:
            raise G8CLS[c]()


def _lc_getline(filename, lineno, module_globals=None):
    G8["lclog"].append([g8enc(filename), g8enc(lineno), g8enc(module_globals)])
    e, ln = g8enc(filename), g8enc(lineno)
    for fn, l2, r in G8["case"].get("lc", []):
        if fn == e and l2 == ln:
            if "s" in r:
                return r["s"]
            raise G8CLS[r["e"]]()
    return ""


def g8_materialize(case):
    """Make the real objects of the case (once: the case is then sent to the model as it is),
    append their table entries to case["o8"], replace their {"real": r} references by {"o8": k},
    and give the `lc` entries of real frames their (co_filename, f_lineno)."""
    G8["ids"] = {}
    G8["keep"] = []
    if "reals" not in case:
        return
    reals = []
    o8 = case["o8"]
    rmap = {}
    finfo = {}

    def idx_of(obj, entry):
        k = G8["ids"].get(id(obj))
        if k is None:
            k = len(o8)
            o8.append(None)
            G8["ids"][id(obj)] = k
            o8[k] = entry()
        G8["keep"].append((k, obj))
        return k

    gk = idx_of(globals(), lambda: {"cls": "dict", "logged": False, "attrs": []})
    for r, spec in enumerate(case["reals"]):
        if "frame" in spec:
            g = G8GENS[spec["frame"]]()
            next(g)
            G8["keep"].append((None, g))
            f = g.gi_frame
            co = f.f_code
            ck = idx_of(co, lambda: {"cls": "code", "logged": False, "attrs": [
                ["co_filename", [{"v": {"s": co.co_filename}}]], ["co_name", [{"v": {"s": co.co_name}}]],
                ["co_firstlineno", [{"v": co.co_firstlineno}]]]})
            fk = idx_of(f, lambda: {"cls": "frame", "logged": False, "attrs": [
                ["f_lineno", [{"v": f.f_lineno}]], ["f_code", [{"v": {"o8": ck}}]],
                ["f_globals", [{"v": {"o8": gk}}]], ["f_back", [{"v": None}]]]})
            reals.append(f)
            rmap[r] = fk
            finfo[r] = ({"s": co.co_filename}, f.f_lineno)
        else:
            fr, nx = spec["tb"]
            tb = types.TracebackType(None if nx is None else reals[nx], reals[fr], 0, 1)
            tk = idx_of(tb, lambda: {"cls": "traceback", "logged": False, "attrs": [
                ["tb_frame", [{"v": {"o8": rmap[fr]}}]],
                ["tb_next", [{"v": None if nx is None else {"o8": rmap[nx]}}]]]})
            reals.append(tb)
            rmap[r] = tk
    case["lc"] = [list(finfo[fn["real_fn"]]) + [r] if isinstance(fn, dict) and "real_fn" in fn else [fn, ln, r]
                  for fn, ln, r in case["lc"]]
    for key in ("o8", "excs", "tasks", "ops"):
        case[key] = _subst_real(case[key], rmap)
    del case["reals"]
    case["_keep"] = True


def run_python_g8(case):
    H.clear()
    H.update(muts={}, raisers={}, cbs=[HCB(k) for k in range(4)])
    G8.clear()
    G8.update(galog=[], lclog=[], wlog=[], case=case)
    g8_materialize(case)
    case.pop("_keep", None)
    G8["o8"] = case["o8"]
    objs = []
    real = {k: o for k, o in G8["keep"] if k is not None}
    for k, spec in enumerate(case["o8"]):
        if spec["logged"]:
            objs.append(C8(k) if spec["cls"] == "C8" else O8(k))
        else:
            objs.append(real[k])
    G8["objs"] = objs
    fails = {k: (n, c) for k, n, c in case.get("wfail", [])}
    G8["files"] = [FileW(k, fails.get(k)) for k in range(3)]
    G8["excs"] = []
    for e in case["excs"]:
        x = G8CLS[e["cls"]](*[g8dec(a) for a in e["args"]])
        x.__traceback__ = g8dec(e["tb"])
        G8["excs"].append(x)
    G8["tasks"] = []
    for t in case["tasks"]:
        o = T8.__new__(T8)
        o._log_destroy_pending = False
        G8["tasks"].append(o)
    for o, t in zip(G8["tasks"], case["tasks"]):
        o._state = t["st"]
        o._result = g8dec(t["result"])
        o._exception = g8dec(t["exc"])
        o._callbacks = [(H["cbs"][k], None) for k in t["cbs"]]
        o._source_traceback = [tuple(x) for x in t["src"]]
        o._name = g8dec(t["name"])
        o._num_cancels_requested = t["nc"]
        o._must_cancel = False
        o._fut_waiter = g8dec(t["waiter"])
        o._coro = g8dec(t["coro"])
    log = []
    so, se = sys.stdout, sys.stderr
    old_cc, old_gl = linecache.checkcache, linecache.getline
    linecache.checkcache, linecache.getline = _lc_checkcache, _lc_getline
    try:
        sys.stdout, sys.stderr = g8dec(case["sout"]), g8dec(case["serr"])
        for op in case["ops"]:
            t = G8["tasks"][op[1]]
            try:
                if op[0] == "repr":
                    r = repr(t)
                elif op[0] == "stack":
                    r = t.get_stack(limit=g8dec(op[2]))
                else:
                    r = t.print_stack(limit=g8dec(op[2]), file=g8dec(op[3]))
                log.append({"ok": g8enc(r)})
            except RecursionError:
                log.append({"err": "recursion"})
            except BaseException as e:  # noqa: B902
                log.append({"err": g8enc(e)})
    finally:
        sys.stdout, sys.stderr = so, se
        linecache.checkcache, linecache.getline = old_cc, old_gl
    return {"ok": {"log": log, "galog": G8["galog"], "lclog": G8["lclog"], "wlog": G8["wlog"]}}


G8PRIM = [None, True, False, 0, 1, 7, -3, {"s": ""}, {"s": "f.py"}, {"s": "<stdin-3>"}, {"s": "<x>"},
          {"s": "a b"}, {"s": "co"}, {"s": "q.r"}]
G8LINES = ["    x = 1\n", "", "  \n", "\tfoo()\r\n", "a\x0cb\n", "\x0c  y\n", "z", "\n  w\n", "   \t",
           "  a\rb  \n", " k\n", "  it's\n", "\x85 t \x0b u\n"]
G8ERR = ["AttributeError", "RuntimeError", "ValueError"]


def gen_case_g8(rng):
    nreal = rng.choice([0, 0, 1, 2, 3, 4, 5])
    reals = []
    frames = []
    for r in range(nreal):
        if frames and rng.random() < 0.5:
            nx = rng.choice([None] + [i for i, s in enumerate(reals) if "tb" in s])
            reals.append({"tb": [rng.choice(frames), nx]})
        else:
            reals.append({"frame": rng.randrange(3)})
            frames.append(r)
    tbs = [i for i, s in enumerate(reals) if "tb" in s]
    n = rng.randint(2, 9)
    kinds = [rng.choice(["coro", "coro", "code", "frame", "frame", "plain"]) for _ in range(n)]

    def of(kind):
        return [i for i in range(n) if kinds[i] == kind]

    def ref(kind):
        c = of(kind)
        if kind == "frame" and frames and rng.random() < 0.3:
            return {"real": rng.choice(frames)}
        return {"o8": rng.choice(c)} if c else rng.choice(G8PRIM)

    def val(kind=None):
        x = rng.random()
        if kind and x < 0.75:
            return ref(kind)
        if x < 0.85:
            return rng.choice(G8PRIM)
        return {"o8": rng.randrange(n)}

    def answers(kind=None):
        out = []
        for _ in range(rng.choice([1, 1, 1, 2, 3])):
            if rng.random() < 0.12:
                out.append({"e": rng.choice(G8ERR)})
            else:
                out.append({"v": val(kind)})
        return out

    names = {
        "coro": [("cr_code", "code"), ("gi_code", "code"), ("__qualname__", None), ("__name__", None),
                 ("cr_running", None), ("gi_running", None), ("gi_frame", "frame"), ("cr_frame", "frame"),
                 ("ag_frame", "frame")],
        "code": [("co_filename", None), ("co_firstlineno", None), ("co_name", None)],
        "frame": [("f_lineno", None), ("f_back", "frame"), ("f_code", "code"), ("f_globals", None)],
        "plain": [("cr_frame", "frame"), ("gi_frame", "frame"), ("__qualname__", None)],
    }
    o8 = []
    for i in range(n):
        attrs = []
        for nm, kind in names[kinds[i]]:
            if rng.random() < 0.75:
                if nm == "f_back":
                    # acyclic: an earlier frame, a real frame, None or a non-frame value
                    lower = [j for j in of("frame") if j < i]
                    opts = [{"v": None}] * 3 + [{"v": {"o8": j}} for j in lower] * 2 + \
                        [{"v": {"real": f}} for f in frames] + [{"v": rng.choice(G8PRIM)}, {"e": rng.choice(G8ERR)}]
                    attrs.append([nm, [rng.choice(opts) for _ in range(rng.choice([1, 1, 2]))]])
                elif nm in ("co_filename", "co_name") and rng.random() < 0.7:
                    attrs.append([nm, [{"v": rng.choice([{"s": "f.py"}, {"s": "g.py"}, {"s": "<stdin-1>"},
                                                         {"s": "co"}, {"s": ""}])}]])
                elif nm in ("f_lineno", "co_firstlineno") and rng.random() < 0.7:
                    attrs.append([nm, [{"v": rng.choice([1, 2, 3, 10, None])}]])
                else:
                    attrs.append([nm, answers(kind)])
        o8.append({"cls": "C8" if kinds[i] == "coro" else "O8", "logged": True, "attrs": attrs})
    excs = []
    for _ in range(rng.randint(0, 2)):
        excs.append({"cls": rng.choice(["RuntimeError", "ValueError", "U0", "CancelledError"]),
                     "args": rng.choice([[], [{"s": "boom"}], [{"s": ""}]]),
                     "tb": {"real": rng.choice(tbs)} if tbs and rng.random() < 0.7 else None})
    nt = rng.randint(1, 3)
    tasks_ = []
    for _ in range(nt):
        st = rng.choice(["PENDING", "PENDING", "CANCELLED", "FINISHED"])
        exc = {"exc": rng.randrange(len(excs))} if excs and rng.random() < 0.6 else None
        coro_c = of("coro")
        plain = of("plain")
        choices = ([{"o8": rng.choice(coro_c)}] * 6 if coro_c else []) + [None, 0, {"s": ""}, {"s": "x"}, 5] + \
            ([{"o8": rng.choice(plain)}] if plain else [])
        tasks_.append({"st": st, "result": rng.choice([None, 1, {"s": "r"}, {"s": "x" * 40}]),
                       "exc": exc, "cbs": rng.choice([[], [0], [0, 1], [0, 1, 2]]),
                       "src": rng.choice([[], [["s.py", 3]]]),
                       "name": rng.choice([{"s": "Task-1"}, {"s": "n'm"}, 7, None, {"tup": [{"s": "a"}, 1]}]),
                       "nc": rng.choice([0, 0, 1, 2]),
                       "waiter": rng.choice([None, None, {"af": rng.randrange(nt)}, {"cb": 1}, 3, {"s": "w"},
                                             {"o8": rng.randrange(n)}]),
                       "coro": rng.choice(choices)})
    fnames = [{"s": "f.py"}, {"s": "g.py"}, {"s": "<stdin-1>"}, {"s": "co"}, {"s": ""}, None, 1]
    lc = [[rng.choice(fnames), rng.choice([1, 2, 3, 10, None]),
           {"s": rng.choice(G8LINES)} if rng.random() < 0.9 else {"e": "RuntimeError"}]
          for _ in range(rng.randint(0, 6))]
    for f in frames:
        if rng.random() < 0.6:
            lc.append([{"real_fn": f}, None, {"s": rng.choice(G8LINES)}])
    chk = [[rng.choice(fnames), "ValueError"]] if rng.random() < 0.1 else []
    limits = [None, None, None, 0, 1, 2, 3, -1, True, False, {"flt": _bits(2.5)}, {"flt": _bits(0.5)},
              {"flt": _bits(float("nan"))}, {"flt": _bits(-0.0)}, {"s": "1"}, {"tup": [1, 2]}]
    files = [None, None, {"fobj": 0}, {"fobj": 1}, 7]
    ops = []
    for _ in range(rng.randint(1, 4)):
        i = rng.randrange(nt)
        k = rng.random()
        if k < 0.35:
            ops.append(["repr", i])
        elif k < 0.6:
            ops.append(["stack", i, rng.choice(limits)])
        else:
            ops.append(["print", i, rng.choice(limits), rng.choice(files)])
    return {"mod": "asynciofut", "fn": "g8", "reals": reals, "o8": o8, "excs": excs, "tasks": tasks_,
            "lc": lc, "chk": chk, "wfail": [[k, rng.randint(0, 3), rng.choice(["RuntimeError", "ValueError"])]
                                            for k in range(3) if rng.random() < 0.15],
            "sout": rng.choice([None, {"fobj": 0}, {"fobj": 1}, {"fobj": 2}]),
            "serr": rng.choice([None, {"fobj": 0}, {"fobj": 2}, {"fobj": 2}]), "ops": ops}


def main_g8(args):
    rng = random.Random(args.seed)
    cases = [gen_case_g8(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    pys = [run_python_g8(c) for c in cases]  # materializes each case's real objects first
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo, py) in enumerate(zip(cases, leans, pys)):
        if FUEL in json.dumps(lo) and "recursion" in json.dumps(py):
            skipped += 1
            continue
        if "harness_error" in lo or py != lo:
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff_h(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} suite g8 seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--show", type=int, default=5)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--only", type=int)
    ap.add_argument("--suite", choices=["all", "prog", "h", "t", "g2", "g3", "g4", "g5", "g6", "g7", "g8"], default="all",
                    help="prog: Future/Task programs (Model.lean); h: HModel.lean; t: TaskModel.lean; "
                         "g2: TaskG2Model.lean; g3: TaskG3Model.lean; g4: TaskG4Model.lean")
    args = ap.parse_args()
    if args.suite == "g4":
        sys.exit(1 if main_g4(args) else 0)
    if args.suite == "g5":
        sys.exit(1 if main_g5(args) else 0)
    if args.suite == "g6":
        sys.exit(1 if main_g6(args) else 0)
    if args.suite == "g7":
        sys.exit(1 if main_g7(args) else 0)
    if args.suite == "g8":
        sys.exit(1 if main_g8(args) else 0)
    if args.suite == "h":
        sys.exit(1 if main_h(args) else 0)
    if args.suite == "t":
        sys.exit(1 if main_t(args) else 0)
    if args.suite == "g2":
        sys.exit(1 if main_g2(args) else 0)
    if args.suite == "g3":
        sys.exit(1 if main_g3(args) else 0)
    rng = random.Random(args.seed)
    cases = [gen_case(rng) for _ in range(args.cases)]
    if args.only is not None:
        cases = [cases[args.only]]
    leans = []
    for i in range(0, len(cases), 2000):
        leans += run_lean(cases[i:i + 2000])
    bad = skipped = 0
    for n, (c, lo) in enumerate(zip(cases, leans)):
        py = run_python(c)
        if FUEL in json.dumps(lo):
            # The model ran out of fuel: an unbounded recursion (tasks cancelling each other in a
            # cycle). CPython must have hit its recursion limit in the same run.
            if "RecursionError" in json.dumps(py):
                skipped += 1
                continue
        if "harness_error" in lo or not same(py, lo):
            bad += 1
            if bad <= args.show:
                print("MISMATCH", n, json.dumps(c) if args.full else "", file=sys.stderr)
                print("  first diff:", first_diff(py, lo), file=sys.stderr)
                if args.full:
                    print("  python:", json.dumps(py), file=sys.stderr)
                    print("  lean:  ", json.dumps(lo), file=sys.stderr)
    print(f"python {sys.version.split()[0]} seed {args.seed}: {len(cases) - bad - skipped}/"
          f"{len(cases) - skipped} agree ({skipped} unbounded-recursion cases skipped)")
    if args.suite == "all":
        bad += main_h(args)
        bad += main_t(args)
        bad += main_g2(args)
        bad += main_g3(args)
        bad += main_g4(args)
        bad += main_g5(args)
        bad += main_g6(args)
        bad += main_g7(args)
        bad += main_g8(args)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
