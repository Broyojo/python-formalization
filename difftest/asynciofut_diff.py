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
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import run_lean  # noqa: E402

import asyncio  # noqa: E402
from asyncio import events, futures, tasks  # noqa: E402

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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--show", type=int, default=5)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--only", type=int)
    args = ap.parse_args()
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
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
