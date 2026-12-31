"""Watchers of code objects, their extra data and __sizeof__, Objects/codeobject.c: lean/PyLean/CoreLibs/Cwx against the C functions.

Each case is a row of calls. The watchers are C functions of corelibs_cwx_shim.c; real code objects are made and dropped to tell them."""

import importlib.util
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_cwx_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_cwx_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_cwx_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)


def base():
    pass


CODE = type(base.__code__)
log = []
COUNT = {}
# The users of extra data: 1 and 2 have a function to free, 0 has none.
FREE = [1, 0, 2, 1, 0]
FIRST = shim.request(FREE[0])
assert FIRST == 0 and [shim.request(f) for f in FREE[1:]] == [1, 2, 3, 4]


def hook(u):
    assert type(u.exc_value) is KeyError
    t = repr(u.object) if u.object is not None else ""
    m = u.err_msg
    i = m.index(" for ") + 5
    assert m[i:].startswith("<code object base at 0x") and not t
    log.append(m[:i] + "CODE")


def told(r):
    return "%s: %s" % (type(r).__name__, r) if isinstance(r, BaseException) else str(r)


def attempt(f, *args):
    try:
        return told(f(*args))
    except (ValueError, RuntimeError) as e:
        return told(e)


def table():
    l, a = shim.table()
    return "[%s] %d" % (", ".join(l), a)


def run_python(case):
    for i in range(8):
        attempt(shim.clear, i)
    code = base.__code__.replace(co_code=bytes(base.__code__.co_code) * case["times"])
    assert len(code.co_code) == 2 * case["units"]
    has = 0
    count = case["count"]
    shim.users(count)
    out = []
    keep, sys.unraisablehook = sys.unraisablehook, hook
    try:
        for op in case["ops"]:
            k = op["op"]
            if k in ("add", "clear"):
                r = attempt(shim.add, op["cb"]) if k == "add" else attempt(shim.clear, int(op["id"]))
                out.append("%s %s" % (r, table()))
            elif k == "event":
                log.clear()
                shim.event(base.__code__.replace, [(a["what"], a["a"], a["b"], a["fails"]) for a in op["acts"]], log)
                r = "event"
                out.append("[%s] %s" % (", ".join(log), table()))
            elif k == "users":
                # One more user: as after PyUnstable_Eval_RequestCodeExtraIndex(), whose count has no way back for the next case
                count += 1
                shim.users(count)
                r = str(count)
                out.append(r)
            elif k == "get":
                r, p = shim.get(code if op["code"] else 5, int(op["i"]))
                r = told(r)
                out.append("%s %d" % (r, p))
            elif k == "set":
                log.clear()
                r, asked = shim.set(code if op["code"] else 5, int(op["i"]), op["v"], op["again"], op["nomem"], log)
                r = told(r)
                if asked >= 0 and not op["nomem"]:
                    has = 1
                l = "[%s]" % ", ".join(str(shim.get(code, i)[1]) for i in range(len(FREE))) if has else "NULL"
                out.append("%s [%s] asks %s %s" % (r, ", ".join(log), asked if asked >= 0 else "-", l))
            else:
                r = k
                out.append(str(code.__sizeof__()))
            key = k + (" fails" if ": " in r else "")
            COUNT[key] = COUNT.get(key, 0) + 1
    finally:
        sys.unraisablehook = keep
        for i in range(8):
            attempt(shim.clear, i)
    return {"ok": out}


def gen_acts(rng):
    out = []
    for k in range(6):
        what = rng.choice(["none", "none", "none", "clear", "swap"])
        # A watcher that clears a place behind its own would let C call a NULL pointer; place 0 is behind none.
        out.append({"what": what, "a": 0 if what == "clear" else rng.randrange(8), "b": rng.randrange(6), "fails": rng.random() < 0.3})
    return out


def gen_case(rng):
    ops = []
    if rng.random() < 0.15:
        ops = [{"op": "add", "cb": rng.randrange(6)} for _ in range(8)]
    count = first = rng.choice([1, 2, 3, 5, 5])
    for _ in range(rng.randrange(3, 12)):
        q = rng.random()
        if q < 0.2 and count < len(FREE):
            count += 1
            ops.append({"op": "users"})
        elif q < 0.25:
            ops.append({"op": "add", "cb": rng.randrange(6)})
        elif q < 0.35:
            # Mostly a place where a watcher was put
            added = min(sum(o["op"] == "add" for o in ops), 8)
            ids = [0, 1, 2, 3, 7, 8, -1, 2**31 - 1, -(2**31)]
            if added and rng.random() < 0.8:
                ids = range(added)
            ops.append({"op": "clear", "id": str(rng.choice(ids))})
        elif q < 0.5:
            ops.append({"op": "event", "acts": gen_acts(rng)})
        elif q < 0.65:
            ops.append({"op": "get", "code": int(rng.random() < 0.9), "i": str(rng.choice([0, 1, 2, 3, 4, 5, -1, 2**63 - 1, -(2**63)]))})
        elif q < 0.9:
            ops.append({"op": "set", "code": int(rng.random() < 0.95), "i": str(rng.choice([0, 0, 1, 2, 2, 3, 4, 0, 2, 5, -1, 2**63 - 1])), "v": rng.choice([0, 1, 2, 3]), "again": rng.choice([99, 99, 0, 4]), "nomem": int(rng.random() < 0.1)})
        else:
            ops.append({"op": "size"})
    times = rng.choice([1, 2, 3, 4])
    return {"mod": "corelibs", "fn": "cwx.run", "count": first, "free": FREE, "basicsize": CODE.__basicsize__, "times": times, "units": len(base.__code__.co_code) // 2 * times, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print(COUNT)
