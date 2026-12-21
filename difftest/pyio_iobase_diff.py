"""Differential test: flush/close/__exit__/__del__ of io.IOBase and _pyio.IOBase, the lifetime
of an io.IOBase object (finalizer, resurrection, weak references), and the C __getstate__.

Usage: python3 difftest/pyio_iobase_diff.py [--cases N] [--seed S]

`iob_c`/`iob_py`: a subclass whose flush (which may call self.close() first), close (which may
keep a reference to self), closed property and __setattr__ (which may refuse every attribute)
replay a script and log their calls; every result (with the class of its __context__), the
log, the private closed flag and `_finalizing` are compared with the Lean model
(PyIO/IOBaseClose.lean). `life_c`: the same object, then its last reference dropped and, if
close() resurrected it, released again; the weak reference's callback and sys.unraisablehook
are logged. `pickle_c`: __getstate__ of C FileIO/Buffered*/TextIOWrapper subclasses with
arbitrary class names (dots, multi-byte characters around the 100-byte limit).
"""

import builtins
import gc
import io
import sys
import warnings
import weakref

import _pyio

import common
import pyio_diff

warnings.simplefilter("ignore")
MODS = {"c": io, "py": _pyio}
EXC = [("ValueError", "boom"), ("OSError", "bad"), ("KeyError", "'k'"), ("AttributeError", "nope"),
       ("RuntimeError", "r")]
IRETS = [True, False, 0, 1, 2, -1, None] + [{"raise": c, "msg": m} for c, m in EXC]
KEEP = []
CUR = [None]


def hook(u):
    if CUR[0] is not None:
        CUR[0].append(["unraisable", type(u.exc_value).__name__])


sys.unraisablehook = hook


def raised(r):
    cls, msg = r["raise"], r["msg"]
    if cls == "KeyError":
        raise KeyError("k")
    raise getattr(builtins, cls)(msg)


def ret(r):
    if isinstance(r, dict):
        if "raise" in r:
            raised(r)
        return bytes(r["b"])
    return r


def iret(r):
    if isinstance(r, dict):
        raised(r)
    return r


def make_class(mod, c, st):
    ns = {}

    def __setattr__(self, name, value):
        st["log"].append(["setattr", name])
        if st["setfail"]:
            raised(st["setfail"])
        object.__setattr__(self, name, value)
    ns["__setattr__"] = __setattr__
    if "flushes" in c:
        def flush(self):
            st["log"].append(["flush"])
            if st["flushes"]:
                rc, r = st["flushes"].pop(0)
                if rc:
                    self.close()
                return ret(r)
            return None
        ns["flush"] = flush
    if "closes" in c:
        def close(self):
            st["log"].append(["close"])
            if st["keeps"]:
                KEEP.append(self)
            return ret(st["closes"].pop(0)) if st["closes"] else None
        ns["close"] = close
    if "closedprop" in c:
        v = c["closedprop"]["v"]
        ns["closed"] = property(lambda self: iret(v))
    return type("K", (mod.IOBase,), ns)


def script_ret(rng):
    r = rng.random()
    if r < 0.55:
        return None
    if r < 0.65:
        return {"b": [rng.choice([97, 10])] * rng.randint(0, 2)}
    if r < 0.8:
        return rng.choice([0, 1, 2, -1, 7])
    c, m = rng.choice(EXC)
    return {"raise": c, "msg": m}


def gen_obj(rng, c):
    if rng.random() < 0.3:
        c["closedprop"] = {"v": rng.choice(IRETS)}
    if rng.random() < 0.6:
        c["flushes"] = [[rng.random() < 0.35, script_ret(rng)] for _ in range(rng.randint(0, 4))]
    if rng.random() < 0.45:
        c["closes"] = [script_ret(rng) for _ in range(rng.randint(0, 3))]
    if rng.random() < 0.15:
        cls, msg = rng.choice(EXC)
        c["setfail"] = {"raise": cls, "msg": msg}
    c["keeps"] = rng.random() < 0.35


# class names for __getstate__: ASCII, dots, 2/3/4-byte characters, around 100 bytes
CHARS = [97, 98, 46, 95, 0xE9, 0x4E2D, 0x1F600, 0x7FF, 0x800, 0xFFFF, 0x10000, 32, 10]


def gen_name(rng):
    k = rng.random()
    if k < 0.3:
        return [rng.choice(CHARS) for _ in range(rng.randint(0, 12))]
    # a long name whose 100-byte limit falls inside or right after a multi-byte character
    head = [97] * rng.randint(90, 101)
    tail = [rng.choice(CHARS) for _ in range(rng.randint(0, 6))]
    pre = [rng.choice([97, 46, 0xE9]) for _ in range(rng.randint(0, 3))]
    return pre + ([46] if rng.random() < 0.3 else []) + head + tail


PICKLE_BASES = ["FileIO", "BufferedReader", "BufferedWriter", "BufferedRandom", "TextIOWrapper"]


def gen_case(rng):
    r = rng.random()
    if r < 0.15:
        c = {"mod": "pyio", "fn": "pickle_c", "base": rng.choice(PICKLE_BASES)}
        if rng.random() < 0.1:
            c["own"] = True
            c["name"] = [ord(ch) for ch in "_io." + c["base"]]
        else:
            c["name"] = gen_name(rng)
        return c
    if r < 0.4:
        c = {"mod": "pyio", "fn": "life_c"}
        gen_obj(rng, c)
        ops = [{"op": rng.choice(["del", "closed", "del"])} for _ in range(rng.randint(0, 2))]
        c["ops"] = ops + [{"op": "drop"}, {"op": "release"}]
        return c
    c = {"mod": "pyio", "fn": rng.choice(["iob_c", "iob_py"])}
    gen_obj(rng, c)
    c["ops"] = [{"op": rng.choice(["flush", "close", "close", "exit", "closed", "del", "del"])}
                for _ in range(rng.randint(1, 6))]
    return c


def enc_res(thunk):
    try:
        return {"ok": pyio_diff.enc(thunk())}
    except Exception as e:
        d = pyio_diff.norm(e)
        ctx = e.__context__
        d["ctx"] = type(ctx).__name__ if ctx is not None else None
        return d


def new_state(c):
    return {"log": [], "flushes": [list(x) for x in c.get("flushes", [])],
            "closes": list(c.get("closes", [])), "setfail": c.get("setfail"), "keeps": c["keeps"]}


def apply(f, op):
    if op == "flush":
        return f.flush()
    if op == "close":
        return f.close()
    if op == "exit":
        return f.__exit__(None, None, None)
    if op == "closed":
        return f.closed
    return f.__del__()


def run_iob(c):
    key = c["fn"].split("_")[1]
    st = new_state(c)
    f = make_class(MODS[key], c, st)()
    CUR[0] = st["log"]
    out = [enc_res(lambda: apply(f, op["op"])) for op in c["ops"]]
    CUR[0] = None
    d = f.__dict__
    flag = ("__IOBase_closed" in d) if key == "c" else bool(d.get("_IOBase__closed", False))
    res = {"ok": out, "log": list(st["log"]), "flag": flag, "fin": bool(d.get("_finalizing", False))}
    KEEP.clear()
    return res


def run_life(c):
    st = new_state(c)
    holder = [make_class(io, c, st)()]
    wr = weakref.ref(holder[0], lambda w: st["log"].append(["weakrefs"]))
    CUR[0] = st["log"]
    out = []
    for op in c["ops"]:
        k = op["op"]
        if k == "drop":
            holder.clear()
            out.append({"ok": wr() is None})
        elif k == "release":
            KEEP.clear()
            out.append({"ok": wr() is None})
        else:
            out.append(enc_res(lambda: apply(holder[0], k)))
    CUR[0] = None
    log = list(st["log"])
    KEEP.clear()
    return {"ok": out, "log": log}


def run_pickle(c):
    base = getattr(io, c["base"])
    t = base if c.get("own") else type("".join(map(chr, c["name"])), (base,), {})
    obj = t.__new__(t)
    try:
        obj.__getstate__()
        return {"ok": {"ok": None}}
    except Exception as e:
        return {"ok": pyio_diff.norm(e)}


def run_python(c):
    # finalizers of earlier cases' garbage must not report into this case's log
    CUR[0] = None
    gc.collect()
    gc.disable()
    try:
        if c["fn"] == "pickle_c":
            return run_pickle(c)
        if c["fn"] == "life_c":
            return run_life(c)
        return run_iob(c)
    finally:
        CUR[0] = None
        gc.enable()


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
