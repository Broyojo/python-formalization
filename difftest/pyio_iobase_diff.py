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
`proto_c`/`proto_py`: closed, _checkClosed, __enter__, __iter__, seek and readlines over a
subclass whose `closed` or private flag lookup, `__iter__`, iterator or readline(), `__len__` and
`__length_hint__` answer any object or raise, one scripted answer per call (subclasses of
AttributeError and StopIteration, truth tests and lengths that raise, `__index__` arguments);
every call is logged and `self` is compared by identity (PyIO/IOProto.lean).
"""

import builtins
import dataclasses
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


class SubStop(StopIteration):
    pass


XCLS = {"FrozenInstanceError": dataclasses.FrozenInstanceError, "SubStop": SubStop}
PEXC = [("ValueError", "boom"), ("OSError", "bad"), ("AttributeError", "nope"), ("FrozenInstanceError", "fz"),
        ("TypeError", "tt"), ("StopIteration", ""), ("SubStop", "sub"), ("RuntimeError", "r")]
IDS = [0]


def praise(r):
    raise (XCLS.get(r["raise"]) or getattr(builtins, r["raise"]))(*([r["msg"]] if r["msg"] else []))


def p_exc(rng):
    c, m = rng.choice(PEXC)
    return {"raise": c, "msg": m}


def p_len(rng):
    return p_exc(rng) if rng.random() < 0.25 else rng.choice([0, 1, 1, 2, 3, 5, sys.maxsize, sys.maxsize - 1, 2**62])


def p_obj(rng):
    IDS[0] += 1
    if rng.random() < 0.6:
        return {"id": IDS[0], "len": p_len(rng)}
    return {"id": IDS[0], "bool": p_exc(rng) if rng.random() < 0.4 else rng.random() < 0.5}


def p_val(rng):
    """What a lookup of `closed` or of the flag answers."""
    k = rng.random()
    if k < 0.4:
        return rng.choice([False, False, False, True, None])
    if k < 0.5:
        return {"i": rng.choice([0, 1, -1])}
    if k < 0.55:
        return {"b": [97] * rng.randint(0, 1)}
    return p_obj(rng) if k < 0.75 else p_exc(rng)


def p_line(rng):
    k = rng.random()
    if k < 0.65:
        return {"b": [97] * rng.randint(0, 3) + [10]}
    if k < 0.92:
        return p_obj(rng) if k < 0.85 else rng.choice([None, True, False, {"i": 0}, {"i": 3}, {"b": []}])
    return p_exc(rng)


INTS = [0, 1, -1, 2, 5, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**70]


def p_arg(rng):
    k = rng.random()
    if k < 0.5:
        return {"int": rng.choice(INTS), "tp": rng.choice(["int", "int", "ISub"])}
    if k < 0.6:
        return None
    if k < 0.7:
        return {"noidx": rng.choice(["str", "float", "NI", "x" * 199 + "\u00e9", "\u4e2d" * 70])}
    IDS[0] += 1
    k = rng.random()
    r = (rng.choice(INTS) if k < 0.4 else p_exc(rng) if k < 0.7 else {"other": rng.choice(["str", "float"])} if k < 0.8
         else {"sub": rng.choice(INTS), "warn": rng.random() < 0.5})
    return {"id": IDS[0], "idx": r}


def gen_proto(rng):
    IDS[0] = 0
    c = {"mod": "pyio", "fn": rng.choice(["proto_c", "proto_c", "proto_py"])}
    quiet = rng.random() < 0.5  # mostly open, so that readlines gets to its lines

    def script(n):
        return [rng.choice([False, False, None, {"raise": "AttributeError", "msg": "nope"}])
                if quiet else p_val(rng) for _ in range(rng.randint(0, n))]
    if rng.random() < 0.5:
        c["closed"] = script(6)
    else:
        c["flag"] = [{"raise": "AttributeError", "msg": "nope"} if quiet and c["fn"] == "proto_c" else x
                     for x in script(6)]
    if rng.random() < 0.35:
        c["iter"] = rng.choice(["it", "it", "it", "self", {"i": 5}, None, p_exc(rng)])
    if rng.random() < 0.2:
        c["selflen"] = p_exc(rng) if rng.random() < 0.5 else rng.choice([0, 3, 2**62])
    if rng.random() < 0.2:
        c["selfhint"] = p_exc(rng) if rng.random() < 0.4 else rng.choice([None, 0, 4, -1, 2**62])
    c["nexts"] = [p_line(rng) for _ in range(rng.randint(0, 9))]
    ops = []
    for _ in range(rng.randint(1, 5)):
        k = rng.choice(["closed", "check", "enter", "iter", "seek", "readlines", "readlines", "readlines"])
        op = {"op": k}
        if k == "check" and c["fn"] == "proto_py" and rng.random() < 0.5:
            op["msg"] = rng.choice(["m", ""])
        if k == "seek":
            op["args"] = [p_arg(rng) for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 2, 3, 4]))]
        if k == "readlines":
            small = {"int": rng.randint(-1, 12), "tp": "int"}
            if c["fn"] == "proto_py":
                op["args"] = rng.choice([[], [None], [small], [small], [{"int": rng.choice(INTS), "tp": "int"}]])
            else:
                op["args"] = rng.choice([[], [small], [small], [small], [p_arg(rng)],
                                         [p_arg(rng) for _ in range(rng.choice([1, 1, 2, 3]))]])
        ops.append(op)
    c["ops"] = ops
    return c


def gen_case(rng):
    if rng.random() < 0.5:
        return gen_proto(rng)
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


class ISub(int):
    __module__ = "pf"  # `%T` prints the module, `tp_name` does not


class NI:
    pass


def make_proto(c, key, log):
    def ans(r):
        if isinstance(r, dict):
            if "raise" in r:
                praise(r)
            if "i" in r:
                return r["i"]
            if "b" in r:
                return bytes(r["b"])
            return objs(r)
        return r

    class L:
        def __len__(self):
            log.append(["len", self.id])
            return ans(self.r)

    class B:
        def __bool__(self):
            log.append(["bool", self.id])
            return ans(self.r)

    class It:
        def __iter__(self):
            return self

        def __next__(self):
            log.append(["next", 0])
            if not nexts:
                raise StopIteration
            return ans(nexts.pop(0))

    def objs(r):
        o = L() if "len" in r else B()
        o.id, o.r = r["id"], r["len"] if "len" in r else r["bool"]
        return o

    nexts = list(c["nexts"])
    ns = {"__module__": "pf"}

    def readline(self, size=-1):
        log.append(["readline", 0])
        return ans(nexts.pop(0)) if nexts else b""
    ns["readline"] = readline
    if "closed" in c:
        closed_s = list(c["closed"])

        def closed(self):
            log.append(["closed", 0])
            return ans(closed_s.pop(0)) if closed_s else False
        ns["closed"] = property(closed)
    flag_s, name = list(c.get("flag", [])), "__IOBase_closed" if key == "c" else "_IOBase__closed"

    def __getattribute__(self, n):
        if n == name:
            log.append(["flag", 0])
            if flag_s:
                return ans(flag_s.pop(0))
        return object.__getattribute__(self, n)
    ns["__getattribute__"] = __getattribute__
    if "iter" in c:
        def __iter__(self):
            log.append(["iter", 0])
            r = c["iter"]
            return It() if r == "it" else self if r == "self" else ans(r)
        ns["__iter__"] = __iter__
    if "selflen" in c:
        def __len__(self):
            log.append(["selflen", 0])
            return ans(c["selflen"])
        ns["__len__"] = __len__
    if "selfhint" in c:
        def __length_hint__(self):
            log.append(["selfhint", 0])
            return NotImplemented if c["selfhint"] is None else ans(c["selfhint"])
        ns["__length_hint__"] = __length_hint__
    return type("S", (MODS[key].IOBase,), ns)()


def proto_arg(a, log):
    if a is None:
        return None
    if "int" in a:
        return ISub(a["int"]) if a["tp"] == "ISub" else a["int"]
    if "noidx" in a:
        t = a["noidx"]
        return "a" if t == "str" else 1.5 if t == "float" else type(t, (), {})()

    class Idx:
        __module__, __qualname__ = "pf", "Idx"

        def __index__(self):
            log.append(["index", a["id"]])
            r = a["idx"]
            if isinstance(r, dict):
                if "raise" in r:
                    praise(r)
                if "other" in r:
                    return "a" if r["other"] == "str" else 1.5
                if r["warn"]:
                    warnings.simplefilter("error")
                else:
                    warnings.simplefilter("ignore")
                return ISub(r["sub"])
            return r
    return Idx()


def proto_enc(f, x):
    if x is f:
        return "self"
    if x is None or isinstance(x, bool):
        return x
    if isinstance(x, int):
        return {"i": x}
    if isinstance(x, bytes):
        return {"b": list(x)}
    if isinstance(x, list):
        return [proto_enc(f, y) for y in x]
    return "it" if type(x).__name__ == "It" else {"o": x.id}


def run_proto(c):
    key, log, out = c["fn"].split("_")[1], [], []
    f = make_proto(c, key, log)
    base = MODS[key].IOBase
    for op in c["ops"]:
        k = op["op"]
        try:
            with warnings.catch_warnings():
                args = [proto_arg(a, log) for a in op.get("args", [])]
                if k == "closed":
                    r = f.closed
                elif k == "check":
                    r = f._checkClosed(op["msg"]) if "msg" in op else f._checkClosed()
                elif k == "enter":
                    r = f.__enter__()
                elif k == "iter":
                    r = iter(f)
                elif k == "seek":
                    r = base.seek(f, *args)
                else:
                    r = base.readlines(f, *args)
            out.append({"ok": proto_enc(f, r)})
        except Exception as e:
            cls = type(e).__name__
            out.append({"exc": cls, "msg": str(e)})
    return {"ok": out, "log": [list(x) for x in log]}


def run_python(c):
    if c["fn"].startswith("proto"):
        CUR[0] = None
        return run_proto(c)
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
    common.main(gen_case, run_python, default_cases=30000)
