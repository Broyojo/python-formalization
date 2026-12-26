"""Differential test: the C io.StringIO called with arbitrary objects (lean/PyLean/PyIO/StringObj.lean)
vs. the running CPython.

Usage: python3 difftest/pyio_sobj_diff.py [--cases N] [--seed S]

fn "sobj_c": `cls.__new__(cls)` (io.StringIO, or a subclass), then calls. The arguments of `read`,
`seek`, `truncate` are None, ints, bools, int subclasses, objects with no `__index__`, and objects
whose `__index__` first acts on the stream, then returns an int, raises or returns something else;
those of `__init__`, `write` and `__setstate__` are objects of any type; `__next__` meets a
`readline` that is overridden (on the class, or on the instance for the exact type, which must not
look at it). Type names go past the %.200s cut. Every value or exception (class and message) is
compared, and the text, the position and the instance dict (which object it is, too) at the end.

An `__index__` of `truncate` closes the stream only where it is realized: the other case is
bugs/pyio-stringio-truncate-index-close-crash.yaml.

fn "stringio_dealloc": `del f` for an exact io.StringIO, with an attribute whose `__del__` logs and
weak references with and without callbacks.
"""

import io
import sys
import weakref

import common
import pyio_sstate_diff as B

LONG = "L" * 199 + "é" + "M" * 9
NAMES = ["Obj", "Obj", "N" * 230, LONG]


def named(name, bases, body=None):
    return type(name, bases, dict(body or {}, __module__="pf_mod"))


BUILTIN = {"float": 2.5, "bytes": b"a", "list": [1], "complex": 1j, "set": {1}}
ERRS = {"ValueError": ValueError, "RuntimeError": RuntimeError, "KeyError": None, "StopIteration": StopIteration}


def exc(p):
    return ERRS[p[0]](p[1]) if p[1] else ERRS[p[0]]()


def gen_err(rng):
    return rng.choice([["ValueError", "boom"], ["RuntimeError", "x"]])


def gen_arg(rng, n=8, hooks=None):
    r = rng.random()
    if r < 0.12:
        return None
    if r < 0.45:
        return {"int": ["int", B.an_int(rng, n)]}
    if r < 0.5:
        return {"int": ["bool", rng.choice([0, 1])]}
    if r < 0.56:
        return {"int": [rng.choice(NAMES), B.an_int(rng, n)]}
    if r < 0.68:
        return {"noindex": rng.choice(["str"] + sorted(BUILTIN) + NAMES)}
    hook = [(hooks or B.gen_hook_op)(rng) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    q = rng.random()
    if q < 0.65:
        ret = B.an_int(rng, n)
    elif q < 0.85:
        ret = {"raise": gen_err(rng)}
    else:
        ret = {"nonint": rng.choice(["str", "float", "NoneType"])}
    tp = rng.choice(NAMES)
    return {"index": {"tp": tp, "t": "pf_mod." + tp, "hook": hook, "ret": ret}}


def hook_no_close(rng):
    while True:
        h = B.gen_hook_op(rng)
        if h["op"] != "close":
            return h


def hook_realized(rng):
    k = rng.choice(["read", "seek", "close", "close"])
    if k == "read":
        return {"op": k, "n": B.opt_int(rng)}
    if k == "seek":
        return {"op": k, "pos": B.small_int(rng)}
    return {"op": k}


def gen_itm(rng, kind):
    """`kind`: "text", "nl", "pos" or "any"."""
    r = rng.random()
    if kind == "text" and r < 0.8:
        return None if r < 0.15 else {"s": B.gen_text(rng, rng.choice([0, 3, 8]))}
    if kind == "nl" and r < 0.85:
        nl = rng.choice(B.NEWLINES)
        return None if nl is None else {"s": nl}
    if kind == "pos" and r < 0.85:
        return {"int": [rng.choice(["int", "bool"]), 0]}
    r = rng.random()
    if r < 0.15:
        return None
    if r < 0.3:
        return {"s": B.gen_text(rng)}
    if r < 0.45:
        return {"int": [rng.choice(["int", "bool", "Obj"]), rng.choice([0, 1])]}
    return {"other": rng.choice(sorted(BUILTIN) + NAMES)}


class Ids:
    n = 0


def gen_dict(rng, ids, fail):
    if ids.n and rng.random() < 0.2:
        return {"again": rng.random()}
    ids.n += 1
    items = []
    for k in rng.sample(range(6), rng.randint(0, 4)):
        items.append([k, rng.randint(0, 9)])
    return {"dict": {"tp": rng.choice(["dict", "dict", "Obj"]), "id": ids.n, "items": items,
                     "fail": rng.randint(0, len(items)) if fail else None}}


def gen_state(rng, ids):
    r = rng.random()
    if r < 0.12:
        return {"op": "setstate", "tp": rng.choice(["list", "NoneType", "str"] + NAMES)}
    pos = {"int": [rng.choice(["int", "int", "bool", "Obj"]), 0]}
    pos["int"][1] = rng.choice([0, 1]) if pos["int"][0] == "bool" else B.an_int(rng)
    if rng.random() < 0.15:
        pos = gen_itm(rng, "any")
    r = rng.random()
    d = None if r < 0.35 else gen_dict(rng, ids, False) if r < 0.85 else gen_itm(rng, "any")
    items = [gen_itm(rng, "text"), gen_itm(rng, "nl"), pos, d] + [None] * rng.choice([0, 0, 0, 1, 2])
    if rng.random() < 0.1:
        items = items[:rng.randint(0, 3)]
    return {"op": "setstate", "tp": rng.choice(["tuple", "tuple", "Obj", "N" * 230]), "items": items}


def gen_next(rng):
    hook = [B.gen_hook_op(rng) for _ in range(rng.choice([0, 0, 1, 2]))]
    r = rng.random()
    if r < 0.4:
        ret = {"s": B.gen_text(rng, 2)}
    elif r < 0.65:
        ret = "super"
    elif r < 0.82:
        ret = {"raise": rng.choice([["ValueError", "boom"], ["StopIteration", ""]])}
    else:
        ret = {"other": rng.choice(["int", "NoneType", "bytes"] + NAMES)}
    return {"op": "ynext", "hook": hook, "ret": ret}


def gen_dealloc(rng):
    refs = [rng.choice(["basic", "cb", "cb", "cbr"]) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
    return {"mod": "pyio", "fn": "stringio_dealloc", "dict": rng.random() < 0.5, "refs": refs,
            "how": rng.choice(["new", "accum", "realized", "closed"])}


def gen_case(rng):
    if rng.random() < 0.05:
        return gen_dealloc(rng)
    exact = rng.random() < 0.5
    ids = Ids()
    ops = []
    seen = []
    if rng.random() < 0.85:
        ops.append(B.gen_init(rng))
    for _ in range(rng.randint(1, 14)):
        k = rng.choice(["yread", "yread", "yseek", "yseek", "ytruncate", "ytruncate", "ynext", "ynext", "yinit",
                        "writeobj", "ask", "ask", "setattr", "vars", "getstate", "getstate", "setstate", "setstate",
                        "faildict", "write", "write", "getvalue", "tell", "close", "closetrunc", "init"])
        if k == "yread":
            ops.append({"op": k, "n": gen_arg(rng)})
        elif k == "yseek":
            o = {"op": k, "pos": gen_arg(rng)}
            if rng.random() < 0.6:
                w = gen_arg(rng, 0)
                if rng.random() < 0.6:
                    w = {"int": ["int", rng.choice([0, 1, 2, 3, -1, 2**31, -2**31 - 1, 2**31 - 1])]}
                o["whence"] = w
                if rng.random() < 0.5:
                    o["pos"] = {"int": ["int", 0]}
            ops.append(o)
        elif k == "ytruncate":
            ops.append({"op": k, "n": gen_arg(rng, 8, hook_no_close)})
        elif k == "closetrunc":
            if rng.random() < 0.5:
                ops += [{"op": "setstate", "tp": "tuple", "items": [{"s": [97, 10, 98]}, {"s": [10]}, {"int": ["int", 0]}, None]},
                        {"op": "ytruncate", "n": gen_arg(rng, 5, hook_realized)}]
        elif k == "ynext":
            if exact:
                ops.append({"op": "vars"})
            ops.append(gen_next(rng))
        elif k == "yinit":
            o = {"op": k}
            if rng.random() < 0.8:
                o["v"] = gen_itm(rng, "text")
            if rng.random() < 0.8:
                o["nl"] = gen_itm(rng, "nl")
            ops.append(o)
        elif k == "writeobj":
            ops.append({"op": k, "tp": rng.choice(["int", "NoneType"] + sorted(BUILTIN) + NAMES)})
        elif k == "ask":
            ops.append({"op": rng.choice(["readable", "writable", "seekable"])})
        elif k == "setattr":
            ops.append({"op": k, "k": rng.randint(0, 5), "v": rng.randint(0, 9)})
        elif k in ("setstate", "faildict"):
            o = gen_state(rng, ids)
            if k == "faildict":
                ops.append({"op": "setattr", "k": rng.randint(0, 5), "v": rng.randint(0, 9)})
                o = {"op": "setstate", "tp": "tuple",
                     "items": [None, None, {"int": ["int", 0]}, gen_dict(rng, ids, True)]}
            for i in range(len(o.get("items", []))):
                d = o["items"][i]
                if d and "again" in d:
                    o["items"][i] = seen[int(d["again"] * len(seen))] if seen else None
                elif d and "dict" in d:
                    seen.append(d)
            ops.append(o)
        elif k == "write":
            ops.append({"op": k, "b": B.gen_text(rng)})
        elif k == "close":
            if rng.random() < 0.6:
                ops.append({"op": k})
        elif k == "init":
            if rng.random() < 0.5:
                ops.append(B.gen_init(rng))
        else:
            ops.append({"op": k})
    ops += [{"op": "getvalue"}, {"op": "tell"}, {"op": "newlines"}, {"op": "closed"}, {"op": "getstate"}, {"op": "vars"}]
    return {"mod": "pyio", "fn": "sobj_c", "exact": exact, "tp": "_io.StringIO" if exact else rng.choice(NAMES), "ops": ops}


def ret_of(r):
    if isinstance(r, dict) and "raise" in r:
        raise exc(r["raise"])
    if isinstance(r, dict):
        return B.NONINT[r["nonint"]]
    return r


def run_hook(f, hook):
    for h in hook:
        try:
            B.apply(f, h)
        except Exception:
            pass


def arg(f, a):
    if a is None:
        return None
    if "int" in a:
        tp, v = a["int"]
        return v if tp == "int" else bool(v) if tp == "bool" else named(tp, (int,))(v)
    if "noindex" in a:
        return other(a["noindex"])
    ix = a["index"]

    def __index__(self):
        run_hook(f, ix["hook"])
        return ret_of(ix["ret"])
    return named(ix["tp"], (), {"__index__": __index__})()


def other(tp):
    if tp == "str":
        return "1"
    if tp == "int":
        return 7
    if tp == "NoneType":
        return None
    return BUILTIN[tp] if tp in BUILTIN else named(tp, ())()


class BadKey:
    """Equal hash to an attribute name that the instance dict has; the comparison raises, once the dict is built."""
    armed = False

    def __init__(self, k):
        self.k = k

    def __hash__(self):
        return hash("a%d" % self.k)

    def __eq__(self, o):
        if BadKey.armed:
            raise ValueError("bad key")
        return self is o


def item(st, i):
    if i is None:
        return None
    if "s" in i:
        return B.text(i["s"])
    if "int" in i:
        return arg(None, i)
    if "other" in i:
        return other(i["other"])
    d = i["dict"]
    if d["id"] in st["dicts"]:
        return st["dicts"][d["id"]]
    r = {} if d["tp"] == "dict" else named(d["tp"], (dict,))()
    for n, (k, v) in enumerate(d["items"]):
        if d["fail"] == n:
            # any key that is in the instance dict: its comparison is what raises
            r[BadKey(st["key"])] = 0
        r["a%d" % k] = v
    st["dicts"][d["id"]] = r
    return r


def pairs(d):
    return [[int(k[1:]), v] for k, v in d.items()]


def apply(f, op, st):
    k = op["op"]
    if k == "yinit":
        kw = {}
        if "v" in op:
            kw["initial_value"] = item(st, op["v"])
        if "nl" in op:
            kw["newline"] = item(st, op["nl"])
        return f.__init__(**kw)
    if k == "yread":
        return f.read(arg(f, op["n"]))
    if k == "ytruncate":
        return f.truncate(arg(f, op["n"]))
    if k == "yseek":
        a = [arg(f, op["pos"])]
        if "whence" in op:
            a.append(arg(f, op["whence"]))
        return f.seek(*a)
    if k == "writeobj":
        return f.write(other(op["tp"]))
    if k == "ynext":
        r = op["ret"]

        def readline(*a):
            run_hook(f, op["hook"])
            if r == "super":
                return io.StringIO.readline(f)
            if "raise" in r:
                raise exc(r["raise"])
            return B.text(r["s"]) if "s" in r else other(r["other"])
        if type(f) is io.StringIO:
            f.readline = readline
            try:
                return next(f)
            finally:
                del f.readline
        type(f).readline = readline
        try:
            return next(f)
        finally:
            del type(f).readline
    if k in ("readable", "writable", "seekable"):
        return getattr(f, k)()
    if k == "setattr":
        setattr(f, "a%d" % op["k"], op["v"])
        st["key"] = op["k"]
        return None
    if k == "vars":
        d = f.__dict__
        i = next((i for i, x in st["dicts"].items() if x is d), 0)
        return {"dict": [i, pairs(d)]}
    if k == "getstate":
        s = f.__getstate__()
        assert type(s) is tuple and len(s) == 4
        assert s[3] is None or s[3] is not f.__dict__
        return {"state": [[ord(c) for c in s[0]], None if s[1] is None else [ord(c) for c in s[1]], s[2],
                          None if s[3] is None else pairs(s[3])]}
    if k == "setstate":
        if "items" not in op:
            return f.__setstate__([] if op["tp"] == "list" else other(op["tp"]))
        t = tuple(item(st, i) for i in op["items"])
        t = t if op["tp"] == "tuple" else named(op["tp"], (tuple,))(t)
        BadKey.armed = True
        try:
            return f.__setstate__(t)
        finally:
            BadKey.armed = False
    return B.apply(f, op)


def norm(e, op):
    cls, msg = type(e).__name__, str(e)
    if cls == "UnicodeEncodeError":
        msg = "~utf-8 encode error"
    elif cls == "ValueError" and msg.startswith("illegal newline value: ") and any(
            isinstance(x, int) and x >= 0x7F for x in newline_of(op)):
        msg = "~illegal newline value"
    return {"exc": cls, "msg": msg}


def newline_of(op):
    if op["op"] == "init":
        return op["nl"] or []
    nl = op["nl"] if op["op"] == "yinit" else op["items"][1]
    return (nl or {}).get("s", [])


def run_dealloc(c):
    log, errs = [], []

    class D:
        def __del__(self):
            log.append("del")

    f = io.StringIO.__new__(io.StringIO)
    if c["how"] != "new":
        f.__init__("a", "\n")
    if c["how"] == "accum":
        f.__init__()
        f.write("abc")
    if c["how"] == "closed":
        f.close()
    if c["dict"]:
        f.x = D()
    keep = []
    for k, r in enumerate(c["refs"]):
        if r == "basic":
            keep.append(weakref.ref(f))
        else:
            def cb(w, k=k, r=r):
                log.append([k, w() is None])
                if r == "cbr":
                    raise ValueError(str(k))
            keep.append(weakref.ref(f, cb))
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: errs.append([type(u.exc_value).__name__, str(u.exc_value)])
    try:
        del f
    finally:
        sys.unraisablehook = old
    return {"ok": [log, errs]}


def run_python(c):
    if c["fn"] == "stringio_dealloc":
        return run_dealloc(c)
    cls = io.StringIO if c["exact"] else named(c["tp"], (io.StringIO,))
    f = cls.__new__(cls)
    st = {"dicts": {}, "key": 0}
    out = []
    for op in c["ops"]:
        try:
            r = apply(f, op, st)
            out.append({"ok": r if isinstance(r, dict) else B.enc(r)})
        except StopIteration:
            out.append({"exc": "StopIteration", "msg": ""})
        except Exception as e:
            out.append(norm(e, op))
    try:
        f.close()
    except Exception:
        pass
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen_case, run_python)
