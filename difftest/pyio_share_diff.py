"""Differential test: io.BytesIO's copy-on-write buffer, with object identity, vs. the Lean
model in lean/PyLean/PyIO/BytesShare.lean (fn "share_c").

Usage: python3 difftest/pyio_share_diff.py [--cases N] [--seed S]

The program keeps every bytes object that getvalue(), read() and readline() return in a
list `held` (and, if "keep", the initial value), until a "drop" op deletes it; "hash h"
compares hash(held[h]) with the hash of a fresh copy of its contents, "same h k" is
held[h] is held[k]. getbuffer() views are kept in `views`; "viewset" stores a byte
through one, "viewbytes" reads it, "release" releases it. Positions are kept small or
at least 2**60, so no case asks the allocator for a size between 2**24 and 2**60 bytes.
"sizeof" is f.__sizeof__(); with "slots": k the stream is an instance of a subclass of
io.BytesIO with __slots__ of k names. Extra sizeof cases put the stream in a shared,
unshared, exported or closed state first.

fn "bytesio_dealloc": `del f` for an exact io.BytesIO, with an attribute whose __del__ logs
("dict") and weak references in creation order (`basic`, `cb` logs its index and whether the
reference is dead, `cbr` logs then raises ValueError(index)); the result is the log and the
exceptions reported to sys.unraisablehook, in order.
"""

import io
import sys
import weakref

import common

M = sys.maxsize
BYTES = [97, 98, 10, 0, 255]


def gen_bytes(rng, n=6):
    return [rng.choice(BYTES) for _ in range(rng.randint(0, n))]


def opt_int(rng, n):
    r = rng.random()
    if r < 0.2:
        return None
    if r < 0.27:
        return rng.choice([M, M + 1, -M - 1, 2**63, 2**64, -2**63 - 1])
    return rng.choice([-1, 0, 1, 2, 3, rng.randint(0, n + 3), n])


SLOT_CLS = {k: type("S%d" % k, (io.BytesIO,), {"__slots__": tuple("abc"[:k])}) for k in range(4)}


def gen_dealloc(rng):
    refs = [rng.choice(["basic", "cb", "cb", "cbr"]) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
    return {"mod": "pyio", "fn": "bytesio_dealloc", "init": gen_bytes(rng, rng.choice([0, 2, 8])),
            "dict": rng.random() < 0.5, "refs": refs}


def gen_sizeof(rng):
    """A short run that puts the stream in one state, with __sizeof__ around it."""
    init = gen_bytes(rng, rng.choice([0, 1, 2, 3, 6, 9, 20]))
    keep = rng.random() < 0.5
    st = rng.choice(["fresh", "shared", "unshared", "exported", "closed", "grown", "shrunk"])
    S = [{"op": "sizeof"}]
    if st == "fresh":
        ops = S
    elif st == "shared":
        ops = S + [{"op": "getvalue"}] + S + [{"op": "read", "n": None}] + S
    elif st == "unshared":
        ops = [{"op": "getvalue"}] + S + [{"op": "drop", "h": 1 if keep else 0}] + S
    elif st == "exported":
        ops = S + [{"op": "getbuffer"}] + S + [{"op": "getbuffer"}] + S + [{"op": "release", "v": 0}] + S
    elif st == "closed":
        ops = S + [{"op": "close"}] + S
    elif st == "grown":
        ops = [{"op": "write", "b": gen_bytes(rng, rng.choice([1, 3, 9, 20]))}, *S,
               {"op": "write", "b": gen_bytes(rng, rng.choice([1, 3, 9, 20]))}, *S]
    else:
        ops = S + [{"op": "truncate", "n": rng.randint(0, len(init) + 1)}] + S + [{"op": "write", "b": gen_bytes(rng)}] + S
    c = {"mod": "pyio", "fn": "share_c", "init": init, "keep": keep, "ops": ops}
    if rng.random() < 0.4:
        c["slots"] = rng.randrange(4)
    return c


def gen_case(rng):
    r = rng.random()
    if r < 0.12:
        return gen_dealloc(rng)
    if r < 0.3:
        return gen_sizeof(rng)
    init = gen_bytes(rng, rng.choice([0, 1, 2, 4, 8, 12]))
    n = len(init)
    keep = rng.random() < 0.4
    held = 1 if keep else 0
    views = 0
    ops = []
    for _ in range(rng.randint(1, 18)):
        k = rng.choice(["write", "write", "write", "getvalue", "getvalue", "getvalue", "read", "read",
                        "readline", "seek", "seek", "seek", "tell", "truncate", "truncate", "getbuffer",
                        "viewset", "viewset", "viewbytes", "release", "close", "closed", "drop", "drop",
                        "drop", "hash", "hash", "hash", "same", "same", "sizeof", "sizeof"])
        op = {"op": k}
        if k == "write":
            op["b"] = gen_bytes(rng)
        elif k in ("read", "readline", "truncate"):
            op["n"] = opt_int(rng, n + 4)
        elif k == "seek":
            w = rng.choice([0, 0, 0, 1, 1, 2, 2, 3])
            p = rng.choice([0, 0, 1, 2, 3, n, n + 2, -1, -2, rng.randint(0, 10)])
            if rng.random() < 0.06:
                p = rng.choice([M, M - 1, M - 2, 2**62, 2**63, -M - 1])
            op.update(pos=p, whence=w)
        elif k in ("viewset", "viewbytes", "release"):
            if views == 0:
                continue
            op["v"] = rng.randrange(views)
            if k == "viewset":
                op["i"] = rng.choice([0, 0, 1, 2, rng.randint(0, 12)])
                op["x"] = rng.choice([120, 121, 0, 255, 256])
        elif k == "close":
            if rng.random() < 0.6:
                continue
        elif k in ("drop", "hash"):
            if held == 0:
                continue
            op["h"] = rng.randrange(held)
        elif k == "same":
            if held == 0:
                continue
            op.update(h=rng.randrange(held), k=rng.randrange(held))
        ops.append(op)
        if k in ("getvalue", "read", "readline"):
            held += 1
            if rng.random() < 0.3:
                # hash the result and drop it: the buffer is unshared again with a cached hash
                ops += [{"op": "hash", "h": held - 1}, {"op": "drop", "h": held - 1}]
                held -= 1
        elif k == "drop":
            held -= 1
        elif k == "getbuffer":
            views += 1
    ops += [{"op": "release", "v": v} for v in range(views)]
    ops += [{"op": "sizeof"}, {"op": "getvalue"}, {"op": "hash", "h": held}, {"op": "tell"}, {"op": "closed"}]
    c = {"mod": "pyio", "fn": "share_c", "init": init, "keep": keep, "ops": ops}
    if rng.random() < 0.1:
        c["slots"] = rng.randrange(4)
    return c


def enc(v):
    if v is None or isinstance(v, (bool, int)):
        return v
    if isinstance(v, (bytes, bytearray)):
        return {"b": list(v)}
    raise TypeError(type(v))


def apply(f, op, held, views):
    k = op["op"]
    if k == "write":
        if not f.closed:
            p = f.tell()
            assert p < 2**24 or p > 2**60, ("unsafe allocation", p)
        return f.write(bytes(op["b"]))
    if k in ("getvalue", "read", "readline"):
        v = f.getvalue() if k == "getvalue" else getattr(f, k)(op["n"])
        held.append(v)
        return bytes(bytearray(v))
    if k == "seek":
        return f.seek(op["pos"], op["whence"])
    if k == "tell":
        return f.tell()
    if k == "truncate":
        return f.truncate(op["n"])
    if k == "getbuffer":
        views.append(f.getbuffer())
        return None
    if k in ("viewset", "viewbytes", "release") and op["v"] >= len(views):
        # a view index past the end (a failed getbuffer() was counted) acts as a released view
        if k == "release":
            return None
        raise ValueError("operation forbidden on released memoryview object")
    if k == "viewset":
        views[op["v"]][op["i"]] = op["x"]
        return None
    if k == "viewbytes":
        return bytes(views[op["v"]])
    if k == "release":
        views[op["v"]].release()
        return None
    if k == "close":
        return f.close()
    if k == "closed":
        return f.closed
    # An index past the end (the generator counts a failed getvalue/read as kept) is a
    # no-op for drop, True for hash, and None for same, as in the model.
    if k == "drop":
        if op["h"] < len(held):
            del held[op["h"]]
        return None
    if k == "hash":
        if op["h"] >= len(held):
            return True
        x = held[op["h"]]
        return hash(x) == hash(bytes(bytearray(x)))
    if k == "sizeof":
        return f.__sizeof__()
    if k == "same":
        def get(i):
            return held[i] if i < len(held) else None
        return get(op["h"]) is get(op["k"])
    raise ValueError(k)


def run_dealloc(c):
    log, errs = [], []

    class D:
        def __del__(self):
            log.append("del")

    f = io.BytesIO(bytes(c["init"]))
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
    if c["fn"] == "bytesio_dealloc":
        return run_dealloc(c)
    x = bytes(c["init"])
    f = SLOT_CLS[c["slots"]](x) if "slots" in c else io.BytesIO(x)
    held = [x] if c["keep"] else []
    del x
    views, out = [], []
    for op in c["ops"]:
        try:
            out.append({"ok": enc(apply(f, op, held, views))})
        except AssertionError as e:
            if e.args and e.args[0] == "unsafe allocation":
                raise
            out.append({"exc": type(e).__name__, "msg": str(e)})
        except Exception as e:
            out.append({"exc": type(e).__name__, "msg": str(e)})
    for v in views:
        v.release()
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
