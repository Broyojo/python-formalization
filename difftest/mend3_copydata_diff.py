"""PyObject_CopyData(dest, src), called through ctypes.

    python3 difftest/mend3_copydata_diff.py --cases 20000 --seed 1

The objects are memoryviews over one block of memory, made with PyMemoryView_FromBuffer from any shape and strides (0 to 3 dimensions, both
orders, negative strides, dimensions of 0 and 1, sometimes read-only), objects whose __buffer__ gives such a view and notes the call, ones
whose __buffer__ raises, and an int. Compared: the exception, all bytes of the block, and the calls of __buffer__ and __release_buffer__.
Not generated: pointers for the loop outside the block (the function does not check them, bug typeobj-copydata-shape-mismatch), and a
memcpy of the whole buffer onto a part of itself, which C does not define.
"""

import ctypes as C

import common
from typeobj_abstract_diff import bufc_api

SIZE = 96


def strides_for(rng, shape, item):
    r = rng.random()
    if r < 0.65:
        order = range(len(shape) - 1, -1, -1) if r < 0.4 else range(len(shape))
        st, sd = [0] * len(shape), item * (rng.choice([1, 1, 1, 2, -1]))
        for i in order:
            st[i] = sd
            sd *= shape[i]
        return st
    return [rng.choice([-8, -4, -2, -1, 1, 2, 3, 4, 8, 12]) for _ in shape]


def contiguous(o, order):
    if o["len"] == 0:
        return True
    sd = o["itemsize"]
    for d, s in list(zip(o["shape"], o["strides"]))[:: -1 if order == "C" else 1]:
        if d > 1 and s != sd:
            return False
        sd *= d
    return True


def indices(shape):
    out = [[]]
    for d in shape:
        out = [i + [k] for i in out for k in range(d)]
    return out


def fine(d, s):
    if d["len"] < s["len"]:
        return True
    if any(contiguous(d, o) and contiguous(s, o) for o in "CF"):
        return d["buf"] + s["len"] <= SIZE and s["buf"] + s["len"] <= SIZE and (abs(d["buf"] - s["buf"]) >= s["len"] or d["buf"] == s["buf"])
    if len(d["shape"]) != len(s["shape"]):
        return False
    for i in indices(s["shape"]):
        for o in (d, s):
            p = o["buf"] + sum(a * b for a, b in zip(o["strides"], i))
            if not 0 <= p <= SIZE - s["itemsize"]:
                return False
    return True


def view(rng, shape, item):
    n = item
    for d in shape:
        n *= d
    return {"kind": rng.choice(["mv", "mv", "cls"]), "buf": rng.randrange(SIZE), "shape": shape, "strides": strides_for(rng, shape, item),
            "itemsize": item, "len": n, "ro": False}


def gen(rng):
    while True:
        item = rng.choice([1, 1, 2, 4])
        shape = [rng.choice([1, 2, 2, 3, 3, 4, 0] if rng.random() < 0.3 else [2, 3, 4]) for _ in range(rng.choice([0, 1, 1, 2, 2, 2, 3]))]
        s = view(rng, shape, item)
        r = rng.random()
        if r < 0.8:
            d = view(rng, list(shape), item)
        elif r < 0.9:
            d = view(rng, shape[::-1], item)
        else:
            d = view(rng, [rng.choice([1, 2, 3, 5]) for _ in shape], rng.choice([item, 1, 2]))
        if fine(d, s):
            break
    s["ro"] = rng.random() < 0.3
    d["ro"] = rng.random() < 0.05
    for o in (d, s):
        if rng.random() < 0.05:
            o["kind"] = rng.choice(["raise", "int"])
    return {"mod": "typeobj", "fn": "bufc_copydata", "init": [rng.randrange(256) for _ in range(SIZE)], "d": d, "s": s}


def make(o, who, arena, log, keep):
    if o["kind"] == "int":
        return 7

    class E:
        def __buffer__(self, flags):
            log.append(f"get {who} {int(flags)}")
            if o["kind"] == "raise":
                raise ValueError(who)
            return mv

        def __release_buffer__(self, view):
            log.append(f"rel {who}")
    if o["kind"] == "raise":
        return E()
    n = len(o["shape"])
    sh, st = (C.c_ssize_t * max(n, 1))(*o["shape"]), (C.c_ssize_t * max(n, 1))(*o["strides"])
    b = bufc_api()["Py_buffer"](buf=C.addressof(arena) + o["buf"], len=o["len"], itemsize=o["itemsize"], readonly=o["ro"], ndim=n,
                                shape=C.addressof(sh) if n else None, strides=C.addressof(st) if n else None)
    keep += [sh, st]
    f = C.pythonapi.PyMemoryView_FromBuffer
    f.restype, f.argtypes = C.py_object, [C.c_void_p]
    mv = f(C.addressof(b))
    return mv if o["kind"] == "mv" else E()


def run_python(c):
    arena, log, keep = (C.c_ubyte * SIZE)(*c["init"]), [], []
    d, s = make(c["d"], "d", arena, log, keep), make(c["s"], "s", arena, log, keep)
    f = C.pythonapi.PyObject_CopyData
    f.restype, f.argtypes = C.c_int, [C.py_object, C.py_object]
    err = None
    try:
        r = f(d, s)
        assert r == 0
    except Exception as e:
        err = [type(e).__name__, str(e)]
    return {"ok": {"err": err, "mem": list(arena), "log": log}}


if __name__ == "__main__":
    common.main(gen, run_python)
