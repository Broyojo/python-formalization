"""PyByteArray_AsString, called through ctypes after a series of operations on the bytearray.

    python3 difftest/mend3_asstring_diff.py --cases 20000 --seed 1

Operations: b.resize(n) (also negative and too large), del b[:k], b.take_bytes(k), and a write through the pointer itself. After each one:
the exception, the pointer's distance from ob_bytes, ob_alloc, and size + 1 bytes read at the pointer (the last is the NUL); the first
size of them are also compared with bytes(b) here.
"""

import ctypes as C

import common


class BA(C.Structure):
    _fields_ = [("refcnt", C.c_ssize_t), ("type", C.c_void_p), ("size", C.c_ssize_t), ("alloc", C.c_ssize_t), ("bytes", C.c_void_p),
                ("start", C.c_void_p), ("exports", C.c_ssize_t), ("obj", C.c_void_p)]


def gen(rng):
    n = rng.choice([0, 1, 2, 3, 5, 8, 9, 16, 30, 60, rng.randrange(80)])
    ops, size = [], n
    for _ in range(rng.randrange(1, 9)):
        op = rng.choice(["resize", "resize", "del", "take", "write", "write"])
        x = rng.randrange(256)
        if op == "resize":
            k = rng.choice([0, 1, size, size + 1, size - 1, size // 2, size // 2 - 1, size + size // 8, size + size // 8 + 1, 2 * size, rng.randrange(90),
                            -1, 2**62, 2**63 - 1, 2**63 - 40])
            if 0 <= k < 2**20:
                size = k
        elif op == "write":
            k = rng.randrange(size) if size else 0
        else:
            k = rng.choice([0, 1, 1, 2, 3, size // 2, size // 2 + 1, size - 1, size, rng.randrange(size + 1)])
            k = max(0, min(k, size))
            size -= k
        ops.append([op, k, x])
    return {"mod": "bytesobj", "fn": "asstring", "init": [rng.randrange(256) for _ in range(n)], "ops": ops}


def run_python(c):
    f = C.pythonapi.PyByteArray_AsString
    f.restype, f.argtypes = C.c_void_p, [C.py_object]
    b, out = bytearray(bytes(c["init"])), []
    for op, k, x in c["ops"]:
        exc = None
        try:
            if op == "resize":
                b.resize(k)
            elif op == "del":
                del b[:k]
            elif op == "take":
                b.take_bytes(k)
            elif k < len(b):
                C.c_ubyte.from_address(f(b) + k).value = x
        except Exception as e:
            exc = [type(e).__name__, str(e)]
        p = f(b)
        seen = list(C.string_at(p, len(b) + 1))
        assert seen[:-1] == list(b)
        out.append({"exc": exc, "off": p - BA.from_address(id(b)).bytes, "alloc": BA.from_address(id(b)).alloc, "seen": seen})
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen, run_python)
