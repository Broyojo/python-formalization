"""Differential test: PyLong_AsNativeBytes, PyLong_FromNativeBytes,
PyLong_FromUnsignedNativeBytes, PyLong_AsInt32/64, PyLong_AsUInt32/64 and
_PyLong_AsByteArray (Objects/longobject.c) vs. the Lean model, through ctypes.

Usage: python3 difftest/longobj_native_diff.py [--cases N] [--seed S]

Each C function gets its own PyDLL handle, so argtypes set here cannot clash with other
users of ctypes.pythonapi. The argument is an int, a bool, an int subclass, or an object
whose __index__ returns an int, an int subclass (under warnings "ignore" and "error"), a
non-int, or raises, or that has no __index__. Buffers start with random bytes, so bytes
the C code does not write are seen. Values: 0, +-1, +-2**k and +-1 around them for every
k near a byte, digit or C-type boundary, and huge ints. PyLong_AsNativeBytes also gets NULL.
int.__sizeof__ runs on int, bool, a Python subclass, and C subclasses of int whose
tp_basicsize/tp_itemsize differ from int's; each case carries every class's layout.
"""

import ctypes
import sys
import warnings

sys.set_int_max_str_digits(0)

import common


def cfunc(name, restype, argtypes):
    f = getattr(ctypes.PyDLL(None), name)
    f.restype, f.argtypes = restype, argtypes
    return f


AS_NATIVE = cfunc("PyLong_AsNativeBytes", ctypes.c_ssize_t,
                  [ctypes.py_object, ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_int])
# The same function with a raw pointer first argument, to pass vv == NULL.
AS_NATIVE_P = cfunc("PyLong_AsNativeBytes", ctypes.c_ssize_t,
                    [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_int])
FROM_NATIVE = cfunc("PyLong_FromNativeBytes", ctypes.py_object, [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int])
FROM_UNATIVE = cfunc("PyLong_FromUnsignedNativeBytes", ctypes.py_object,
                     [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int])
AS_BYTE_ARRAY = cfunc("_PyLong_AsByteArray", ctypes.c_int,
                      [ctypes.py_object, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int])
FIXED = {}
for (_size, _u), (_name, _ct) in {(4, False): ("PyLong_AsInt32", ctypes.c_int32),
                                  (8, False): ("PyLong_AsInt64", ctypes.c_int64),
                                  (4, True): ("PyLong_AsUInt32", ctypes.c_uint32),
                                  (8, True): ("PyLong_AsUInt64", ctypes.c_uint64)}.items():
    FIXED[(_size, _u)] = (cfunc(_name, ctypes.c_int, [ctypes.py_object, ctypes.POINTER(_ct)]), _ct)


class MyInt(int):
    pass


class _Slot(ctypes.Structure):
    _fields_ = [("slot", ctypes.c_int), ("pfunc", ctypes.c_void_p)]


class _Spec(ctypes.Structure):
    _fields_ = [("name", ctypes.c_char_p), ("basicsize", ctypes.c_int), ("itemsize", ctypes.c_int),
                ("flags", ctypes.c_uint), ("slots", ctypes.POINTER(_Slot))]


_SLOTS = (_Slot * 1)(_Slot(0, None))
_FROM_SPEC = cfunc("PyType_FromSpecWithBases", ctypes.py_object, [ctypes.POINTER(_Spec), ctypes.py_object])
_SPECS = []


def c_subclass(basic, item):
    """A C-level subclass of int with tp_basicsize `basic` and tp_itemsize `item` (0 inherits
    int's), which a Python class statement cannot make: there every subclass keeps 24/4."""
    spec = _Spec(b"longobj_diff.Big%d_%d" % (basic, item), basic, item,
                 (1 << 18) | (1 << 10), _SLOTS)  # Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE
    _SPECS.append(spec)
    return _FROM_SPEC(ctypes.byref(spec), (int,))


SIZEOF_CLASSES = {"int": int, "MyInt": MyInt, "bool": bool}
for _b, _i in [(40, 0), (64, 4), (24, 8), (32, 4), (48, 2)]:
    _t = c_subclass(_b, _i)
    SIZEOF_CLASSES[_t.__name__] = _t
LAYOUT = [[n, t.__basicsize__, t.__itemsize__] for n, t in SIZEOF_CLASSES.items()]


class Idx:
    def __init__(self, ret):
        self.ret = ret

    def __index__(self):
        if isinstance(self.ret, Exception):
            raise self.ret
        return self.ret


class NoIdx:
    pass


def edge_value(rng):
    k = rng.choice([0, 1, 7, 8, 15, 16, 23, 24, 29, 30, 31, 32, 33, 39, 40, 47, 48, 55, 56, 59, 60,
                    61, 63, 64, 65, 71, 72, 89, 90, 95, 96, 120, 127, 128, 129, 200, 256, 1000,
                    rng.randrange(0, 300)])
    v = (1 << k) + rng.choice([-1, 0, 0, 1, rng.randrange(-3, 4)])
    if rng.random() < 0.1:
        v = rng.getrandbits(rng.randrange(1, 400))
    if rng.random() < 0.05:
        v = rng.choice([0, 1, 2, 127, 128, 255, 256])
    return -v if rng.random() < 0.45 else v


def gen_obj(rng):
    """The argument as JSON, and enough to rebuild it on the Python side."""
    r = rng.random()
    a = edge_value(rng)
    if r < 0.45:
        return {"kind": "int", "a": a, "py": "int"}
    if r < 0.5:
        b = rng.random() < 0.5
        return {"kind": "int", "a": int(b), "py": "bool"}
    if r < 0.6:
        return {"kind": "int", "a": a, "py": "myint"}
    k = rng.choice(["int", "int", "sub", "other", "raise", "none", "float"])
    o = {"kind": "other", "tp": "Idx", "fq": "Idx", "py": "idx_" + k}
    if k == "int":
        o["idx"] = {"k": "int", "a": a, "exact": True, "fq": "int"}
    elif k == "sub":
        o["idx"] = {"k": "int", "a": a, "exact": False, "fq": "MyInt"}
    elif k == "other":
        o["idx"] = {"k": "other", "fq": "float"}
    elif k == "raise":
        o["idx"] = {"k": "raise", "msg": "boom"}
    elif k == "none":
        o.update({"tp": "NoIdx", "fq": "NoIdx", "idx": None})
    else:
        o.update({"tp": "float", "fq": "float", "idx": None})
    o["a"] = a
    return o


def build_obj(o):
    kind = o["py"]
    if kind == "int":
        return o["a"]
    if kind == "bool":
        return bool(o["a"])
    if kind == "myint":
        return MyInt(o["a"])
    return {"idx_int": lambda: Idx(o["a"]), "idx_sub": lambda: Idx(MyInt(o["a"])),
            "idx_other": lambda: Idx(1.5), "idx_raise": lambda: Idx(ValueError("boom")),
            "idx_none": lambda: NoIdx(), "idx_float": lambda: 1.5}[kind]()


def gen_flags(rng):
    return rng.choice([-1, -1, 0, 1, 2, 3, 4, 5, 7, 8, 12, 16, 17, 19, 20, 24, 28, 31, 3 | 16, 3 | 4 | 8 | 16,
                       -2, -3, -5, -9, -17, -(1 << 31), (1 << 31) - 1, rng.randrange(-(1 << 31), 1 << 31),
                       rng.randrange(0, 32)])


def gen_case(rng):
    fn = rng.choice(["nb_as_native"] * 4 + ["nb_fixed"] * 3 + ["nb_from_native"] * 2 + ["nb_byte_array"] * 2
                    + ["int_ident"] * 2)
    c = {"mod": "longobj", "fn": fn}
    if fn == "int_ident":
        c["cls"] = rng.choice(["int", "int", "MyInt", "bool"] + [n for n in SIZEOF_CLASSES if n.startswith("Big")])
        if c["cls"] == "bool":
            a = rng.choice([0, 1])
        else:
            k = rng.choice([0, 1, 5, 6, 10, 11, 29, 30, 31, 60, 61, 62, 63, 64, 100])
            a = rng.choice([(1 << k) + rng.choice([-1, 0, 1]), -5, -6, 1024, 1025, 1023, 256, 257,
                            rng.randrange(-10, 1100), rng.getrandbits(rng.choice([8, 40, 200]))])
            a = rng.choice([a, -a])
        c["a"] = a
        c["meth"] = rng.choice(["int", "trunc", "real", "getnewargs", "ratio", "sizeof", "sizeof"])
        if c["meth"] == "sizeof":
            c["layout"] = LAYOUT
        return c
    if fn == "nb_as_native":
        c["obj"] = gen_obj(rng) if rng.random() < 0.93 else {"kind": "null", "py": "null"}
        n = rng.choice([0, 0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 32, 33, -1, -(1 << 63),
                        rng.randrange(1, 40)])
        a = c["obj"].get("a", 0)
        if rng.random() < 0.3 and a:
            n = rng.choice([abs(a).bit_length() // 8, abs(a).bit_length() // 8 + 1, (abs(a).bit_length() + 7) // 8])
        c["n"], c["flags"], c["warn_err"] = n, gen_flags(rng), rng.random() < 0.3
        c["buf"] = [rng.randrange(256) for _ in range(max(n, 0))]
    elif fn == "nb_fixed":
        c["obj"] = gen_obj(rng)
        c["size"], c["unsigned"] = rng.choice([4, 8]), rng.random() < 0.5
        if rng.random() < 0.5:
            k = 8 * c["size"] + rng.choice([-1, 0, 1, -2])
            v = (1 << k) + rng.choice([-1, 0, 1])
            v = rng.choice([v, -v])
            o = c["obj"]
            if o["py"] in ("int", "myint", "idx_int", "idx_sub"):
                o["a"] = v
                if o["kind"] == "other":
                    o["idx"]["a"] = v
        c["warn_err"] = rng.random() < 0.3
        c["result"] = 0x5A5A5A5A if c["size"] == 4 else 0x5A5A5A5A5A5A5A5A
    elif fn == "nb_from_native":
        n = rng.choice([0, 1, 2, 3, 4, 5, 8, 9, 16, 17, rng.randrange(0, 40)])
        c["bs"] = None if rng.random() < 0.05 else [
            rng.choice([0, 0, 1, 127, 128, 255, 255, rng.randrange(256)]) for _ in range(n)]
        c["flags"] = gen_flags(rng)
        c["unsigned"] = rng.random() < 0.5
    else:
        a = edge_value(rng)
        c["a"] = a
        nb = abs(a).bit_length() // 8
        n = max(0, rng.choice([0, 1, 2, 4, 8, 9, 16, nb - 1, nb, nb + 1, nb + 2, rng.randrange(0, nb + 3)]))
        c["buf"] = [rng.randrange(256) for _ in range(n)]
        c["little"], c["signed"], c["with_exc"] = (rng.random() < 0.5, rng.random() < 0.7, rng.random() < 0.5)
    return c


def exc_out(e, extra):
    return ["exc", type(e).__name__, str(e), extra]


def run_python(c):
    fn = c["fn"]

    def thunk():
        with warnings.catch_warnings():
            warnings.simplefilter("error" if c.get("warn_err") else "ignore", DeprecationWarning)
            if fn == "nb_as_native":
                n = c["n"]
                buf = (ctypes.c_ubyte * max(n, 1))(*c["buf"]) if n > 0 else None
                try:
                    if c["obj"]["kind"] == "null":
                        r = AS_NATIVE_P(None, buf, n, c["flags"])
                    else:
                        r = AS_NATIVE(build_obj(c["obj"]), buf, n, c["flags"])
                except Exception as e:
                    return exc_out(e, list(buf)[:n] if n > 0 else [])
                return ["ok", r, list(buf)[:n] if n > 0 else []]
            if fn == "nb_fixed":
                obj = build_obj(c["obj"])
                f, ct = FIXED[(c["size"], c["unsigned"])]
                out = ct(c["result"])
                try:
                    f(obj, ctypes.byref(out))
                except Exception as e:
                    return exc_out(e, out.value)
                return ["ok", 0, out.value]
            if fn == "nb_from_native":
                f = FROM_UNATIVE if c["unsigned"] else FROM_NATIVE
                bs = c["bs"]
                raw = None if bs is None else ctypes.create_string_buffer(bytes(bs), max(len(bs), 1))
                n = 3 if bs is None else len(bs)
                try:
                    r = f(raw, n, c["flags"])
                except Exception as e:
                    return exc_out(e, None)
                return ["ok", r, None]
            if fn == "int_ident":
                a = c["a"]
                x = int(str(a)) if c["cls"] == "int" else SIZEOF_CLASSES[c["cls"]](a)

                def kind(r):
                    # the cached small int first: an exact small receiver is that object
                    if r is int(str(int(r))):
                        return ["small", int(r)]
                    if r is x:
                        return ["self"]
                    return ["fresh", "int" if type(r) is int else type(r).__name__, int(r)]
                m = c["meth"]
                if m == "int":
                    return kind(x.__int__())
                if m == "trunc":
                    return kind(x.__trunc__())
                if m == "real":
                    return kind(x.real)
                if m == "getnewargs":
                    return [kind(y) for y in x.__getnewargs__()]
                if m == "ratio":
                    return [kind(y) for y in x.as_integer_ratio()]
                return x.__sizeof__()
            if fn == "nb_byte_array":
                n = len(c["buf"])
                buf = (ctypes.c_ubyte * max(n, 1))(*c["buf"])
                try:
                    r = AS_BYTE_ARRAY(c["a"], buf, n, int(c["little"]), int(c["signed"]), int(c["with_exc"]))
                except Exception as e:
                    return [[type(e).__name__, str(e)], list(buf)[:n]]
                return [r, list(buf)[:n]]
            raise ValueError(fn)

    return common.py_result(thunk)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
