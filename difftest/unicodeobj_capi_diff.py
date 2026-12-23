"""Differential test, slice "capi" of unicodeobj (UO_SLICE=capi; this file has no other slice):
the str constructors, copies and resizes of the C API in Objects/unicodeobject.c
(lean/PyLean/UnicodeObj/CapiNew.lean) vs. CPython, called through ctypes.pythonapi with typed
arguments (c_ssize_t, c_uint32, c_int, c_void_p buffers and objects).

Usage: python3 difftest/unicodeobj_capi_diff.py [--cases N] [--seed S]

Objects are passed as c_void_p addresses and results read as c_void_p, so that a string can be
built with any stored kind (PyUnicode_New, then its units written in memory) and with exactly one
reference (modifiable), or hashed afterwards (not modifiable, refcount 1), or held by Python (a
literal; not modifiable), or an instance of a str subclass. A result is described by reading its
memory: kind and ascii flag from state, length, units, the NUL after them, and its identity (the
argument, the empty singleton, a LATIN1 singleton, or new). Layout of a 64-bit non-free-threaded
build: length at +16, state at +32, data at +40 (ascii) or +56,
or for a (non-compact) subclass instance at the pointer stored at +56.

fn:
  capi_new        PyUnicode_New(size, maxchar): every kind boundary of maxchar up to 2**32 - 1,
                  sizes 0, small, negative, -2**63, the size limit of each kind and the values next
                  to it, sys.maxsize; sizes are at most a few thousand or 2**48 or more (no
                  allocator gives those)
  capi_fsas       PyUnicode_FromStringAndSize(buffer or NULL, size): buffers longer than size,
                  NUL and invalid UTF-8 inside, negative sizes
  capi_fs         PyUnicode_FromString(buffer): bytes after an embedded NUL are not read
  capi_fkad       PyUnicode_FromKindAndData(kind, buffer, size): kinds 1, 2, 4 and invalid ones,
                  negative sizes, units at every kind boundary, surrogates, invalid UCS-4
                  (0x110000, 0xFFFFFFFF) alone and among others
  capi_fascii     _PyUnicode_FromASCII through s[a:b] of an ASCII str (PyUnicode_Substring)
  capi_copy       _PyUnicode_Copy(obj)
  capi_fobj       PyUnicode_FromObject(obj): exact, subclass, other objects whose type names are
                  long, with two-, three- and four-byte characters at the 100-byte cut
  capi_cc         PyUnicode_CopyCharacters(to, to_start, from, from_start, how_many)
  capi_asucs4     PyUnicode_AsUCS4(str, buffer or NULL, size, copy_null), buffer pre-filled
  capi_asucs4copy PyUnicode_AsUCS4Copy(str)
  capi_resize     PyUnicode_Resize(p or NULL, length), *p NULL, a non-str, a str of every
                  flavour; huge lengths
  capi_fsas also passes sizes above PY_SSIZE_T_MAX - 56 with a short buffer: the decoder raises
                  MemoryError before reading (:5331-5334), as test_unicode.py:306 does; no size
                  between len(buffer) and PY_SSIZE_T_MAX - 56 is passed (it would read past it)
  capi_l1         get_latin1_char through bytes([c]).decode('latin-1') (_PyUnicode_FromUCS1 with
                  one byte): which static slot (ascii[i] / latin1[i], located from the addresses
                  of chr(0), chr(1), chr(128), chr(129)), its kind and character
  capi_wsub       _PyUnicode_FindMaxChar through PyUnicodeWriter_Create(0) +
                  PyUnicodeWriter_WriteSubstring(str, a, b) + PyUnicodeWriter_Finish, for a proper
                  non-empty range of a str of any stored kind (also wider than needed): the kind
                  of the result is the one FindMaxChar picks; it also runs
                  _PyUnicode_ResizeCompact's realloc branch (Finish after overallocation, 4 or
                  more characters) and get_latin1_char (_PyUnicode_Result of one character)
  capi_adj        unicode_adjust_maxchar through str.replace(old, new) with one-character old of
                  the string's (widest) kind and a narrower new (replace(), :10811)
  capi_askind     unicode_askind through str.find(sub) with a narrower sub of 2 or more characters
                  (any_find_slice, :9615-9619)
"""

import ctypes
import sys

import common

api = ctypes.pythonapi
P = ctypes.c_void_p
SS = ctypes.c_ssize_t

api.PyUnicode_New.argtypes = [SS, ctypes.c_uint32]
api.PyUnicode_New.restype = P
api.PyUnicode_FromStringAndSize.argtypes = [P, SS]
api.PyUnicode_FromStringAndSize.restype = P
api.PyUnicode_FromString.argtypes = [P]
api.PyUnicode_FromString.restype = P
api.PyUnicode_FromKindAndData.argtypes = [ctypes.c_int, P, SS]
api.PyUnicode_FromKindAndData.restype = P
api._PyUnicode_Copy.argtypes = [P]
api._PyUnicode_Copy.restype = P
api.PyUnicode_FromObject.argtypes = [P]
api.PyUnicode_FromObject.restype = P
api.PyUnicode_CopyCharacters.argtypes = [P, SS, P, SS, SS]
api.PyUnicode_CopyCharacters.restype = SS
api.PyUnicode_AsUCS4.argtypes = [P, P, SS, ctypes.c_int]
api.PyUnicode_AsUCS4.restype = P
api.PyUnicode_AsUCS4Copy.argtypes = [P]
api.PyUnicode_AsUCS4Copy.restype = P
api.PyUnicode_Resize.argtypes = [ctypes.POINTER(P), SS]
api.PyUnicode_Resize.restype = ctypes.c_int
api.PyObject_Hash.argtypes = [P]
api.PyObject_Hash.restype = SS
api.Py_IncRef.argtypes = [P]
api.Py_DecRef.argtypes = [P]
api.PyMem_Free.argtypes = [P]
api.PyUnicodeWriter_Create.argtypes = [SS]
api.PyUnicodeWriter_Create.restype = P
api.PyUnicodeWriter_WriteSubstring.argtypes = [P, P, SS, SS]
api.PyUnicodeWriter_WriteSubstring.restype = ctypes.c_int
api.PyUnicodeWriter_Finish.argtypes = [P]
api.PyUnicodeWriter_Finish.restype = P

MAXCHAR = {0: 0x7F, 1: 0xFF, 2: 0xFFFF, 4: 0x10FFFF}
CT = {1: ctypes.c_uint8, 2: ctypes.c_uint16, 4: ctypes.c_uint32}
SMAX = sys.maxsize
EMPTY = id("")


def width(k):
    return 1 if k == 0 else k


def kind_of(units):
    m = max(units, default=0)
    return 0 if m < 128 else 1 if m < 256 else 2 if m < 65536 else 4


def info(addr):
    """Kind code, length and data address of the str at addr."""
    length = ctypes.c_ssize_t.from_address(addr + 16).value
    st = ctypes.c_uint32.from_address(addr + 32).value
    k, compact, ascii_ = (st >> 2) & 7, (st >> 5) & 1, (st >> 6) & 1
    if compact:
        data = addr + (40 if ascii_ else 56)
    else:  # a str subclass instance: PyUnicodeObject, data.any at +56
        data = ctypes.c_void_p.from_address(addr + 56).value
    return (0 if ascii_ else k), length, data


def units_at(data, k, start, n):
    if n <= 0:
        return []
    return list((CT[width(k)] * n).from_address(data + start * width(k)))


def read(addr):
    k, n, data = info(addr)
    return k, units_at(data, k, 0, n), units_at(data, k, n, 1)[0]


# ---- argument objects ----

class UoStr(str):
    pass


KEEP = []


def raw_str(k, units):
    """A new exact str of stored kind k holding units, with one reference (ours)."""
    a = api.PyUnicode_New(len(units), MAXCHAR[k])
    if units:
        _, _, data = info(a)
        buf = (CT[width(k)] * len(units))(*units)
        ctypes.memmove(data, buf, len(units) * width(k))
    return a


class Arg:
    """A PyObject * argument built from its JSON description; release() drops our reference."""

    def __init__(self, d):
        self.d = d
        self.raw = False
        if d["t"] == "other":
            self.obj = other_obj(d["_name"])
            self.addr = id(self.obj)
        elif d.get("py"):
            self.obj = "".join(map(chr, d["u"]))
            hash(self.obj)  # never modifiable, even with one reference
            self.addr = id(self.obj)
        elif not d["exact"]:
            self.obj = UoStr("".join(map(chr, d["u"])))
            self.addr = id(self.obj)
        else:
            self.raw = True
            self.addr = raw_str(d["k"], d["u"])
            if not d["mod"]:
                api.PyObject_Hash(self.addr)

    def release(self):
        if self.raw:
            api.Py_DecRef(self.addr)
            self.raw = False


def describe(r, arg_addr=None):
    if arg_addr is not None and r == arg_addr:
        return {"id": "same"}
    if r == EMPTY:
        return {"id": "empty"}
    k, u, _ = read(r)
    if len(u) == 1 and u[0] < 256 and r == id(chr(u[0])):
        return {"id": "latin1", "c": u[0]}
    return {"id": "new", "k": k, "u": u}


def obj_result(thunk, arg_addr=None):
    def go():
        r = thunk()
        try:
            return describe(r, arg_addr)
        finally:
            api.Py_DecRef(r)
    return common.py_result(go)


def sk_result(thunk):
    def go():
        r = thunk()
        try:
            k, u, _ = read(r)
            return {"k": k, "u": u}
        finally:
            api.Py_DecRef(r)
    return common.py_result(go)


# ---- generators ----

EDGE_CH = [0, 1, 0x41, 0x7F, 0x80, 0xE9, 0xFF, 0x100, 0x7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF,
           0xFFFD, 0xFFFF, 0x10000, 0x1F600, 0x10FFFF]
LONG_NAMES = ["A" * 99 + "\u00e9", "A" * 98 + "\u20ac", "A" * 97 + "\U0001F600", "B" * 100,
              "C" * 101, "x" * 300, "\u00e9" * 60, "\u4e2d" * 40, "\U0001F600" * 30, "plain"]
OTHER = {}


def other_obj(name):
    if name not in OTHER:
        if name in ("int", "NoneType", "bytes", "list"):
            OTHER[name] = {"int": 7, "NoneType": None, "bytes": b"ab", "list": [1]}[name]
        else:
            OTHER[name] = type(name, (), {})()
    return OTHER[name]


def gen_units(rng, k=None, n=None):
    if n is None:
        n = rng.choice([0, 1, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17])
    if k is None:
        k = rng.choice([0, 1, 2, 4])
    hi = MAXCHAR[k]
    pool = [c for c in EDGE_CH if c <= hi]
    out = []
    for _ in range(n):
        out.append(rng.choice(pool) if rng.random() < 0.6 else rng.randint(0, hi))
    return k, out


def gen_str(rng, allow_sub=True, k=None, n=None, mod=None):
    r = rng.random()
    k, u = gen_units(rng, k, n)
    if allow_sub and r < 0.15:
        return {"t": "str", "k": kind_of(u), "u": u, "exact": False, "mod": False}
    if r < 0.3 and kind_of(u) == k:
        return {"t": "str", "k": k, "u": u, "exact": True, "mod": False, "py": True}
    if r < 0.4:  # wider stored kind than needed
        k = max(k, kind_of(u))
    else:
        k = max(k, kind_of(u))
    m = rng.random() < 0.6 if mod is None else mod
    if not u or (len(u) == 1 and not m):
        m = False
    if not u:
        return {"t": "str", "k": 0, "u": [], "exact": True, "mod": False, "py": True}
    return {"t": "str", "k": k, "u": u, "exact": True, "mod": m}


def gen_other(rng):
    name = rng.choice(LONG_NAMES + ["int", "NoneType", "bytes", "list"])
    return {"t": "other", "tp": type(other_obj(name)).__name__, "_name": name}


def gen_arg(rng):
    return gen_other(rng) if rng.random() < 0.15 else gen_str(rng)


def limit(k):
    ss = 40 if k == 0 else 56
    return (SMAX - ss) // width(k) - 1


def gen_new(rng):
    mc = rng.choice([0, 1, 0x7F, 0x80, 0xFF, 0x100, 0xFFFF, 0x10000, 0xD800, 0x10FFFF, 0x110000,
                     0x110001, 2 ** 31, 2 ** 32 - 1, rng.randint(0, 2 ** 32 - 1), rng.randint(0, 0x10FFFF)])
    k = kind_of([min(mc, 0x10FFFF)])
    r = rng.random()
    if r < 0.4:
        size = rng.choice([0, 1, 2, 3, 7, 100, rng.randint(0, 3000)])
    elif r < 0.6:
        size = rng.choice([-1, -2, -2 ** 63, -rng.randint(1, 2 ** 63)])
    else:
        lim = limit(rng.choice([0, 1, 2, 4]) if rng.random() < 0.3 else k)
        size = rng.choice([lim, lim + 1, lim + 2, lim - 1, SMAX, SMAX - 1, 2 ** 48, 2 ** 62,
                           rng.randint(2 ** 48, SMAX)])
        size = min(size, SMAX)
    return {"mod": "unicodeobj", "fn": "capi_new", "size": size, "maxchar": mc}


def utf8_piece(rng):
    r = rng.random()
    if r < 0.4:
        return chr(rng.choice([c for c in EDGE_CH if c])).encode("utf-8", "surrogatepass")
    if r < 0.6:
        return bytes([rng.choice([0, 0x80, 0xC0, 0xC2, 0xE0, 0xED, 0xF0, 0xF4, 0xF5, 0xFF])])
    return b"ab"[: rng.randint(0, 2)]


def gen_fsas(rng):
    b = b"".join(utf8_piece(rng) for _ in range(rng.randint(0, 5)))
    r = rng.random()
    if r < 0.15:
        return {"mod": "unicodeobj", "fn": "capi_fsas", "b": None,
                "size": rng.choice([0, 0, 1, 5, -1, -2 ** 63, SMAX])}
    if r < 0.3:
        size = rng.choice([-1, -7, -2 ** 63])
    elif r < 0.42:  # refused before any byte is read
        size = rng.choice([SMAX, SMAX - 1, SMAX - 55, SMAX - rng.randint(0, 55)])
    else:
        size = rng.randint(0, len(b))
    return {"mod": "unicodeobj", "fn": "capi_fsas", "b": list(b), "size": size}


def gen_fs(rng):
    b = b"".join(utf8_piece(rng) for _ in range(rng.randint(0, 5)))
    return {"mod": "unicodeobj", "fn": "capi_fs", "b": list(b) + [0]}


def gen_fkad(rng):
    kind = rng.choice([1, 2, 4, 1, 2, 4, 0, 3, -1, 5, 8, 2 ** 31 - 1, -2 ** 31])
    w = kind if kind in (1, 2, 4) else rng.choice([1, 2, 4])
    hi = {1: 0xFF, 2: 0xFFFF, 4: 0x10FFFF}[w]
    n = rng.choice([0, 1, 1, 2, 3, 4, 5, 8, 9])
    pool = [c for c in EDGE_CH if c <= hi]
    b = [rng.choice(pool) if rng.random() < 0.7 else rng.randint(0, hi) for _ in range(n)]
    if w == 4 and b and rng.random() < 0.25:
        b[rng.randrange(n)] = rng.choice([0x110000, 0x110001, 0x7FFFFFFF, 0xFFFFFFFF])
    r = rng.random()
    size = rng.choice([-1, -2 ** 63]) if r < 0.1 else rng.randint(0, n)
    return {"mod": "unicodeobj", "fn": "capi_fkad", "kind": kind, "w": w, "b": b, "size": size}


def gen_fascii(rng):
    n = rng.randint(2, 12)
    s = [rng.choice([0, 0x41, 0x7F, rng.randint(0, 127)]) for _ in range(n)]
    a = rng.randint(0, n - 1)
    b = rng.randint(a + 1, n)
    if a == 0 and b == n:
        b -= 1
    return {"mod": "unicodeobj", "fn": "capi_fascii", "s": s, "a": a, "b": b}


def gen_copy(rng):
    return {"mod": "unicodeobj", "fn": rng.choice(["capi_copy", "capi_fobj"]), "a": gen_arg(rng)}


def gen_cc(rng):
    tk = rng.choice([0, 1, 2, 4])
    tn = rng.choice([0, 1, 2, 3, 4, 5, 8])
    if rng.random() < 0.08:
        to = gen_other(rng)
    else:
        to = gen_str(rng, k=tk, n=tn, mod=rng.random() < 0.85)
    frm = gen_other(rng) if rng.random() < 0.05 else gen_str(rng)
    flen = len(frm.get("u", []))
    tlen = len(to.get("u", []))

    def idx(n):
        r = rng.random()
        if r < 0.8:
            return rng.randint(0, n)
        return rng.choice([n + 1, -1, -2 ** 63, SMAX])
    hm = rng.choice([0, 1, 2, 3, rng.randint(0, 8), -1, -2 ** 63, SMAX])
    return {"mod": "unicodeobj", "fn": "capi_cc", "to": to, "ts": idx(tlen), "from": frm,
            "fs": idx(flen), "hm": hm}


def gen_asucs4(rng):
    s = gen_str(rng, mod=False)
    if rng.random() < 0.3:
        return {"mod": "unicodeobj", "fn": "capi_asucs4copy", "s": s}
    L = len(s["u"])
    n = rng.choice([0, 1, L, L + 1, L + 2, max(L - 1, 0), L + 5])
    size = rng.choice([n, n, rng.randint(0, n), -1, -2 ** 63]) if rng.random() < 0.9 else 0
    return {"mod": "unicodeobj", "fn": "capi_asucs4", "s": s, "n": n, "null": rng.random() < 0.08,
            "size": size, "cn": rng.choice([0, 1, 1, 2, -1])}


def gen_resize(rng):
    r = rng.random()
    if r < 0.05:
        p = "null"
    elif r < 0.1:
        p = "ptrnull"
    elif r < 0.17:
        p = gen_other(rng)
    else:
        p = gen_str(rng, mod=rng.random() < 0.6)
    L = len(p["u"]) if isinstance(p, dict) and p.get("t") == "str" else 3
    k = p["k"] if isinstance(p, dict) and p.get("t") == "str" else 0
    r = rng.random()
    if r < 0.7:
        length = rng.choice([0, 1, 2, L, L, L - 1, L + 1, L + 5, rng.randint(0, 40)])
        length = max(length, 0)
    elif r < 0.8:
        length = rng.choice([-1, -2 ** 63])
    else:
        lim = limit(k)
        length = rng.choice([lim, lim + 1, SMAX, 2 ** 48, 2 ** 62])
    return {"mod": "unicodeobj", "fn": "capi_resize", "p": p, "len": length}


def gen_l1(rng):
    c = rng.choice([0, 1, 0x41, 0x7F, 0x80, 0x81, 0xE9, 0xFE, 0xFF, rng.randint(0, 255)])
    return {"mod": "unicodeobj", "fn": "capi_l1", "c": c}


def gen_wsub(rng):
    s = gen_str(rng, n=rng.choice([2, 3, 4, 5, 6, 8, 9, 16, 17]))
    n = len(s["u"])
    while True:
        a = rng.randint(0, n - 1)
        b = rng.randint(a + 1, n)
        if (a, b) != (0, n):
            break
    return {"mod": "unicodeobj", "fn": "capi_wsub", "s": s, "a": a, "b": b}


def gen_adj(rng):
    k = rng.choice([1, 2, 4])
    lo = {1: 0x80, 2: 0x100, 4: 0x10000}[k]
    hi = MAXCHAR[k]
    old = rng.choice([c for c in EDGE_CH if lo <= c <= hi] + [rng.randint(lo, hi)])
    nk = rng.choice([x for x in (0, 1, 2) if x < k])
    new = rng.choice([c for c in EDGE_CH if c <= MAXCHAR[nk]] + [rng.randint(0, MAXCHAR[nk])])
    n = rng.choice([0, 1, 2, 3, 5, 8])
    units = []
    for _ in range(n):
        r = rng.random()
        if r < 0.3:
            units.append(old)
        else:
            mk = rng.choice([x for x in (0, 1, 2, 4) if x <= k])
            units.append(rng.choice([c for c in EDGE_CH if c <= MAXCHAR[mk]]))
    units.insert(rng.randint(0, len(units)), old)
    return {"mod": "unicodeobj", "fn": "capi_adj", "u": units, "old": old, "new": new}


def gen_askind(rng):
    k1 = rng.choice([2, 4])
    k2 = rng.choice([x for x in (0, 1, 2) if width(x) < k1])
    lo1 = {2: 0x100, 4: 0x10000}[k1]
    _, sub = gen_units(rng, k2, rng.choice([2, 3, 4, 5]))
    _, pre = gen_units(rng, rng.choice([0, 1, 2, 4]), rng.choice([0, 1, 2, 3, 5]))
    _, post = gen_units(rng, rng.choice([0, 1, 2, 4]), rng.choice([0, 1, 2, 3]))
    pre = [c for c in pre if c <= MAXCHAR[k1]]
    post = [c for c in post if c <= MAXCHAR[k1]]
    wide = rng.choice([c for c in EDGE_CH if lo1 <= c <= MAXCHAR[k1]])
    mid = sub if rng.random() < 0.6 else sub[:-1] + [sub[-1] ^ 1]
    s = pre + [wide] + mid + post if rng.random() < 0.5 else pre + mid + [wide] + post
    return {"mod": "unicodeobj", "fn": "capi_askind", "s": s, "sub": sub}


def gen_case(rng):
    r = rng.random()
    if r < 0.05:
        return gen_l1(rng)
    if r < 0.15:
        return gen_wsub(rng)
    if r < 0.21:
        return gen_adj(rng)
    if r < 0.27:
        return gen_askind(rng)
    r = rng.random()
    if r < 0.12:
        return gen_new(rng)
    if r < 0.22:
        return gen_fsas(rng)
    if r < 0.28:
        return gen_fs(rng)
    if r < 0.42:
        return gen_fkad(rng)
    if r < 0.46:
        return gen_fascii(rng)
    if r < 0.56:
        return gen_copy(rng)
    if r < 0.76:
        return gen_cc(rng)
    if r < 0.86:
        return gen_asucs4(rng)
    return gen_resize(rng)


def mkarg(d):
    return Arg(d)


# ---- running ----

def run_new(c):
    def go():
        r = api.PyUnicode_New(c["size"], c["maxchar"])
        if r == EMPTY:
            return {"id": "empty"}
        try:
            k, n, data = info(r)
            return {"id": "new", "k": k, "len": n, "nul": units_at(data, k, n, 1)[0]}
        finally:
            api.Py_DecRef(r)
    return common.py_result(go)


def run_cc(c):
    to = mkarg(c["to"])
    frm = mkarg(c["from"])
    try:
        res = common.py_result(lambda: api.PyUnicode_CopyCharacters(to.addr, c["ts"], frm.addr, c["fs"], c["hm"]))
        if c["to"]["t"] == "str":
            k, n, data = info(to.addr)
            after = units_at(data, k, 0, n)
        else:
            after = []
        return {"ok": {"r": res, "to": after}}
    finally:
        to.release()
        frm.release()


def run_asucs4(c):
    s = mkarg(c["s"])
    try:
        n = c["n"]
        buf = (ctypes.c_uint32 * max(n, 1))(*([0xAAAAAAAA] * max(n, 1)))
        target = None if c["null"] else ctypes.addressof(buf)
        res = common.py_result(lambda: api.PyUnicode_AsUCS4(s.addr, target, c["size"], c["cn"]) == ctypes.addressof(buf))
        return {"ok": {"r": res, "buf": [] if c["null"] else list(buf)[:n]}}
    finally:
        s.release()


def run_asucs4copy(c):
    s = mkarg(c["s"])
    try:
        out = {}

        def go():
            r = api.PyUnicode_AsUCS4Copy(s.addr)
            out["buf"] = list((ctypes.c_uint32 * (len(c["s"]["u"]) + 1)).from_address(r))
            api.PyMem_Free(r)
            return True
        res = common.py_result(go)
        return {"ok": {"r": res, "buf": out.get("buf", [])}}
    finally:
        s.release()


def run_resize(c):
    p = c["p"]
    if p == "null":
        return common.py_result(lambda: api.PyUnicode_Resize(None, c["len"]))
    if p == "ptrnull":
        slot = P(None)
        return common.py_result(lambda: api.PyUnicode_Resize(ctypes.byref(slot), c["len"]))
    a = mkarg(p)
    old = a.addr
    mod = p.get("t") == "str" and p["exact"] and p["mod"]
    extra = a.raw and not mod  # a raw string we keep alive to compare after a copy
    if not mod:
        api.Py_IncRef(old)  # the reference *p owns (a raw modifiable string gives ours)
    a.raw = False
    slot = P(old)

    def go():
        api.PyUnicode_Resize(ctypes.byref(slot), c["len"])
        new = slot.value
        k, n, data = info(new)
        if new == old and n == len(p["u"]):
            return {"id": "same"}
        if new == EMPTY:
            return {"id": "empty"}
        m = min(n, len(p["u"]))
        fresh = None if mod else True
        if not mod:
            k0, _, d0 = info(old)
            assert units_at(d0, k0, 0, len(p["u"])) == p["u"], "shared string changed"
        return {"id": "new", "k": k, "pre": units_at(data, k, 0, m), "len": n,
                "nul": units_at(data, k, n, 1)[0], "fresh": fresh}
    res = common.py_result(go)
    api.Py_DecRef(slot.value)
    if extra:
        api.Py_DecRef(old)
    return res


def slot_of(addr):
    for name, base, nxt, lo in (("ascii", id(chr(0)), id(chr(1)), 0), ("latin1", id(chr(128)), id(chr(129)), 128)):
        stride = nxt - base
        off = addr - base
        if stride > 0 and off >= 0 and off % stride == 0 and off // stride < 128:
            return name, off // stride
    return "other", 0


def run_l1(c):
    def go():
        r = bytes([c["c"]]).decode("latin-1")
        name, i = slot_of(id(r))
        k, u, _ = read(id(r))
        return {"slot": name, "i": i, "k": k, "u": u}
    return common.py_result(go)


def run_wsub(c):
    s = mkarg(c["s"])
    try:
        def go():
            w = api.PyUnicodeWriter_Create(0)
            api.PyUnicodeWriter_WriteSubstring(w, s.addr, c["a"], c["b"])
            r = api.PyUnicodeWriter_Finish(w)
            try:
                return describe(r)
            finally:
                api.Py_DecRef(r)
        return common.py_result(go)
    finally:
        s.release()


def run_adj(c):
    def go():
        s = "".join(map(chr, c["u"]))
        r = s.replace(chr(c["old"]), chr(c["new"]))
        k, u, _ = read(id(r))
        return {"k": k, "u": u}
    return common.py_result(go)


def run_askind(c):
    s = "".join(map(chr, c["s"]))
    sub = "".join(map(chr, c["sub"]))
    return common.py_result(lambda: s.find(sub))


def run_python(c):
    fn = c["fn"]
    if fn == "capi_l1":
        return run_l1(c)
    if fn == "capi_wsub":
        return run_wsub(c)
    if fn == "capi_adj":
        return run_adj(c)
    if fn == "capi_askind":
        return run_askind(c)
    if fn == "capi_new":
        return run_new(c)
    if fn == "capi_fsas":
        if c["b"] is None:
            return sk_result(lambda: api.PyUnicode_FromStringAndSize(None, c["size"]))
        buf = ctypes.create_string_buffer(bytes(c["b"]), len(c["b"]) + 1)
        return sk_result(lambda: api.PyUnicode_FromStringAndSize(ctypes.addressof(buf), c["size"]))
    if fn == "capi_fs":
        buf = ctypes.create_string_buffer(bytes(c["b"]), len(c["b"]))
        return sk_result(lambda: api.PyUnicode_FromString(ctypes.addressof(buf)))
    if fn == "capi_fkad":
        w = c["w"]
        buf = (CT[w] * max(len(c["b"]), 1))(*c["b"])
        return sk_result(lambda: api.PyUnicode_FromKindAndData(c["kind"], ctypes.addressof(buf), c["size"]))
    if fn == "capi_fascii":
        s = "".join(map(chr, c["s"]))

        def go():
            r = s[c["a"]:c["b"]]
            api.Py_IncRef(id(r))
            return id(r)
        return obj_result(go)
    if fn in ("capi_copy", "capi_fobj"):
        a = mkarg(c["a"])
        try:
            f = api._PyUnicode_Copy if fn == "capi_copy" else api.PyUnicode_FromObject
            return obj_result(lambda: f(a.addr), a.addr)
        finally:
            a.release()
    if fn == "capi_cc":
        return run_cc(c)
    if fn == "capi_asucs4":
        return run_asucs4(c)
    if fn == "capi_asucs4copy":
        return run_asucs4copy(c)
    if fn == "capi_resize":
        return run_resize(c)
    raise ValueError(fn)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
