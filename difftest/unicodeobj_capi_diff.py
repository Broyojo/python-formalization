"""Differential test, slices "capi", "capiw" and "capifs" of unicodeobj:
UO_SLICE=capi (the default): the str constructors, copies and resizes of the C API in
Objects/unicodeobject.c (lean/PyLean/UnicodeObj/CapiNew.lean);
UO_SLICE=capiw: the wchar_t and UTF-8 export functions and PyUnicodeWriter_WriteUCS4
(lean/PyLean/UnicodeObj/CapiWide.lean; fn names start with capiw_, listed below);
UO_SLICE=capifs: the filesystem-encoding functions with the UTF-8 codec and surrogateescape (the
test platform's configuration; lean/PyLean/UnicodeObj/CapiFs.lean; fn names start with capifs_);
vs. CPython, called through ctypes.pythonapi with typed arguments (c_ssize_t, c_uint32, c_int,
POINTER(c_ssize_t), c_int32 wchar_t arrays, c_void_p buffers and objects).

Usage: [UO_SLICE=capiw|capifs] python3 difftest/unicodeobj_capi_diff.py [--cases N] [--seed S]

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

fn of slice capiw (wchar_t is a signed 32-bit int on the test platform; a unit is passed as the
c_int32 with the same 32 bits as its Py_UCS4 value, so 0xFFFFFFFF is the wchar_t -1):
  capiw_fwc       PyUnicode_FromWideChar(buffer or NULL, size): sizes -1 (wcslen; every buffer
                  ends with a 0, and may hold others), -2, -2**63, 0, 1 and 0..len; NULL with 0, -1,
                  1, 5; units at every kind boundary, surrogates, 0x110000, 0x7FFFFFFF and the
                  negative wchar_t 0x80000000, 0xFFFFFFFF, alone and among others
  capiw_awc       PyUnicode_AsWideChar(obj or NULL, buffer or NULL, size): strings of every stored
                  kind, other objects; the buffer (len 0..len(s)+3, pre-filled with 0x12345) and
                  0 <= size <= len(buffer) (a negative size or one past the buffer is undefined
                  behaviour and not run); NULL buffer with any size, -2**63 included
  capiw_awcs      PyUnicode_AsWideCharString(obj or NULL, &size or NULL): U+0000 inside, NULL size
  capiw_u8        PyUnicode_AsUTF8AndSize(obj, &psize or NULL), the str fresh or with its UTF-8
                  cache asked for first (PyUnicode_AsUTF8, whose failure leaves no cache): the bytes
                  at the pointer up to and including the NUL, *psize (-1 after a failure, also
                  read when the call raises), surrogates, U+0000, other objects
  capiw_u8a       PyUnicode_AsUTF8(obj)
  capiw_nonul     _PyUnicode_AsUTF8NoNUL(obj)
  capiw_ucs4      PyUnicodeWriter_WriteUCS4(writer, units, size) after WriteStr of a prefix, then
                  Finish: sizes -1, -2**63, 0 and 0..len (never more than the array holds), units
                  at every kind boundary and, in 30% of the cases, above U+10FFFF (0x110000,
                  0x7FFFFFFF, 0xFFFFFFFF, random 32-bit), which a release build copies as they are

fn of slice capifs (results through py_object; the converters' variable *addr starts as a sentinel
bytes object, printed "old" when a call leaves it, and the converter's int result is read only on
success, since ctypes.pythonapi raises the set exception instead of returning 0):
  capifs_enc      PyUnicode_EncodeFSDefault(obj): strings with surrogates (U+DC80..U+DCFF, which
                  surrogateescape turns into bytes, and the others, which it refuses, alone, in runs
                  and mixed), U+0000, every UTF-8 length, the UTF-8 cache filled first; non-str
                  objects (TypeError of PyErr_BadArgument)
  capifs_osenc    os.fsencode(str)
  capifs_dec      PyUnicode_DecodeFSDefaultAndSize(buffer, size): valid and invalid UTF-8 (lone
                  continuation bytes, truncated sequences, overlongs, encoded surrogates, bytes
                  above 0xF4), NULs, sizes 0, 1, 0..len, negative, -2**63, and above
                  PY_SSIZE_T_MAX - 56 (MemoryError before reading)
  capifs_decz     PyUnicode_DecodeFSDefault(buffer): bytes after the first NUL are not read
  capifs_osdec    os.fsdecode(bytes)
  capifs_enc_nomem, capifs_dec_nomem, capifs_decz_nomem
                  the _testlimitedcapi wrappers of PyUnicode_EncodeFSDefault,
                  PyUnicode_DecodeFSDefaultAndSize and PyUnicode_DecodeFSDefault called by
                  _testcapi.call_with_nomemory(0, 0, ...): every allocation fails, so only the
                  singletons (b'', one byte, '', one ASCII character) come back and every other
                  input is MemoryError (the model's allocator fsAllFail)
  capifs_conv     PyUnicode_FSConverter(arg, &var) and
  capifs_fsdec    PyUnicode_FSDecoder(arg, &var): arg NULL (cleanup: var holds a strong reference
                  to a bytes object, released and set to NULL, result 1), str and bytes (exact and
                  subclass, NULs, surrogates), objects whose class has no __fspath__, __fspath__ =
                  None, a property __fspath__ that raises, or a __fspath__ that raises ValueError or
                  returns a str, bytes (exact or subclass) or another object; class names with
                  dots and longer than 200 bytes; the stored object's type, value and identity
                  (the argument, what __fspath__ returned, or new)
"""

import ctypes
import os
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
SLICE = os.environ.get("UO_SLICE", "capi")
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
    if SLICE == "capiw":
        return gen_capiw(rng)
    if SLICE == "capifs":
        return gen_capifs(rng)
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
    if c["fn"].startswith("capifs_"):
        return run_capifs(c)
    fn = c["fn"]
    if fn.startswith("capiw_"):
        return run_capiw(c)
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


# ---- slice capiw: wchar_t and UTF-8 export, PyUnicodeWriter_WriteUCS4 ----

SS_P = ctypes.POINTER(SS)
api.PyUnicode_FromWideChar.argtypes = [P, SS]
api.PyUnicode_FromWideChar.restype = P
api.PyUnicode_AsWideChar.argtypes = [P, P, SS]
api.PyUnicode_AsWideChar.restype = SS
api.PyUnicode_AsWideCharString.argtypes = [P, SS_P]
api.PyUnicode_AsWideCharString.restype = P
api.PyUnicode_AsUTF8AndSize.argtypes = [P, SS_P]
api.PyUnicode_AsUTF8AndSize.restype = P
api.PyUnicode_AsUTF8.argtypes = [P]
api.PyUnicode_AsUTF8.restype = P
api._PyUnicode_AsUTF8NoNUL.argtypes = [P]
api._PyUnicode_AsUTF8NoNUL.restype = P
api.PyUnicodeWriter_WriteStr.argtypes = [P, P]
api.PyUnicodeWriter_WriteStr.restype = ctypes.c_int
api.PyUnicodeWriter_WriteUCS4.argtypes = [P, P, SS]
api.PyUnicodeWriter_WriteUCS4.restype = ctypes.c_int

W_EDGE = [0, 1, 0x41, 0x7F, 0x80, 0xFF, 0x100, 0xFFFF, 0x10000, 0x10FFFF, 0xD800, 0xDC80, 0xDFFF,
          0x110000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]
FILL = 0x12345


def s32(v):
    return ((v + 2 ** 31) % 2 ** 32) - 2 ** 31


def warr(units):
    return (ctypes.c_int32 * max(len(units), 1))(*[s32(v) for v in units])


def read_w(addr, n):
    if n <= 0:
        return []
    return [v % 2 ** 32 for v in (ctypes.c_int32 * n).from_address(addr)]


def gen_wunits(rng, n, valid=False):
    out = []
    for _ in range(n):
        r = rng.random()
        if r < 0.5:
            v = rng.choice(W_EDGE)
        elif r < 0.7:
            v = rng.randint(0, 0x7F)
        elif r < 0.85:
            v = rng.randint(0, 0x10FFFF)
        else:
            v = rng.randint(0, 2 ** 32 - 1)
        if valid and v > 0x10FFFF:
            v = rng.choice([0x41, 0xE9, 0x20AC, 0x1F600])
        out.append(v)
    return out


def gen_canon_str(rng):
    _, u = gen_units(rng)
    if rng.random() < 0.15:
        u = u + [0] + u[:2]
    return u


def gen_capiw(rng):
    r = rng.random()
    if r < 0.22:
        if rng.random() < 0.08:
            return {"mod": "unicodeobj", "fn": "capiw_fwc", "b": None,
                    "size": rng.choice([0, -1, 1, 5])}
        n = rng.choice([0, 1, 1, 2, 3, 4, 5, 8, 17])
        units = gen_wunits(rng, n)
        if rng.random() < 0.6:
            units = [v if v != 0 else 0x41 for v in units]
        b = units + [0] + gen_wunits(rng, rng.choice([0, 1, 2]))
        size = rng.choice([-1, -1, -1, rng.randint(0, len(b)), rng.randint(0, len(b)), 0, 1,
                           -2, -(2 ** 63)])
        if size > len(b):
            size = len(b)
        return {"mod": "unicodeobj", "fn": "capiw_fwc", "b": b, "size": size}
    if r < 0.42:
        obj = None if rng.random() < 0.05 else gen_arg(rng)
        if rng.random() < 0.15:
            return {"mod": "unicodeobj", "fn": "capiw_awc", "obj": obj, "w": None,
                    "size": rng.choice([0, -1, 5, -(2 ** 63), SMAX])}
        n = len(obj["u"]) if obj and obj["t"] == "str" else 3
        blen = rng.randint(0, n + 3)
        size = rng.choice([0, blen, rng.randint(0, blen), min(n, blen), min(n + 1, blen)])
        return {"mod": "unicodeobj", "fn": "capiw_awc", "obj": obj, "w": blen, "size": size}
    if r < 0.55:
        obj = None if rng.random() < 0.05 else gen_arg(rng)
        if obj and obj["t"] == "str" and rng.random() < 0.3:
            obj = dict(obj, u=obj["u"] + [0] + obj["u"][:1], k=max(obj["k"], kind_of(obj["u"])))
            obj["py"] = False
            if not obj["exact"]:
                obj["k"] = kind_of(obj["u"])
        return {"mod": "unicodeobj", "fn": "capiw_awcs", "obj": obj, "psize": rng.random() < 0.5}
    if r < 0.85:
        fn = rng.choice(["capiw_u8", "capiw_u8", "capiw_u8a", "capiw_nonul"])
        if rng.random() < 0.1:
            return {"mod": "unicodeobj", "fn": fn, "s": None,
                    "_name": rng.choice(LONG_NAMES + ["int", "NoneType", "bytes"]),
                    "filled": False, "psize": rng.random() < 0.5}
        return {"mod": "unicodeobj", "fn": fn, "s": gen_canon_str(rng),
                "filled": rng.random() < 0.4, "psize": rng.random() < 0.5}
    _, pre = gen_units(rng)
    pre = [c for c in pre if not 0xD800 <= c <= 0xDFFF]
    n = rng.choice([0, 1, 2, 3, 5, 8])
    units = gen_wunits(rng, n, valid=rng.random() < 0.7)
    size = rng.choice([n, n, rng.randint(0, n), 0, -1, -(2 ** 63)])
    return {"mod": "unicodeobj", "fn": "capiw_ucs4", "pre": pre, "u": units, "size": size}


def u8_obj(c):
    if c["s"] is None:
        return other_obj(c["_name"])
    s = "".join(map(chr, c["s"]))
    if c["filled"]:
        try:
            api.PyUnicode_AsUTF8(id(s))
        except UnicodeEncodeError:
            pass
    return s


def run_u8(c):
    obj = u8_obj(c)
    addr = id(obj)
    fn = c["fn"]
    psize = SS(7777)
    try:
        if fn == "capiw_u8":
            r = api.PyUnicode_AsUTF8AndSize(addr, ctypes.byref(psize) if c["psize"] else None)
        elif fn == "capiw_u8a":
            r = api.PyUnicode_AsUTF8(addr)
        else:
            r = api._PyUnicode_AsUTF8NoNUL(addr)
        n = SS(0)
        r2 = api.PyUnicode_AsUTF8AndSize(addr, ctypes.byref(n))
        res = {"ok": list(ctypes.string_at(r, n.value + 1)), "same": r == r2}
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": str(e)}
    out = {"r": res}
    if fn == "capiw_u8":
        out["psize"] = psize.value if c["psize"] else None
    return {"ok": out}


def run_capiw(c):
    fn = c["fn"]
    if fn == "capiw_fwc":
        if c["b"] is None:
            return sk_result(lambda: api.PyUnicode_FromWideChar(None, c["size"]))
        buf = warr(c["b"])
        return sk_result(lambda: api.PyUnicode_FromWideChar(ctypes.addressof(buf), c["size"]))
    if fn == "capiw_awc":
        a = mkarg(c["obj"]) if c["obj"] else None
        try:
            addr = a.addr if a else None
            if c["w"] is None:
                return common.py_result(lambda: {"r": api.PyUnicode_AsWideChar(addr, None, c["size"]),
                                                 "buf": []})
            buf = warr([FILL] * c["w"])

            def go():
                r = api.PyUnicode_AsWideChar(addr, ctypes.addressof(buf), c["size"])
                return {"r": r, "buf": read_w(ctypes.addressof(buf), c["w"])}
            return common.py_result(go)
        finally:
            if a:
                a.release()
    if fn == "capiw_awcs":
        a = mkarg(c["obj"]) if c["obj"] else None
        try:
            addr = a.addr if a else None
            n = len(c["obj"]["u"]) if c["obj"] and c["obj"]["t"] == "str" else 0
            sz = SS(7777)

            def go():
                r = api.PyUnicode_AsWideCharString(addr, ctypes.byref(sz) if c["psize"] else None)
                try:
                    return {"buf": read_w(r, n + 1), "size": sz.value if c["psize"] else None}
                finally:
                    api.PyMem_Free(r)
            return common.py_result(go)
        finally:
            if a:
                a.release()
    if fn in ("capiw_u8", "capiw_u8a", "capiw_nonul"):
        return run_u8(c)
    if fn == "capiw_ucs4":
        pre = "".join(map(chr, c["pre"]))
        buf = (ctypes.c_uint32 * max(len(c["u"]), 1))(*c["u"])

        def go():
            w = api.PyUnicodeWriter_Create(0)
            api.PyUnicodeWriter_WriteStr(w, id(pre))
            try:
                rv = api.PyUnicodeWriter_WriteUCS4(w, ctypes.addressof(buf), c["size"])
            except Exception as e:
                rv = {"exc": type(e).__name__, "msg": str(e)}
            r = api.PyUnicodeWriter_Finish(w)
            try:
                k, u, _ = read(r)
                return {"rv": rv, "k": k, "u": u}
            finally:
                api.Py_DecRef(r)
        return common.py_result(go)
    raise ValueError(fn)



# ---- slice capifs: filesystem encoding ----

PO = ctypes.py_object
api.PyUnicode_EncodeFSDefault.argtypes = [P]
api.PyUnicode_EncodeFSDefault.restype = PO
api.PyUnicode_DecodeFSDefaultAndSize.argtypes = [P, SS]
api.PyUnicode_DecodeFSDefaultAndSize.restype = PO
api.PyUnicode_DecodeFSDefault.argtypes = [P]
api.PyUnicode_DecodeFSDefault.restype = PO
api.PyUnicode_FSConverter.argtypes = [P, ctypes.POINTER(P)]
api.PyUnicode_FSConverter.restype = ctypes.c_int
api.PyUnicode_FSDecoder.argtypes = [P, ctypes.POINTER(P)]
api.PyUnicode_FSDecoder.restype = ctypes.c_int

FS_CH = [0, 0x41, 0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF, 0xD800, 0xDBFF,
         0xDC00, 0xDC7F, 0xDC80, 0xDCFF, 0xDD00, 0xDFFF, 0x20AC, 0x1F600]
FS_BYTES = [0x00, 0x41, 0x7F, 0x80, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0, 0xF4,
            0xF5, 0xFF, 0xA0, 0x9F, 0x90, 0x8F]
FS_NAMES = ["Path", "a.b.Path", "x.", ".", "pkg.mod.\u00e9" + "P" * 3] + LONG_NAMES[:6] + \
    ["q." + "D" * 250]


class FsStr(str):
    pass


class FsBytes(bytes):
    pass


SENTINEL = b"\x00sentinel"


def gen_fs_units(rng):
    n = rng.choice([0, 1, 1, 2, 3, 4, 6, 10])
    out = []
    for _ in range(n):
        r = rng.random()
        if r < 0.5:
            out.append(rng.choice(FS_CH))
        elif r < 0.7:
            out.append(rng.randint(0xDC80, 0xDCFF))
        elif r < 0.85:
            out.append(rng.randint(0x20, 0x7E))
        else:
            out.append(rng.randint(0, 0x10FFFF))
    if rng.random() < 0.6:
        out = [c for c in out if c != 0]
    return out


def gen_fs_bytes(rng, nul=None):
    n = rng.choice([0, 1, 1, 2, 3, 4, 5, 8, 12])
    out = []
    for _ in range(n):
        r = rng.random()
        if r < 0.3:
            out.append(rng.choice(FS_BYTES))
        elif r < 0.5:
            out += list("".join(map(chr, gen_fs_units(rng))).encode("utf-8", "surrogatepass"))
        elif r < 0.75:
            out.append(rng.randint(0x20, 0x7E))
        else:
            out.append(rng.randint(0, 255))
    if nul is False or (nul is None and rng.random() < 0.6):
        out = [b for b in out if b != 0]
    return out


def gen_sb(rng):
    if rng.random() < 0.5:
        return {"t": "str", "u": gen_fs_units(rng), "exact": rng.random() < 0.7,
                "filled": rng.random() < 0.3}
    return {"t": "bytes", "b": gen_fs_bytes(rng), "exact": rng.random() < 0.7}


def gen_fs_arg(rng):
    r = rng.random()
    if r < 0.5:
        return gen_sb(rng)
    look = rng.choice(["missing", "none", "raise", "call", "call", "call", "call"])
    d = {"t": "obj", "name": rng.choice(FS_NAMES), "look": look}
    if look == "call":
        r2 = rng.random()
        if r2 < 0.15:
            d["call"] = {"t": "raise"}
        elif r2 < 0.35:
            d["call"] = {"t": "other",
                         "name": rng.choice(FS_NAMES + ["int", "NoneType", "list"])}
        else:
            d["call"] = gen_sb(rng)
    return d


def gen_capifs_nomem(rng):
    k = rng.choice(["enc", "dec", "decz"])
    if k == "enc":
        u = gen_fs_units(rng)
        if rng.random() < 0.4:
            u = u[:1]
        return {"mod": "unicodeobj", "fn": "capifs_enc_nomem", "s": u,
                "filled": rng.random() < 0.3}
    if k == "dec":
        b = gen_fs_bytes(rng)
        if rng.random() < 0.3:
            b = b[:1]
        size = rng.choice([len(b), len(b), rng.randint(0, len(b)), 0, 1 if b else 0, -1])
        return {"mod": "unicodeobj", "fn": "capifs_dec_nomem", "b": b, "size": size}
    pre = gen_fs_bytes(rng, nul=False)
    if rng.random() < 0.4:
        pre = pre[:1]
    return {"mod": "unicodeobj", "fn": "capifs_decz_nomem", "b": pre + [0] + gen_fs_bytes(rng)}


def gen_capifs(rng):
    if rng.random() < 0.12:
        return gen_capifs_nomem(rng)
    r = rng.random()
    if r < 0.18:
        if rng.random() < 0.06:
            return {"mod": "unicodeobj", "fn": "capifs_enc", "s": None, "filled": False,
                    "_name": rng.choice(["int", "bytes", "NoneType"])}
        return {"mod": "unicodeobj", "fn": "capifs_enc", "s": gen_fs_units(rng),
                "filled": rng.random() < 0.3}
    if r < 0.24:
        return {"mod": "unicodeobj", "fn": "capifs_osenc", "s": gen_fs_units(rng), "filled": False}
    if r < 0.44:
        b = gen_fs_bytes(rng)
        size = rng.choice([len(b), len(b), rng.randint(0, len(b)), 0, 1 if b else 0, -1,
                           -(2 ** 63), SMAX, SMAX - 55, SMAX - 56 + 1])
        if 0 <= size <= SMAX - 56 and size > len(b):
            size = len(b)
        return {"mod": "unicodeobj", "fn": "capifs_dec", "b": b, "size": size}
    if r < 0.52:
        return {"mod": "unicodeobj", "fn": "capifs_decz",
                "b": gen_fs_bytes(rng) + [0] + gen_fs_bytes(rng)}
    if r < 0.58:
        return {"mod": "unicodeobj", "fn": "capifs_osdec", "b": gen_fs_bytes(rng)}
    fn = rng.choice(["capifs_conv", "capifs_fsdec"])
    arg = None if rng.random() < 0.05 else gen_fs_arg(rng)
    return {"mod": "unicodeobj", "fn": fn, "arg": arg}


def fs_sb(d):
    if d["t"] == "str":
        s = "".join(map(chr, d["u"]))
        s = s if d["exact"] else FsStr(s)
        if d["filled"]:
            try:
                api.PyUnicode_AsUTF8(id(s))
            except UnicodeEncodeError:
                pass
        return s
    b = bytes(d["b"])
    return b if d["exact"] else FsBytes(b)


def fs_err(self):
    raise ValueError("boom")


def fs_obj(d):
    """The argument object and the object its __fspath__ returns (or None)."""
    if d["t"] != "obj":
        return fs_sb(d), None
    look, ret, ns = d["look"], None, {}
    if look == "none":
        ns["__fspath__"] = None
    elif look == "raise":
        ns["__fspath__"] = property(lambda self: fs_err(self))
    elif look == "call":
        c = d["call"]
        if c["t"] == "raise":
            ns["__fspath__"] = fs_err
        else:
            ret = other_obj(c["name"]) if c["t"] == "other" else fs_sb(c)
            ns["__fspath__"] = lambda self: ret
    return type(d["name"], (), ns)(), ret


def fs_slot(v, arg, ret):
    if v is None:
        return None
    if v == id(SENTINEL):
        return "old"
    o = ctypes.cast(v, PO).value
    src = "arg" if v == id(arg) else "ret" if ret is not None and v == id(ret) else "new"
    try:
        if isinstance(o, str):
            return {"t": "str", "u": [ord(ch) for ch in o], "exact": type(o) is str, "src": src}
        return {"t": "bytes", "b": list(o), "exact": type(o) is bytes, "src": src}
    finally:
        api.Py_DecRef(v)


def run_capifs_nomem(c):
    import _testcapi
    import _testlimitedcapi
    nomem = _testcapi.call_with_nomemory
    fn = c["fn"]
    if fn == "capifs_enc_nomem":
        obj = fs_sb({"t": "str", "u": c["s"], "exact": True, "filled": c["filled"]})
        return common.py_result(
            lambda: list(nomem(0, 0, _testlimitedcapi.unicode_encodefsdefault, obj)))
    data = bytes(c["b"])

    def go():
        if fn == "capifs_dec_nomem":
            r = nomem(0, 0, _testlimitedcapi.unicode_decodefsdefaultandsize, data, c["size"])
        else:
            r = nomem(0, 0, _testlimitedcapi.unicode_decodefsdefault, data)
        k, u, _ = read(id(r))
        return {"k": k, "u": u}
    return common.py_result(go)


def run_capifs(c):
    fn = c["fn"]
    if fn.endswith("_nomem"):
        return run_capifs_nomem(c)
    if fn in ("capifs_enc", "capifs_osenc"):
        obj = other_obj(c["_name"]) if c["s"] is None else fs_sb(
            {"t": "str", "u": c["s"], "exact": True, "filled": c["filled"]})
        if fn == "capifs_osenc":
            return common.py_result(lambda: list(os.fsencode(obj)))
        return common.py_result(lambda: list(api.PyUnicode_EncodeFSDefault(id(obj))))
    if fn == "capifs_osdec":
        return common.py_result(lambda: [ord(ch) for ch in os.fsdecode(bytes(c["b"]))])
    if fn in ("capifs_dec", "capifs_decz"):
        buf = ctypes.create_string_buffer(bytes(c["b"]), max(len(c["b"]), 1))

        def go():
            if fn == "capifs_dec":
                r = api.PyUnicode_DecodeFSDefaultAndSize(ctypes.addressof(buf), c["size"])
            else:
                r = api.PyUnicode_DecodeFSDefault(ctypes.addressof(buf))
            k, u, _ = read(id(r))
            return {"k": k, "u": u}
        return common.py_result(go)
    conv = api.PyUnicode_FSConverter if fn == "capifs_conv" else api.PyUnicode_FSDecoder
    if c["arg"] is None:
        held = bytes([7, len(KEEP) % 256]) * 3
        api.Py_IncRef(id(held))
        var = P(id(held))
        code = conv(None, ctypes.byref(var))
        return {"ok": {"code": code, "slot": fs_slot(var.value, None, None)}}
    arg, ret = fs_obj(c["arg"])
    var = P(id(SENTINEL))
    try:
        code = conv(id(arg), ctypes.byref(var))
        out = {"code": code}
    except Exception as e:
        out = {"exc": [type(e).__name__, str(e)]}
    out["slot"] = fs_slot(var.value, arg, ret)
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
