"""Differential test, slice "misc" of unicodeobj (lean/PyLean/UnicodeObj/MiscKind.lean,
InternMisc.lean, DedentObj.lean, LocaleCodec.lean; fn names start with misc_), vs. CPython through
ctypes.pythonapi and subprocesses.

Usage: python3 difftest/unicodeobj_misc_diff.py [--cases N] [--seed S]

fn:
  misc_kind    PyUnicode_KIND(op): strings of every stored kind, also wider than their characters
               (PyUnicode_New(n, 0xff / 0xffff / 0x10ffff) filled with narrower units), str
               subclass instances, other objects (TypeError 'expect str, got <qualified name>':
               builtins, a class of this script, classes of other modules); the kind as returned
  misc_data    PyUnicode_DATA(op): the units at the returned pointer, in the stored width, and the
               NUL after them
  misc_intern  a sequence of operations on one interpreter: new exact strings (fresh texts, Latin-1
               singletons, statically allocated names), subclass instances, other objects,
               PyUnicode_InternInPlace (mortal), PyUnicode_InternImmortal,
               PyUnicode_InternFromString (valid and invalid UTF-8), _PyUnicode_InternInPlace(interp,
               &p), and _PyUnicode_FromId(&id) on a few _Py_Identifier structs (each used up to
               several times; valid and invalid UTF-8; static names). For every operation the
               change of sys.getunicodeinternedsize() and of
               sys.getunicodeinternedsize(_only_immortal=True) across the call, and for
               _PyUnicode_FromId the identifier's index relative to the first one the case assigned;
               at the end, for each handle, the first handle that is the same object and
               sys._is_interned / sys._is_immortal
  misc_dedent  _PyUnicode_Dedent through `python -I -S -c CMD` (pymain_run_command, which appends
               '\\n'): CMD is a raw string literal assigned on its first line and printed on its
               last, with every non-blank line indented by a common margin W (spaces and tabs,
               possibly empty) plus extra whitespace, blank lines of spaces and tabs of any length,
               and form feeds, non-ASCII and astral characters; the program prints the literal's
               characters after dedent. Some commands carry bytes that are invalid UTF-8 (lone
               surrogates after the command-line decoding, alone or in runs, anywhere including
               the margin and the first line): the UnicodeEncodeError on the last stderr line
  misc_locale  PyUnicode_DecodeLocaleAndSize(str, len, errors), PyUnicode_DecodeLocale(str, errors)
               and PyUnicode_EncodeLocale(unicode, errors) under LC_CTYPE C (ASCII), C.utf8 and an
               ISO-8859-1 locale built with localedef; errors NULL, "strict", "surrogateescape",
               "replace", "": invalid and truncated UTF-8, encoded surrogates, bytes above 0x7F,
               embedded NULs, len short of the NUL; strings with U+DC80..U+DCFF, other surrogates,
               U+0000, characters each locale cannot encode, a subclass and a non-str
"""

import atexit
import collections
import ctypes
import fractions
import locale
import os
import shutil
import subprocess
import sys
import tempfile

import common

api = ctypes.pythonapi
P = ctypes.c_void_p
SS = ctypes.c_ssize_t
PO = ctypes.py_object

api.PyUnicode_New.argtypes = [SS, ctypes.c_uint32]
api.PyUnicode_New.restype = PO
api.PyUnicode_KIND.argtypes = [PO]
api.PyUnicode_KIND.restype = ctypes.c_int
api.PyUnicode_DATA.argtypes = [PO]
api.PyUnicode_DATA.restype = P
api.Py_IncRef.argtypes = [PO]
api.Py_IncRef.restype = None
api.PyUnicode_InternInPlace.argtypes = [ctypes.POINTER(PO)]
api.PyUnicode_InternInPlace.restype = None
api.PyUnicode_InternImmortal.argtypes = [ctypes.POINTER(PO)]
api.PyUnicode_InternImmortal.restype = None
api._PyUnicode_InternInPlace.argtypes = [P, ctypes.POINTER(PO)]
api._PyUnicode_InternInPlace.restype = None
api.PyInterpreterState_Get.argtypes = []
api.PyInterpreterState_Get.restype = P
api.PyUnicode_InternFromString.argtypes = [ctypes.c_char_p]
api.PyUnicode_InternFromString.restype = PO
api._PyUnicode_FromId.restype = PO
api.PyUnicode_DecodeLocaleAndSize.argtypes = [P, SS, ctypes.c_char_p]
api.PyUnicode_DecodeLocaleAndSize.restype = PO
api.PyUnicode_DecodeLocale.argtypes = [P, ctypes.c_char_p]
api.PyUnicode_DecodeLocale.restype = PO
api.PyUnicode_EncodeLocale.argtypes = [PO, ctypes.c_char_p]
api.PyUnicode_EncodeLocale.restype = PO

INTERP = api.PyInterpreterState_Get()
CT = {1: ctypes.c_uint8, 2: ctypes.c_uint16, 4: ctypes.c_uint32}


class Ident(ctypes.Structure):
    _fields_ = [("string", ctypes.c_char_p), ("index", SS), ("mutex", ctypes.c_uint8)]


api._PyUnicode_FromId.argtypes = [ctypes.POINTER(Ident)]


class MiscSub(str):
    pass


class MiscOther:
    pass


def cps(s):
    return [ord(ch) for ch in s]


def width(k):
    return 1 if k == 0 else k


def info(addr):
    st = ctypes.c_uint32.from_address(addr + 32).value
    k, compact, ascii_ = (st >> 2) & 7, (st >> 5) & 1, (st >> 6) & 1
    if compact:
        data = addr + (40 if ascii_ else 56)
    else:
        data = ctypes.c_void_p.from_address(addr + 56).value
    return (0 if ascii_ else k), data


# ---- kind / data ----

KIND_MAX = {0: 0x7F, 1: 0xFF, 2: 0xFFFF, 4: 0x10FFFF}
# %T is the fully qualified name, which leaves out the builtins and __main__ modules
OTHERS = [(5, "int"), (b"ab", "bytes"), (None, "NoneType"), (MiscOther(), "MiscOther"),
          ([1], "list"), (3.5, "float"), (collections.OrderedDict(), "collections.OrderedDict"),
          (fractions.Fraction(1, 3), "fractions.Fraction")]


def rand_units(rng, top, n):
    pools = [range(0, 0x80), range(0x80, 0x100), range(0x100, 0xD800), range(0xD800, 0xE000),
             range(0xE000, 0x10000), range(0x10000, 0x110000)]
    pools = [p for p in pools if p[0] <= top]
    return [min(rng.choice(rng.choice(pools)), top) for _ in range(n)]


def gen_kind(rng):
    fn = rng.choice(["misc_kind", "misc_data"])
    r = rng.random()
    if r < 0.15:
        i = rng.randrange(len(OTHERS))
        return {"mod": "unicodeobj", "fn": fn, "a": {"t": "other", "n": OTHERS[i][1]}, "_o": i}
    k = rng.choice([0, 1, 2, 4])
    n = rng.choice([0, 1, 2, 3, 8, rng.randint(0, 40)])
    sub = r < 0.3
    if sub:
        u = rand_units(rng, 0x10FFFF, n)
        kk = 0 if max(u, default=0) < 128 else 1 if max(u) < 256 else 2 if max(u) < 65536 else 4
        return {"mod": "unicodeobj", "fn": fn, "a": {"t": "str", "k": kk, "u": u, "exact": False}}
    u = rand_units(rng, KIND_MAX[k], n)
    if n == 0:
        k = 0
    return {"mod": "unicodeobj", "fn": fn, "a": {"t": "str", "k": k, "u": u, "exact": True}}


def make_str(a):
    if not a["exact"]:
        return MiscSub("".join(map(chr, a["u"])))
    u, k = a["u"], a["k"]
    if not u:
        return ""
    s = api.PyUnicode_New(len(u), KIND_MAX[k])
    kk, data = info(id(s))
    arr = (CT[width(kk)] * len(u)).from_address(data)
    for i, x in enumerate(u):
        arr[i] = x
    return s


def run_kind(c):
    a = c["a"]
    obj = OTHERS[c["_o"]][0] if a["t"] == "other" else make_str(a)
    if c["fn"] == "misc_kind":
        return common.py_result(lambda: api.PyUnicode_KIND(obj))

    def go():
        p = api.PyUnicode_DATA(obj)
        k, _ = info(id(obj))
        n = len(obj)
        return list((CT[width(k)] * (n + 1)).from_address(p))
    return common.py_result(go)


# ---- interning ----

STATICS = ["__init__", "__name__", "__dict__"]
SUFFIX = ["", "", "\xe9", "€", "\U0001f600"]


def gen_intern(rng):
    token = "m" + format(rng.getrandbits(64), "x")
    texts = [token + rng.choice(SUFFIX) for _ in range(2)] + [token, "€" + token[1:]]
    texts += [rng.choice(STATICS), rng.choice(["", "a", "\xe9", "\xff"])]
    ids = []
    for _ in range(rng.randint(1, 3)):
        r = rng.random()
        if r < 0.6:
            ids.append(list(rng.choice(texts[:4]).encode()))
        elif r < 0.75:
            ids.append(list(rng.choice(STATICS).encode()))
        elif r < 0.85:
            ids.append(list(token.encode() + b"\xc3"))
        else:
            ids.append(list(rng.choice(["a", "\xe9", ""]).encode()))
    ops, n = [], 0
    for _ in range(rng.randint(1, 12)):
        r = rng.random()
        if n == 0 or r < 0.25:
            ops.append({"op": "new", "s": cps(rng.choice(texts))})
        elif r < 0.32:
            ops.append({"op": "sub", "s": cps(rng.choice(texts))})
        elif r < 0.35:
            ops.append({"op": "other"})
        elif r < 0.47:
            ops.append({"op": "mortal", "h": rng.randrange(n)})
        elif r < 0.55:
            ops.append({"op": "immortal", "h": rng.randrange(n)})
        elif r < 0.72:
            ops.append({"op": "priv", "h": rng.randrange(n)})
        elif r < 0.8:
            b = rng.choice([rng.choice(texts).encode(), b"\xff", token.encode() + b"\xc3"])
            ops.append({"op": "fromstring", "s": list(b)})
            if b == b"\xff" or b.endswith(b"\xc3"):
                n -= 1
        else:
            k = rng.randrange(len(ids))
            ops.append({"op": "fromid", "id": k})
            if bytes(ids[k]).endswith(b"\xc3"):
                n -= 1
        n += 1
    cands = set()
    for t in texts:
        cands.add(t)
    for b in ids:
        try:
            cands.add(bytes(b).decode())
        except UnicodeDecodeError:
            pass
    return {"mod": "unicodeobj", "fn": "misc_intern", "statics": [cps(s) for s in STATICS],
            "ids": ids, "cands": sorted(cps(t) for t in cands), "ops": ops}


def sizes():
    return sys.getunicodeinternedsize(), sys.getunicodeinternedsize(_only_immortal=True)


def new_str(s):
    return "".join(list(s)) if len(s) != 1 else chr(ord(s))


def inplace(f, x, priv):
    p = PO(x)
    api.Py_IncRef(x)  # the call steals one reference; what it leaves in p is never released
    s0 = sizes()
    if priv:
        f(INTERP, ctypes.byref(p))
    else:
        f(ctypes.byref(p))
    s1 = sizes()
    return p.value, s0, s1


def run_intern(c):
    hs, rs = [], []
    idents = [Ident(bytes(b), -1, 0) for b in c["ids"]]
    keep = [i.string for i in idents]
    base = [None]
    for op in c["ops"]:
        k = op["op"]
        extra = None
        res = {"ok": None}
        if k in ("new", "sub", "other"):
            s0 = sizes()
            hs.append(new_str("".join(map(chr, op["s"]))) if k == "new" else
                      MiscSub("".join(map(chr, op["s"]))) if k == "sub" else MiscOther())
            s1 = sizes()
        elif k in ("mortal", "immortal", "priv"):
            f = {"mortal": api.PyUnicode_InternInPlace, "immortal": api.PyUnicode_InternImmortal,
                 "priv": api._PyUnicode_InternInPlace}[k]
            v, s0, s1 = inplace(f, hs[op["h"]], k == "priv")
            hs.append(v)
        elif k == "fromstring":
            arg = bytes(op["s"])
            s0 = sizes()
            res = common.py_result(lambda: api.PyUnicode_InternFromString(arg))
            s1 = sizes()
            if "ok" in res:
                hs.append(res["ok"])
                res = {"ok": None}
        else:
            ident = idents[op["id"]]
            s0 = sizes()
            res = common.py_result(lambda: api._PyUnicode_FromId(ctypes.byref(ident)))
            s1 = sizes()
            if base[0] is None:
                base[0] = ident.index
            extra = ident.index - base[0]
            if "ok" in res:
                hs.append(res["ok"])
                res = {"ok": None}
        rs.append([res, s1[0] - s0[0], s1[1] - s0[1], extra])
    del keep

    def is_interned(x):
        return sys._is_interned(x) if isinstance(x, str) else False

    def show(x):
        first = next(i for i, y in enumerate(hs) if y is x)
        return [first, is_interned(x), sys._is_immortal(x)]
    return {"ok": [rs, [show(x) for x in hs]]}


# ---- dedent ----

CONTENT = ["a", "b", "xy", " ", "\t", "\xe9", "€", "\U0001f600", "\x0c", "q z"]


def gen_dedent(rng):
    margin = "".join(rng.choice([" ", "\t"]) for _ in range(rng.choice([0, 0, 1, 2, 3, 4, 6])))
    first_extra = rng.choice(["", "", rng.choice(CONTENT)])
    lines = [margin + "x = r'''" + first_extra]
    for _ in range(rng.randint(0, 6)):
        r = rng.random()
        if r < 0.25:
            lines.append("".join(rng.choice([" ", "\t"]) for _ in range(rng.randint(0, 8))))
        else:
            extra = rng.choice(["", "", " ", "\t", "  ", "\t "])
            body = "".join(rng.choice(CONTENT) for _ in range(rng.randint(1, 4))).rstrip("\\")
            lines.append(margin + extra + body)
    lines.append(margin + rng.choice(["", " ", "  ab"]) + "''';print(list(map(ord, x)))")
    cmd = "\n".join(lines)
    bad = rng.random()
    if bad < 0.05:
        i = rng.randrange(len(lines[0]) + 1, len(cmd) + 1)
        cmd = cmd[:i] + "\udcff" + cmd[i:]
    elif bad < 0.15:
        # Lone surrogates anywhere (margin, first line, blank lines, end), alone or in runs,
        # possibly several runs: U+DC80..U+DCBF are continuation bytes after surrogateescape,
        # so a run stays a run of surrogates whatever precedes it. textwrap.dedent would
        # succeed on all of these; _PyUnicode_Dedent raises at the first run.
        for _ in range(rng.choice([1, 1, 2])):
            i = rng.randrange(0, len(cmd) + 1)
            run = "".join(chr(rng.randrange(0xDC80, 0xDCC0)) for _ in range(rng.choice([1, 1, 2, 3])))
            cmd = cmd[:i] + run + cmd[i:]
    return {"mod": "unicodeobj", "fn": "misc_dedent", "cmd": cps(cmd)}


def run_dedent(c):
    cmd = "".join(map(chr, c["cmd"])).encode("utf-8", "surrogateescape")
    env = {k: v for k, v in os.environ.items() if k != "LOCPATH"}
    p = subprocess.run([sys.executable, "-I", "-S", "-c", cmd], capture_output=True, env=env)
    if p.returncode == 0:
        import ast
        return {"ok": ast.literal_eval(p.stdout.decode().strip())}
    last = p.stderr.decode("utf-8", "backslashreplace").strip().splitlines()[-1]
    name, _, msg = last.partition(": ")
    return {"exc": name, "msg": msg}


# ---- locale ----

LOCDIR = tempfile.mkdtemp(prefix="uo_misc_loc_")
atexit.register(shutil.rmtree, LOCDIR, True)
os.makedirs(os.path.join(LOCDIR, "u8"))
shutil.copy("/usr/lib/locale/C.utf8/LC_CTYPE", os.path.join(LOCDIR, "u8", "LC_CTYPE"))
subprocess.run(["localedef", "-c", "-i", "en_US", "-f", "ISO-8859-1", os.path.join(LOCDIR, "lat")],
               capture_output=True)
assert os.path.exists(os.path.join(LOCDIR, "lat", "LC_CTYPE"))
os.environ["LOCPATH"] = LOCDIR

ERRS = [None, b"strict", b"surrogateescape", b"surrogateescape", b"replace", b""]
BYTES = [b"a", b"\x7f", b"\x80", b"\xff", b"\xc3\xa9", b"\xc3", b"\xe2\x82\xac", b"\xe2\x82",
         b"\xed\xa0\x80", b"\xf0\x9f\x98\x80", b"\xf4\x90\x80\x80", b"\xc0\xaf", b"\xe0\x80\x41",
         b"\x00", b"z"]
CHARS = [0x61, 0x7F, 0x80, 0xE9, 0xFF, 0x100, 0x20AC, 0xD800, 0xDBFF, 0xDC00, 0xDC7F, 0xDC80,
         0xDCA9, 0xDCFF, 0xDD00, 0xFFFF, 0x10000, 0x1F600, 0x10FFFF, 0]


def gen_locale(rng):
    loc = rng.choice(["C", "u8", "lat"])
    errors = rng.choice(ERRS)
    c = {"mod": "unicodeobj", "fn": "misc_locale", "loc": loc,
         "errors": None if errors is None else list(errors)}
    op = rng.choice(["dec", "decz", "enc", "enc"])
    c["op"] = op
    if op in ("dec", "decz"):
        b = b"".join(rng.choice(BYTES) for _ in range(rng.randint(0, 6)))
        if rng.random() < 0.6:
            b = b.replace(b"\x00", b"")
        c["b"] = list(b)
        c["len"] = len(b) if rng.random() < 0.8 else rng.randint(0, len(b))
        return c
    if rng.random() < 0.05:
        c["a"] = {"t": "other", "n": "int"}
        return c
    u = [rng.choice(CHARS) for _ in range(rng.randint(0, 5))]
    if rng.random() < 0.6:
        u = [x for x in u if x != 0]
    if rng.random() < 0.3:
        u = [x for x in u if not 0xD800 <= x < 0xE000 or 0xDC80 <= x <= 0xDCFF]
    c["a"] = {"t": "str", "u": u, "exact": rng.random() < 0.85}
    return c


def run_locale(c):
    name = {"C": "C", "u8": "u8", "lat": "lat"}[c["loc"]]
    locale.setlocale(locale.LC_CTYPE, name)
    if True:
        errors = None if c["errors"] is None else bytes(c["errors"])
        if c["op"] == "enc":
            a = c["a"]
            if a["t"] == "other":
                obj = 5
            else:
                s = "".join(map(chr, a["u"]))
                obj = s if a["exact"] else MiscSub(s)
            return common.py_result(lambda: list(api.PyUnicode_EncodeLocale(obj, errors)))
        buf = ctypes.create_string_buffer(bytes(c["b"]), len(c["b"]) + 1)
        if c["op"] == "dec":
            return common.py_result(lambda: cps(api.PyUnicode_DecodeLocaleAndSize(
                ctypes.addressof(buf), c["len"], errors)))
        return common.py_result(lambda: cps(api.PyUnicode_DecodeLocale(ctypes.addressof(buf), errors)))


# ---- driver ----

GENS = [(3, gen_kind), (3, gen_intern), (1, gen_dedent), (4, gen_locale)]
RUNS = {"misc_kind": run_kind, "misc_data": run_kind, "misc_intern": run_intern,
        "misc_dedent": run_dedent, "misc_locale": run_locale}


def gen_case(rng):
    total = sum(w for w, _ in GENS)
    r = rng.uniform(0, total)
    for w, g in GENS:
        if r < w:
            return g(rng)
        r -= w
    return GENS[-1][1](rng)


def run_python(c):
    return RUNS[c["fn"]](c)


if __name__ == "__main__":
    # warm up every call once, so that no lazy interning happens inside a measured window
    sizes()
    inplace(api._PyUnicode_InternInPlace, "warm" + "up", True)
    common.main(gen_case, run_python, default_cases=17000)
