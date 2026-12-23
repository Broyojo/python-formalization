"""Differential test, slice "ctor" of unicodeobj (UO_SLICE=ctor): the error-handler fast paths and
str() construction of Objects/unicodeobject.c (lean/PyLean/UnicodeObj/FastErr.lean, CtorNew.lean,
CtorMisc.lean; handler CtorDiff.lean) vs. CPython.

Usage: python3 difftest/unicodeobj_ctor_diff.py [--cases N] [--seed S]

fn:
  ctor_name  _Py_GetErrorHandler (and get_error_handler_wide, the same model) on a name or NULL:
             every handler name is first re-registered with codecs.register_error as a handler
             returning '<name>', then '\\udc80' is encoded with ascii (unicode_encode_ucs1, which
             has fast paths for strict, replace, ignore, backslashreplace, xmlcharrefreplace and
             surrogateescape) and utf-8 (codecs.h, which adds surrogatepass): a fast path ignores
             the registered handler, so the two outputs name the class the name got; names are the
             seven, their case variants, prefixes, extensions, namereplace, and random ASCII;
             the built-in handlers are restored after each case
  ctor_enc   s.encode(enc, 'backslashreplace' / 'xmlcharrefreplace') for ascii, latin-1 and
             utf-8: each maximal run of unencodable characters goes through backslashreplace /
             xmlcharrefreplace (the encoders around them are test glue in CtorDiff.lean); code
             points at every width boundary of both size tables (9/10, 99/100, ..., 0xff/0x100,
             0xffff/0x10000, 999999/1000000, 0x10ffff) and surrogates
  ctor_twin  the registered twin: codecs.backslashreplace_errors /
             codecs.xmlcharrefreplace_errors(UnicodeEncodeError('ascii', s, a, b, 'r')) against
             the fast-path helper on s[a:b]
  ctor_bw    _testcapi.PyBytesWriter(k).grow(g): PyBytesWriter_Grow, the writer step of
             backslashreplace / xmlcharrefreplace: the PY_SSIZE_T_MAX - size check (MemoryError),
             the buffer that already fits, the 25% overallocation and the bytes object's
             PY_SSIZE_T_MAX - 33 check (OverflowError 'byte string is too large'), at their
             boundaries; only cases whose allocation, if any, is at most 2**20 bytes or at least
             2**62 (refused: past the address space), so nothing large is allocated
  ctor_tr    _testinternalcapi._PyUnicode_TransformDecimalAndSpaceToASCII(arg): ASCII strings
             (U+007F included), every Unicode decimal digit (Nd), every whitespace character,
             U+007F, non-decimal digits (superscripts, U+2460), letters, surrogates, and a non-str
  ctor_iter  `for c in s` in a function (the specialized FOR_ITER calls unicode_iteritem): each
             character and whether it is the static LATIN1 singleton (c is chr(ord(c)))
  ctor_fmt   self.__format__(spec) for an exact str or a str subclass instance whose __str__ is
             inherited, returns a str, a subclass instance, self, a non-str or raises; specs from
             the grammar (fill, align, sign, z, #, 0, width, separators, precision, type) and
             random (without surrogates, which the model prints as U+FFFD in the 'Invalid format
             specifier' message); the result's text, class and identity (the empty singleton, the
             LATIN1 singleton chr(c) for a one-character result below U+0100, self, the object
             __str__ returned, or new)
  ctor_mod   unicode_mod: str.__mod__(v, w) for a str or str subclass v (printf formats from a
             small pool, tuple or single arguments), and w.__rmod__(v) for a non-str v (int,
             None, list) and a str w, which calls unicode_mod(v, w): NotImplemented
  ctor_call  str(*args) (unicode_vectorcall), str.__new__(str, *args) (tp_new_wrapper, clinic
             unicode_new and unicode_new_impl), both also with an empty non-NULL kwnames tuple
             through _testcapi.pyobject_vectorcall(f, args, ()) (paths vec0, new0: the
             vectorcall takes its positional path, tp_new_wrapper builds an empty dict), and
             S(*args) for a str subclass S (unicode_new_impl with
             unicode_subtype_new), 0 to 4 positional arguments: exact str, str subclass instances
             (any __str__), None, ints, bytes, bytearrays, user objects whose __str__ returns a
             str / subclass instance / non-str or raises, with classes in modules __main__, m and
             a.b (so %T and tp_name differ); encoding/errors values that are str, str subclass,
             None, int, with a NUL or a surrogate; tp_str of int and bytes is supplied as its
             str() (the model takes tp_str as an oracle)
  ctor_kw    str(*args, **kw) with keyword names that are exact str (non-interned copies) or
             instances of up to two str subclasses (C1 possibly derived from C0) whose __hash__,
             __eq__ and __str__ are Python methods or inherited, through
             _testcapi.pyobject_vectorcall(str, ...) (unicode_vectorcall's keyword branch),
             pyobject_vectorcall(str.__new__, (str, ...)) (tp_new_wrapper) and str(*args, **d)
             for a dict d of at most five distinct names (CALL_FUNCTION_EX): every Python-level
             callback logs (method, self, other) and does what its mode says (__hash__: the str
             hash, a constant (-1 included), RuntimeError, TypeError, or stateful: its k-th call
             on the object returns the k-th of 2-3 values, str hashes of the text or a keyword
             plus 0, 8, 16, 64 (same slot) or 1 (another slot); __eq__: str's answer,
             NotImplemented, True, False, RuntimeError, a result whose __bool__ raises, an answer
             that alternates with the call count; __str__: a str, a non-str, RuntimeError), and
             any callback raises RuntimeError('at') when it is call number failAt; names include
             the keywords, near misses (suggestions), unknown words, surrogates, the same object
             twice (also in d, kept apart by build-time hashes, and in 15% of the cases one
             object several times whose stateful __hash__ lands again in its first slot:
             compare_generic finds it by identity), and texts with equal hashes; the result (or exception) and the whole call log
             are compared
  ctor_fmt also sends widths of 9223372036854775767 .. 2**63-1 (PyUnicode_New refuses them for
             every kind before allocating: MemoryError) and above (ValueError 'Too many decimal
             digits'), with refusals (sign) and fast paths (huge precision) around them
"""

import codecs
import os
import sys

import common

MAXU = 0x10FFFF
EMPTY = str()
SURR = [0xD800, 0xDBFF, 0xDC00, 0xDC7F, 0xDC80, 0xDCFF, 0xDD00, 0xDFFF]
BOUNDS = [0, 1, 9, 10, 99, 100, 126, 127, 128, 255, 256, 999, 1000, 0x7FF, 0x800, 9999, 10000,
          0xFFFF, 0x10000, 99999, 100000, 999999, 1000000, MAXU, 0xE9, 0x20AC, 0x1F600]
DECIMALS = [c for c in range(0x110000) if chr(c).isdecimal()]
SPACES = [c for c in range(0x110000) if chr(c).isspace()]
DIGITS_NOT_DEC = [c for c in range(0x110000) if chr(c).isdigit() and not chr(c).isdecimal()][:200]
NAMES = ["strict", "surrogateescape", "replace", "ignore", "backslashreplace", "surrogatepass",
         "xmlcharrefreplace", "namereplace"]
BUILTIN = {n: codecs.lookup_error(n) for n in NAMES}


def rand_cp(rng):
    r = rng.random()
    if r < 0.3:
        return rng.choice(BOUNDS)
    if r < 0.45:
        return rng.choice(SURR)
    if r < 0.6:
        return rng.randint(0, 127)
    if r < 0.75:
        return rng.randint(128, 0xFFFF)
    return rng.randint(0, MAXU)


# ---- ctor_name ----

def gen_name(rng):
    r = rng.random()
    if r < 0.08:
        return {"name": None}
    base = rng.choice(NAMES)
    if r < 0.5:
        n = base
    elif r < 0.6:
        n = base.upper() if rng.random() < 0.5 else base.capitalize()
    elif r < 0.7:
        n = base[:rng.randint(0, len(base) - 1)]
    elif r < 0.8:
        n = base + rng.choice(["x", " ", "s", "_"])
    elif r < 0.9:
        n = rng.choice(["", " strict", "Strict", "IGNORE", "xmlcharrefreplac", "surrogate"])
    else:
        n = "".join(chr(rng.randint(97, 122)) for _ in range(rng.randint(1, 8)))
    return {"name": list(n.encode())}


def unknown_handler(name):
    def f(e):
        raise LookupError(f"unknown error handler name '{name}'")
    return f


def classify(name):
    def mk(n):
        return lambda e: ("<" + n + ">", e.end)
    for n in NAMES:
        codecs.register_error(n, mk(n))
    if name is not None:
        codecs.register_error(name, mk(name))
    try:
        outs = []
        for enc in ("ascii", "utf-8"):
            try:
                if name is None:
                    outs.append("\udc80".encode(enc))
                else:
                    outs.append("\udc80".encode(enc, name))
            except UnicodeEncodeError:
                outs.append("exc")
    finally:
        for n, h in BUILTIN.items():
            codecs.register_error(n, h)
        if name is not None and name not in BUILTIN:
            # there is no unregister: a handler that raises what an unknown name raises keeps
            # later decodes (ctor_call, ctor_kw) as they are with the name unregistered
            codecs.register_error(name, unknown_handler(name))
    a, u = outs
    table = {b"?": "replace", b"": "ignore", b"\\udc80": "backslashreplace",
             b"&#56448;": "xmlcharrefreplace", b"\x80": "surrogateescape"}
    if a == "exc":
        return "strict"
    if a in table:
        return table[a]
    if u == b"\xed\xb2\x80":
        return "surrogatepass"
    return "other"


# ---- ctor_enc / ctor_twin ----

def gen_enc(rng):
    n = rng.randint(1, 8)
    return {"s": [rand_cp(rng) for _ in range(n)], "enc": rng.choice(["ascii", "latin-1", "utf-8"]),
            "h": rng.choice(["bs", "xml"])}


def gen_twin(rng):
    n = rng.randint(1, 8)
    s = [rand_cp(rng) for _ in range(n)]
    a = rng.randint(0, n - 1)
    b = rng.randint(a + 1, n)
    return {"s": s, "a": a, "b": b, "h": rng.choice(["bs", "xml"])}


# ---- ctor_bw ----

MAXS = sys.maxsize


def bw_request(k, g):
    """The size byteswriter_resize would allocate for PyBytesWriter(k).grow(g), or None."""
    if g == 0 or g > MAXS - k:
        return None
    tot = k + g
    if tot <= max(k, 256):
        return None
    req = tot + tot // 4 if tot <= MAXS - tot // 4 else tot
    if req > MAXS - 33:
        return None
    return req


def gen_bw(rng):
    x = MAXS * 4 // 5
    while True:
        k = rng.choice([0, 1, 100, 255, 256, 257, 300, 1000, 4096])
        g = rng.choice([0, 1, 5, rng.randint(0, 300), rng.randint(0, 3000), MAXS - k, MAXS - k + 1,
                        MAXS - k - 32, MAXS - k - 33, MAXS - k - rng.randint(0, 40), MAXS - 33, MAXS - 32,
                        MAXS, x - k + rng.randint(-30, 3), rng.randint(2 ** 62, MAXS)])
        if g < 0 or g > MAXS:
            continue
        r = bw_request(k, g)
        if r is None or r <= 2 ** 20 or r >= 2 ** 62:
            return {"k": k, "g": g}


def run_bw(c):
    import _testcapi
    w = _testcapi.PyBytesWriter(c["k"])

    def go():
        w.grow(c["g"])
        return w.get_size()
    return common.py_result(go)


# ---- ctor_mod ----

MOD_FMTS = ["", "a", "%s", "%d", "%%", "%s-%s", "%5s", "%.1s", "%x", "%c", "%r", "%-3d|", "%s%%"]


def mod_item(rng):
    if rng.random() < 0.5:
        return ("int", rng.choice([0, 1, -7, 65, 255, 10 ** 20]))
    return ("str", "".join(chr(rng.choice([97, 98, 0xE9, 0x20AC])) for _ in range(rng.randint(0, 3))))


def mod_json(it):
    k, v = it
    if k == "int":
        return {"t": "int", "v": ("-" if v < 0 else "") + format(abs(v), "x")}
    return {"t": "str", "s": [ord(ch) for ch in v]}


def gen_mod(rng):
    r = rng.random()
    if r < 0.25:
        v = {"k": rng.choice(["int", "none", "list"])}
        w = ("single", [("str", rng.choice(MOD_FMTS))])
    else:
        v = {"k": rng.choice(["str", "str", "sub"]), "s": rng.choice(MOD_FMTS)}
        if rng.random() < 0.5:
            w = ("tuple", [mod_item(rng) for _ in range(rng.randint(0, 3))])
        else:
            w = ("single", [mod_item(rng)])
    return {"pv": v, "pw": [w[0], [list(i) for i in w[1]]]}


def mod_lean(c):
    v = c["pv"]
    if v["k"] == "int":
        lv = {"t": "int", "v": "5"}
    elif v["k"] == "none":
        lv = {"t": "none"}
    elif v["k"] == "list":
        lv = {"t": "obj", "name": "list", "base": {"k": "object"}}
    elif v["k"] == "str":
        lv = {"t": "str", "s": [ord(ch) for ch in v["s"]]}
    else:
        lv = {"t": "obj", "name": "SM", "base": {"k": "str", "s": [ord(ch) for ch in v["s"]]}}
    kind, items = c["pw"]
    its = [mod_json(tuple(i)) for i in items]
    lw = {"k": "tuple", "items": its} if kind == "tuple" else {"k": "single", "item": its[0]}
    return lv, lw


class SM(str):
    pass


def run_mod(c):
    v = c["pv"]
    kind, items = c["pw"]
    objs = [i[1] for i in items]
    w = tuple(objs) if kind == "tuple" else objs[0]
    if v["k"] in ("int", "none", "list"):
        left = {"int": 5, "none": None, "list": [1]}[v["k"]]
        f = lambda: w.__rmod__(left)
    else:
        left = v["s"] if v["k"] == "str" else SM(v["s"])
        f = lambda: str.__mod__(left, w)

    def go():
        r = f()
        if r is NotImplemented:
            return "NotImplemented"
        return [ord(ch) for ch in r]
    return common.py_result(go)


# ---- ctor_tr ----

def gen_tr(rng):
    if rng.random() < 0.03:
        return {"arg": {"k": "int"}}
    pools = [lambda: rng.randint(0, 127), lambda: rng.choice(DECIMALS), lambda: rng.choice(SPACES),
             lambda: 127, lambda: rng.choice(DIGITS_NOT_DEC), lambda: rng.choice(SURR),
             lambda: rand_cp(rng), lambda: rng.choice([0xE9, 0x41, 0x20AC, 0x1F600, 0xA0, 0x85])]
    w = rng.sample(range(len(pools)), rng.randint(1, 3))
    n = rng.randint(0, 8)
    return {"arg": {"k": "str", "s": [pools[rng.choice(w)]() for _ in range(n)]}}


# ---- objects ----

CLASSES = {}


def ty_of(cls):
    if cls is None:
        return None
    mod = cls.__module__
    fq = cls.__qualname__ if mod in ("builtins", "__main__") else mod + "." + cls.__qualname__
    return {"n": cls.__name__ if cls.__flags__ & (1 << 9) else cls.__name__, "fq": fq}


def mk_class(base, name, module):
    key = (base, name, module)
    if key not in CLASSES:
        CLASSES[key] = type(name, (base,), {"__module__": module})
    return CLASSES[key]


RET = []  # the object the last __str__ returned


def gen_slot(rng, is_str):
    r = rng.random()
    if is_str and r < 0.35:
        return {"k": "default"}
    if r < 0.55:
        s = [rand_cp(rng) for _ in range(rng.randint(1, 4))]
        return {"k": "ret", "s": s}
    if r < 0.7:
        return {"k": "retsub", "s": [rand_cp(rng) for _ in range(rng.randint(0, 3))],
                "tp": {"name": rng.choice(["T", "U"]), "mod": rng.choice(["__main__", "m"])}}
    if is_str and r < 0.8:
        return {"k": "self"}
    if r < 0.9:
        return {"k": "nonstr", "tp": rng.choice([None, {"name": "V", "mod": "a.b"}])}
    return {"k": "raise"}


def make_slot(spec):
    k = spec["k"]
    if k == "default":
        return None
    if k == "ret":
        def f(self, s=spec["s"]):
            r = "".join(map(chr, s))
            RET.append(r)
            return r
    elif k == "retsub":
        t = mk_class(str, spec["tp"]["name"], spec["tp"]["mod"])

        def f(self, s=spec["s"], t=t):
            r = t("".join(map(chr, s)))
            RET.append(r)
            return r
    elif k == "self":
        def f(self):
            RET.append(self)
            return self
    elif k == "nonstr":
        if spec["tp"] is None:
            def f(self):
                return 5
        else:
            v = mk_class(object, "V", "a.b")

            def f(self, v=v):
                return v()
    else:
        def f(self):
            raise ValueError("boom")
    return f


def lean_slot(spec):
    k = spec["k"]
    if k == "retsub":
        t = mk_class(str, spec["tp"]["name"], spec["tp"]["mod"])
        return {"k": "retsub", "s": spec["s"], "tp": ty_of(t)}
    if k == "nonstr":
        return {"k": "nonstr", "tp": ty_of(int if spec["tp"] is None else mk_class(object, "V", "a.b"))}
    return spec


STR_CLASSES = {}


def str_sub(name, module, slotspec):
    key = (name, module, repr(slotspec))
    if key not in STR_CLASSES:
        ns = {"__module__": module}
        f = make_slot(slotspec)
        if f is not None:
            ns["__str__"] = f
        STR_CLASSES[key] = type(name, (str,), ns)
    return STR_CLASSES[key]


def obj_class(name, module, slotspec):
    key = ("o", name, module, repr(slotspec))
    if key not in STR_CLASSES:
        STR_CLASSES[key] = type(name, (object,), {"__module__": module, "__str__": make_slot(slotspec)})
    return STR_CLASSES[key]


def rand_text(rng, maxn=5):
    return [rand_cp(rng) for _ in range(rng.randint(0, maxn))]


def gen_obj(rng, role):
    """A described argument; role is 'x' (the object) or 'enc' (encoding/errors)."""
    r = rng.random()
    if role == "enc":
        if r < 0.55:
            return {"k": "str", "s": list(rng.choice(["utf-8", "latin-1", "ascii", "UTF8", "utf-16",
                                                      "strict", "replace", "ignore",
                                                      "surrogateescape", "backslashreplace"]).encode())}
        if r < 0.65:
            return {"k": "str", "s": rng.choice([[117, 0, 102], [117, 0xDC80], [0xE9]])}
        if r < 0.75:
            return {"k": "sub", "s": list(b"utf-8"), "cls": ["E", rng.choice(["__main__", "m"])],
                    "slot": {"k": "default"}}
        if r < 0.85:
            return {"k": "none"}
        if r < 0.92:
            return {"k": "int", "v": rng.randint(-3, 300)}
        return {"k": "obj", "cls": ["W", rng.choice(["__main__", "m", "a.b"])], "slot": {"k": "raise"}}
    if r < 0.18:
        return {"k": "str", "s": rand_text(rng)}
    if r < 0.38:
        slot = gen_slot(rng, True)
        return {"k": "sub", "s": rand_text(rng), "cls": [rng.choice(["S", "S2"]), rng.choice(["__main__", "m"])],
                "slot": slot}
    if r < 0.43:
        return {"k": "none"}
    if r < 0.5:
        return {"k": "int", "v": rng.choice([0, 1, -5, 7, 10 ** 20])}
    if r < 0.68:
        b = rng.choice([b"", b"a", b"abc", b"\xff", b"\xc3\xa9", b"\xed\xb2\x80", b"\x00", b"\x80a",
                        bytes(rng.randint(0, 255) for _ in range(rng.randint(0, 5)))])
        return {"k": "bytes", "v": list(b)}
    if r < 0.75:
        return {"k": "bytearray", "v": list(b"ab\xe9")}
    return {"k": "obj", "cls": [rng.choice(["Foo", "Bar"]), rng.choice(["__main__", "m", "a.b"])],
            "slot": gen_slot(rng, False)}


def build(o):
    k = o["k"]
    if k == "str":
        return "".join(map(chr, o["s"]))
    if k == "sub":
        return str_sub(o["cls"][0], o["cls"][1], o["slot"])("".join(map(chr, o["s"])))
    if k == "none":
        return None
    if k == "int":
        return o["v"]
    if k == "bytes":
        return bytes(o["v"])
    if k == "bytearray":
        return bytearray(o["v"])
    return obj_class(o["cls"][0], o["cls"][1], o["slot"])()


def lean_obj(o):
    k = o["k"]
    if k == "str":
        return {"k": "str", "s": o["s"]}
    if k == "sub":
        cls = str_sub(o["cls"][0], o["cls"][1], o["slot"])
        return {"k": "sub", "s": o["s"], "tp": ty_of(cls), "slot": lean_slot(o["slot"])}
    if k == "none":
        return {"k": "none"}
    if k == "int":
        return {"k": "other", "tp": ty_of(int), "buf": None,
                "slot": {"k": "rep", "s": [ord(c) for c in str(o["v"])]}}
    if k in ("bytes", "bytearray"):
        v = build(o)
        return {"k": "other", "tp": ty_of(type(v)), "buf": o["v"],
                "slot": {"k": "rep", "s": [ord(c) for c in str(v)]}}
    cls = obj_class(o["cls"][0], o["cls"][1], o["slot"])
    return {"k": "other", "tp": ty_of(cls), "buf": None, "slot": lean_slot(o["slot"])}


def describe(r, arg, ret, latin1=False):
    tp = None if type(r) is str else ty_of(type(r))["n"]
    if r is EMPTY:
        src = "empty"
    elif latin1 and type(r) is str and len(r) == 1 and ord(r) < 256 and r is chr(ord(r)):
        src = "latin1"
    elif r is arg:
        src = "arg"
    elif ret is not None and r is ret:
        src = "ret"
    else:
        src = "new"
    return {"v": [ord(c) for c in r], "tp": tp, "src": src}


# ---- ctor_fmt ----

FILLS = ["", "*", "0", "\u20ac", "<", "{"]


HUGE = [9223372036854775767, 9223372036854775768, 2 ** 63 - 2, 2 ** 63 - 1, 2 ** 63, 2 ** 64, 10 ** 20]


def gen_huge_spec(rng):
    s = ""
    if rng.random() < 0.5:
        s += rng.choice(FILLS) + rng.choice("<>^=")
    if rng.random() < 0.1:
        s += rng.choice("+- ")
    if rng.random() < 0.8:
        s += str(rng.choice(HUGE))
    if rng.random() < 0.4:
        s += "." + str(rng.choice([0, 1, 3] + HUGE))
    if rng.random() < 0.3:
        s += rng.choice(["s", "d"])
    return [ord(c) for c in s]


def gen_spec(rng):
    if rng.random() < 0.08:
        return gen_huge_spec(rng)
    if rng.random() < 0.15:
        # no surrogates: the model renders a lone surrogate in a message as U+FFFD
        return [c for c in (rand_cp(rng) for _ in range(rng.randint(0, 4))) if not 0xD800 <= c <= 0xDFFF]
    if rng.random() < 0.15:
        return []
    s = ""
    if rng.random() < 0.4:
        s += rng.choice(FILLS) + rng.choice("<>^=")
    elif rng.random() < 0.2:
        s += rng.choice("<>^=")
    if rng.random() < 0.1:
        s += rng.choice("+- ")
    if rng.random() < 0.05:
        s += "z"
    if rng.random() < 0.05:
        s += "#"
    if rng.random() < 0.1:
        s += "0"
    if rng.random() < 0.5:
        s += str(rng.choice([0, 1, 2, 3, 5, 8, 12]))
    if rng.random() < 0.05:
        s += rng.choice([",", "_"])
    if rng.random() < 0.4:
        s += "." + str(rng.choice([0, 1, 2, 3, 6]))
    if rng.random() < 0.3:
        s += rng.choice(["s", "s", "d", "x", "\u20ac"])
    return [ord(c) for c in s]


def gen_fmt(rng):
    s = rand_text(rng, 4)
    if rng.random() < 0.4:
        so = {"exact": True, "s": s}
    else:
        so = {"exact": False, "s": s, "cls": [rng.choice(["S", "S2"]), rng.choice(["__main__", "m"])],
              "slot": gen_slot(rng, True)}
    return {"self": so, "spec": gen_spec(rng)}


def gen_call(rng):
    path = rng.choice(["vec", "vec", "new", "sub", "vec0", "new0"])
    n = rng.choice([0, 1, 1, 2, 2, 3, 3, 4])
    args = []
    for i in range(n):
        args.append(gen_obj(rng, "x" if i == 0 else "enc"))
    c = {"path": path, "args": args}
    if path == "sub":
        c["subcls"] = [rng.choice(["P", "Q"]), rng.choice(["__main__", "m"])]
    return c


# ---- ctor_kw ----

KWNAMES = ["object", "encoding", "errors", "objec", "encodin", "errros", "obj", "x", "",
           "object\udc80", "\xe9ncoding", "objects"]
HMODES = [["text"], ["text"], ["text"], ["const", 7], ["const", -1], ["raise"], ["type"]]
EMODES = [["text"], ["text"], ["text"], ["ni"], ["true"], ["false"], ["raise"], ["badbool"], ["alt"]]
LOG = []
STATE = {"fail": -1, "armed": True}
KW_CLASSES = {}


def kw_class(spec, base_cls):
    """A str subclass; spec = (name, hash, cmp, str) of the methods the class itself defines."""
    key = (spec, base_cls)
    if key in KW_CLASSES:
        return KW_CLASSES[key]
    name, h, c, st = spec
    ns = {"__module__": "__main__"}

    def note(ev):
        if not STATE["armed"]:
            return False
        i = len(LOG)
        LOG.append(ev)
        if i == STATE["fail"]:
            raise RuntimeError("at")
        return True

    if h:
        def __hash__(self):
            b = BEH.get(id(self))
            if not STATE["armed"]:
                return BUILDH[id(self)].pop(0) if BUILDH.get(id(self)) else str.__hash__(self)
            if not note(["h", OBJIDX[id(self)]]) or b is None:
                return str.__hash__(self)
            m = b["hash"]
            if m[0] == "text":
                return str.__hash__(self)
            if m[0] == "const":
                return m[1]
            if m[0] == "seq":
                # stateful: the k-th call on this object (counted in the log) returns m[1][k]
                k = LOG[:-1].count(["h", OBJIDX[id(self)]])
                return m[1][min(k, len(m[1]) - 1)]
            if m[0] == "type":
                raise TypeError("t")
            raise RuntimeError("h")
        ns["__hash__"] = __hash__
    if c:
        def __eq__(self, other):
            if not STATE["armed"]:
                return str.__eq__(self, other)
            b = BEH.get(id(self))
            oth = ["n", OBJIDX[id(other)]] if id(other) in OBJIDX else ["l", [ord(ch) for ch in other]]
            if not note(["c", OBJIDX[id(self)], oth]) or b is None:
                return str.__eq__(self, other)
            m = b["eq"]
            if m[0] == "text":
                return str.__eq__(self, other)
            if m[0] == "ni":
                return NotImplemented
            if m[0] == "true":
                return True
            if m[0] == "false":
                return False
            if m[0] == "badbool":
                return BadBool()
            if m[0] == "alt":
                return (len(LOG) - 1) % 2 == 0
            raise RuntimeError("e")
        ns["__eq__"] = __eq__
        if not h:
            ns["__hash__"] = str.__hash__
    if st:
        def __str__(self):
            b = BEH.get(id(self))
            note(["s", OBJIDX[id(self)]])
            m = b["str"]
            if m[0] == "ret":
                return "".join(map(chr, m[1]))
            if m[0] == "nonstr":
                return 5
            raise RuntimeError("s")
        ns["__str__"] = __str__
    cls = type(name, (base_cls,), ns)
    KW_CLASSES[key] = cls
    return cls


class BadBool:
    def __bool__(self):
        raise ValueError("bool")


BEH = {}
OBJIDX = {}
BUILDH = {}  # dict path: the hashes the object gives while d is built (unarmed)


def kw_cls_json(cls):
    return {"n": cls.__name__, "fq": cls.__qualname__,
            "mro": [k.__qualname__ for k in cls.__mro__ if issubclass(k, str) and k is not str],
            "hash": cls.__hash__ is not str.__hash__, "cmp": cls.__eq__ is not str.__eq__,
            "str": cls.__str__ is not str.__str__}


def seq_hash(rng, t):
    """A stateful __hash__: 2 or 3 answers, each the str hash of the name's text, of a keyword or
    of the empty string plus an offset (8, 16, 64: the same slot of an 8-, 16- or 64-slot table; 1:
    another slot), or a constant."""
    out = []
    for _ in range(rng.choice([2, 2, 3])):
        r = rng.random()
        if r < 0.15:
            out.append(rng.choice([7, -1, 0]))
            continue
        base = t if r < 0.7 else rng.choice(["object", "encoding", "errors", ""])
        v = hash(base) + rng.choice([0, 0, 8, 8, 16, 64, 1, -8])
        if not -2**63 <= v < 2**63:
            v = hash(base)
        out.append(v)
    return ["seq", out]


def gen_kw(rng):
    path = rng.choice(["vec", "vec", "new", "dict"])
    c0 = ("C0", rng.random() < 0.7, rng.random() < 0.7, rng.random() < 0.3)
    c1 = ("C1", rng.random() < 0.4, rng.random() < 0.4, rng.random() < 0.3)
    c1_base = rng.choice(["str", "C0"])
    n = rng.choice([1, 1, 1, 2, 2, 3, 4, 6])
    ident = rng.random() < 0.15
    if ident:
        # the same object twice (or more) with a stateful __hash__ whose later answers collide
        # in slot with the first (compare_generic: identity before the stored hash)
        c0 = ("C0", True, c0[2], c0[3])
        n = max(n, 2)
    if path == "dict":
        n = min(n, 5)
    names = []
    for i in range(n):
        if i > 0 and (ident or rng.random() < 0.15):
            if ident and rng.random() < 0.8:
                names.append({"dup": 0})
                continue
            if not ident:
                names.append({"dup": rng.randrange(i)})
                continue
        if rng.random() < 0.7:
            t = rng.choice(KWNAMES[:3]) if rng.random() < 0.6 else rng.choice(KWNAMES)
        else:
            t = "".join(chr(rng.choice([97, 98, 0xE9, 0x20AC])) for _ in range(rng.randint(0, 3)))
        k = rng.choice(["exact", "C0", "C0", "C1"])
        hm = rng.choice(HMODES) if rng.random() < 0.75 else seq_hash(rng, t)
        if ident and i == 0:
            k = "C0"
            hm = ["seq", [hash(t), hash(t) + rng.choice([8, 8, 16, 64, 1, 0])]]
        beh = {"hash": hm, "eq": rng.choice(EMODES),
               "str": rng.choice([["ret", [111, 98, 106]], ["ret", [0xE9]], ["nonstr"], ["raise"]])}
        names.append({"k": k, "t": [ord(ch) for ch in t], "beh": beh})
    if path == "dict":
        texts = [tuple(x["t"]) for x in names if "dup" not in x]
        if len(set(texts)) != len(texts):
            return None
        for x in names:
            if "dup" not in x and x["beh"]["hash"][0] not in ("text", "seq"):
                x["beh"]["hash"] = ["text"]
    nargs = rng.choice([0, 0, 0, 1, 1, 2, 3])
    args = [gen_obj(rng, "x" if i == 0 else "enc") for i in range(nargs)]
    vals = []
    for x in names:
        vals.append(gen_obj(rng, "enc" if rng.random() < 0.6 else "x"))
    fail = rng.choice([-1, -1, -1, 0, 1, 2, 3])
    c = {"path": path, "c0": c0, "c1": c1, "c1_base": c1_base, "names": names,
         "py_args": args, "py_vals": vals, "fail": fail}
    if path == "dict" and any("dup" in x for x in names):
        # d must hold every entry, the same object several times: only an object whose class
        # defines __hash__ can, given build-time hashes that keep its copies apart
        objs, _, _ = kw_build(c)
        if any(type(objs[x["dup"]]).__hash__ is str.__hash__ for x in names if "dup" in x):
            return None
        if len(kw_dict(c, objs, [None] * len(objs))) != len(objs):
            return None
    return c


def kw_dict(c, objs, vals):
    """The dict d of the dict path, built unarmed; an object given several times hashes to its str
    hash plus 1, 2, ... for its later copies, so each copy goes into a new entry (checked)."""
    STATE["armed"] = False
    BUILDH.clear()
    seen = {}
    for o in objs:
        seen[id(o)] = seen.get(id(o), 0) + 1
    for o in objs:
        if seen[id(o)] > 1 and type(o).__hash__ is not str.__hash__:
            BUILDH[id(o)] = [str.__hash__(o) + j for j in range(seen[id(o)])]
    d = {}
    try:
        for o, v in zip(objs, vals):
            d[o] = v
    finally:
        BUILDH.clear()
        STATE["armed"] = True
    return d


def kw_build(c):
    """The name objects, their classes and indices."""
    C0 = kw_class(tuple(c["c0"]), str)
    C1 = kw_class(tuple(c["c1"]), C0 if c["c1_base"] == "C0" else str)
    objs = []
    for x in c["names"]:
        if "dup" in x:
            objs.append(objs[x["dup"]])
            continue
        t = "".join(map(chr, x["t"]))
        if x["k"] == "exact":
            o = "".join(["#", t])[1:]  # a new, non-interned str
        else:
            o = (C0 if x["k"] == "C0" else C1)(t)
        objs.append(o)
    return objs, C0, C1


def kw_lean(c):
    objs, C0, C1 = kw_build(c)
    first = {}
    for i, o in enumerate(objs):
        first.setdefault(id(o), i)
    names, behs = [], []
    for i, (x, o) in enumerate(zip(c["names"], objs)):
        src = c["names"][x["dup"]] if "dup" in x else x
        while "dup" in src:
            src = c["names"][src["dup"]]
        if type(o) is str:
            names.append({"k": "exact", "s": [ord(ch) for ch in o]})
        else:
            names.append({"k": "sub", "s": [ord(ch) for ch in o], "cls": kw_cls_json(type(o)),
                          "oid": first[id(o)]})
        behs.append(src["beh"])
    texts = {tuple(n["s"]) for n in names} | {tuple(map(ord, k)) for k in ("object", "encoding", "errors")}
    hashes = [[list(t), hash("".join(map(chr, t)))] for t in texts]
    kw = [{"name": nm, "val": lean_obj(v), "canon": first[id(o)]}
          for nm, v, o in zip(names, c["py_vals"], objs)]
    return {"args": [lean_obj(o) for o in c["py_args"]], "kw": kw, "beh": behs, "hashes": hashes,
            "failAt": c["fail"]}


def kw_desc(r, cands):
    tp = None if type(r) is str else ty_of(type(r))["n"]
    if r is EMPTY:
        src = "empty"
    elif any(r is a for a in cands):
        src = "arg"
    elif RET and r is RET[-1]:
        src = "ret"
    else:
        src = "new"
    return {"v": [ord(ch) for ch in r], "tp": tp, "src": src}


def clean(msg):
    return "".join("\ufffd" if 0xD800 <= ord(ch) <= 0xDFFF else ch for ch in msg)


def run_kw(c):
    import _testcapi
    objs, C0, C1 = kw_build(c)
    BEH.clear()
    OBJIDX.clear()
    for i, (x, o) in enumerate(zip(c["names"], objs)):
        src = x
        while "dup" in src:
            src = c["names"][src["dup"]]
        if type(o) is not str:
            BEH[id(o)] = src["beh"]
        OBJIDX.setdefault(id(o), i)
    args = [build(o) for o in c["py_args"]]
    vals = [build(o) for o in c["py_vals"]]
    LOG.clear()
    RET.clear()
    STATE["fail"] = c["fail"]
    d = None
    if c["path"] == "dict":
        d = kw_dict(c, objs, vals)
    try:
        if c["path"] == "vec":
            r = _testcapi.pyobject_vectorcall(str, tuple(args) + tuple(vals), tuple(objs))
        elif c["path"] == "new":
            r = _testcapi.pyobject_vectorcall(str.__new__, (str,) + tuple(args) + tuple(vals), tuple(objs))
        else:
            r = str(*args, **d)
        res = {"ok": kw_desc(r, args + vals)}
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": clean(str(e))}
    finally:
        STATE["fail"] = -1
    return {"ok": {"r": res, "log": list(LOG)}}


# ---- driver ----

def gen_case(rng):
    r = rng.random()
    if r < 0.08:
        c, fn = gen_name(rng), "ctor_name"
    elif r < 0.2:
        c, fn = gen_enc(rng), "ctor_enc"
    elif r < 0.28:
        c, fn = gen_twin(rng), "ctor_twin"
    elif r < 0.4:
        c, fn = gen_tr(rng), "ctor_tr"
    elif r < 0.46:
        c, fn = {"s": rand_text(rng, 12)}, "ctor_iter"
    elif r < 0.62:
        c, fn = gen_fmt(rng), "ctor_fmt"
    elif r < 0.67:
        c, fn = gen_bw(rng), "ctor_bw"
    elif r < 0.73:
        c, fn = gen_mod(rng), "ctor_mod"
    elif r < 0.86:
        c, fn = gen_call(rng), "ctor_call"
    else:
        c, fn = gen_kw(rng), "ctor_kw"
        if c is None:
            return None
    c["mod"] = "unicodeobj"
    c["fn"] = fn
    # the Lean view of the objects
    if fn == "ctor_fmt":
        so = c["self"]
        c["py_self"] = so
        if so["exact"]:
            c["self"] = dict(so, tp=None, slot={"k": "default"})
        else:
            cls = str_sub(so["cls"][0], so["cls"][1], so["slot"])
            c["self"] = dict(so, tp=ty_of(cls), slot=lean_slot(so["slot"]))
    if fn == "ctor_mod":
        c["v"], c["w"] = mod_lean(c)
    if fn == "ctor_kw":
        c.update(kw_lean(c))
    if fn == "ctor_call":
        c["py_args"] = c["args"]
        c["args"] = [lean_obj(o) for o in c["py_args"]]
        if c["path"] == "sub":
            sc = c["subcls"]
            c["sub"] = ty_of(mk_class(str, sc[0], sc[1]))
    return c


def iterate(s):
    out = []
    for ch in s:
        out.append([ord(ch), ch is chr(ord(ch))])
    return out


def run_python(c):
    fn = c["fn"]
    if fn == "ctor_name":
        name = None if c["name"] is None else bytes(c["name"]).decode()
        return {"ok": classify(name)}
    if fn == "ctor_enc":
        h = "backslashreplace" if c["h"] == "bs" else "xmlcharrefreplace"
        s = "".join(map(chr, c["s"]))
        return common.py_result(lambda: list(s.encode(c["enc"], h)))
    if fn == "ctor_twin":
        s = "".join(map(chr, c["s"]))
        f = codecs.backslashreplace_errors if c["h"] == "bs" else codecs.xmlcharrefreplace_errors
        r, pos = f(UnicodeEncodeError("ascii", s, c["a"], c["b"], "r"))
        return {"ok": [[ord(ch) for ch in r], pos]}
    if fn == "ctor_bw":
        return run_bw(c)
    if fn == "ctor_mod":
        return run_mod(c)
    if fn == "ctor_tr":
        import _testinternalcapi
        f = _testinternalcapi._PyUnicode_TransformDecimalAndSpaceToASCII
        if c["arg"]["k"] == "int":
            arg = 5
        else:
            arg = "".join(map(chr, c["arg"]["s"]))

        def go():
            r = f(arg)
            return {"v": [ord(ch) for ch in r], "same": r is arg}
        return common.py_result(go)
    if fn == "ctor_iter":
        return {"ok": iterate("".join(map(chr, c["s"])))}
    if fn == "ctor_fmt":
        so = c["py_self"]
        text = "".join(map(chr, so["s"]))
        if so["exact"]:
            self = text
        else:
            self = str_sub(so["cls"][0], so["cls"][1], so["slot"])(text)
        spec = "".join(map(chr, c["spec"]))
        RET.clear()

        def go():
            r = self.__format__(spec)
            return describe(r, self, RET[-1] if RET else None, latin1=True)
        return common.py_result(go)
    if fn == "ctor_kw":
        return run_kw(c)
    if fn == "ctor_call":
        import _testcapi
        args = [build(o) for o in c["py_args"]]
        RET.clear()

        def go():
            if c["path"] == "vec":
                r = str(*args)
            elif c["path"] == "new":
                r = str.__new__(str, *args)
            elif c["path"] == "vec0":
                # an empty, non-NULL kwnames tuple (only a C caller passes one)
                r = _testcapi.pyobject_vectorcall(str, tuple(args), ())
            elif c["path"] == "new0":
                r = _testcapi.pyobject_vectorcall(str.__new__, (str,) + tuple(args), ())
            else:
                r = mk_class(str, c["subcls"][0], c["subcls"][1])(*args)
            return describe(r, args[0] if args else None, RET[-1] if RET else None)
        return common.py_result(go)
    raise ValueError(fn)


if __name__ == "__main__":
    import warnings
    warnings.simplefilter("ignore")
    common.main(gen_case, run_python, default_cases=17000)
