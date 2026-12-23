"""Differential test, slice "uenc" of unicodeobj (UO_SLICE=uenc; this file has no other slice):
the encode/decode entry points of Objects/unicodeobject.c that choose between the built-in
codecs and the codec registry (lean/PyLean/UnicodeObj/EncApi.lean) vs. CPython.

Usage: python3 difftest/unicodeobj_enc_diff.py [--cases N] [--seed S]

fn "uenc", field "api":
  bytes, bytearray, strnew   bytes.decode / bytearray.decode / str(obj, encoding, errors), which
                             call PyUnicode_FromEncodedObject (then PyUnicode_Decode,
                             unicode_check_encoding_errors, _Py_normalize_encoding)
  fromenc, decode            PyUnicode_FromEncodedObject / PyUnicode_Decode through ctypes, with
                             raw C-string names (invalid UTF-8, NULL) and data with NUL bytes
  encode                     str.encode (unicode_encode_impl behind its clinic converter), with
                             non-str, NUL and surrogate arguments
  asenc                      PyUnicode_AsEncodedString through ctypes (a non-str argument)
  asencobj, asdecobj,        the ABI-only PyUnicode_AsEncodedObject, PyUnicode_AsDecodedObject,
  asencuni, asdecuni         PyUnicode_AsEncodedUnicode, PyUnicode_AsDecodedUnicode
  twin_dec, twin_enc         codecs.decode / codecs.encode (the registry path) with a name the fast
                             path takes: the model predicts the fast path's result, plus the note
                             "decoding with '<name>' codec failed" on an exception
"dev": the case runs in a child `python3 -X dev` (unicode_check_encoding_errors looks names up).
"werr": RuntimeWarning is an error (the bytearray warning of PyUnicode_AsEncodedString raises).
"hook" (when not "werr"): RuntimeWarning is shown through a warnings.showwarning that re-enters
  Python while PyUnicode_AsEncodedString holds the encoder's bytearray: "raise" raises ValueError,
  "append" extends the bytearray by "hx", "set" replaces its contents by "hx", "clear" empties it
  (the uoenc-ba encoder keeps a reference to the bytearray it returns); CPython copies the
  bytearray after the warning (:3912-3913).
encode arguments: str, int, None ("not None") and instances of classes with long names of ASCII,
  two- and four-byte characters (the %.50s cut of _PyArg_BadArgument).

Names: every spelling of the twelve shortcut names (case, punctuation runs of any length,
non-ASCII separators, up to 100 bytes), one character past the 10-byte buffer, unknown names,
the empty name, and the test codecs "uoenc-*" registered by a search function here, whose coders
return str, bytes, bytearray, int, raise, or return a non-tuple, one with _is_text_encoding False
and one a plain tuple; names past 400 bytes for the %.400s truncation.
"""

import codecs
import ctypes
import json
import os
import subprocess
import sys
import warnings

import common

HERE = os.path.dirname(os.path.abspath(__file__))

TAGS = [("uoenc-good", 0), ("uoenc-swap", 1), ("uoenc-ba", 2), ("uoenc-int", 3), ("uoenc-raise", 4),
        ("uoenc-bad", 5), ("uoenc-nontext", 6), ("uoenc-tuple", 7)]


LAST_BA = [None]


def make_coder(k, enc):
    def coder(*args):
        n = len(args)
        if k in (0, 6, 7):
            return (b"enc" + bytes([n]), 0) if enc else ("dec" + str(n), 0)
        if k == 1:
            return ("s", 0) if enc else (b"b", 0)
        if k == 2:
            LAST_BA[0] = bytearray(b"ba")
            return (LAST_BA[0], 0)
        if k == 3:
            return (7, 0)
        if k == 4:
            raise ValueError("boom")
        return "x"
    return coder


def make_info(k):
    e, d = make_coder(k, True), make_coder(k, False)
    if k == 7:
        return (e, d, None, None)
    if k == 6:
        return codecs.CodecInfo(e, d, name="uoenc", _is_text_encoding=False)
    return codecs.CodecInfo(e, d, name="uoenc")


INFOS = [make_info(k) for k in range(8)]


def search(name):
    for p, k in TAGS:
        if name == p or name.startswith(p + "-"):
            return INFOS[k]
    return None


_registered = [False]


def setup():
    if not _registered[0]:
        codecs.register(search)
        _registered[0] = True


def s_of(cps):
    return "".join(map(chr, cps))


def enc_v(v):
    if type(v) is str:
        return {"str": [ord(c) for c in v]}
    if type(v) is bytes:
        return {"bytes": list(v)}
    if type(v) is bytearray:
        return {"bytearray": list(v)}
    if type(v) is int:
        return {"int": v}
    return {"other": type(v).__name__}


def obj_of(o):
    k = o["k"]
    if k == "bytes":
        return bytes(o["v"])
    if k == "bytearray":
        return bytearray(o["v"])
    if k == "mv":
        return memoryview(bytes(o["v"]))
    if k == "ncmv":
        return memoryview(b"abcd")[::2]
    if k == "str":
        return s_of(o["v"])
    if k == "int":
        return 5
    return None


def cname(x):
    return None if x is None else bytes(x)


def pyname(x):
    return bytes(x).decode("utf-8")


def call(c):
    api = c["api"]
    enc, err = c.get("enc"), c.get("errors")
    errs = None if err is None else s_of(err)
    pyapi = ctypes.pythonapi
    if api in ("bytes", "bytearray", "strnew"):
        o = obj_of(c["obj"])
        kw = {}
        if enc is not None:
            kw["encoding"] = pyname(enc)
        if errs is not None:
            kw["errors"] = errs
        if api == "strnew":
            return str(o, **kw)
        return o.decode(**kw)
    if api == "fromenc":
        f = pyapi.PyUnicode_FromEncodedObject
        f.restype, f.argtypes = ctypes.py_object, [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
        o = obj_of(c["obj"])
        return f(None if o is None else id(o), cname(enc), None if errs is None else errs.encode())
    if api == "decode":
        f = pyapi.PyUnicode_Decode
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.c_char_p, ctypes.c_ssize_t, ctypes.c_char_p, ctypes.c_char_p]
        d = bytes(c["data"])
        return f(d, len(d), cname(enc), None if errs is None else errs.encode())
    if api == "encode":
        s = s_of(c["s"])
        args = {}
        for k, key in (("encarg", "encoding"), ("errarg", "errors")):
            a = c.get(k)
            if a is not None:
                if a["k"] == "str":
                    args[key] = s_of(a["s"])
                elif a["k"] == "none":
                    args[key] = None
                elif a["k"] == "cls":
                    args[key] = type(s_of(a["s"]), (), {})()
                else:
                    args[key] = 5
        return s.encode(**args)
    if api in ("asenc", "asencobj", "asdecobj", "asencuni", "asdecuni"):
        name = {"asenc": "PyUnicode_AsEncodedString", "asencobj": "PyUnicode_AsEncodedObject",
                "asdecobj": "PyUnicode_AsDecodedObject", "asencuni": "PyUnicode_AsEncodedUnicode",
                "asdecuni": "PyUnicode_AsDecodedUnicode"}[api]
        f = getattr(pyapi, name)
        f.restype, f.argtypes = ctypes.py_object, [ctypes.py_object, ctypes.c_char_p, ctypes.c_char_p]
        return f(obj_of(c["obj"]), cname(enc), None if errs is None else errs.encode())
    if api == "twin_dec":
        args = [bytes(c["data"]), pyname(enc)] + ([] if errs is None else [errs])
        return codecs.decode(*args)
    if api == "twin_enc":
        args = [s_of(c["s"]), pyname(enc)] + ([] if errs is None else [errs])
        return codecs.encode(*args)
    raise RuntimeError("bad api " + api)


def run_local(c):
    setup()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        if c["werr"]:
            warnings.simplefilter("error", RuntimeWarning)
        elif c.get("hook"):
            warnings.simplefilter("always", RuntimeWarning)
            hook, hx = c["hook"], bytes(c.get("hx") or [])

            def showwarning(*a, **k):
                ba = LAST_BA[0]
                if hook == "raise":
                    raise ValueError("hook")
                if hook == "append":
                    ba.extend(hx)
                elif hook == "set":
                    ba[:] = hx
                elif hook == "clear":
                    ba.clear()
            warnings.showwarning = showwarning
        try:
            return {"v": enc_v(call(c))}
        except Exception as x:
            return {"exc": type(x).__name__, "msg": str(x), "notes": list(getattr(x, "__notes__", []))}


def run_python(c):
    if c["dev"]:
        code = ("import sys, json; sys.path.insert(0, %r); import unicodeobj_enc_diff as M; "
                "print(json.dumps(M.run_local(json.loads(sys.argv[1]))))" % HERE)
        p = subprocess.run([sys.executable, "-X", "dev", "-c", code, json.dumps(c)],
                           capture_output=True, text=True, check=True)
        return {"ok": json.loads(p.stdout.strip().splitlines()[-1])}
    return common.py_result(lambda: run_local(c))


# ---- generators ----

KEYS = ["utf8", "utf_8", "utf16", "utf_16", "utf32", "utf_32", "ascii", "us_ascii", "latin1", "latin_1",
        "iso_8859_1", "iso8859_1"]
PUNCT = list(" -_,;:/#\t+=!~") + ["\u00e9", "\u20ac", "\u00a0", "\U0001f600"]


def rand_case(rng, s):
    return "".join(ch.upper() if rng.random() < 0.4 else ch for ch in s)


def punct_run(rng, lo, hi):
    return "".join(rng.choice(PUNCT) for _ in range(rng.randint(lo, hi)))


def spelling(rng):
    """A name whose normalization is one of the twelve keys."""
    key = rng.choice(KEYS)
    big = rng.random() < 0.15
    parts = key.split("_")
    sep = lambda: punct_run(rng, 1, 30 if big else 3)
    s = sep().join(parts) if len(parts) > 1 else key
    s = punct_run(rng, 0, 40 if big else 2) + s + punct_run(rng, 0, 40 if big else 2)
    return rand_case(rng, s)


def near_miss(rng):
    """A key with one more letter or a trailing dot: not a key, and never a real codec name (a dot
    inside would be: encodings.search_function retries with "." replaced by "_")."""
    key = rng.choice(KEYS)
    r = rng.random()
    if r < 0.6:
        s = key + rng.choice(["x", "q", ".", "xx"])
    else:
        s = rng.choice(["x", "q"]) + key
    return rand_case(rng, s)


def tag_name(rng):
    p, _ = rng.choice(TAGS)
    r = rng.random()
    if r < 0.5:
        s = p
    elif r < 0.7:
        s = p + "-" + rng.choice(["x", "\u00e9", "\u00e9" * rng.randint(150, 260), "x" * rng.randint(380, 420),
                                  "\U0001f600" * rng.randint(90, 110)])
    elif r < 0.85:
        s = p.replace("-", " ")
    else:
        s = p.replace("-", "_")  # not the test codec
    return rand_case(rng, s)


def unknown_name(rng):
    return rng.choice(["", "zq", "zq-" + "x" * rng.randint(0, 20), "\u00e9\u00e9", " ", "-", "zq\u20ac",
                       "x" * rng.randint(5, 30)])


def py_name(rng):
    r = rng.random()
    if r < 0.45:
        return spelling(rng)
    if r < 0.6:
        return near_miss(rng)
    if r < 0.85:
        return tag_name(rng)
    return unknown_name(rng)


def c_name(rng):
    r = rng.random()
    if r < 0.1:
        return None
    if r < 0.2:
        return list(rng.choice([b"utf\xff8", b"UTF\xc38", b"zz\xff", b"uoenc-good-\xff", b"latin\x801",
                                b"\xfe\xfe", b"ascii\xff"]))
    return list(py_name(rng).encode("utf-8"))


BPOOL = [0x41, 0x00, 0x7f, 0x80, 0xc3, 0xa9, 0xff, 0xfe, 0xed, 0xa0, 0xd8, 0xdc, 0xf0, 0x9f]
SPOOL = [0x41, 0, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x20ac, 0xd800, 0xdc80, 0xdfff, 0x10000, 0x10ffff]
ERRS = [None, None, "strict", "ignore", "replace", "surrogateescape", "backslashreplace", "surrogatepass",
        "xmlcharrefreplace", "uo_nonesuch", "namereplace"]


def rbytes(rng, lo=0):
    return [rng.choice(BPOOL) for _ in range(rng.randint(lo, 8))]


def rstr(rng, ascii_only=False):
    pool = [0x41, 0x62, 0x7f, 0x20] if ascii_only else SPOOL
    return [rng.choice(pool) for _ in range(rng.randint(0, 6))]


def rerr(rng, enc=False):
    e = rng.choice(ERRS)
    if enc and e == "namereplace":
        e = "replace"
    return None if e is None else [ord(ch) for ch in e]


def cls_arg(rng):
    """An instance of a class whose name is around the 50-byte cut of %.50s."""
    ch = rng.choice(["x", "\u00e9", "\u20ac", "\U0001f600"])
    n = 50 // len(ch.encode()) + rng.randint(-2, 2)
    return {"k": "cls", "s": [ord(x) for x in ch * max(n, 1)]}


def add_hook(rng, c):
    if not c["werr"] and rng.random() < 0.6:
        c["hook"] = rng.choice(["raise", "append", "set", "clear"])
        c["hx"] = rbytes(rng)
        if rng.random() < 0.5:
            name = rand_case(rng, rng.choice(["uoenc-ba", "uoenc-ba-x", "uoenc ba", "uoenc-ba-" + "x" * 400]))
            if c["api"] == "asenc":
                c["enc"] = list(name.encode())
            elif c.get("encarg") is not None and c["encarg"]["k"] == "str":
                c["encarg"] = {"k": "str", "s": [ord(x) for x in name]}


def gen_case(rng):
    api = rng.choice(["bytes", "bytes", "bytearray", "strnew", "fromenc", "decode", "decode", "encode", "encode",
                      "asenc", "asencobj", "asdecobj", "asencuni", "asdecuni", "twin_dec", "twin_enc"])
    c = {"mod": "unicodeobj", "fn": "uenc", "api": api, "dev": rng.random() < 0.02,
         "werr": rng.random() < 0.3, "enc": None, "errors": None}
    if api in ("bytes", "bytearray"):
        c["obj"] = {"k": api, "v": rbytes(rng)}
        c["enc"] = None if rng.random() < 0.1 else list(py_name(rng).encode())
        c["errors"] = rerr(rng)
    elif api == "strnew":
        k = rng.choice(["bytes", "bytes", "bytearray", "mv", "ncmv", "str", "int"])
        c["obj"] = {"k": k, "v": rstr(rng) if k == "str" else rbytes(rng)}
        c["enc"] = list(py_name(rng).encode()) if rng.random() < 0.9 else None
        c["errors"] = rerr(rng)
        if c["enc"] is None and c["errors"] is None:
            c["errors"] = [ord(ch) for ch in "strict"]
    elif api == "fromenc":
        k = rng.choice(["bytes", "bytes", "bytearray", "mv", "ncmv", "str", "int", "null"])
        c["obj"] = {"k": k, "v": rstr(rng) if k == "str" else rbytes(rng)}
        c["enc"] = c_name(rng)
        c["errors"] = rerr(rng)
    elif api == "decode":
        c["data"] = rbytes(rng)
        c["enc"] = c_name(rng)
        c["errors"] = rerr(rng)
    elif api == "encode":
        c["s"] = rstr(rng)
        r = rng.random()
        if r < 0.1:
            c["encarg"] = None
        elif r < 0.13:
            c["encarg"] = {"k": "int"}
        elif r < 0.15:
            c["encarg"] = rng.choice([{"k": "none"}, cls_arg(rng)])
        elif r < 0.2:
            c["encarg"] = {"k": "str", "s": rng.choice([[0x75, 0, 0x38], [0xd800], [0x61, 0xdfff]])}
        else:
            c["encarg"] = {"k": "str", "s": [ord(ch) for ch in py_name(rng)]}
        r = rng.random()
        if c["encarg"] is None or r < 0.3:
            c["errarg"] = None
        elif r < 0.33:
            c["errarg"] = {"k": "int"}
        elif r < 0.35:
            c["errarg"] = rng.choice([{"k": "none"}, cls_arg(rng)])
        elif r < 0.4:
            c["errarg"] = {"k": "str", "s": rng.choice([[0x73, 0], [0xd800]])}
        else:
            e = rerr(rng, enc=True)
            c["errarg"] = None if e is None else {"k": "str", "s": e}
        add_hook(rng, c)
    elif api == "asenc":
        c["obj"] = {"k": "str", "v": rstr(rng)} if rng.random() < 0.9 else {"k": rng.choice(["bytes", "int"]), "v": []}
        c["enc"] = c_name(rng)
        c["errors"] = rerr(rng, enc=True)
        add_hook(rng, c)
    elif api in ("asencobj", "asdecobj", "asencuni", "asdecuni"):
        if rng.random() < 0.9:
            c["obj"] = {"k": "str", "v": rstr(rng, ascii_only=True)}
        else:
            c["obj"] = {"k": rng.choice(["bytes", "int"]), "v": []}
        r = rng.random()
        if r < 0.15:
            c["enc"] = None
        elif r < 0.85:
            c["enc"] = list(tag_name(rng).encode())
        else:
            c["enc"] = list(unknown_name(rng).encode())
        c["errors"] = None if c["enc"] is None else rerr(rng)
        c["dev"] = False
    else:
        c["enc"] = list(spelling(rng).encode())
        c["errors"] = rerr(rng, enc=api == "twin_enc")
        if api == "twin_dec":
            c["data"] = rbytes(rng)
        else:
            c["s"] = rstr(rng)
        c["dev"] = False
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
