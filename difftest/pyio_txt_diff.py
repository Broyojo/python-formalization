"""Differential test: the core of _pyio.TextIOWrapper (_read_chunk, read, readline, tell,
seek, truncate, __init__, _configure, reconfigure) against the Lean model
(lean/PyLean/PyIO/Txt.lean, TxtInit.lean).

Usage: python3 difftest/pyio_txt_diff.py [--cases N] [--seed S]

Every object the wrapper talks to is an `Opq`: each attribute lookup, call, bool(), len()
and repr() on it is an event, and so are codecs.getincrementaldecoder/-encoder, codecs.lookup,
codecs.lookup_error, IncrementalNewlineDecoder(...), text_encoding(...) and
_get_locale_encoding(). An event is logged, may first change the wrapper's fields (re-entry),
and answers or raises. In "script" cases the answers are random (wrong types, None, short
reads, exceptions); in "real" cases an Opq forwards to a real io.BytesIO and real codecs
(utf-8, utf-16, utf-32, utf-7, iso2022_jp, latin-1, ...) and records their answers. Python
runs first and records every answer; the model replays them and must make the same requests
in the same order, return the same results / exceptions, and leave the same fields.
"""

import codecs
import io
import math
import sys
import types

import _pyio

import common

LOG = []
SCRIPT = []
OBJS = []
ST = {"mode": "script", "rng": None, "obj": None, "ppatch": 0.0, "limit": 300}
STATS = {}
METH = {}  # id of a method handle -> attribute name
REAL_TEXT_ENCODING = _pyio.text_encoding
REAL_NL = _pyio.IncrementalNewlineDecoder


class Stop(Exception):
    pass


class Opq:
    __slots__ = ("_i", "_t")

    def __init__(self, t=None):
        object.__setattr__(self, "_i", len(OBJS))
        object.__setattr__(self, "_t", t)
        OBJS.append(self)

    def __getattr__(self, a):
        i = object.__getattribute__(self, "_i")
        t = object.__getattribute__(self, "_t")
        real = None if t is None else (lambda: wrap(getattr(t, a)))
        v = event(["get", i, a], real, lambda: gen_get(a), enc)
        if isinstance(v, Opq):
            METH[v._i] = a
        return v

    def __call__(self, *args, **kw):
        i = object.__getattribute__(self, "_i")
        t = object.__getattribute__(self, "_t")
        ev = ["call", i, [enc(x) for x in args], [[k, enc(v)] for k, v in kw.items()]]
        real = None if t is None else (lambda: wrap(t(*[unwrap(x) for x in args],
                                                      **{k: unwrap(v) for k, v in kw.items()})))
        return event(ev, real, lambda: gen_call(METH.get(i, "?")), enc)

    def __bool__(self):
        t = object.__getattribute__(self, "_t")
        real = None if t is None else (lambda: bool(t))
        return event(["truth", self._i], real, lambda: ST["rng"].random() < 0.8, lambda v: v)

    def __len__(self):
        t = object.__getattribute__(self, "_t")
        real = None if t is None else (lambda: len(t))
        return event(["len", self._i], real, lambda: ST["rng"].choice([0, 1, 1, 2, 3, 5, 9]), lambda v: v)

    def __repr__(self):
        return event(["repr", self._i], None, lambda: "R%d" % self._i, lambda v: v)


def oid(x):
    return x._i if isinstance(x, Opq) else enc(x)


def wrap(x):
    if x is None or isinstance(x, (bool, int, bytes, str, Opq)):
        return x
    if isinstance(x, tuple):
        return tuple(wrap(y) for y in x)
    return Opq(x)


def unwrap(x):
    if isinstance(x, Opq):
        t = object.__getattribute__(x, "_t")
        return x if t is None else t
    if isinstance(x, tuple):
        return tuple(unwrap(y) for y in x)
    return x


def enc(v):
    if v is None or isinstance(v, bool):
        return v
    if isinstance(v, int):
        return {"i": v}
    if isinstance(v, bytes):
        return {"b": list(v)}
    if isinstance(v, str):
        return {"s": [ord(c) for c in v]}
    if isinstance(v, tuple):
        return {"t": [enc(x) for x in v]}
    if isinstance(v, Opq):
        return {"o": v._i}
    raise Exception("unencodable %r" % (type(v),))


def exc_json(e):
    return {"cls": type(e).__name__, "msg": str(e), "mro": [c.__name__ for c in type(e).__mro__]}


def event(ev, real, gen, encf):
    LOG.append(ev)
    rng = ST["rng"]
    patch = {}
    if len(LOG) > ST["limit"]:
        e = Stop("stop")
        SCRIPT.append({"patch": patch, "raise": exc_json(e)})
        raise e
    if rng.random() < ST["ppatch"]:
        patch = gen_patch()
        apply_patch(patch)
    try:
        v = real() if (real is not None and ST["mode"] == "real") else gen()
    except Exception as e:
        SCRIPT.append({"patch": patch, "raise": exc_json(e)})
        raise
    SCRIPT.append({"patch": patch, "ans": encf(v)})
    return v


# --- random answers ---------------------------------------------------------------

def rbytes(rng, n=6):
    return bytes(rng.choice(b"ab\r\n\x00\xc3\xa9") for _ in range(rng.randint(0, n)))


def rstr(rng, n=6):
    return "".join(rng.choice("ab\r\n\xe9€") for _ in range(rng.randint(0, n)))


def rexc(rng):
    return rng.choice([ValueError("v"), OSError("o"), LookupError("lk"), AttributeError("at"),
                       TypeError("ty"), UnicodeDecodeError("utf-8", b"\xff", 0, 1, "bad")])


def gen_get(a):
    rng = ST["rng"]
    r = rng.random()
    if a == "closed":
        if r < 0.85:
            return rng.random() < 0.15
        if r < 0.9:
            return Opq()
        raise rexc(rng)
    if r < 0.88:
        return Opq()
    if r < 0.95:
        raise AttributeError("no " + a)
    if r < 0.98:
        raise rexc(rng)
    return None


def gen_call(m):
    rng = ST["rng"]
    r = rng.random()
    if r < 0.04:
        raise rexc(rng)
    if m in ("read1", "read"):
        if r < 0.75:
            return rbytes(rng) if rng.random() < 0.85 else b""
        return rng.choice([None, "ab", Opq(), 5, (b"a",)])
    if m == "decode":
        if r < 0.8:
            return rstr(rng)
        return rng.choice([b"ab", None, Opq(), 3, ("a",)])
    if m == "getstate":
        if r < 0.8:
            return (rbytes(rng, 2) if rng.random() < 0.4 else b"", rng.choice([0, 0, 1, 2, 2**64 + 1]))
        return rng.choice([None, (b"",), (b"", 0, 1), Opq(), (Opq(), 1), ("ab", 0), "ab", b"\x00\x01", 7])
    if m in ("tell", "seek", "truncate"):
        if r < 0.8:
            return rng.choice([0, 1, 3, 7, 100, -1, 2**63])
        return rng.choice([None, True, "x", Opq()])
    if m in ("readable", "writable", "seekable"):
        return rng.choice([True, True, False, Opq(), 1, 0])
    if m == "__index__":
        return rng.choice([0, 1, 2, 5, -1, -3, 100, True, "x", None, Opq()])
    if m == "?":
        return Opq() if r < 0.5 else None
    return rng.choice([None, None, None, 0, Opq()])


FIELDS = {"buffer": "_buffer", "decoder": "_decoder", "encoder": "_encoder",
          "decoded": "_decoded_chars", "used": "_decoded_chars_used", "snapshot": "_snapshot",
          "seekable": "_seekable", "telling": "_telling", "hasRead1": "_has_read1",
          "b2c": "_b2cratio", "encoding": "_encoding", "errors": "_errors",
          "readuniversal": "_readuniversal", "readtranslate": "_readtranslate",
          "readnl": "_readnl", "writetranslate": "_writetranslate", "writenl": "_writenl",
          "lineBuffering": "_line_buffering", "writeThrough": "_write_through"}
RAW = {"used", "hasRead1", "readuniversal", "readtranslate", "writetranslate"}


def enc_float(x):
    if x == 0:
        return [0, 0]
    m, e = math.frexp(x)
    return [int(m * 2 ** 53), e - 53]


def enc_field(k, v):
    if k in RAW:
        return v
    if k == "b2c":
        return enc_float(v)
    return enc(v)


def gen_field(k):
    rng = ST["rng"]
    if k in ("decoder", "encoder"):
        return rng.choice([None, Opq(), Opq()])
    if k == "buffer":
        return Opq() if rng.random() < 0.92 else None
    if k == "decoded":
        return rstr(rng, 8) if rng.random() < 0.95 else rng.choice([b"ab\n", ("a",), None])
    if k == "used":
        return rng.randint(0, 4)
    if k == "snapshot":
        r = rng.random()
        if r < 0.3:
            return None
        if r < 0.92:
            return (rng.choice([0, 1, 2]), rbytes(rng, 8))
        return rng.choice([(1,), Opq(), (None, b"a"), (0, "ab"), (0, Opq())])
    if k in ("seekable", "telling"):
        return rng.choice([True, True, False, Opq()])
    if k in ("hasRead1", "readuniversal", "readtranslate", "writetranslate"):
        return rng.random() < 0.6
    if k == "b2c":
        return rng.choice([0.0, 1.0, 0.5, 2.0, 1 / 3, 7 / 3, 4.0, 1e-3])
    if k in ("encoding",):
        return rng.choice(["utf-8", "latin-1", None, 5])
    if k == "errors":
        return rng.choice(["strict", "replace", None])
    if k in ("readnl", "writenl"):
        return rng.choice([None, "", "\n", "\r", "\r\n"])
    return rng.choice([True, False, None])


def gen_patch():
    rng = ST["rng"]
    k = rng.choice(list(FIELDS))
    return {k: enc_field(k, gen_field(k))}


def dec(j):
    if j is None or isinstance(j, bool):
        return j
    if "i" in j:
        return j["i"]
    if "b" in j:
        return bytes(j["b"])
    if "s" in j:
        return "".join(map(chr, j["s"]))
    if "t" in j:
        return tuple(dec(x) for x in j["t"])
    return OBJS[j["o"]]


def apply_patch(p):
    o = ST["obj"]
    for k, v in p.items():
        if k in RAW:
            val = v
        elif k == "b2c":
            val = math.ldexp(v[0], v[1])
        else:
            val = dec(v)
        setattr(o, FIELDS[k], val)


def enc_state(o):
    return {k: enc_field(k, getattr(o, f)) for k, f in FIELDS.items()}


# --- the patched module functions ---------------------------------------------------

def fake_getincdec(e):
    return event(["getIncDec", enc(e)], lambda: wrap(codecs.getincrementaldecoder(e)),
                 lambda: gen_factory(), enc)


def fake_getincenc(e):
    return event(["getIncEnc", enc(e)], lambda: wrap(codecs.getincrementalencoder(e)),
                 lambda: gen_factory(), enc)


def gen_factory():
    rng = ST["rng"]
    if rng.random() < 0.1:
        raise rng.choice([LookupError("unknown encoding: x"), ValueError("v")])
    return Opq()


def fake_lookup(e):
    v = event(["isText", enc(e)], lambda: codecs.lookup(e)._is_text_encoding,
              lambda: gen_bool_or_lookup(), lambda v: v)
    return types.SimpleNamespace(_is_text_encoding=v)


def gen_bool_or_lookup():
    rng = ST["rng"]
    if rng.random() < 0.1:
        raise LookupError("unknown encoding")
    return rng.random() < 0.85


def fake_lookup_error(e):
    def gen():
        if ST["rng"].random() < 0.2:
            raise LookupError("unknown error handler name")
        return None
    event(["lookupError", enc(e)], lambda: (codecs.lookup_error(e), None)[1], gen, lambda v: None)


# the rest of `codecs` (IncrementalDecoder, used by the real IncrementalNewlineDecoder) is real
FAKE_CODECS = types.SimpleNamespace(**vars(codecs))
FAKE_CODECS.getincrementaldecoder = fake_getincdec
FAKE_CODECS.getincrementalencoder = fake_getincenc
FAKE_CODECS.lookup = fake_lookup
FAKE_CODECS.lookup_error = fake_lookup_error


def fake_nl(d, translate):
    return event(["nlDec", oid(d), translate], lambda: Opq(REAL_NL(unwrap(d), translate)),
                 lambda: Opq(), enc)


def fake_text_encoding(e, stacklevel=2):
    def gen():
        return ST["rng"].choice(["utf-8"] * 6 + ["locale", "latin-1", None, 5, ("a",), Opq()])
    return event(["textEncoding", enc(e)], lambda: REAL_TEXT_ENCODING(e), gen, enc)


class TW(_pyio.TextIOWrapper):
    def __del__(self):
        pass

    def _get_locale_encoding(self):
        return event(["locale"], lambda: "UTF-8",
                     lambda: ST["rng"].choice(["UTF-8", "latin-1", 5, Opq()]), enc)


TW.__name__ = TW.__qualname__ = "TextIOWrapper"

# --- cases -------------------------------------------------------------------------

REAL_CODECS = ["utf-8", "utf-8", "utf-16", "utf-16-le", "utf-32", "utf-7", "iso2022_jp",
               "latin-1", "shift_jis", "utf-8-sig", "cp1252"]
ALPHA = ["a", "b", "\r", "\n", "\r\n", "\xe9", "€", "あ", "\U0001f600", "z"]


def newline_fields(nl):
    return {"readuniversal": not nl, "readtranslate": nl is None, "readnl": enc(nl),
            "writetranslate": nl != "", "writenl": enc(nl or "\n")}


def rsize(rng):
    r = rng.random()
    if r < 0.75:
        return {"i": rng.choice([-1, 0, 1, 2, 3, 5, 8, 20, 100])}
    if r < 0.82:
        return None
    return rng.choice([True, False, {"s": [120]}, {"b": [120]}, {"t": [{"i": 1}]}, {"o": "new"},
                       {"i": 2**64}])


def gen_ops(rng, real):
    ops = []
    for _ in range(rng.randint(1, 7 if real else 3)):
        r = rng.random()
        tells = [i for i, o in enumerate(ops) if o["op"] == "tell"]
        if r < 0.2:
            ops.append({"op": "read", "size": rsize(rng)})
        elif r < 0.4:
            ops.append({"op": "readline", "size": rsize(rng)})
        elif r < 0.55:
            ops.append({"op": "tell"})
        elif r < 0.75:
            if tells and rng.random() < 0.7:
                c = {"ref": rng.choice(tells)}
            else:
                c = rng.choice([{"i": 0}, {"i": 0}, {"i": rng.randint(1, 40)}, {"i": -1},
                                {"i": (1 << 192) * rng.randint(1, 3) + rng.randint(0, 9)},
                                {"i": (1 << 64) + 3}, {"i": (1 << 256)}, True, None, {"s": [48]}])
            w = rng.choice([{"i": 0}] * 5 + [{"i": 1}, {"i": 2}, {"i": 3}, True, None, {"s": [49]}])
            ops.append({"op": "seek", "cookie": c, "whence": w})
        elif r < 0.82:
            ops.append({"op": "truncate", "pos": rng.choice([None, None, {"i": 2}, {"i": 0}])})
        elif r < 0.92 or real:
            ops.append({"op": "readChunk"})
        elif r < 0.95:
            ops.append({"op": "init", "buffer": {"o": "new"},
                        "encoding": rng.choice([None, None, None, {"s": list(b"utf-8")}, {"s": list(b"locale")},
                                                {"i": 5}, {"t": [{"i": 1}]}, {"t": []},
                                                {"t": [{"i": 1}, {"i": 2}]}]),
                        "errors": rng.choice([None, {"s": list(b"strict")}, {"i": 5}, {"t": []}]),
                        "newline": rng.choice([None, {"s": []}, {"s": [10]}, {"s": [13, 10]},
                                               {"s": [120]}, {"i": 3}, {"o": "new"}]),
                        "lineBuffering": rng.choice([True, False]),
                        "writeThrough": rng.choice([True, False])})
        elif r < 0.97:
            ops.append({"op": "configure",
                        "encoding": {"s": list(b"utf-8")}, "errors": {"s": list(b"strict")},
                        "newline": rng.choice([None, {"s": []}, {"s": [10]}, {"s": [13]}, {"o": "new"}]),
                        "lineBuffering": rng.choice([True, False]),
                        "writeThrough": rng.choice([True, None])})
        else:
            op = {"op": "reconfigure",
                  "encoding": rng.choice([None, None, {"s": list(b"latin-1")}, {"s": list(b"locale")},
                                          {"i": 7}, {"t": [{"i": 1}]}]),
                  "errors": rng.choice([None, None, {"s": list(b"replace")}, {"i": 7}, {"t": []}]),
                  "lineBuffering": rng.choice([None, True]),
                  "writeThrough": rng.choice([None, False])}
            if rng.random() < 0.5:
                op["newline"] = rng.choice([None, {"s": []}, {"s": [10]}, {"s": [120]}, {"i": 1}])
            ops.append(op)
    return ops


def resolve_new(j):
    """Replace {"o": "new"} in an op's arguments by a fresh Opq."""
    if isinstance(j, dict):
        if j.get("o") == "new":
            return {"o": Opq()._i}
        return {k: resolve_new(v) for k, v in j.items()}
    if isinstance(j, list):
        return [resolve_new(x) for x in j]
    return j


def run_ops(o, ops, results, vals):
    for op in ops:
        def arg(k):
            a = op[k]
            if isinstance(a, dict) and "ref" in a:
                return vals[a["ref"]]
            return dec(a)
        k = op["op"]
        v = None
        try:
            if k == "readChunk":
                v = o._read_chunk()
            elif k == "read":
                v = o.read(arg("size"))
            elif k == "readline":
                v = o.readline(arg("size"))
            elif k == "tell":
                v = o.tell()
            elif k == "truncate":
                v = o.truncate(arg("pos"))
            elif k == "seek":
                v = o.seek(arg("cookie"), arg("whence"))
            elif k == "init":
                _pyio.TextIOWrapper.__init__(o, arg("buffer"), arg("encoding"), arg("errors"),
                                             arg("newline"), arg("lineBuffering"), arg("writeThrough"))
                v = None
            elif k == "configure":
                o._configure(arg("encoding"), arg("errors"), arg("newline"), arg("lineBuffering"),
                             arg("writeThrough"))
                v = None
            elif k == "reconfigure":
                kw = {"encoding": arg("encoding"), "errors": arg("errors"),
                      "line_buffering": arg("lineBuffering"), "write_through": arg("writeThrough")}
                if "newline" in op:
                    kw["newline"] = arg("newline")
                o.reconfigure(**kw)
                v = None
            results.append(["ok", enc(v)])
        except Exception as e:
            results.append(["exc", type(e).__name__, str(e)])
            v = None
        vals.append(v if k not in ("init", "configure", "reconfigure") else None)


def gen_case(rng):
    LOG.clear()
    SCRIPT.clear()
    OBJS.clear()
    METH.clear()
    ST["rng"] = rng
    real = rng.random() < 0.45
    ST["mode"] = "real" if real else "script"
    ST["ppatch"] = 0.01 if real else rng.choice([0.0, 0.05, 0.15])
    o = TW.__new__(TW)
    ST["obj"] = o
    check_errors = rng.random() < 0.3
    if real:
        codec = rng.choice(REAL_CODECS)
        n = rng.choice([0, 1, 3, 8, 20, 60]) if rng.random() < 0.9 else rng.randint(700, 1500)
        text = "".join(rng.choice(ALPHA) for _ in range(n))
        try:
            data = text.encode(codec)
        except UnicodeError:
            data = text.encode("utf-8")
            codec = "utf-8"
        nl = rng.choice([None, None, "", "\n", "\r", "\r\n"])
        st = {"buffer": enc(Opq(io.BytesIO(data))), "decoder": None, "encoder": None,
              "decoded": enc(""), "used": 0, "snapshot": None, "seekable": True, "telling": True,
              "hasRead1": rng.random() < 0.7, "b2c": [0, 0], "encoding": enc(codec),
              "errors": enc(rng.choice(["strict", "strict", "replace"])),
              "lineBuffering": False, "writeThrough": False}
        st.update(newline_fields(nl))
    else:
        st = {k: enc_field(k, gen_field(k)) for k in FIELDS}
        if rng.random() < 0.7:
            st.update(newline_fields(rng.choice([None, "", "\n", "\r", "\r\n"])))
    apply_patch(st)
    ops = resolve_new(gen_ops(rng, real))
    saved = (_pyio.codecs, _pyio.IncrementalNewlineDecoder, _pyio.text_encoding, _pyio._CHECK_ERRORS)
    _pyio.codecs, _pyio.IncrementalNewlineDecoder, _pyio.text_encoding = FAKE_CODECS, fake_nl, fake_text_encoding
    _pyio._CHECK_ERRORS = check_errors
    results, vals = [], []
    try:
        run_ops(o, ops, results, vals)
    finally:
        _pyio.codecs, _pyio.IncrementalNewlineDecoder, _pyio.text_encoding, _pyio._CHECK_ERRORS = saved
    for op, r in zip(ops, results):
        key = (ST["mode"], op["op"], r[0], r[2][:50] if r[0] == "exc" else
               ("cookie>2**64" if op["op"] == "tell" and isinstance(r[1], dict) and "i" in r[1] and r[1]["i"] >= 2**64 else ""))
        STATS[key] = STATS.get(key, 0) + 1
    expect = {"results": results, "log": list(LOG), "state": enc_state(o), "left": 0}
    return {"mod": "pyio", "fn": "txt", "mode": ST["mode"], "state": st, "ops": ops,
            "script": list(SCRIPT), "checkErrors": check_errors, "expect": expect}


def run_python(c):
    return {"ok": c["expect"]}


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    import atexit, os
    if os.environ.get("TXT_STATS"):
        atexit.register(lambda: [print(v, k, file=sys.stderr) for k, v in sorted(STATS.items())])
    common.main(gen_case, run_python, default_cases=20000)
