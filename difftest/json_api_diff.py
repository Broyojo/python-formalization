"""Lib/json/__init__.py on scripted objects: `dump`, `dumps`, `detect_encoding`, `load` and `loads`.

`cls`, the options, the hooks, `fp`, the document and all that they return can be an `Ext`: every operation on it (a read,
a call, `bool()`, `len()`, an item, `iter()`, `next()`, a format, `isinstance`) writes a line to a log and takes its outcome
from a tape: a value, `StopIteration` with any value, a `ValueError` or another exception. The globals `JSONEncoder`,
`JSONDecoder`, `JSONDecodeError`, `_default_encoder`, `_default_decoder`, and `loads` for `load`, are scripted too; the two
classes refuse a keyword as the real ones do. Documents are also real `str`, `bytes`, `bytearray` and other values. The
result of a case is the outcome, exceptions included, and the log, as in lean/PyLean/JsonMod/ApiObjTape.lean.

The generator runs the case once to choose for each step an outcome of the kind it can have."""

import json as J
import json.decoder
import json.encoder

import common

REAL = {"JSONEncoder": json.encoder.JSONEncoder, "JSONDecoder": json.decoder.JSONDecoder}


class Boom(BaseException):
    def __init__(self, n):
        self.n = n


class State:
    def __init__(self, tape, pick=None):
        self.tape, self.log, self.pick, self.used = list(tape), [], pick, []

    def step(self, op, *args):
        self.log.append([{"g": op}] + [enc(a) for a in args])
        act = self.tape.pop(0) if self.tape else self.pick(op, args) if self.pick else {"ret": None}
        self.used.append(act)
        if "ret" in act:
            return dec(act["ret"])
        if "stop" in act:
            v = dec(act["stop"])
            raise StopIteration if v is None and len(self.log) % 2 else StopIteration(v)
        if "ve" in act:
            raise ValueError(act["ve"])
        raise Boom(act["err"])


ST = None


def name(o):
    return object.__getattribute__(o, "n")


class Base:
    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattribute__(self, k):
        return ST.step("get", self, G(k))

    def __call__(self, /, *args, **kws):
        return ST.step("call", self, *args, *[(G(k), v) for k, v in kws.items()])


class G(Base):
    """A global, or a name in the log."""

    def __call__(self, /, *args, **kws):
        n = name(self)
        if n in REAL:
            REAL[n](**dict.fromkeys(kws))
        r = Base.__call__(self, *args, **kws)
        return Boom(name(r)) if n == "JSONDecodeError" else r


class Scripted(Base):
    def __bool__(self):
        return ST.step("bool", self)

    def __len__(self):
        return ST.step("len", self)

    def __getitem__(self, i):
        return ST.step("item", self, i)

    def __format__(self, spec):
        return ST.step("format", self)


class Ext(Scripted):
    def __iter__(self):
        return ST.step("iter", self)

    def __next__(self):
        return ST.step("next", self)


class Ext2(Scripted):
    __iter__ = None  # not iterable, although it has items


TYPES = {str: "str", bytes: "bytes", bytearray: "bytearray"}


def isinstance_(o, t):
    return ST.step("isinstance", o, t) if type(o) in (Ext, Ext2) else isinstance(o, t)


def cps(s):
    return [ord(c) for c in s]


def enc(v):
    t = type(v)
    if v is None or t is bool:
        return v
    if t is int:
        return {"i": str(v)}
    if t is str:
        return {"s": cps(v)}
    if t in (Ext, Ext2):
        return {"e": name(v)}
    if t is G:
        return {"g": name(v)}
    if t in (bytes, bytearray):
        return {"t": [{"g": "bytes"}, {"l": [enc(x) for x in v]}]}
    if t is tuple:
        return {"t": [enc(x) for x in v]}
    if v in TYPES:
        return {"g": TYPES[v]}
    return {"?": t.__name__}


def dec(j, ba=False):
    if j is None or type(j) is bool:
        return j
    if "i" in j:
        return int(j["i"])
    if "s" in j:
        return "".join(map(chr, j["s"]))
    if "b" in j:
        return bytearray(j["b"]) if ba else bytes(j["b"])
    return (Ext if j["e"] < 100 else Ext2)(j["e"])


# --- the run ---

GLOBALS = ["JSONEncoder", "JSONDecoder", "JSONDecodeError", "_default_encoder", "_default_decoder"]


def run(c, st):
    global ST
    ST = st
    fn = c["fn"][4:]
    names = GLOBALS + ["loads"] * (fn == "load")
    f = {"dumps": J.dumps, "dump": J.dump, "detect": J.detect_encoding, "loads": J.loads, "load": J.load}[fn]
    old = {n: getattr(J, n) for n in names}
    x, fp = dec(c["x"], c.get("ba")), Ext(0)
    kws = {k: dec(v) for k, v in c["kws"]}
    for n in names:
        setattr(J, n, G(n))
    J.isinstance = isinstance_
    try:
        try:
            r = f(x, fp, **kws) if fn == "dump" else f(fp, **kws) if fn == "load" else f(x, **kws)
            assert fn != "dump" or r is None
            out = {"ret": enc(r)}
        except StopIteration as e:
            out = {"stop": enc(e.value)}
        except Boom as e:
            out = {"err": {"e": e.n}}
        except TypeError as e:
            m = str(e)
            out = ({"err": {"t": [{"g": "TypeError"}, enc(m)]}} if m.startswith("the JSON object must be")
                   else {"exc": "TypeError", "msg": m})
        except UnicodeDecodeError:
            out = {"exc": "UnicodeDecodeError", "msg": "~invalid data"}
        except Exception as e:
            out = {"exc": type(e).__name__, "msg": str(e)}
        return {"ok": [out, st.log]}
    finally:
        for n in names:
            setattr(J, n, old[n])
        del J.isinstance


def run_python(c):
    return run(c, State(c["tape"]))


# --- generation ---

def T(s):
    return {"s": cps(s)}


def I(n):
    return {"i": str(n)}


def g_ext(rng):
    return {"e": rng.choice([1, 2, 3, 4, 5, 5, 100, 101])}


def g_val(rng):
    return rng.choice([None, True, False, I(rng.randint(-1, 3)), T(rng.choice(["", "a", "\ufeff"])), g_ext(rng), g_ext(rng)])


def g_raise(rng):
    return rng.choice([{"stop": None}, {"stop": I(rng.randint(-2, 9))}, {"stop": g_val(rng)}, {"ve": "boom"},
                       {"err": rng.randint(1, 9)}, {"err": rng.randint(1, 9)}])


def picker(rng, p):
    def pick(op, args):
        if rng.random() < p:
            return g_raise(rng)
        odd = rng.random() < 0.06
        no_str = rng.choice([None, True, I(3)])
        if op == "bool":
            return {"ret": g_val(rng) if odd else rng.random() < 0.5}
        if op == "isinstance":
            return {"ret": rng.random() < 0.5}
        if op == "len":
            return {"ret": rng.choice([I(-1), I(2 ** 63), I(2 ** 63 - 1), None, True, T("a")]) if odd else I(rng.choice([0, 1, 2, 2, 3, 4, 4, 5]))}
        if op == "item":
            return {"ret": rng.choice([I(0), I(0), I(7), g_val(rng)])}
        if op == "format":
            return {"ret": g_val(rng) if odd else T(rng.choice(["", "Foo", "é"]))}
        if op == "next":
            return {"stop": g_val(rng)} if rng.random() < 0.25 else {"ret": g_val(rng)}
        if op == "iter":
            return {"ret": g_val(rng) if odd else {"e": rng.choice([1, 2, 3])}}
        if op == "get" and enc(args[1]) == {"g": "__name__"}:
            return {"ret": rng.choice([T("Foo"), T(""), g_val(rng)])}
        if op == "call" and enc(args[0]) == {"g": "JSONDecodeError"}:  # a class of exceptions: it returns one
            return {"ret": {"e": rng.choice([1, 2, 3])}}
        if op == "call" and len(ST.log) > 1 and ST.log[-2][-1] == {"g": "iterencode"}:
            return {"ret": rng.choice([None, True, I(3), {"e": 100}]) if odd else {"e": rng.choice([1, 2, 3])}}
        if op == "call" and len(args) == 2 and enc(args[1]) != {"s": [49]}:
            return {"ret": rng.choice([True, False, False, None, g_ext(rng), g_val(rng)])}
        return {"ret": no_str if odd else {"e": rng.choice([1, 2, 3, 4, 5, 100])}}
    return pick


DUMP = ["skipkeys", "ensure_ascii", "check_circular", "allow_nan", "sort_keys"]
LOAD = ["object_hook", "parse_float", "parse_int", "parse_constant", "object_pairs_hook", "array_hook"]
BYTES = [0, 0, 0, 1, 34, 0x80, 0xbb, 0xbf, 0xef, 0xfe, 0xff, 0xd8, 0xdc]
BOMS = [b"", b"", b"\xef\xbb\xbf", b"\xff\xfe", b"\xfe\xff", b"\xff\xfe\0\0", b"\0\0\xfe\xff"]
CODECS = ["utf-8", "utf-16-le", "utf-16-be", "utf-32-le", "utf-32-be"]


def g_bytes(rng):
    if rng.random() < 0.5:
        return list(rng.choice(BOMS)) + [rng.choice(BYTES) for _ in range(rng.randint(0, 6))]
    s = "".join(rng.choice('1"[]a\u0100\ud800\udc00\U0001f600') for _ in range(rng.randint(0, 4)))
    return list(rng.choice(BOMS) + s.encode(rng.choice(CODECS), "surrogatepass"))


def g_doc(rng):
    r = rng.random()
    if r < 0.35:
        return {"e": rng.choice([6, 7, 102])}
    if r < 0.6:
        return {"b": g_bytes(rng)}
    if r < 0.9:
        return T(rng.choice(["", "\ufeff"]) + rng.choice(["", "1", "[]", "x"]))
    return rng.choice([None, True, I(5)])


def g_kws(rng, dumping):
    ks = []
    if dumping:
        few = rng.random() < 0.5
        for k in DUMP:
            if rng.random() < (0.2 if few else 0.6):
                v = k not in ("skipkeys", "sort_keys")
                ks.append([k, v if rng.random() < 0.4 else rng.choice([I(1), I(0), T(""), T("a"), None, not v, {"e": 8}, {"e": 8}])])
        rest = ["indent", "separators", "default"]
    else:
        few = rng.random() < 0.3
        rest = LOAD
    for k in rest:
        if rng.random() < (0.12 if few else 0.45):
            ks.append([k, rng.choice([None, g_val(rng), {"e": 9}])])
    if rng.random() < 0.35:
        ks.append(["cls", rng.choice([None, {"e": 10}, {"e": 10}, {"e": 103}, I(3)])])
    if rng.random() < 0.25:
        own = ["sort_key"] if dumping else ["strict", "strict", "stric"]
        for k in rng.sample(own + ["self", "zzzzzzzz", "qqqqqqqqqq"], rng.choice([1, 1, 2])):
            if k not in [a for a, _ in ks]:
                ks.append([k, g_val(rng)])
    rng.shuffle(ks)
    return ks


def gen_case(rng):
    fn = rng.choice(["dumps", "dump", "dump", "detect", "loads", "loads", "loads", "load"])
    c = {"mod": "json", "fn": "api." + fn, "lim": 4300, "tape": [], "kws": [], "x": None}
    if fn in ("dumps", "dump"):
        c["x"], c["kws"] = g_val(rng), g_kws(rng, True)
    elif fn == "detect":
        c["x"] = {"b": g_bytes(rng)} if rng.random() < 0.6 else {"e": 6}
    else:
        c["x"], c["kws"] = g_doc(rng) if fn == "loads" else None, g_kws(rng, False)
    c["ba"] = rng.random() < 0.3
    st = State([], picker(rng, rng.choice([0, 0, 0.05, 0.2])))
    run(c, st)
    c["tape"] = st.used
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
