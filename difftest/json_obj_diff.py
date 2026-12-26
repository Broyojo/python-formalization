"""Lib/json/decoder.py on scripted objects: `JSONDecodeError`, `JSONObject`, `JSONArray` and `JSONDecoder`, pure Python.

Every scripted object is an `Ext`: a read, a store, a call, `operator.index`, `int()`, `str()`, `bool()` or `- k` of it
writes a line to a log and takes its outcome from a tape: a value, `StopIteration` with any value, a `ValueError` or
another exception. An empty tape gives None. The result of a case is the outcome, exceptions included, and the log, as in
lean/PyLean/JsonMod/DecObjTape.lean. The globals `scanstring` and `scanner.make_scanner` are scripted too, except in
`obj.real`, which runs `JSONDecoder(...).decode(s)` with the pure-Python scanner and scripted hooks."""

import builtins
import json.decoder as D
import json.scanner as S
import sys
import types
import warnings

import common

REAL_VE = builtins.ValueError
FLOAT, INT = float, int


class Boom(BaseException):
    def __init__(self, n):
        self.n = n


class State:
    def __init__(self, tape):
        self.tape, self.log = list(tape), []

    def step(self, op, *args):
        self.log.append([{"g": op}] + [enc(a) for a in args])
        act = self.tape.pop(0) if self.tape else {"ret": None}
        if "ret" in act:
            return dec(act["ret"])
        if "stop" in act:
            v = dec(act["stop"])
            raise StopIteration if v is None and len(self.log) % 2 else StopIteration(v)
        if "ve" in act:
            raise REAL_VE(act["ve"])
        raise Boom(act["err"])


ST = None
warnings.simplefilter("ignore", DeprecationWarning)  # an `__index__` that returns a bool


class Base:
    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattribute__(self, k):
        return ST.step("get", self, G(k))

    def __setattr__(self, k, v):
        ST.step("set", self, G(k), v)

    def __call__(self, *args, **kws):
        return ST.step("call", self, *args, *[(G(k), v) for k, v in kws.items()])

    def __sub__(self, k):
        return ST.step("sub", self, k)

    def __str__(self):
        return ST.step("str", self)

    def __bool__(self):
        return ST.step("bool", self)


class Ext(Base):
    def __index__(self):
        return ST.step("index", self)

    def __int__(self):
        return ST.step("int", self)


class Ext2(Base):
    pass


class G:
    """A name."""

    def __init__(self, name):
        self.name = name

    def __call__(self, *args, **kws):
        return ST.step("call", self, *args, *[(G(k), v) for k, v in kws.items()])


class Err(D.JSONDecodeError):
    def __init__(self):
        pass

    def __setattr__(self, k, v):
        ST.step("set", self, G(k), v)


class VE:
    """The global `ValueError` of decoder.py: `ValueError.__init__` of an `Err` is logged."""

    @staticmethod
    def __init__(self, text):
        if type(self) is Err:
            ST.step("ValueError.__init__", self, text)
        REAL_VE.__init__(self, text)


NAMES = [(D.JSONObject, "JSONObject"), (D.JSONArray, "JSONArray"), (FLOAT, "float"), (INT, "int")]


def cps(s):
    return [ord(c) for c in s]


def enc(v):
    t = type(v)
    if v is None or t is bool:
        return v
    if t is int:
        return {"i": str(v) if abs(v) < 10 ** 600 else big_str(v)}
    if t is str:
        return {"s": cps(v)}
    if t in (Ext, Ext2):
        return {"e": object.__getattribute__(v, "n")}
    if t is Err:
        return {"e": 0}
    if t is G:
        return {"g": v.name}
    if t is tuple:
        return {"t": [enc(x) for x in v]}
    if t is list:
        return {"l": [enc(x) for x in v]}
    if t is dict:
        return {"d": [enc((k, x)) for k, x in v.items()]}
    for o, name in NAMES:
        if v is o:
            return {"g": name}
    if t is types.BuiltinMethodType and v.__name__ == "__getitem__" and v.__self__ is D._CONSTANTS:
        return {"g": "_CONSTANTS.__getitem__"}
    return {"?": t.__name__}


def big_str(v):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return str(v)
    finally:
        sys.set_int_max_str_digits(old)


def dec(j):
    if j is None or type(j) is bool:
        return j
    if "i" in j:
        return big_int(j["i"])
    if "s" in j:
        return "".join(map(chr, j["s"]))
    if "e" in j:
        return (Ext if j["e"] < 100 else Ext2)(j["e"])
    if "g" in j:
        return G(j["g"])
    return tuple(dec(x) for x in j["t"])


def big_int(t):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return int(t)
    finally:
        sys.set_int_max_str_digits(old)


# --- generation ---

HUGE = [2 ** 63 - 2, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 10 ** 20]


def I(n):
    return {"i": big_str(n)}


def T(s):
    return {"s": cps(s)}


def g_ext(rng):
    return {"e": rng.choice([1, 2, 3, 4, 5, 100, 101])}


def g_val(rng):
    return rng.choice([None, True, False, I(rng.randint(-3, 9)), T(rng.choice(["", "a", "xyz"])), g_ext(rng), g_ext(rng)])


def g_raise(rng):
    return rng.choice([{"stop": None}, {"stop": None}, {"stop": I(rng.randint(-2, 9))}, {"stop": g_val(rng)}, {"ve": "boom"},
                       {"err": rng.randint(1, 9)}])


def g_pos(rng, s):
    r = rng.random()
    if r < 0.45:
        return I(rng.randint(-len(s) - 2, len(s) + 3))
    if r < 0.55:
        return I(rng.choice(HUGE))
    if r < 0.58:
        return I(rng.choice([1, -1]) * 10 ** rng.choice([638, 639, 640, 641]))
    return rng.choice([None, True, False, {"e": 1}, {"e": 2}, {"e": 100}, T("a")])


def g_text(rng, alphabet, n):
    return "".join(rng.choice(alphabet) for _ in range(rng.randint(0, n)))


def ws(rng):
    return rng.choice(["", "", "", " ", "  ", "\n", " \t\r\n", "\x0b", "\xa0"]) if rng.random() < 0.6 else ""


def g_container(rng, obj):
    """A document for a scripted `scan_once`: each value is one `v`, each key is `k"`. Returns it and the tape."""
    op, cl = "{}" if obj else "[]"
    s, tape = rng.choice(["", " ", "ab"]) + op, []
    start = len(s)
    s += ws(rng)
    n = rng.choice([0, 1, 1, 2, 3, 4])
    for k in range(n):
        if obj:
            s += '"k"'
            tape.append({"ret": {"t": [T(rng.choice("abc")), I(len(s))]}})
            s += ws(rng) + rng.choice([":"] * 12 + ["", ",", "::"]) + ws(rng)
        s += "v"
        tape.append({"ret": {"t": [g_val(rng), I(len(s))]}})
        s += ws(rng)
        if k < n - 1:
            s += rng.choice([","] * 12 + ["", ";", ",,", cl]) + ws(rng)
    s += rng.choice([cl] * 8 + ["", "," + cl, ", " + cl, ",", "x"]) + rng.choice(["", "", " z"])
    if rng.random() < 0.25 and tape:
        i = rng.randrange(len(tape))
        tape[i:] = [g_raise(rng)]
    elif rng.random() < 0.1 and tape:
        i = rng.randrange(len(tape))
        if tape[i]["ret"]["t"][1]:
            tape[i]["ret"]["t"][1] = I(rng.choice(HUGE + [-1, -2, 0, len(s), len(s) + 1]))
    tape.append({"ret": g_val(rng)} if rng.random() < 0.7 else g_raise(rng))
    if rng.random() < 0.08:
        start = rng.choice(HUGE + [-1, -2, -len(s), len(s), len(s) + 1])
    return s, start, tape


def hook(rng):
    return rng.choice([None, None, {"e": 4}, {"e": 5}, {"e": 101}, I(3)])


def real_doc(rng, depth):
    r = rng.random()
    if depth == 0 or r < 0.4:
        return rng.choice(["null", "true", "false", "0", "-1", "12", '"a"', '"b\\n"', '""', "nul", "-", "", "x", '"', '"\t"'])
    sep = lambda: rng.choice(["", "", "", "", " ", "\n"])
    com = lambda: rng.choice([","] * 15 + ["", ",,"]) + sep()
    n = rng.choice([0, 1, 1, 2, 3])
    if r < 0.7:
        return "[" + sep() + com().join(real_doc(rng, depth - 1) + sep() for _ in range(n)) + rng.choice(["]"] * 15 + ["", ",]"])
    return "{" + sep() + com().join(
        rng.choice(['"a"', '"b"', '"a"', '"c"', "a"] if rng.random() < 0.2 else ['"a"', '"b"']) + sep() + ":" + sep()
        + real_doc(rng, depth - 1) + sep() for _ in range(n)) + rng.choice(["}"] * 15 + ["", ",}"])


KW = ["object_hook", "parse_float", "parse_int", "parse_constant", "strict", "object_pairs_hook", "array_hook"]


def gen_case(rng):
    fn = rng.choice(["jde_init", "jde_init", "jde_reduce", "object", "object", "object", "array", "array", "raw_decode", "decode",
                     "init", "init", "const", "real", "real", "real"])
    c = {"mod": "json", "fn": "obj." + fn, "lim": rng.choice([0, 640, 4300]), "tape": []}
    val = lambda: {"ret": g_val(rng)} if rng.random() < 0.9 else g_raise(rng)
    if fn == "jde_init":
        s = g_text(rng, "\n\nab\r", 8)
        c.update(msg=rng.choice([T("Expecting value"), T(""), T("%d"), {"e": 3}, I(7), None, True]), s=cps(s), pos=g_pos(rng, s))
        tape = []
        ints = lambda: {"ret": I(rng.choice([0, 1, 2, 5, -1, -3, 2 ** 70]))} if rng.random() < 0.95 else g_raise(rng)
        col = rng.choice([I(rng.randint(-3, 9)), {"e": 5}, {"e": 101}, None, T("z"), True, I(10 ** 641)])
        if c["pos"] in ({"e": 1}, {"e": 2}):
            tape += [ints(), ints(), {"ret": col} if rng.random() < 0.95 else g_raise(rng)]
        if c["msg"] == {"e": 3}:
            tape.append({"ret": T("mm")} if rng.random() < 0.95 else g_raise(rng))
        if c["pos"] in ({"e": 1}, {"e": 2}):
            if col == {"e": 5}:
                tape.append(ints())
            tape.append(ints())
        c["tape"] = tape + [{"ret": None} if rng.random() < 0.95 else g_raise(rng) for _ in range(6)]
    elif fn == "jde_reduce":
        c["tape"] = [val() for _ in range(4)]
    elif fn in ("object", "array"):
        s, e, tape = g_container(rng, fn == "object")
        c.update(s=cps(s), end=str(e), tape=tape, scan={"e": 1} if rng.random() < 0.97 else None)
        if fn == "object":
            c.update(strict=rng.choice([True, False, {"e": 2}]), ohook=hook(rng), phook=hook(rng))
        else:
            c.update(ahook=hook(rng))
    elif fn == "raw_decode":
        c["s"] = cps(g_text(rng, "\nab", 6))
        if rng.random() < 0.7:
            c["idx"] = rng.choice([I(rng.randint(-2, 9)), {"e": 2}, None])
        c["tape"] = [{"ret": {"e": 1}} if rng.random() < 0.9 else val(),
                     {"ret": {"t": [g_val(rng), g_val(rng)]}} if rng.random() < 0.5 else
                     {"ret": rng.choice([None, I(1), {"e": 3}])} if rng.random() < 0.2 else g_raise(rng)]
        c["tape"] += [{"ret": I(rng.randint(0, 5))} for _ in range(4)]
    elif fn == "decode":
        s = ws(rng) + g_text(rng, "ab", 2) + ws(rng) + rng.choice(["", "", "x"])
        c["s"] = cps(s)
        end = rng.choice([I(rng.randint(-2, len(s) + 2)), I(rng.randint(0, len(s))), I(rng.choice(HUGE)), {"e": 2}, {"e": 101}, None,
                          True, T("a")])
        c["tape"] = [{"ret": {"e": 1}} if rng.random() < 0.9 else val(),
                     {"ret": {"t": [g_val(rng), end]}} if rng.random() < 0.9 else rng.choice([{"ret": None}, g_raise(rng)]),
                     {"ret": I(rng.choice([0, 1, len(s), 2 ** 63]))} if rng.random() < 0.9 else g_raise(rng)]
    elif fn == "init":
        names = rng.sample(KW, rng.randint(0, 7))
        if rng.random() < 0.15:
            names.insert(rng.randint(0, len(names)), rng.choice(["object_hok", "stric", "zzzzzzzzzz", "self", "qqqqqqqqq"]))
        c["kws"] = [[k, g_val(rng)] for k in names]
        c["args"] = [g_val(rng) for _ in range(rng.choice([0] * 9 + [1, 2]))]
        have = dict(c["kws"])
        tape = [{"ret": None}]
        for p in ("parse_float", "parse_int", "parse_constant"):
            v = have.get(p)
            if type(v) is dict and "e" in v:
                tape.append({"ret": rng.random() < 0.5} if rng.random() < 0.9 else g_raise(rng))
            tape.append({"ret": None})
        c["tape"] = tape + [{"ret": g_val(rng)} for _ in range(8)]
        if rng.random() < 0.2:
            c["tape"].insert(0, g_raise(rng))
            del c["tape"][1]
        elif rng.random() < 0.2:
            c["tape"][-rng.randint(1, 7)] = g_raise(rng)
    elif fn == "const":
        c["s"] = cps(rng.choice(["NaN", "Infinity", "-Infinity", "nan", "", "-NaN", "+Infinity", "Inf"]))
    else:
        s = rng.choice(["", " ", "\n"]) + real_doc(rng, rng.choice([1, 2, 2, 3])) + rng.choice(["", "", "", " ", "\n\t", " x", "]"])
        if "." in s:
            return None
        h = lambda n: {"e": n} if rng.random() < 0.6 else None
        c.update(s=cps(s), strict=rng.random() < 0.8, ohook=h(1), phook=h(2) if rng.random() < 0.5 else None, ahook=h(3))
        c["tape"] = [{"ret": g_val(rng)} if rng.random() < 0.75 else g_raise(rng) for _ in range(12)]
    return c


# --- the run ---

def patched(c, thunk):
    global ST
    ST = State(c["tape"])
    old = (D.scanstring, D.scanner, sys.get_int_max_str_digits())
    real = c["fn"] == "obj.real"
    D.scanstring = D.py_scanstring if real else G("scanstring")
    D.scanner = types.SimpleNamespace(make_scanner=S.py_make_scanner if real else G("scanner.make_scanner"))
    D.ValueError = VE
    NAMES.append((D.scanstring, "scanstring"))
    sys.set_int_max_str_digits(c["lim"])
    try:
        try:
            out = {"ret": thunk()}
        except StopIteration as e:
            out = {"stop": enc(e.value)}
        except Boom as e:
            out = {"err": {"e": e.n}}
        except D.JSONDecodeError as e:
            out = {"jde": [enc(e.msg), cps(e.doc), enc(e.pos), str(e.lineno), enc(e.colno), cps(e.args[0])]}
            if not real:
                out["from_none"] = e.__suppress_context__
        except Exception as e:
            out = {"exc": type(e).__name__, "msg": str(e)}
        return {"ok": [out, ST.log]}
    finally:
        D.scanstring, D.scanner = old[0], old[1]
        del D.ValueError
        NAMES.pop()
        sys.set_int_max_str_digits(old[2])


def run_python(c):
    fn = c["fn"][4:]
    s = "".join(map(chr, c.get("s", [])))
    v = lambda k: dec(c[k])
    pair = lambda r: [enc(r[0]), str(r[1])]

    if fn == "jde_init":
        return patched(c, lambda: enc(D.JSONDecodeError.__init__(Err(), v("msg"), s, v("pos"))))
    if fn == "jde_reduce":
        def f():
            r = D.JSONDecodeError.__reduce__(Ext(0))
            assert type(r) is tuple and len(r) == 2 and type(r[1]) is tuple and len(r[1]) == 3
            return [enc(r[0])] + [enc(x) for x in r[1]]
        return patched(c, f)
    if fn == "object":
        return patched(c, lambda: pair(D.JSONObject((s, int(c["end"])), v("strict"), v("scan"), v("ohook"), v("phook"))))
    if fn == "array":
        return patched(c, lambda: pair(D.JSONArray((s, int(c["end"])), v("scan"), v("ahook"))))
    if fn == "raw_decode":
        return patched(c, lambda: [enc(x) for x in D.JSONDecoder.raw_decode(Ext(0), s, *([v("idx")] if "idx" in c else []))])
    if fn == "decode":
        return patched(c, lambda: enc(D.JSONDecoder.decode(Ext(0), s)))
    if fn == "init":
        return patched(c, lambda: enc(D.JSONDecoder.__init__(Ext(0), *map(dec, c["args"]), **{k: dec(x) for k, x in c["kws"]})))
    if fn == "const":
        try:
            return {"ok": repr(D._CONSTANTS.__getitem__(s))}
        except KeyError:
            return {"ok": "KeyError"}
    return patched(c, lambda: enc(D.JSONDecoder(strict=c["strict"], object_hook=v("ohook"), object_pairs_hook=v("phook"),
                                                array_hook=v("ahook")).decode(s)))


if __name__ == "__main__":
    common.main(gen_case, run_python)
