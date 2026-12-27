"""Lib/http/cookies.py on scripted objects and globals (scripted.py), against lean/PyLean/TextLibs/Ck/Morsel.lean and Cookie.lean, and its regular
expressions, `_quote` and `_unquote` on texts, against Rx.lean and Text.lean.

    python3 difftest/textlibs_cookies.py [--cases N] [--seed S]
"""
import builtins
import http.cookies as M
import sys
import types
import urllib.parse
import warnings

import common
import scripted as X
from scripted import G, I, T, dec, step

Base = X.Base
for _op, _name in (("__ne__", "ne"), ("__lt__", "lt"), ("__gt__", "gt"), ("__le__", "le"), ("__ge__", "ge")):
    setattr(Base, _op, (lambda n: lambda s, o: step(n, s, o))(_name))
Base.__repr__ = lambda s: step("repr", s)
Base.__setitem__ = lambda s, k, v: step("setitem", s, k, v)


class Endless(BaseException):
    """An iterator is asked when the tape is empty: it would give None for ever."""


def _next(self):
    if not X.ST.tape:
        raise Endless
    return step("next", self)


Base.__next__ = _next


class Fake(type):
    """A class that is a global: a scripted call, and for `str` and `int` the real class in `isinstance`."""
    names = {}

    def __call__(cls, *args):
        return step("call", G(Fake.names[cls]), *args)


class FakeReal(Fake):
    def __instancecheck__(cls, o):
        return builtins.isinstance(o, {"str": str, "int": int}[Fake.names[cls]])


FStr, FInt = FakeReal("FStr", (), {}), FakeReal("FInt", (), {})
FM = Fake("FM", (), {"_reserved": M.Morsel._reserved, "_flags": M.Morsel._flags})
Fake.names.update({FStr: "str", FInt: "int", FM: "Morsel"})
X.CLASSES["Morsel"] = FM
X.NAMES += [(FM, "Morsel"), (NotImplemented, "NotImplemented"), (M.Morsel._reserved, "Morsel._reserved")]
_enc = X.enc


def enc(v):
    if type(v) is dict:
        return [{"g": "dict"}] + [enc(x) for kv in v.items() for x in kv]
    if type(v) in (tuple, list):
        return {"t" if type(v) is tuple else "l": [enc(x) for x in v]}
    return _enc(v)


X.enc = enc


class FakeDict:
    def __call__(self, *args):
        return step("call", G("dict"), *args)


FD = FakeDict()
for _n in ("update", "__setitem__", "setdefault", "__eq__"):
    setattr(FD, _n, G("dict." + _n))
NEW = {n: G(n) for n in ("_is_legal_key", "_quote", "_unquote", "_getdate", "_unquote_sub", "_unquote_replace", "_has_control_character", "_Translator",
                         "_semispacejoin", "_spacejoin", "_nulljoin", "sorted", "len", "chr")}
NEW |= {"_control_character_re": types.SimpleNamespace(search=G("_control_character_re.search")), "str": FStr, "int": FInt, "Morsel": FM, "dict": FD,
        "warnings": types.SimpleNamespace(_DEPRECATED_MSG=warnings._DEPRECATED_MSG, _deprecated=lambda name, message, remove:
                                          step("call", G("warnings._deprecated"), name, message, remove))}
TIME = types.SimpleNamespace(time=G("time.time"), gmtime=G("time.gmtime"))
FNS = {f"{c.__name__}.{n}": f for c in (M.Morsel, M.BaseCookie, M.SimpleCookie) for n, f in vars(c).items() if type(f) is types.FunctionType and n != "__str__"}
FNS |= {n: getattr(M, n) for n in ("_has_control_character", "_quote", "_unquote_replace", "_unquote", "_getdate")}
MATCH, LEGAL, CTL = M._CookiePattern.match, M._is_legal_key, M._control_character_re.search


def patched(name, thunk):
    new = {k: v for k, v in NEW.items() if k != name}
    old, missing = {k: vars(M).get(k, X) for k in new}, X
    t, q = sys.modules["time"], urllib.parse.quote
    vars(M).update(new)
    sys.modules["time"] = TIME
    urllib.parse.quote = lambda s, safe, encoding: step("call", G("urllib.parse.quote"), s, safe, encoding)
    try:
        return thunk()
    finally:
        sys.modules["time"], urllib.parse.quote = t, q
        for k, v in old.items():
            if v is missing:
                del vars(M)[k]
            else:
                setattr(M, k, v)


def gv(rng):
    r = rng.random()
    if r < .6:
        return {"e": rng.randint(1, 7)}
    return rng.choice([None, True, False, I(rng.randint(-3, 9)), T(rng.choice(["", "a", "xyz", "Path", "secure", "$v"]))])


def gact(rng, p):
    return {"ret": gv(rng)} if rng.random() < p else X.g_raise(rng)


E = lambda n: {"e": n}
R = lambda v: {"ret": v}
NAMES = ["Path", "secure", "Secure", "expires", "max-age", "comment", "a", "$Path", "partitioned", "version", "HttpOnly"]
KINDS = {"Morsel.update": 3, "Morsel.OutputString": 6, "BaseCookie._BaseCookie__parse_string": 8, "BaseCookie.output": 2, "BaseCookie.__repr__": 2, "BaseCookie.js_output": 2,
         "BaseCookie.load": 2, "_getdate": 2, "_unquote": 2, "Morsel.__eq__": 2, "Morsel.set": 2, "Morsel.__setstate__": 2}
SKIP = {"Morsel.key", "Morsel.value", "Morsel.coded_value"}
CASES = [f for f in FNS if f not in SKIP for _ in range(KINDS.get(f, 1))]


def text(rng):
    r = rng.random()
    if r < .35:
        return "".join(rng.choice(' a=;"\\\n,$1') for _ in range(rng.randrange(12)))
    if r < .75:
        val = lambda: rng.choice(["v", "", '"x;y"', '"a\\"b"', '"a\\\n"', '"open', "Wed, 01-Jan-2020 00:00:00 GMT", "Wednesday, 01 Jan 2020 00:00:00 GMT", "Wed, 1 Jan 2020 00:00:00 GMT",
                                  "Wed, 123456789  00:00:00 GMT", "Wed, 01-Jan-2020 00:00:00 GMTx", "Weday, 01-Jan-2020 00:00:00 GMT", "abcdefgday, 01-Jan-2020 00:00:00 GMT", "a b", "[1]", "a\\b", "é", "\"é\""])
        sp = lambda: rng.choice(["", "", "", " ", "\t ", "  "])
        return "".join(sp() + rng.choice(NAMES + ["é", "", "a=b"]) + rng.choice([sp() + "=" + sp() + val()] * 5 + [""]) + sp() + rng.choice([";", ";", "; ", " ", "", ","]) for _ in range(rng.randint(1, 4)))
    return "".join(chr(rng.choice([rng.randrange(32), rng.randrange(32, 127), rng.randrange(127, 300), 34, 92, 0x1F600])) for _ in range(rng.randrange(6)))


def items(rng, value):
    """What `sorted` or `items` gives: a list of pairs, or a scripted object."""
    if rng.random() < .1:
        return gv(rng)
    return {rng.choice("ttl"): [{"t": [T(rng.choice(NAMES + ["path", "domain"])), value()]} if rng.random() < .97 else gv(rng) for _ in range(rng.randrange(5))]}


class Jar(M.SimpleCookie):
    """Writes down what `__parse_string` sets."""

    def _BaseCookie__set(self, k, r, c):
        LOG.append([{"g": "set"}, enc(k), enc(r), enc(c)])

    def __getitem__(self, k):
        return JarMorsel(k)


class JarMorsel:
    def __init__(self, k):
        self.k = k

    def __setitem__(self, a, v):
        LOG.append([{"g": "attribute"}, enc(self.k), enc(a), enc(v)])


LOG = []


def gen_case(rng):
    if rng.random() < .1:
        if rng.random() < .5:
            return {"mod": "textlibs", "fn": "cookies.load", "args": [T(text(rng))]}
        ks = sorted({"".join(rng.choice("aZ0!#$%&'*+-.^_`|~:") for _ in range(rng.randint(1, 3))) for _ in range(rng.randrange(5))})
        ps = [{"t": [T(k), T(v)]} for k in ks if k[0] != "$" for v in [text(rng)] if not CTL(v)]
        return {"mod": "textlibs", "fn": "cookies.own", "args": ps}
    if rng.random() < .4:
        fn = rng.choice(["match", "scan", "match", "scan", "legal", "ctl", "quote", "unquote"])
        t = text(rng)
        if fn == "unquote":
            t = rng.choice([M._quote(t), '"' + t + '"', '"' + "".join(rng.choice('\\\\"0123478\n') for _ in range(rng.randrange(9))) + '"', t])
        elif fn == "legal" and rng.random() < .5:
            t = "".join(rng.choice("aZ0!#$%&'*+-.^_`|~:") for _ in range(rng.randrange(6))) + rng.choice(["", "", "\n", "="])
        return {"mod": "textlibs", "fn": "cookies.rx." + fn, "args": [T(t)]}
    fn = rng.choice(CASES)
    p = rng.choice([1, .95, .8])
    n = FNS[fn].__code__.co_argcount if fn != "_has_control_character" else rng.randrange(4)
    args = [gv(rng) for _ in range(n)]
    if "." in fn:
        args[0] = E(1)
    tape = [gact(rng, p) for _ in range(rng.randint(0, 25))]
    yes = lambda q=.7: R(rng.random() < q)
    tx = lambda: R(rng.choice([T("path"), T("a"), T("version")]))
    if fn in ("Morsel.__setitem__", "Morsel.setdefault", "Morsel.set", "Morsel.isReservedKey"):
        if rng.random() < .7:
            args[1] = T(rng.choice(NAMES))
            tape = [R(E(2)), yes(fn != "Morsel.set" and .8 or .2)] + ([yes()] if fn == "Morsel.set" else []) + [yes(.4)] + tape
    elif fn == "Morsel.__setstate__":
        if rng.random() < .7:
            args[1] = E(2)
            tape = [R(gv(rng)) for _ in range(3)] + [yes(.5)] + tape
    elif fn == "Morsel.__eq__":
        if rng.random() < .8:
            args[1], tape = E(2), [R({"g": "Morsel"}), yes()] + [x for _ in range(3) for x in (R(gv(rng)), R(gv(rng)), yes(.8) if rng.random() < .8 else R(E(3)))] + tape
            if rng.random() < .3:
                tape[rng.randrange(1, len(tape))] = X.g_raise(rng)
    elif fn == "Morsel.update":
        its = items(rng, lambda: gv(rng))
        tape = [R(E(2)), R(E(3)), R(its)] + [x for _ in range(4) for x in (R(E(4)), yes(.9), yes(.1))] + tape
    elif fn == "Morsel.OutputString":
        val = lambda: rng.choice([T(""), T("v"), True, False, I(5), I(0), E(6), None])
        args[1] = rng.choice([None, E(2)])
        tape = [R(gv(rng)), R(gv(rng)), R(E(2)), R(E(3)), R(items(rng, val))]
        if args[1]:
            del tape[2]
        s = lambda: rng.choice([yes(.8), R(E(7)), R(T("Name"))])
        tape += [s() if rng.random() < p else X.g_raise(rng) for _ in range(25)]
        if rng.random() < .8:   # the texts of scripted objects are texts
            tape = [R(T("key")), R(T("val"))] + tape[2:]
    elif fn in ("BaseCookie.output", "BaseCookie.__repr__", "BaseCookie.js_output"):
        tape = ([yes()] if "js" in fn else []) + [R(E(2)), R(E(3)), R(items(rng, lambda: E(5)))] + ([x for _ in range(4) for x in (R(E(4)), R(T("t")), yes(.1))] if fn.endswith("output") else
                                                                                           [x for _ in range(4) for x in (rng.choice([R(T("t")), R(E(4))]), R(T("t")))]) + tape
        if "js" in fn:
            tape = tape[:4] + [x for _ in range(4) for x in (R(E(4)), R(T("t")))] + tape[4:]
        if fn.endswith("Cookie.output") and rng.random() < .7:
            args[3] = T("\r\n")
    elif fn == "BaseCookie.load":
        args[1] = rng.choice([T("a=b"), E(2), E(2), E(2)])
        if args[1] == E(2):
            tape = [R(gv(rng)), R(E(3)), R(items(rng, lambda: gv(rng)))] + tape
    elif fn == "BaseCookie.__setitem__":
        tape = [R(rng.choice([{"g": "Morsel"}, {"g": "int"}]))][:"e" in (args[2] if type(args[2]) is dict else {})] + [ R(E(3)), R({"t": [gv(rng), gv(rng)]})] + tape
    elif fn == "BaseCookie._BaseCookie__parse_string":
        args[2] = E(2)
        tape = [R(I(rng.choice([0, 9, 9, 9])))]
        for i in range(rng.randrange(5)):
            k, v = rng.choice(NAMES + ["a", "b", "c"]), rng.choice([None, T("v"), T('"v"')])
            if i == 0 and rng.random() < .8:
                k = "a"
            if k in "abc" and rng.random() < .8:
                v = T("v")
            tape += [R(E(3)), R(E(4)), yes(.95), R(E(3)), R(T(k)), R(E(3)), R(v), R(E(3)), R(I(rng.choice([1, 2, 3, 3, 3, 3, 3, 3, 9, -1])))]
            if k[0] == "$" or (k.lower() in M.Morsel._reserved and v is None):
                pass
            elif k.lower() in M.Morsel._reserved:
                tape += [R(T("u"))]
            elif v is not None:
                tape += [R(E(3)), R({"t": [T("r"), T("c")]} if rng.random() < .97 else gv(rng))]
        tape += [R(E(3)), R(rng.choice([None, None, E(4)]))] + [rng.choice([R(E(5)), R(E(5)), R(E(5)), R(None)]) if rng.random() < p else X.g_raise(rng) for _ in range(15)]
        if rng.random() < .2:
            tape = tape[:rng.randrange(len(tape))]
        if tape and rng.random() < .15:
            tape[rng.randrange(len(tape))] = X.g_raise(rng)
    elif fn == "_getdate":
        if rng.random() < .8:
            tape = [R(I(100)), R({rng.choice("tl"): [I(rng.choice([2026, 5, 1, 12, 59, 100000])) for _ in range(9 if rng.random() < .9 else rng.randrange(12))]}), R(T("Mon")), R(T("Jan"))]
            args = [rng.choice([I(5), I(-7)]), E(1), E(2)]
            if rng.random() < .3:
                tape[rng.randrange(4)] = gact(rng, .5)
    elif fn == "_unquote":
        args = [rng.choice([T('"ab"'), T('"ab'), T("ab"), T("a"), None, E(1)])]
        tape = [R(rng.choice([I(4), I(4), I(4), I(1), E(3)]))] + tape
    elif fn == "_quote" and rng.random() < .5:
        args, tape = [E(1)], [yes(.3), R(E(2)), R(rng.choice([T("x"), T("yz"), E(3)]))] + tape
    if fn == "_quote" and type(args[0]) is dict and "s" in args[0]:   # the table of `translate` is a name here
        tape = [yes(1)] + tape
    c = {"mod": "textlibs", "fn": "cookies." + fn, "args": args, "tape": tape, "lim": 4300}
    return c if in_model(c) else None


OUT = ["has no attribute", "unhashable type: '", "argument of type", "not a container", "<", "not type", "'tuple' and", "%d format", "a real number", "Exceeds", "sequence item",
       "index out of range", "'list' and", "is not a container or", "descriptor", "takes ", "'G' object"]


def bad_log(v):
    return type(v) is dict and "?" in v or type(v) in (list, tuple) and any(map(bad_log, v)) or type(v) is dict and any(map(bad_log, v.values()))


def in_model(c):
    """No operation that the scripted world leaves out: an attribute of a built-in value, `in` on one, a class as a text, a text with quotes in a `repr`,
    an object that cannot be hashed."""
    try:
        r = run_python(c)["ok"]
    except Endless:
        return False
    return not ("msg" in r[0] and any(x in r[0]["msg"] for x in OUT) or bad_log(r))


def run_python(c):
    fn = c["fn"][8:]
    if fn in ("own", "load"):
        LOG.clear()
        if fn == "load":
            Jar().load(dec(c["args"][0]))
            return {"ok": list(LOG)}
        ps = [dec(a) for a in c["args"]]
        jar = M.SimpleCookie(dict(ps))
        t = jar.output(header="", sep=";")
        again = M.SimpleCookie(t)
        assert again == jar and [(k, m.value) for k, m in sorted(again.items())] == ps and list(map(str, again.values())) == list(map(str, jar.values()))
        Jar().load(t)
        return {"ok": [enc(t), list(LOG)]}
    if fn.startswith("rx."):
        t = dec(c["args"][0])
        if fn in ("rx.match", "rx.scan"):
            m = MATCH(t)
            return {"ok": m and enc((m["key"], m["val"], m.end()))}
        r = {"legal": lambda: LEGAL(t) is not None, "ctl": lambda: CTL(t) is not None, "quote": lambda: M._quote(t), "unquote": lambda: M._unquote(t)}[fn[3:]]()
        return {"ok": enc(r)}
    args = [dec(a) for a in c["args"]]
    return X.run(c, lambda: patched(fn, lambda: FNS[fn](*args)), enc)


if __name__ == "__main__":
    common.main(gen_case, run_python)
