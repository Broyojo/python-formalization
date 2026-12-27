"""Lib/email/utils.py against lean/PyLean/TextLibs/Em/Util.lean and Util2.lean: the bodies on scripted objects and globals (scripted.py), and the
module as it stands on texts built from the grammar of addresses and parameters and then damaged.

    python3 difftest/textlibs_email_utils.py [--cases N] [--seed S]
"""
import codecs
import email.charset
import email.utils as M
import random
import socket
import sys
import types

import common
import scripted as X
import textlibs_email_addr as A
import textlibs_cookies as C
from scripted import G, I, T, step

E, R, Endless = C.E, C.R, C.Endless
NS = types.SimpleNamespace
X.EXC |= {c.__name__: c for c in (LookupError, UnicodeEncodeError)}


def call(*a, **k):
    return step("call", *a, *k.values())


class F(G):
    """A global that is a scripted call, keywords included."""

    def __init__(self, name):
        self.name = name

    def __call__(self, *a, **k):
        return call(G(self.name), *a, **k)


X.Ext2.__call__ = call
G.__call__ = call
UTC = F("datetime.timezone.utc")
X.NAMES += [(UTC, "datetime.timezone.utc")]
X.CLASSES |= {"list": list, "tuple": tuple, "datetime.timezone.utc": UTC}


class Named(type):
    """`tuple` and `list` for `isinstance`."""

    def __instancecheck__(cls, o):
        return isinstance(o, cls.of)


FTuple, FList = Named("FTuple", (), {"of": tuple}), Named("FList", (), {"of": list})


class DT(F):
    fromtimestamp = F("datetime.datetime.fromtimestamp")
    now = F("datetime.datetime.now")


class TZ(F):
    utc = UTC


FNS = {n: f for n, f in vars(M).items() if type(f) is types.FunctionType and f.__module__ == "email.utils"}
NEW = {n: F(n) for n in (*FNS, "_AddressList", "_parsedate_tz", "quote", "len", "bytes", "enumerate")} | {
    "str": C.FStr, "int": C.FInt, "tuple": FTuple, "list": FList,
    "specialsre": NS(search=F("specialsre.search")), "escapesre": NS(sub=F("escapesre.sub")), "rfc2231_continuation": NS(match=F("rfc2231_continuation.match")),
    "datetime": NS(datetime=DT("datetime.datetime"), timezone=TZ("datetime.timezone"), timedelta=F("datetime.timedelta(seconds=)")),
    "time": NS(time=F("time.time")), "os": NS(getpid=F("os.getpid")),
    "urllib": NS(parse=NS(quote=F("urllib.parse.quote(safe=, encoding=)"), unquote=F("urllib.parse.unquote(encoding=)")))}
MODS = {"random": NS(getrandbits=F("random.getrandbits")), "socket": NS(getfqdn=F("socket.getfqdn")), "codecs": NS(lookup=F("codecs.lookup")),
        "email.charset": NS(Charset=F("Charset"))}


def patched(name, thunk):
    new = {k: v for k, v in NEW.items() if k != name}
    old = {k: vars(M).get(k, X) for k in new}
    mods = {k: sys.modules[k] for k in MODS}
    vars(M).update(new)
    sys.modules.update(MODS)
    try:
        return thunk()
    finally:
        sys.modules.update(mods)
        for k, v in old.items():
            if v is X:
                del vars(M)[k]
            else:
                setattr(M, k, v)


def consume(gen):
    """Runs a generator to its end; what is done at a `yield` is scripted, and an exception there is thrown into it."""
    try:
        x = next(gen)
        while True:
            try:
                step("yield", x)
            except BaseException as e:
                x = gen.throw(e)
            else:
                x = next(gen)
    except StopIteration:
        return None


# --- cases ---

CALLS = {
    "_iter_escaped_chars": lambda r, t: {"l": [{"t": [I(i), T(c)]} for i, c in enumerate(t)]}, "enumerate": lambda r, t: {"l": [{"t": [I(i), T(c)]} for i, c in enumerate(t)]},
    "len": lambda r, t: I(r.randrange(5)), "_strip_quoted_realnames": lambda r, t: T(t), "str": lambda r, t: T(t[:3]), "_AddressList": lambda r, t: E(5),
    "_pre_parse_validation": lambda r, t: {"l": [T(t[:4]) for _ in range(r.randrange(1, 3))]}, "_post_parse_validation": lambda r, t: {"l": [{"t": [T("a"), T("b")]}] * r.randrange(3)},
    "_check_parenthesis": lambda r, t: r.random() < .6, "unquote": lambda r, t: T(t[:3]), "quote": lambda r, t: r.choice([T(t[:3]), T("q"), E(6), I(4)]),
    "rfc2231_continuation.match": lambda r, t: r.choice([None, E(7), E(7), E(7)]), "int": lambda r, t: I(r.choice([0, 0, 1, 2, 3, -1, 10 ** 20])),
    "decode_rfc2231": lambda r, t: {r.choice("tl"): [None, T("en"), r.choice([T("v"), E(3)])][:3 if r.random() < .95 else 2]},
    "_parsedate_tz": lambda r, t: r.choice([None, {"l": [I(k) for k in range(9)] + [r.choice([None, I(60)])]}, {"l": [I(k) for k in range(9)] + [I(3600)]}, E(6), {"t": [T("a"), None]}, {"l": []}]),
    "specialsre.search": lambda r, t: r.choice([None, E(4), True]), "escapesre.sub": lambda r, t: T(t[:4]), "time.time": lambda r, t: r.choice([I(9), E(3)]),
    "socket.getfqdn": lambda r, t: r.choice([T("h.x"), E(4)]), "urllib.parse.quote(safe=, encoding=)": lambda r, t: T("a%20"), "urllib.parse.unquote(encoding=)": lambda r, t: T("u"),
}
CAUGHT = {"_has_surrogates": "UnicodeEncodeError", "formataddr": "UnicodeEncodeError", "parsedate_to_datetime": "OverflowError", "collapse_rfc2231_value": "LookupError"}


class Live:
    def __init__(self, rng, p, name, text):
        self.rng, self.p, self.name, self.text, self.made = rng, p, name, text, []

    def __bool__(self):
        return True

    def pop(self, _):
        if len(self.made) > 60:
            raise Endless
        self.made.append(self.answer(X.ST.log[-1]))
        return self.made[-1]

    def answer(self, line):
        r, op, a = self.rng, line[0]["g"], line[1:]
        if r.random() > self.p:
            x = r.random()
            if x < .3 and self.name in CAUGHT:
                n = CAUGHT[self.name]
                return {"exc": [r.choice([n, n, "KeyError", "IndexError"]) if n == "LookupError" else n, "boom"]}
            return X.g_raise(r) if x < .75 else C.gact(r, 1)
        if op == "call":
            f = a[0].get("g") if type(a[0]) is dict else None
            if f in CALLS:
                return R(CALLS[f](r, self.text))
            if f == "group":
                return R({"t": [T(r.choice(["x", "x", "y"])), r.choice([None, T("0"), T("1"), T("2")])]})
            return R(r.choice([E(6), E(6), T("w"), I(3)]))
        if op == "get":
            k = a[1]["g"]
            if k == "tzinfo":
                return R(r.choice([None, E(8), E(8), {"g": "datetime.timezone.utc"}]))
            if k == "__class__":
                return R(r.choice([{"g": "str"}, {"g": "tuple"}, {"g": "list"}, {"g": "other"}]))
            return R(r.choice([{"l": [{"t": [T("a"), T("b")]}]}, {"l": []}, E(9)]) if k == "addresslist" else {"g": k})
        if op == "next":
            i = r.random()
            pair = {"t": [r.choice([I(3), E(3)]), r.choice([T("\\"), T('"'), T("("), T(")"), T("c"), E(4)])]}
            return {"stop": None} if i < .3 else R(pair if i < .9 else E(5))
        if op in ("bool", "eq", "ne", "lt", "gt", "le", "ge", "contains"):
            return R(r.random() < .5 if op == "bool" or r.random() < .8 else E(7))
        if op == "str":
            return R(T("s"))
        if op == "iter":
            return R(E(10))
        if op == "slice":
            return R(r.choice([T("sl"), E(5), {"l": [{"t": [T("n*0*"), T("v")]}] * r.randrange(3)}]))
        return R(r.choice([T("w"), I(4), I(1), E(6), {"l": [T("a"), T("b"), T("c")]}, {"l": [T("a")]}, None]))


def params(rng):
    name = lambda: rng.choice(["a", "a", "a", "b", "é", "", "x y"]) + rng.choice(["", "*", "*0", "*1", "*2", "*0*", "*1*", "*2*", "*x", "**", "*01", "*0\n", "*1**"])
    val = lambda: rng.choice(["v", '"v w"', "'", "us-ascii'en'x%20y", "u''%41%", '"a\\"b"', "%zz%2", "<v>", "''", "%27", "é'%C3%A9'", '"', '""'])
    return {rng.choice("lt"): [{"t": [T(name()), T(val())]} for _ in range(rng.randrange(1, 6))]}


def real_case(rng):
    f = rng.choice(["parseaddr"] * 4 + ["getaddresses"] * 4 + ["formataddr", "unquote", "_check_parenthesis", "_strip_quoted_realnames", "_iter_escaped_chars", "decode_rfc2231",
                    "_pre_parse_validation", "_post_parse_validation", "_format_timetuple_and_zone"] + ["decode_params"] * 3)
    t = lambda: T(A.field(rng))
    if f == "parseaddr":
        a = [rng.choice([t(), t(), t(), {"l": [t()]}]) if rng.random() < .97 else rng.choice([None, I(3), {"l": [None]}]), rng.random() < .7]
        if not a[1]:
            a[0] = t()
        if rng.random() < .3:
            a[0] = T(M.formataddr((A.field(rng)[:6].encode("ascii", "ignore").decode(), "a@b.c")))
    elif f == "getaddresses":
        a = [{rng.choice("lt"): [t() for _ in range(rng.randrange(3))]}, rng.random() < .8]
    elif f == "formataddr":
        a = [{"t": [T(A.field(rng).replace("é", "e")), rng.choice([T("a@b"), T(""), t()])]}, T("utf-8")]
    elif f == "_pre_parse_validation":
        a = [{"l": [t() for _ in range(rng.randrange(4))]}]
    elif f == "_post_parse_validation":
        a = [{"l": [{"t": [T("n"), t()]} for _ in range(rng.randrange(4))]}]
    elif f == "_format_timetuple_and_zone":
        a = [{"t": [I(rng.choice([1, 99, 2024, 9999, -5, 12345])), I(rng.randrange(-12, 14)), I(rng.randrange(-1, 32)), *[I(rng.randrange(100)) for _ in range(3)], I(rng.randrange(-8, 8))]}, T(rng.choice(["GMT", "+0100", ""]))]
    elif f == "decode_params":
        a = [params(rng)]
    else:
        a = [T(rng.choice([A.field(rng), '"' + A.field(rng) + '"', "<" + A.field(rng) + ">", "a'b'c'd", "'", "''"]))]
    return {"mod": "textlibs", "fn": "em.utils." + f, "args": a, "tape": [], "lim": 4300, "real": True}


OUT = C.OUT + ["codec can't", "argument of type", "must be str", "is not a", "unsupported operand", "cannot unpack", "has no len", "arg 1 must", "format argument", "not iterable",
               "all arguments converted", "replace()", "UnicodeEncodeError", "object doesn't support", "decoding", "expected a", "takes"]
OUT = [x for x in OUT if x != "index out of range"]


def in_model(c):
    try:
        r = run_python(c)["ok"]
    except (Endless, UnicodeError):
        return False
    if "msg" in r[0] and any(x in r[0]["msg"] for x in OUT) or C.bad_log(r):
        return False
    if r[0].get("exc") == "KeyError" or "make_msgid" in c["fn"] and c["tape"] and next(iter(c["tape"][0].get("ret") or {"": 0}) if type(c["tape"][0].get("ret")) is dict else iter("e")) not in "ie":
        return False    # `*` of what is no number; the `repr` in the text of a KeyError
    return "decode_params" not in c["fn"] or c.get("real") or not any(l[0]["g"] in ("lt", "gt") for l in r[1])


def gen_case(rng):
    if rng.random() < .45:
        c = real_case(rng)
        return c if in_model(c) else None
    name = rng.choice(list(FNS))
    f = FNS[name]
    n = f.__code__.co_argcount + f.__code__.co_kwonlyargcount
    s = lambda: T(rng.choice(["a", "é", "\ud800", "x@y", 'q"r', ""]))
    args = [rng.choice([E(1), E(1), s(), C.gv(rng)])] + [rng.choice([C.gv(rng), None, True, False]) for _ in range(n - 1)]
    if name in ("getaddresses", "decode_params", "_pre_parse_validation", "_post_parse_validation", "formataddr", "collapse_rfc2231_value", "_format_timetuple_and_zone") and rng.random() < .8:
        it = lambda: rng.choice([C.gv(rng), {"t": [s(), s()]}, {"t": [E(2), E(3)]}])
        args[0] = {rng.choice("lt"): [it() for _ in range(rng.randrange(1, 5))]}
        if name == "formataddr":
            args = [{"t": [rng.choice([s(), E(2)]), rng.choice([T("a@b"), E(3)])]}, rng.choice([T("utf-8"), E(4), T("latin-1")])]
        elif name == "collapse_rfc2231_value":
            args = [{"t": [rng.choice([None, T("us-ascii"), E(2)]), T("en"), rng.choice([T("v"), E(3)])]}, T("replace"), T("us-ascii")]
        elif name == "_format_timetuple_and_zone":
            args = [{"t": [rng.choice([I(rng.randrange(13)), I(rng.randrange(13)), E(2)]) for _ in range(rng.choice([9, 9, 9, 6]))]}, rng.choice([T("Z"), E(3)])]
    if name == "_sanitize" and "s" in (args[0] if type(args[0]) is dict else {}) and "\ud800" in X.dec(args[0]):
        return None
    if name == "make_msgid":
        args = [rng.choice([None, T("id"), E(2)]), rng.choice([None, T("dom"), E(3)])]
    if name in ("unquote", "_strip_quoted_realnames", "decode_rfc2231", "_iter_escaped_chars", "_check_parenthesis") and rng.random() < .3:
        args[0] = T(A.field(rng)[:8])
    c = {"mod": "textlibs", "fn": "em.utils." + name, "args": args, "lim": 4300}
    c["tape"] = live = Live(rng, rng.choice([1, .98, .95, .85]), name, "".join(rng.choice('a"\\(),') for _ in range(rng.randrange(7))))
    init = X.State.__init__
    X.State.__init__ = lambda s, tape: setattr(s, "tape", tape) or setattr(s, "log", [])
    try:
        run_python(c)
    except (Endless, UnicodeError):
        return None
    finally:
        X.State.__init__ = init
    c["tape"] = live.made
    return c if in_model(c) else None


def run_python(c):
    name = c["fn"][9:]
    args = [X.dec(a) for a in c["args"]]
    f = FNS[name]
    n = f.__code__.co_argcount
    kw = dict(zip(f.__code__.co_varnames[n:n + f.__code__.co_kwonlyargcount], args[n:]))
    if c.get("real"):
        return X.run(c, lambda: list(f(*args)) if name == "_iter_escaped_chars" else f(*args[:n], **kw), X.enc)
    if name == "_iter_escaped_chars":
        return X.run(c, lambda: patched(name, lambda: consume(f(*args))), X.enc)
    return X.run(c, lambda: patched(name, lambda: f(*args[:n], **kw)), X.enc)


if __name__ == "__main__":
    common.main(gen_case, run_python)
