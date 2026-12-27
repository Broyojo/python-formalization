"""Lib/email/_parseaddr.py against lean/PyLean/TextLibs/Em/Addr.lean, Addr2.lean and Date.lean: the bodies on scripted objects and globals
(scripted.py), and the parser and the date functions as they stand on texts built from the grammar and then damaged.

    python3 difftest/textlibs_email_addr.py [--cases N] [--seed S]
"""
import email._parseaddr as M
import sys
import types

import common
import scripted as X
import textlibs_cookies as C
from scripted import G, I, T, step

E, R, Endless = C.E, C.R, C.Endless
Base = X.Base


def _slot(name, op):
    setattr(Base, name, lambda s, *a: step(op, s, *a))


for _n, _o in (("__neg__", "neg"), ("__mul__", "mul"), ("__floordiv__", "floordiv"), ("__mod__", "mod"), ("__delitem__", "delitem")):
    _slot(_n, _o)
Base.__setitem__ = lambda s, k, v: step("setslice", s, k.start, k.stop, v) if type(k) is slice else step("setitem", s, k, v)


class Named(X.Ext):
    """A table of the module, which is a global."""


TABLES = {n: Named(900 + i) for i, n in enumerate(("_daynames", "_monthnames", "_timezones"))}
X.NAMES += [(v, k) for k, v in TABLES.items()]


def enc(v):
    return next(({"g": n} for n, o in TABLES.items() if v is o), None) or C.enc(v)


X.enc = enc


class AL:
    """The class AddrlistClass as a global."""

    def __init__(self):
        pass


AL.__init__ = lambda *a: step("call", G("AddrlistClass.__init__"), *a)
fake = lambda name: (lambda *a: step("call", G(name), *a))
NEW = {n: fake(n) for n in ("len", "int", "tuple", "quote", "_parsedate_tz", "parsedate_tz", "AddressList")} | TABLES | {
    "time": types.SimpleNamespace(mktime=fake("time.mktime")), "AddrlistClass": AL}
CAL = types.SimpleNamespace(timegm=fake("calendar.timegm"))
FNS = {n: f for n, f in vars(M.AddrlistClass).items() if type(f) is types.FunctionType}
FNS |= {"AddressList." + n: f for n, f in vars(M.AddressList).items() if type(f) is types.FunctionType}
DATES = ["_parsedate_tz", "parsedate_tz", "parsedate", "mktime_tz", "quote"]
FNS |= {n: getattr(M, n) for n in DATES}


class FakeTuple(type):
    def __instancecheck__(cls, o):
        return isinstance(o, tuple)

    def __call__(cls, *a):
        return step("call", G("tuple"), *a)


NEW["tuple"] = FakeTuple("FakeTuple", (), {})


def patched(name, thunk):
    new = {k: v for k, v in NEW.items() if k != name}
    old = {k: vars(M).get(k, X) for k in new}
    import calendar
    vars(M).update(new)
    sys.modules["calendar"] = CAL
    try:
        return thunk()
    finally:
        sys.modules["calendar"] = calendar
        for k, v in old.items():
            if v is X:
                del vars(M)[k]
            else:
                setattr(M, k, v)


# --- texts ---

ATOM = ["a", "john", "x", "b.c", "J", "é", "x+y", "'", "=?utf-8?q?a?=", "1"]


def comment(rng, d=0):
    part = lambda: rng.choice(["c", " ", "\\)", "\\(", "é", '"', "<", "@", ",", "z" if d > 2 else comment(rng, d + 1)])
    return "(" + "".join(part() for _ in range(rng.randrange(4))) + ")"


def ws(rng):
    return rng.choice(["", "", "", " ", "  ", "\t", "\r\n ", "\n", comment(rng), " " + comment(rng) + " "])


def go(rng, *l):
    return "".join(l)


def quoted(rng):
    return '"' + "".join(rng.choice(["a", " ", '\\"', "\\\\", ",", "@", "(", ")", "<", ".", "é", ";", ":"]) for _ in range(rng.randrange(5))) + '"'


def word(rng):
    return rng.choice([rng.choice(ATOM), rng.choice(ATOM), quoted(rng)])


def dots(rng, w):
    return "".join(go(rng, w(rng), ws(rng), ".", ws(rng)) for _ in range(rng.choice([0, 0, 1, 2]))) + w(rng)


def domain(rng):
    return rng.choice([lambda: dots(rng, lambda r: r.choice(ATOM)), lambda: "[" + rng.choice(["1.2.3.4", "", "a b", "\\]", "(c)", "a[b"]) + "]"])()


def spec(rng):
    return go(rng, dots(rng, word), ws(rng), "@", ws(rng), domain(rng))


def mailbox(rng):
    name = "".join(go(rng, word(rng), ws(rng), rng.choice([" ", ""])) for _ in range(rng.randrange(3)))
    route = "".join(go(rng, "@", domain(rng), rng.choice([",", ""])) for _ in range(rng.randrange(3)))
    return rng.choice([lambda: spec(rng), lambda: go(rng, name, ws(rng), "<", ws(rng), spec(rng), ws(rng), ">"),
                       lambda: go(rng, name, "<", route, ":", spec(rng), ">")])()


def address(rng, d=0):
    if rng.random() < .15 and d < 2:
        return go(rng, word(rng), ws(rng), ":", ws(rng), ",".join(address(rng, d + 1) for _ in range(rng.randrange(3))), ws(rng), ";")
    return go(rng, ws(rng), mailbox(rng), ws(rng))


def damage(rng, t):
    t = list(t)
    for _ in range(rng.choice([0, 0, 1, 1, 2, 4])):
        if t:
            i = rng.randrange(len(t))
            t[i:i + rng.randrange(3)] = rng.choice(["", "", "(", ")", '"', "\\", "<", ">", "@", ",", ":", ";", ".", "[", "]", " ", "\r", "\n", "x"])
    if rng.random() < .15:
        t = t[:rng.randrange(len(t) + 1)]
    return "".join(t)


def field(rng):
    if rng.random() < .2:
        return "".join(rng.choice('ab ()<>@,:;."[]\\\r\n\t') for _ in range(rng.randrange(14)))
    return damage(rng, ",".join(address(rng) for _ in range(rng.choice([1, 1, 1, 2, 3]))))[:90]


DIG = ["0", "1", "9", "12", "31", "007", "68", "69", "99", "100", "2024", "-5", "+5", "1_0", "٣", "x", "", "00", "59"]


def date(rng):
    n = lambda: rng.choice(DIG)
    day = rng.choice(["", "", "Mon, ", "Mon,", "mon ", "Friday, ", "Thu,", ", ", "a,b,"])
    mon = rng.choice(["Jan", "feb", "December", "MAY", "Sept", "", "sep", "Jan,"])
    time = rng.choice([lambda: n() + ":" + n(), lambda: n() + ":" + n() + ":" + n(), lambda: n() + ":" + n() + ":" + n(), lambda: ".".join(n() for _ in range(rng.randint(1, 4))), n,
                       lambda: "%02d:%02d:%02d" % (rng.randrange(24), rng.randrange(60), rng.randrange(61))])
    zone = rng.choice([lambda: "", lambda: "GMT", lambda: "+%04d" % rng.randrange(10000), lambda: "-%04d" % rng.randrange(2500), lambda: "-0000", lambda: "est", lambda: "Z", n,
                       lambda: "+%d" % rng.randrange(10 ** 9), lambda: "- 5", lambda: "PDT (x)", lambda: "ß"])
    y = rng.choice([lambda: str(rng.randrange(1900, 2100)), n, n])
    s = rng.choice([" ", " ", " ", "  ", "\t", "\u2003"])
    t = rng.choice([lambda: s.join([n(), mon, y(), time(), zone()]), lambda: s.join([mon, n(), y(), time(), zone()]), lambda: n() + "-" + mon + "-" + y() + s + time() + s + zone(),
                    lambda: s.join([n(), mon, y(), time()]) + zone(), lambda: s.join([mon, n(), time(), y()]), lambda: s.join([n(), mon, time(), y(), zone()])])()
    t = day + t
    if rng.random() < .3:
        t = list(t)
        for _ in range(rng.randint(1, 3)):
            i = rng.randrange(len(t) + 1)
            t[i:i + rng.randrange(3)] = rng.choice(["", ",", ":", "-", "+", " ", ".", "1", "x"])
        t = "".join(t)
    return t


# --- cases ---

class Live:
    """A tape that is made while the body runs, from what it asks for: mostly what a parser on a text would give."""

    def __init__(self, rng, p, text, pos):
        self.rng, self.p, self.text, self.pos, self.made, self.names = rng, p, text, pos, [], {}

    def __bool__(self):
        return True

    def __iter__(self):
        return iter(self.made)

    def pop(self, _):
        if len(self.made) > 150:
            raise Endless
        a = self.answer(X.ST.log[-1])
        self.made.append(a)
        return a

    def answer(self, line):
        rng, op, a = self.rng, line[0]["g"], line[1:]
        if rng.random() > self.p:
            return X.g_raise(rng) if rng.random() < .6 else C.gact(rng, 1)
        s = lambda v: "".join(map(chr, v["s"])) if type(v) is dict and "s" in v else None
        if op == "set":
            if a[1] == {"g": "pos"} and "i" in (a[2] or {}):
                self.pos = int(a[2]["i"])
            return R(None)
        if op == "get":
            k = a[1]["g"]
            real = {"field": T(self.text), "pos": I(self.pos), "LWS": T(" \t"), "FWS": T(" \t\r\n"), "CR": T("\r\n"), "specials": T('()<>@,:;."[]'), "atomends": T('()<>@,:;."[] \t\r\n'),
                    "phraseends": T('()<>@,:;"[] \t\r\n'), "commentlist": rng.choice([{"l": []}, {"l": [T("c")]}, {"l": [T("c"), T("d")]}, E(8)]), "addresslist": rng.choice([{"l": [T("p"), I(1)]}, {"l": []}, E(9)])}
            return R(real[k]) if k in real and a[0] != E(8) else R({"g": k})
        if op == "call":
            f = a[0].get("g") if type(a[0]) is dict else None
            if f == "len":
                v = a[1]
                return R(I(len(next(iter(v.values()))))) if type(v) is dict and next(iter(v)) in "slt" else R(I(rng.randrange(7)))
            if f == "int":
                try:
                    return R(I(int(s(a[1]) if s(a[1]) is not None else int(a[1]["i"]))))
                except (ValueError, KeyError, TypeError, AttributeError):
                    return {"exc": ["ValueError", "bad"]}
            if f in ("_parsedate_tz", "parsedate_tz"):
                l = [I(rng.randrange(60)) for _ in range(9)] + [rng.choice([None, I(3600)])]
                return R(rng.choice([None, {"l": l}, {"l": l}, {"t": l}, E(3)]))
            if f in ("getphraselist", "getaddress"):
                self.pos += rng.randrange(4)
                return R(rng.choice([{"l": []}, {"l": [T("w")]}, {"l": [T("w"), T("v")]}, {"t": [T("w")]}, E(5)]))
            if f == "gotonext":
                while self.pos < len(self.text) and self.text[self.pos] in " \t" and rng.random() < .9:
                    self.pos += 1
                return R(T(rng.choice(["", "", " "])))
            if f and f.startswith("get"):
                self.pos += rng.randrange(1, 4)
                return R(T(rng.choice(["w", "w v", "", " "])))
            return R(rng.choice([None, T("q"), I(3), E(6)]))
        if op == "contains" and "g" in a[0]:
            n = a[0]["g"]
            return R(rng.random() < .5 if s(a[1]) is None else s(a[1]) in REAL[n])
        if op == "item" and "g" in a[0]:
            return R(I(REAL["_timezones"].get(s(a[1]), 100)))
        if op == "bool":
            return R(rng.random() < .6)
        if op in ("iter",):
            return R(E(10))
        if op == "next":
            return R(rng.choice([T("c"), E(4), I(2)])) if rng.random() < .6 else {"stop": None}
        if op in ("eq", "ne", "lt", "gt", "le", "ge", "contains"):
            return R(rng.choice([True, False, E(7)]))
        if op == "str":
            return R(T("s"))
        return R(rng.choice([T("w"), I(4), E(6), {"l": [T("1"), T("jan"), T("2000"), T("1:2"), T("+0100")]}, {"l": [T("1-jan-9"), T("2.3"), T("z")]}]))


REAL = {n: getattr(M, n) for n in TABLES}
METHODS = [n for n in FNS if "." not in n and n not in DATES and n != "__init__"]
PLAIN = [n for n in METHODS if n != "getdelimited"]


def real_case(rng):
    base = {"mod": "textlibs", "tape": [], "lim": 4300, "real": True}
    r = rng.random()
    if r < .4:
        return base | {"fn": "em.addr.all", "args": [T(field(rng))]}
    if r < .6:
        t = field(rng)
        name = rng.choice(PLAIN)
        return base | {"fn": "em.addr.at", "args": [T(t), I(rng.randrange(len(t) + 2) if rng.random() < .7 else 0), T(name)]}
    if r < .97:
        return base | {"fn": "em.addr." + rng.choice(["_parsedate_tz", "_parsedate_tz", "parsedate_tz", "parsedate"]), "args": [T(date(rng))]}
    return base | {"fn": "em.addr.quote", "args": [T(field(rng))]}


def gen_case(rng):
    if rng.random() < .5:
        return real_case(rng)
    name = rng.choice(list(FNS) + ["getaddress", "getaddrspec", "_parsedate_tz", "_parsedate_tz", "getrouteaddr"])
    f = FNS[name]
    args = [C.gv(rng) for _ in range(f.__code__.co_argcount)]
    args[0] = E(1)
    t = field(rng)
    if name in DATES:
        args[0] = rng.choice([T(date(rng)), T(date(rng)), E(1), None]) if name in ("_parsedate_tz", "quote") else C.gv(rng)
        if name == "mktime_tz":
            args[0] = {rng.choice("lt"): [I(k) for k in range(9)] + [rng.choice([None, I(5), E(2)])]}
            if args[0] and "l" in args[0] and args[0]["l"][9] is None:
                args[0] = E(1)
    elif name == "getdelimited":
        b = rng.choice('("[')
        args[1:] = [T(b), T({"(": ")\r", '"': '"\r', "[": "]\r"}[b]), rng.choice([True, False, b == "(", E(3)])]
        if rng.random() < .9 and b in t:
            t = t[t.index(b):]
    elif name == "getrouteaddr" and "<" in t:
        t = t[t.index("<"):]
    elif name == "getatom":
        args[1] = rng.choice([None, T(" ,"), E(3)])
    elif name == "getaddress":
        t = t[rng.randrange(len(t) + 1):]
    c = {"mod": "textlibs", "fn": "em.addr." + name, "args": args, "lim": 4300}
    live = Live(rng, rng.choice([1, .99, .97, .9]), t, 0)
    c["tape"] = live
    run = X.State.__init__
    X.State.__init__ = lambda s, tape: setattr(s, "tape", tape) or setattr(s, "log", [])
    try:
        run_python(c)
    except Endless:
        return None
    finally:
        X.State.__init__ = run
    c["tape"] = live.made
    return c if in_model(c) else None


OUT = C.OUT + ["object doesn't support", "does not support item", "must be str", "is not a", "replace() argument", "unsupported operand", "cannot unpack", "has no len", "not in list"]


def in_model(c):
    try:
        r = run_python(c)["ok"]
    except Endless:
        return False
    return not ("msg" in r[0] and any(x in r[0]["msg"] for x in OUT) or C.bad_log(r))


def end(a, f):
    v = f()
    return (v, a.pos, a.commentlist)


def run_python(c):
    name = c["fn"][8:]
    args = [X.dec(a) for a in c["args"]]
    if name == "all":
        def whole():
            a = M.AddressList(args[0])
            return (a.addresslist, a.pos, a.commentlist)
        return X.run(c, whole, enc)
    if name == "at":
        a = M.AddrlistClass(args[0])
        a.pos = args[1]
        return X.run(c, lambda: end(a, getattr(a, args[2])), enc)
    f = FNS[name]
    if c.get("real"):
        return X.run(c, lambda: f(*args), enc)
    return X.run(c, lambda: patched(f.__name__ if name in DATES else None, lambda: f(*args)), enc)


if __name__ == "__main__":
    common.main(gen_case, run_python)
