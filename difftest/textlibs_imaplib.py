"""Differential test of Lib/imaplib.py.

    python3 difftest/textlibs_imaplib.py --cases 20000 --seed 1

As in textlibs_xmlrpcserver.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of the module. No connection is opened.
"""

import collections
import importlib.util
import imaplib
import sys
import types
import warnings

import common
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

SPEC = importlib.util.spec_from_file_location("imaplib_again", imaplib.__file__)
V = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(V)
SEEN = collections.Counter()
xs_val = X.val
me = object()


def val(x):
    if issubclass(type(x), (V.IMAP4, V._Authenticator)):
        return {"m": "self"}
    if type(x) is Date:
        return {"m": x.name}
    if type(x) in (bytes, bytearray):
        return [{"m": type(x).__name__}, xs_val(x.decode("latin-1"))]
    return xs_val(x)


P.val = Q0.val = M.val = X.val = val
WORDS = ["", "a", "é b", "'", "%s", "ALL", "(a b)", "\ud800"]
NAMES = ["It", "\xe9", "a" * 199, "a" * 200, "a" * 201, "\xe9" * 101, "a" + "\xe9" * 100, "a" * 198 + "中文", "a" * 197 + "\U00010400b"]


def method(name, give=None):
    return X.method(name, give or (lambda w: thing(w)))


class It(X.It):
    """An object; the state has the name of its type"""

    def __init__(self, w):
        super().__init__(w)
        w.more.append(["type of %d" % self.n, type(self).__name__])

    held = None

    def __buffer__(self, flags):
        if self.w.once and self.held is not None:
            return memoryview(self.held)  # the match reads the bytes again for each group
        self.held = self.w.call("__buffer__", (self,), {}, lambda w: w.octets(w))
        return memoryview(self.held)

    upper, astimezone, strftime = method("upper", lambda w: letters(w)), method("astimezone", lambda w: moment(w)), method("strftime")
    replace, encode = method("replace", lambda w: data(w)), method("encode", lambda w: data(w))
    __abs__, __neg__ = method("abs", lambda w: size(w)), method("neg")
    __sub__, __add__, __call__ = method("-"), method("+"), method("call")
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, lambda w: thing(w))
    __len__ = method("len", lambda w: w.rng.choice([0, 1, 47, 48, 49, 96, 10 ** 6]))
    month = property(lambda self: self.w.call(".month", (self,), {}, lambda w: w.rng.randrange(1, 13) if w.rng.random() < .8 else w.rng.choice([0, 13, -1, True, -13, -14, 10 ** 30, None, "a"])))
    tzinfo = property(lambda self: self.w.call(".tzinfo", (self,), {}, lambda w: None if w.rng.random() < .4 else thing(w)))

    def __getitem__(self, i):
        if type(i) is slice:
            assert i.step is None
            return self.w.call("[%s:%s]" % ("" if i.start is None else i.start, "" if i.stop is None else i.stop), (self,), {}, lambda w: w.part(w))
        return self.w.call("[]", (self, i), {}, lambda w: w.member(w))

    def __index__(self):
        """As the index of the pair of the two zones"""
        pair = self.w.pair
        x = self.w.call("[]", (pair, self), {}, lambda w: w.rng.choice(pair))
        return 0 if x is pair[0] else 1

    def compare(self, sign, o):
        """A member of the tuple of the three macros stands on the left."""
        a, b = (o, self) if self.w.op == "fetchParts" else (self, o)
        return self.w.call(sign, (a, b), {}, X.truth)


class Word(X.Word):
    """An instance of a subclass of str, for the patterns, which do not take it"""


def obj(w):
    r = w.rng
    return It(w) if r.random() < .7 else type(r.choice(NAMES), (It,), {})(w)


def known(w):
    return w.rng.choice([None, True, False, 0, 5, -1, 10 ** 4300, "", "a", [], ["a"], (), ("a",), ("a", "b"), {}, {"a": 1}, b"", b"a", bytearray(b""), bytearray(b"a")])


def thing(w):
    return obj(w) if w.rng.random() < .5 else known(w)


def size(w):
    """What abs() gives; for a number below 0 the loop of Int2AP never ends, which is a limit of the entry"""
    return 1 if type(x := thing(w)) is int and x < 0 else x


def flat(w):
    """No dict: what a slice of one gives is a limit"""
    while type(x := thing(w)) is dict:
        pass
    return x


def bytes_of(w):
    """Bytes with what the patterns look for"""
    r = w.rng
    k = r.random()
    if k < .35:
        return bytes(r.choices(b'ab"\\()\n{ %*\x00\x7f\xff\x1f~!', k=r.randrange(8)))
    if k < .75:
        inner = b"".join(r.choice([b"a", b"(", b")", b"\\\\", b'\\"', b"\\\n", b"\\a", b" ", b"\n", b"\\"]) for _ in range(r.randrange(5)))
        return r.choice([b"", b"", b"(", b"a ", b"\\"]) + b'"' + inner + r.choice([b'"', b'"', b'"', b""]) + r.choice([b"", b"", b"", b")", b"\n", b'"', b'"("'])
    return r.choice([b"", b"INBOX", b"a.b", b"a%", b"*", b"INBOX/x y", b"&AOk-", b"\xc3\xa9"])


def data(w):
    r = w.rng
    k = r.random()
    if k < .5:
        return bytes_of(w)
    if k < .6:
        return bytearray(bytes_of(w))
    if k < .8:
        return bytes_of(w).decode("latin-1") + r.choice(["", "", "é", "中", "\ud800", "\ud800\udfff", "\U00010400", "\x80\ud800"])
    return Word(w, "a") if k < .84 and w.words else thing(w)


def letters(w):
    r = w.rng
    k = r.random()
    if k < .6:
        return r.choice(["ALL", "all", "Full", "FAST", "fast ", "ALLL", "ﬀ", "ß", "", "(FLAGS)", "FLAGS", "(a", "a)", "((a))", ")(", "(", "ſ", "faſt", "fuLl"])
    return r.choice([b"ALL", b"all", bytearray(b"Fast"), b"(a)", ["(", ")"], ["(", 1, ")"], ("(", ")"), ("a",)]) if k < .7 else thing(w)


def flags(w):
    r = w.rng
    s = b""
    for _ in range(r.randrange(1, 4)):
        s += r.choice([b"", b"1 (", b"UID 5 ", b"\n", b"FLAGS ", b"\r"]) + r.choice([b"FLAGS (", b"FLAGS (", b"FLAGS (", b"flags (", b"FLAGS(", b"FLAGS  ("])
        s += b"".join(r.choice([b"\\Seen", b"a", b" ", b" ", b"\t", b"\n", b"\x0b\x0c", b"\x1c", b"\x85", b"\xa0", b"(", b"]"]) for _ in range(r.randrange(6))) + r.choice([b")", b")", b")", b"))", b""])
    return s


def dates(w):
    r = w.rng
    s = r.choice([b"", b"", b"1 (", b"\n", b"x\r"])
    for _ in range(r.choice([1, 1, 1, 2])):
        d = lambda n: bytes(r.choices(b"0123456789", k=n))
        s += r.choice([b"INTERNALDATE", b"INTERNALDATE", b"INTERNALDATE", b"INTERNALDATE", b"internaldate"]) + b' "' + r.choice([b" ", b"0", b"1", b"2", b"3", b"4" if r.random() < .3 else b"3"]) + d(1) + b"-"
        s += r.choice(V.Months[1:]).encode() if r.random() < .85 else r.choice([b"Foo", b"JAN", b"jan", b"Mai", b"", b"Sept"])
        s += b"-" + (d(4) if r.random() < .95 else d(3)) + b" " + d(2) + b":" + d(2) + b":" + d(2) + b" " + r.choice(b"+-+-+-+- ".decode()).encode() + d(4) + r.choice([b'"', b'"', b'"', b'"', b'")', b"", b'"\n'])
        if r.random() < .1:
            i = r.randrange(len(s))
            s = s[:i] + r.choice([b"", b"0", b"-", b"\n", b"\xff"]) + s[i + r.randrange(2):]
    return s


def told_as(make):
    """The bytes of make, as one of the kinds that a pattern may be given"""
    def f(w):
        r = w.rng
        k = r.random()
        w.octets, w.once = make, True
        return make(w) if k < .75 else bytearray(make(w)) if k < .8 else make(w).decode("latin-1") if k < .83 else Word(w, "a") if k < .86 else thing(w)
    return f


def isinstance_(w):
    def f(x, c):
        if issubclass(type(x), P.Obj):
            return w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .4)
        return False if type(c) is Date else isinstance(x, c)
    return f


class Asks(V.IMAP4):
    """Its methods that others of its methods call"""
    _quote = lambda self, *a: self.w.call("self._quote", a, {}, lambda w: thing(w))
    _set_quote = lambda self, *a: self.w.call("self._set_quote", a, {}, lambda w: thing(w))
    w = None


def encoding(w):
    return w.rng.choice(["ascii", "ascii", "utf-8"]) if w.rng.random() < .9 else w.rng.choice(["latin-1", "UTF-8", None, obj(w)])


def made_bytes(w):
    def f(x, e):
        if type(x) is str and type(e) is str and e in ("ascii", "utf-8"):
            return bytes(x, e)
        return w.call("bytes", (x, e), {}, lambda w: bytes_of(w))
    return f


def helper(f, arg):
    """A method of IMAP4 that takes one argument"""
    def op(w):
        w.words = f in ("_astring", "_list_mailbox")
        o = Asks.__new__(Asks)
        vars(o)["w"] = w
        if w.rng.random() < .93:
            o._encoding = encoding(w)
        attrs = [["self._encoding", val(o._encoding)]] if "_encoding" in vars(o) else []
        a = arg(w)
        if w.rng.random() < .3:
            w.sets = [(o, "self.", [lambda w: ("_encoding", encoding(w))])]

        def run():
            with Patch((V, "isinstance", isinstance_(w)), (V, "bytes", made_bytes(w))):
                x = getattr(V.IMAP4, f)(o, a)
            told = {c[0] for c in w.log} & {"self._quote", "self._set_quote"}
            if f in ("_atom", "_sequence_set", "_fetch_parts") and not told or f == "_set_quote" and val(x) == val(a) or f in ("_astring", "_list_mailbox") and not told and type(a) in (bytes, bytearray):
                assert x is a  # not a copy
            return x
        return [a], run, attrs, [], (o, ["_encoding"])
    return op


def op_parenDepth(w):
    r = w.rng
    w.words = True
    a = data(w)
    left = [None if r.random() < .4 else [r.randrange(-3, 9) if r.random() < .5 else thing(w)]]
    return [a], lambda: V._paren_depth(a, *(left[0] or [])), [], left


class Asker(V._Authenticator):
    encode = lambda self, *a: self.w.call("self.encode", a, {}, lambda w: thing(w))
    decode = lambda self, *a: self.w.call("self.decode", a, {}, lambda w: thing(w))


def sent(w):
    """Something to be encoded, now and then of more than one piece"""
    r = w.rng
    n = r.choice([0, 1, 3, 47, 48, 49, 95, 96, 97, 150])
    k = r.random()
    if k < .3:
        return bytes(r.choices(range(256), k=n))
    if k < .4:
        return bytearray(r.choices(range(256), k=n))
    if k < .7:
        return "".join(r.choices("ab\x7f\x80é中\U00010400", k=n)) + r.choice(["", "", "", "\ud800", "\udc80\udc81b"])
    return ["a"] * n if k < .75 else ("a",) * n if k < .8 else flat(w)


def line(w):
    r = w.rng
    return bytes(r.choices(b"abAB+/=", k=r.randrange(6))) + b"\n" if r.random() < .8 else r.choice([b"", bytearray(b"a\n"), "a\n"]) if r.random() < .5 else flat(w)


def auth(f, arg):
    def op(w):
        r = w.rng
        w.part = sent
        c = M.subclass(w, Asker if f == "process" else V._Authenticator)
        if c is Asker:
            c = type("_Authenticator", (Asker,), {})
        o = c.__new__(c)
        if f == "process":
            type(o).w = w
        if f != "__init__" and M.there(w, o, .95):
            o.mech = thing(w) if r.random() < .3 else obj(w)
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items())]
        a = arg(w)
        if f == "process" and r.random() < .3:
            w.sets = [(o, "self.", [lambda w: ("mech", thing(w))])]
        w.member = thing

        def run():
            with Patch((V, "isinstance", isinstance_(w)), (V, "binascii", types.SimpleNamespace(b2a_base64=w.fn("binascii.b2a_base64", line), a2b_base64=w.fn("binascii.a2b_base64", thing)))):
                return getattr(V._Authenticator, f)(o, a)
        return [a], run, attrs, [], (o, ["mech"])
    return op


class Date:
    """The class datetime, or another name of the module datetime"""

    def __init__(self, w, name, give, **more):
        self.name, self.f = name, w.fn(name, give)
        vars(self).update(more)

    def __call__(self, *a, **k):
        return self.f(*a, **k)


def moment(w):
    return obj(w) if w.rng.random() < .93 else known(w)


def nine(w):
    """A time as a tuple"""
    r = w.rng
    n = 9 if r.random() < .85 else r.randrange(12)
    return tuple([2024, 1, 2, 3, 4, 5, 6, 7][:n]) + tuple(r.choice([0, 1, -1, -1, 2, -2, -3, True, None, "a", obj(w), 2 ** 63]) for _ in range(n - 8))


def when(w):
    r = w.rng
    k = r.random()
    if k < .4:
        return nine(w)
    if k < .6:
        return r.choice(['"a"', '"', '""', "", 'a"', '"a', '"' + "é" * 3 + '"', "'a'"])
    return obj(w) if k < .85 else known(w)


def op_time2(w):
    r = w.rng
    number = lambda: r.choice([0, 3600, -3600, 18000]) if r.random() < .85 else thing(w)
    zone = (number(), number())
    if zone[0] is not zone[1] and zone[0] == zone[1] and issubclass(type(zone[0]), P.Obj):
        zone = (0, 3600)
    w.pair, w.member = zone, lambda w: r.choice([0, 1, -1, '"', "a", None, obj(w)])
    w.part = lambda w: nine(w)[:6] if r.random() < .5 else flat(w)
    t = types.SimpleNamespace(daylight=r.choice([0, 1, 1, 1]) if r.random() < .9 else thing(w), timezone=zone[0], altzone=zone[1])
    attrs = [["time." + n, val(v)] for n, v in vars(t).items()]
    t.mktime, t.localtime = w.fn("time.mktime", thing), w.fn("time.localtime", lambda w: nine(w) if r.random() < .6 else r.choice([None, 5, [1, 2], [0] * 9, obj(w), obj(w)]))
    a = when(w)
    names = [(V, "time", t), (V, "datetime", Date(w, "datetime", moment, fromtimestamp=w.fn("datetime.fromtimestamp", moment))), (V, "timezone", Date(w, "timezone", thing, utc=M.Function("timezone.utc"))), (V, "timedelta", w.fn("timedelta", thing)),
             (V, "getattr", lambda o, n, d: w.call("getattr", (o, n, d), {}, lambda w: None if r.random() < .5 else thing(w)) if issubclass(type(o), P.Obj) else getattr(o, n, d)), (V, "isinstance", isinstance_(w))]

    def run():
        with Patch(*names):
            x = V.Time2Internaldate(a)
        assert type(a) is not str or x is a
        return x
    return [a], run, attrs, []


def op_internaldate(w):
    a = told_as(dates)(w)

    def run():
        with Patch((V, "calendar", types.SimpleNamespace(timegm=w.fn("calendar.timegm", lambda w: w.rng.choice([0, 10 ** 9, -5]) if w.rng.random() < .7 else thing(w)))), (V, "time", types.SimpleNamespace(localtime=w.fn("time.localtime", thing)))):
            return V.Internaldate2tuple(a)
    return [a], run, [], []


def op_int2AP(w):
    r = w.rng
    a = r.choice([0, 1, 15, 16, 17, 255, 256, -1, -16, 4095, 65536, r.getrandbits(70), -r.getrandbits(200), True, False]) if r.random() < .7 else thing(w)
    whole = lambda x: int(x) if isinstance(x, int) else w.call("int", (x,), {}, lambda w: r.choice([0, 1, 16, r.getrandbits(40)]))

    def run():
        with Patch((V, "int", whole)):
            return V.Int2AP(a)
    return [a], run, [], []


def op_parseFlags(w):
    a = told_as(flags)(w)
    return [a], lambda: V.ParseFlags(a), [], []


def op_getattr(w):
    r = w.rng
    word = lambda: r.choice(["imaplib", "__main__", "é'", "\n", None, 5, True]) if r.random() < .8 else obj(w)
    name = word()
    a = "__version__" if r.random() < .3 else r.choice(["__versio", "x", "", "a" * 300, "'"]) if r.random() < .6 else word()

    def run():
        with Patch((V, "__name__", name), (warnings, "_deprecated", w.fn("_deprecated", thing))):
            return V.__getattr__(a)
    return [a], run, [["__name__", val(name)]], []


def quotable(w):
    w.octets = bytes_of
    return data(w)


OPS = {"parenDepth": op_parenDepth, "atom": helper("_atom", thing), "sequenceSet": helper("_sequence_set", thing), "setQuote": helper("_set_quote", letters), "fetchParts": helper("_fetch_parts", letters), "quote": helper("_quote", quotable), "astring": helper("_astring", quotable), "listMailbox": helper("_list_mailbox", quotable),
       "authInit": auth("__init__", thing), "authProcess": auth("process", thing), "authEncode": auth("encode", sent), "authDecode": auth("decode", thing), "internaldate": op_internaldate, "int2AP": op_int2AP, "parseFlags": op_parseFlags, "time2": op_time2, "getattr": op_getattr}
WEIGHTS = {"atom": 1, "sequenceSet": 1, "authInit": 1, "authDecode": 1, "time2": 14, "internaldate": 7, "parenDepth": 6, "astring": 6, "listMailbox": 6, "parseFlags": 5, "authEncode": 5}


def gen_case(rng):
    op = rng.choices(list(OPS), [WEIGHTS.get(n, 3) for n in OPS])[0]
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.octets, w.part, w.member = op, False, False, None, bytes_of, flat, letters
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    args, run, attrs, left, *holder = OPS[op](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left]
    attrs, w.more = attrs + [x for e in w.script for x in e[2]] + w.more, []
    w.log.clear()
    w.script.clear()
    w.bad = bad
    sys.set_int_max_str_digits(4300)
    try:
        r = ["ok", val(run())]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    names, now = [], []
    for o, fields in holder:
        names += ["self." + n for n in fields]
        now += [[val(vars(o)[n])] if n in vars(o) else None for n in fields]
    return {"mod": "textlibs", "fn": "im.run", "op": op, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
