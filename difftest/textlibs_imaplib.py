"""Differential test of Lib/imaplib.py.

    python3 difftest/textlibs_imaplib.py --cases 20000 --seed 1

As in textlibs_xmlrpcserver.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of the module. No connection is opened.
"""

import ast
import collections
import importlib.util
import imaplib
import hmac  # noqa: F401, for sys.modules
import io
import re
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
SELVES = V.IMAP4, V._Authenticator
IDLE = V.Idler
RUN = next(n for n in ast.walk(ast.parse(open(V.__file__).read())) if type(n) is ast.FunctionDef and n.name == "run")
exec(compile(ast.Module([RUN], []), V.__file__, "exec"), V.__dict__)  # the function of the program at the end of the file
SSL, STREAM = V.IMAP4_SSL, V.IMAP4_stream
me = object()


def val(x):
    if type(x) is types.MethodType and type(x.__self__) is Process:
        return {"m": "process"}
    if type(x) is types.MethodType and issubclass(type(x.__self__), V.IMAP4):
        return {"m": "self." + x.__name__}
    if issubclass(type(x), IDLE):
        return {"m": "idler"}
    if type(x) is float:
        return {"m": repr(x)}
    if issubclass(type(x), SELVES):
        return {"m": "self"}
    if type(x) is re.Pattern:
        return [{"m": "re.compile"}, val(x.pattern), val(x.flags)]
    if type(x) is Date:
        return {"m": x.name}
    if type(x) is Client:
        return {"m": "M"}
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
        if self.w.op in ("log", "printLog"):
            raise BufferError  # a bytearray before >= or == asks for the buffer first, which the entry leaves out
        if self.w.once and self.held is not None:
            return memoryview(self.held)  # the match reads the bytes again for each group
        self.held = self.w.call("__buffer__", (self,), {}, lambda w: w.octets(w))
        return memoryview(self.held)

    upper, astimezone, strftime = method("upper", lambda w: letters(w)), method("astimezone", lambda w: moment(w)), method("strftime")
    replace, encode = method("replace", lambda w: data(w)), method("encode", lambda w: data(w))
    __abs__, __neg__ = method("abs", lambda w: size(w)), method("neg")
    __sub__, __add__, __call__ = method("-", lambda w: fewer(w)), method("+"), method("call")
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, lambda w: thing(w))
    __len__ = method("len", lambda w: w.rng.choice([0, 1, 47, 48, 49, 96, 10 ** 6]))
    month = property(lambda self: self.w.call(".month", (self,), {}, lambda w: w.rng.randrange(1, 13) if w.rng.random() < .8 else w.rng.choice([0, 13, -1, True, -13, -14, 10 ** 30, None, "a"])))
    tzinfo = property(lambda self: self.w.call(".tzinfo", (self,), {}, lambda w: None if w.rng.random() < .4 else thing(w)))

    def __getitem__(self, i):
        if type(i) is slice:
            assert i.step is None
            for x, name in (i.start, "[n:]"), (i.stop, "[:n]"):
                if x is not None and not isinstance(x, int):
                    return self.w.call(name, (self, x), {}, lambda w: w.part(w))
            i = slice(None if i.start is None else int(i.start), None if i.stop is None else int(i.stop))
            limit = sys.get_int_max_str_digits()
            sys.set_int_max_str_digits(0)
            name = "[%s:%s]" % ("" if i.start is None else i.start, "" if i.stop is None else i.stop)
            sys.set_int_max_str_digits(limit)
            return self.w.call(name, (self,), {}, lambda w: w.part(w))
        return self.w.call("[]", (self, i), {}, lambda w: w.member(w))

    def __index__(self):
        """As the index of the pair of the two zones, or in a slice"""
        pair = self.w.pair
        if pair is None:
            return self.w.call("index", (self,), {}, lambda w: w.rng.choice([0, 1, 2, 5, -1, -9, 10 ** 30]))
        x = self.w.call("[]", (pair, self), {}, lambda w: w.rng.choice(pair))
        return 0 if x is pair[0] else 1

    __rsub__ = lambda self, o: self.w.call("-", (o, self), {}, thing)
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, X.truth)
    __mul__, __mod__ = method("*", lambda w: number(w)), method("%", lambda w: w.rng.choice([0, 7, 99, 12, True, -5]) if w.rng.random() < .5 else thing(w))
    __contains__ = lambda self, x: self.w.call("in", (x, self), {}, X.truth)

    def compare(self, sign, o):
        """A member of the tuple of the three macros stands on the left."""
        a, b = (o, self) if self.w.op == "fetchParts" else (self, o)
        if sign == "<=" and self.w.op in ("read", "log", "printLog"):  # a >= b with the object on the right
            sign, a, b = ">=", o, self
        return self.w.call(sign, (a, b), {}, X.truth)


class Word(X.Word):
    """An instance of a subclass of str, for the patterns, which do not take it"""
    __format__ = lambda self, spec: self.w.call("format", (self,), {}, lambda w: w.rng.choice(WORDS))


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


def fewer(w):
    """What n - 1 gives; print_log never ends for a number below 0, which the entry says, nor in our time for 10 ** 4300"""
    while type(x := thing(w)) is int and not 0 <= x < 50 and w.op == "printLog":
        pass
    return x


def number(w):
    """What secs * 100 gives; that of a text and of bytes is a limit of the entry"""
    while type(x := thing(w)) in (str, bytes, bytearray):
        pass
    return x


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


# Spellings of the names of the three codecs, written out here and not computed
SPELLINGS = ["utf-8", "UTF-8", "utf8", "UTF8", "utf_8", "Utf 8", "-utf--8-", "utf-8\xe9", "latin-1", "latin1", "Latin-1", "LATIN_1", "iso-8859-1", "ISO8859-1", "iso8859_1", "ascii", "ASCII", "us-ascii", "US_ASCII"]


def spelled(w):
    return w.rng.choice(SPELLINGS)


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


class Net(V.IMAP4):
    """A connection whose server sends the bytes of a file; what is kept is told in order"""

    def __init__(self, pre, stream, waits):
        self.debug, self.tagpre, self.wire, self.tagged_commands, self.told, self.continuation_response = 0, pre, io.BytesIO(stream), waits, [], None
        self._mode_ascii()
        self.tagre = re.compile(br"(?P<tag>" + pre + br"\d+) (?P<type>[A-Z]+) (?P<data>.*)", re.ASCII)  # as in _connect

    _log = lambda self, line: None
    readline = lambda self: self.wire.readline()
    read = lambda self, n: self.wire.read(n)
    _append_untagged = lambda self, typ, dat: self.told.append((typ, dat))


Net.__name__ = "IMAP4"


def served(w, pre):
    """The bytes of one response, some with literals, codes, blank lines or something wrong"""
    r = w.rng
    word = lambda: r.choice([b"OK", b"OK", b"NO", b"BAD", b"BYE", b"FETCH", b"FETCH", b"READ-ONLY", b"A-", b"-", b"Ok", b"", b"X1", b"EXISTS"])
    code = lambda: b"[" + r.choice([word(), b"ALERT", b"UIDNEXT"]) + r.choice([b"", b" ", b" 5", b" a]b", b" (a b)", b"x"]) + r.choice([b"]", b"]", b"]", b"] done", b"", b"]]", b" ]"])
    rest = lambda: r.choice([b"", b" ", b" 5", b" ", b" (FLAGS (x)", b' "(" )', b" a\rb", b" \xe9\x00", b" {5", b" {x}", b" {2} "]) if r.random() < .5 else b" " + code() + r.choice([b"", b" x"])
    head = r.choice([b"* ", b"* ", b"* ", b"* ", b"*", b"+", b"+ ", b"", b" * "]) if r.random() < .6 else pre + r.choice([b"1", b"12", b"3", b""]) + r.choice([b" ", b" ", b" ", b""])
    line = head + (r.choice([b"1", b"12 ", b"007 ", b"5 ", b"x "]) if r.random() < .3 else b"") + word() + rest() + (r.choice([b" ", b" done", b" x y"]) if r.random() < .3 else b"")
    blank = lambda: b"\r\n" * r.choice([0, 0, 0, 1, 2])
    out = blank()
    while r.random() < .3:
        body = r.choice([b"", b"ab", b"\r\n", b"(", b"{1}\r\n", b"abcdefghijkl"])
        size = str(len(body)).encode() if r.random() < .95 else r.choice([b"0", b"003", b"99"])
        line += r.choice([b"(", b"", b" BODY ", b"(("]) + b"{" + size + b"}"
        out += line + b"\r\n" + body + blank()
        line = r.choice([b")", b" x", b"", b" FLAGS (", b"))", b"[ALERT x] y", b"[X]"])
    return out + line + r.choice([b"\r\n"] * 12 + [b"\n", b"", b"\r"]) + r.choice([b"", b"* 1 EXISTS\r\n", b"\r\n\r\n"])


def op_reads(w):
    r = w.rng
    pre = bytes(r.randrange(65, 81) for _ in range(4))
    stream, waits = served(w, pre), {pre + n: r.choice([None, ("OK", [b"x"])]) for n in r.sample([b"1", b"12", b"3"], r.randrange(4))}

    def run():
        o = Net(pre, stream, dict(waits))
        x = o._get_response()
        return x, o.tagged_commands, o.continuation_response, o.told, o.wire.read(), [V.Untagged_response, V.Continuation, V.Response_code, o.Literal, o.Untagged_status, o.tagre]
    return [pre, stream, waits], run, [], []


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


X.in_module = lambda: sys._getframe(2).f_code.co_filename == V.__file__
E = V.IMAP4
CALLED = ["_get_line", "_match", "send", "read", "readline", "_mesg", "_log", "print_log", "_append_untagged", "_check_bye", "_new_tag", "_command", "_command_complete", "_get_tagged_response", "_get_response", "capability", "_get_capabilities", "_simple_command", "_untagged_response", "_astring", "_quote", "_sequence_set", "_fetch_parts", "_set_quote", "_list_mailbox", "_atom", "noop", "authenticate", "shutdown", "_refresh_capabilities", "_mode_utf8", "_close_imaplib_file", "_dump_ur", "_mode_ascii", "open", "_connect", "_create_socket", "logout"]
DICTS = ("untagged_responses", "tagged_commands", "_cmd_log")
KEYS = ["OK", "NO", "BAD", "BYE", "READ-ONLY", "CAPABILITY", "FETCH", "a"]


class Machine(V.IMAP4):
    """Its methods that others of its methods call are calls; at a call of the outside a dict is changed in place, or another one takes its place"""

    def __setattr__(self, n, v):
        old = vars(self).get(n)
        if n in DICTS and type(old) is dict and sys._getframe(1).f_code.co_filename != V.__file__:
            if self.w.rng.random() < .4:
                old.clear()
                old.update(v)
                return
            self.w.swap("self." + n, old, v)
            self.w.fresh.discard(n)
            vars(self)[n] = v
        else:
            if n in DICTS and sys._getframe(1).f_code.co_filename == V.__file__:
                assert v is not old
                self.w.fresh.add(n)  # a dict that the module has made
            super().__setattr__(n, v)


def called(n):
    return lambda self, *a, **k: self.w.gives(self, n, a, k)


for _n in CALLED:
    setattr(Machine, _n, called(_n))
Machine.__name__ = "IMAP4"
Machine.w = None


class Mo(It):
    """A match"""
    group = lambda self, k: self.w.call("group", (self, k), {}, lambda w: piece(w, k))
    groups = method("groups", lambda w: tuple(w.rng.choice([b"a", None, b"'", "é"]) for _ in range(w.rng.randrange(3))) if w.rng.random() < .8 else thing(w))
    string = property(lambda self: self.w.call(".string", (self,), {}, lambda w: dataish(w)))


class Tool(It):
    """A socket, a pattern, a line"""
    wrap_socket = property(lambda self: self.w.call(".wrap_socket", (self,), {}, wrapper, [AttributeError]))
    makefile, hexdigest = method("makefile"), method("hexdigest", lambda w: w.rng.choice(["0a", "", 5]) if w.rng.random() < .8 else tool(w))
    read, readline, write, flush, close, wait = (method(n) for n in ("read", "readline", "write", "flush", "close", "wait"))
    stdin, stdout = (property(lambda self, n=n: self.w.call(n, (self,), {}, tool)) for n in (".stdin", ".stdout"))
    process = property(lambda self: self.w.call(".process", (self,), {}, thing))
    match, gettimeout, settimeout, endswith, append = method("match", lambda w: None if w.rng.random() < .4 else Mo(w)), method("gettimeout"), method("settimeout"), method("endswith", X.truth), method("append")
    decode = method("decode", lambda w: w.rng.choice(WORDS))
    __format__ = lambda self, spec: self.w.call("format", (self,), {}, lambda w: w.rng.choice(WORDS))
    pattern = property(lambda self: self.w.call(".pattern", (self,), {}, lambda w: w.rng.choice([b"a'", b"\n\\", "é", It(w)])))
    __hash__ = It.__hash__

    recv, find = lambda self, *a: self.w.call("recv", (self, *a), {}, chunk, [ConnectionError, ConnectionResetError, TimeoutError, OSError]), method("find", lambda w: w.rng.choice([-1, -1, 0, 3, 5]) if w.rng.random() < .8 else thing(w))
    sendall, items, string, lower = method("sendall"), method("items", lambda w: pairs(w)), property(lambda self: self.w.call(".string", (self,), {}, lambda w: dataish(w))), method("lower", lambda w: w.rng.choice(WORDS))

    def shutdown(self, how):
        """The OSError has the errno and the winerror that the state has"""
        w, r = self.w, self.w.rng
        bad, w.bad = w.bad, .5
        try:
            return w.call("shutdown", (self, how), {}, thing, [OSError, ConnectionError, FileNotFoundError, OSError])
        except OSError as e:
            e.errno = r.choice([107, 107, 107, 22, None, 104]) if r.random() < .9 else thing(w)
            changes = [["error.errno", val(e.errno)]]
            if r.random() < .5:
                e.winerror = r.choice([10022, 10022, 0, 10038]) if r.random() < .9 else thing(w)
                changes.append(["error.winerror", val(e.winerror)])
            w.script[-1][2].extend(changes + w.more)
            w.more = []
            raise
        finally:
            w.bad = bad

    def compare(self, sign, o):
        """A state of the table stands on the left of the state of self, and the type of the last response on the left of the new type."""
        return self.w.call(sign, (o, self), {}, X.truth) if sign == "==" and (self.w.op in ("command", "uid") or self is self.w.right) else super().compare(sign, o)


class Process:
    """Its method is a bound method, for the literal"""

    def __init__(self, w):
        self.w = w

    def process(self, x):
        return self.w.call("call", (self.process, x), {}, literal)


class Wrapper(Tool):
    """A wrap_socket, whose answer is a socket"""
    __call__ = method("call", lambda w: tool(w))


def wrapper(w):
    return Wrapper(w) if w.rng.random() < .9 else known(w)


def tool(w):
    return Tool(w) if w.rng.random() < .9 else known(w)


def value(w):
    """No tuple, as the hash of one is a limit"""
    while type(x := tool(w) if w.rng.random() < .5 else known(w)) is tuple:
        pass
    return x


def bits(w):
    r = w.rng
    return r.choice([b"", b"a", b"OK done", b"* 1 FETCH (", b"(", b"it's", b'"', b"a'\"", b"\x00\t\\\x7f\n\r", b"\xc3\xa9", b"\xff\xe2\x82", b"IMAP4REV1 idle", b" a\x1cb  C\t"])


def dataish(w):
    """The data of a response"""
    r = w.rng
    k = r.random()
    return bits(w) if k < .6 else (bits(w), bits(w)) if k < .75 else bytearray(bits(w)) if k < .8 else None if k < .85 else [bits(w), None, ("a", [1, "'"])] if k < .88 else tool(w)


def piece(w, k):
    r = w.rng
    if r.random() < .06:
        return value(w)
    if k == "size":
        return r.choice([b"0", b"5", b"0012", b"1000000", b"12345678901234567890", b"1" * 4300, b"0" * 4301])
    return {"tag": lambda: r.choice([b"AA1", b"AA2"]), "type": lambda: r.choice([b"OK", b"NO", b"BAD", b"BYE", b"FETCH", b"PREAUTH", b"\xe9"]), "data": lambda: dataish(w), "data2": lambda: r.choice([None, b"", b"3", b"(FLAGS"])}[k]()


def literal(w):
    r = w.rng
    return r.choice([b"", b"abc", b"x" * 12, bytearray(b"ab"), "text"]) if r.random() < .85 else tool(w)


def pair_key(w):
    """Keys that are equal though a member has another type, and some that are not"""
    r = w.rng
    return (r.choice([1, True, 2, "OK"]), r.choice([(0,), (False,), 2, "BYE"]))


def kept(w):
    """The dict untagged_responses"""
    r = w.rng
    d = {k: ([dataish(w) for _ in range(r.choice([0, 1, 1, 1, 2]))] if r.random() < .95 else r.choice([None, "ab", 5, (b"a",), tool(w)])) for k in r.sample(KEYS, r.randrange(5))}
    if r.random() < .1 and not w.hashes:  # the hash of an object would be told while a call changes the dict
        d[r.choice([None, 1, b"a", Tool(w), Word(w, "OK"), Word(w, "BYE")])] = [bits(w)]
    if r.random() < .08:
        d[pair_key(w)] = [bits(w)]
    return d


def result(w):
    r = w.rng
    return (r.choice(["OK", "NO", "BAD", "BYE"]), [dataish(w)]) if r.random() < .9 else r.choice([0, "", (), tool(w), False])


def waiting(w):
    r = w.rng
    return {t: None if r.random() < .5 else result(w) for t in r.sample([b"AA1", b"AA2", b"AA0"], r.randrange(4))}


def queue(w):
    """The type of a response is no container, as == between two containers is a limit"""
    r = w.rng
    return [(r.choice(["FETCH", "a", None, 5, Tool(w)]) if r.random() < .3 else "FETCH", [r.choice([bits(w), (bits(w), b"x"), (bits(w), b"x"), None, bytearray(b"a"), tool(w)]) for _ in range(r.choice([0, 1, 1, 2, 2, 2, 2]))]) for _ in range(r.choice([0, 1, 1, 2]))]


def pattern(w):
    return Tool(w)


STATE = {"debug": lambda w: w.rng.choice([0, 0, 0, 1, 3, 4, 4, 5, 5, 5, 6, True]) if w.rng.random() < .97 else value(w), "_idle_capture": X.truth, "untagged_responses": kept, "tagged_commands": waiting, "_encoding": lambda w: w.rng.choice(["ascii", "ascii", "utf-8"]),
         "tagpre": lambda w: b"AA" if w.rng.random() < .9 else value(w), "tagnum": lambda w: w.rng.choice([0, 1, 2, 9, 10 ** 20, 10 ** 4299, 10 ** 4300]) if w.rng.random() < .93 else value(w), "mo": lambda w: None if w.rng.random() < .3 else Mo(w), "_idle_responses": queue,
         "state": lambda w: w.rng.choice(["AUTH", "SELECTED", "NONAUTH", "SELECTED"]) if w.rng.random() < .95 else value(w), "literal": lambda w: None if w.rng.random() < .4 else Process(w).process if w.rng.random() < .45 else literal(w), "is_readonly": X.truth, "utf8_enabled": X.truth,
         "continuation_response": dataish, "tagre": pattern, "Literal": pattern, "Untagged_status": pattern, "sock": lambda w: None if w.rng.random() < .3 else tool(w)}
STATE |= {"capabilities": lambda w: tuple(w.rng.sample(["ENABLE", "STARTTLS", "IMAP4REV1"], w.rng.randrange(1, 4))) if w.rng.random() < .9 else w.rng.choice([(), ["ENABLE", "STARTTLS"], "ENABLE STARTTLS", "", None, {"ENABLE": 1}, {}, b"ENABLE", tool(w), tool(w)]), "user": lambda w: w.rng.choice(["me", "é", b"me", None]) if w.rng.random() < .8 else value(w),
          "password": lambda w: w.rng.choice(["pw", "é", "\ud800", b"pw", bytearray(b"pw"), None]) if w.rng.random() < .85 else value(w), "host": thing, "_tls_established": lambda w: False if w.rng.random() < .85 else X.truth(w)}
KEPT = [*STATE, "_imaplib_file"]


class Socketed(M.World):
    """What the methods of self give, and what they do to its attributes"""

    def gives(self, o, n, a, k):
        w, r = self, self.rng
        exc = {"_get_line": [TimeoutError, E._responsetimeout, E.abort], "send": [OSError, TimeoutError, P.EXC[-3], E.abort], "_get_response": [E.abort, E.readonly, E.error], "_get_tagged_response": [E.abort, E.readonly, E.error, OSError]}.get(n)
        change = None
        if w.op.startswith("idler") and n in ("_command", "_get_response", "_append_untagged", "_command_complete"):
            exc = {"_get_response": [E._responsetimeout, E._responsetimeout, E.abort], "_command_complete": [OSError, E.abort], "_command": [OSError, E.abort, KeyboardInterrupt]}.get(n)
            if n == "_get_response" and w.op == "idlerPop" and r.random() < .9:
                change = "_idle_responses", waiting(w) if r.random() < .3 else [response(w)]
            if n == "_get_response" and w.op == "idlerEnter" and r.random() < .4:
                change = TC, {b"AA1": result(w)}
            if n == "_command" and w.op == "idlerEnter" and r.random() < .8:
                change = TC, {b"AA1": None}
            give = {"_command": lambda w: b"AA1" if r.random() < .95 else value(w), "_get_response": lambda w: r.choice([None, None, b"* OK", b"AA1 OK"]) if r.random() < .9 else tool(w), "_append_untagged": lambda w: None,
                    "_command_complete": lambda w: (r.choice(["OK", "NO", tool(w)]), [dataish(w)] if r.random() < .85 else r.choice([[], [1, 2], None, tool(w)])) if r.random() < .9 else r.choice([(), ("a",), None, tool(w)])}[n]
        elif n == "_match" and w.op != "match":
            yes = {"response": .6}.get(w.op, .5) if not w.short else .25
            hit = r.random() < yes
            change = "mo", Mo(w) if hit else None
            give = (lambda w: hit) if r.random() < .93 else X.truth
        elif n in ("_create_socket", "_connect", "open", "logout") or n == "shutdown" and w.op == "init":
            exc = {"_connect": [E.error, E.abort, OSError, KeyboardInterrupt, ValueError], "shutdown": [OSError, ConnectionError, ValueError]}.get(n, [OSError])
            give = tool
        elif w.op == "connect" and n in ("_get_response", "_refresh_capabilities"):
            change = ("untagged_responses", {k: [dataish(w)] for k in r.sample(["PREAUTH", "OK", "OK", "CAPABILITY", "BYE"], r.randrange(4))}) if n == "_get_response" else ("capabilities", STATE["versions"](w))
            give = lambda w: r.choice([None, None, b"", b"* OK", b"x y\xff"]) if r.random() < .9 else tool(w)
        elif n == "_get_line":
            give = lambda w: b"" if r.random() < .25 else bits(w) if r.random() < .93 else tool(w)
        elif n == "readline":
            give = lambda w: r.choice([b"", b"\r\n", b"ab\r\n", b"a\n", b"a\r", b"\n\r\n", b"it's \xff\r\n", b"it's", b"\r\n "]) if r.random() < .85 else r.choice([bytearray(b"a\r\n"), "a\r\n", tool(w), tool(w), known(w)])
        elif n == "_get_response":
            if r.random() < .5:
                d = dict(o.tagged_commands) if "tagged_commands" in vars(o) else {}
                d[r.choice([b"AA1", b"AA2"])] = result(w)
                change = "tagged_commands", d
            give = lambda w: r.choice([None, None, b"* OK", b"AA1 OK"]) if r.random() < .9 else tool(w)
        elif n == "_new_tag":
            give = lambda w: b"AA1" if r.random() < .95 else value(w)
        elif n in ("_get_tagged_response", "capability", "_simple_command", "_untagged_response", "noop") and w.op != "simple":
            give = lambda w: (r.choice(["OK", "OK", "OK", "NO", "BAD", "BAD"]) if r.random() < .93 else tool(w), [None] if r.random() < .2 else [dataish(w) for _ in range(r.randrange(3))] if r.random() < .85 else tool(w)) if r.random() < .93 else r.choice([(), ("a",), ("a", "b", "c"), None, 5, ["OK", [b"a"]]])
        else:
            give = tool if n in ("_command", "_command_complete") else dataish
        if n == "_simple_command" and w.op == "select" and r.random() < .6 and "untagged_responses" in vars(o):
            change = "untagged_responses", {k: [dataish(w)] for k in r.sample(["READ-ONLY", "EXISTS", "FLAGS"], r.randrange(4))}
        w.short = w.short or r.random() < .3
        bad, w.bad = w.bad, .35 if w.op == "idlerPop" else .2 if exc and n != "_get_response" else w.bad
        try:
            return w.call("self." + n, a, k, give, exc)
        finally:
            w.bad = bad
            if change:
                setattr(o, *change)
                w.script[-1][2].extend([["self." + change[0], val(change[1])], *w.more])
                w.more = []


def part_of(f):
    """A slice of a line, or the last member of what is no list"""
    return lambda w: bits(w) if w.rng.random() < .7 else flat(w)


def to_text(w):
    """str(x, encoding): bytes of ascii and errors as they are; else it is a call"""
    def f(x, *e):
        if not e:
            return str(x)
        e, = e
        if type(e) is str and not issubclass(type(x), P.Obj):
            if type(x) in (bytes, bytearray) and (e == "ascii" or e == "utf-8" and x.isascii()) or type(x) not in (bytes, bytearray):
                return str(x, e)
        return w.call("str", (x, e), {}, lambda w: w.rng.choice([*WORDS, "OK", "BYE", "a \u2003\xdf b", "\u0149 \ufb01"]), [UnicodeDecodeError])
    return f


def to_int(w):
    def f(x):
        if isinstance(x, int) or type(x) in (bytes, bytearray) and x.isdigit():
            return int(x)
        return w.call("int", (x,), {}, lambda w: w.rng.choice([0, 7, 10 ** 4300]))
    return f


def machine(f, args, fields, defaults=(), cls=V.IMAP4):
    def another(w):
        """Another dict as Commands"""
        new = dict(w.table)  # a copy asks no key for its hash; a key that is an object, which xatom has put there, stays
        for n in w.table:
            if w.rng.random() >= .7 and isinstance(n, str) and not isinstance(n, P.Obj):
                del new[n]
        new[w.rng.choice(["COPY", "FETCH", "NOOP", "XX"])] = ("SELECTED",)
        w.swap("Commands", w.table, new)
        w.table = new
        return "Commands", new

    def op(w):
        r = w.rng
        w.__class__, w.short, w.part, w.member, w.octets, w.words = Socketed, False, part_of(f), dataish, bits, False
        o = Machine.__new__(Machine)
        vars(o)["w"] = w
        for n in ["debug", "_encoding", *fields]:
            if r.random() < .985:
                vars(o)[n] = STATE[n](w)
        if f == "uid" and r.random() < .7:
            o.state = "SELECTED"
        attrs = [["self." + n, val(v)] for n, v in vars(o).items() if n != "w"]
        names = [(V, "bytes", made_bytes(w)), (V, "isinstance", isinstance_(w)), (V, "str", to_text(w))] if f in ("_command", "_new_tag") else [(V, "str", to_text(w))]
        if f == "_append_untagged":
            names = [(V, "isinstance", isinstance_(w))]
        if f == "_command":
            names = names[:2]
            table = dict(r.sample(list(V.Commands.items()), 4)) | {"NOOP": V.Commands["NOOP"], "FETCH": ("SELECTED",)} | ({"XTRA": ("AUTH",), b"X": ("SELECTED", "AUTH")} if r.random() < .3 else {})
            w.table = table
            names.append((V, "Commands", table))
            attrs.append(["Commands", val(table)])
        if f == "_get_response":
            names += [(V, "int", to_int(w)), (V, "_paren_depth", w.fn("_paren_depth", lambda w: r.choice([0, 1, 1, 2, -1]) if r.random() < .95 else value(w)))]
        if f in TABLED:
            table = dict(r.sample(list(V.Commands.items()), 4)) | {n: V.Commands[n] for n in ("COPY", "FETCH", "STORE", "SORT", "THREAD", "SEARCH")}
            names.append((V, "Commands", table))
            attrs.append(["Commands", val(table)])
            w.table = table
        if f == "starttls":
            have = r.random() < .95
            names += [(V, "HAVE_SSL", have), (V, "ssl", types.SimpleNamespace(_create_stdlib_context=w.fn("ssl._create_stdlib_context", tool)))]
            attrs.append(["HAVE_SSL", have])
        if f == "_CRAM_MD5_AUTH":
            names = [(V, "isinstance", isinstance_(w)), (sys.modules["hmac"], "HMAC", w.fn("hmac.HMAC", tool, [ValueError, ValueError, TypeError]))]
        names += {"append": [(V, "Time2Internaldate", w.fn("Time2Internaldate", thing))], "authenticate": [(V, "_Authenticator", w.fn("_Authenticator", tool))], "idle": [(V, "Idler", w.fn("Idler", tool))]}.get(f, [])
        if cls is not E:
            names = [(V, "IMAP4", types.SimpleNamespace(**{n: w.fn("IMAP4." + n, tool) for n in ("__init__", "_create_socket", "open")})), (V, "ssl", types.SimpleNamespace(_create_stdlib_context=w.fn("ssl._create_stdlib_context", tool))),
                     (V, "subprocess", types.SimpleNamespace(PIPE=V.subprocess.PIPE, Popen=w.fn("subprocess.Popen", tool)))]
        if f in OUTSIDE:
            more, told_, sets = OUTSIDE[f](w)
            names += more
            attrs += told_
        a = args(w)
        w.right = a[0] if f == "_append_untagged" else None
        left = [None if r.random() < .4 else [g(w)] for _, g in defaults]
        kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
        if r.random() < (.5 if {*DICTS} & {*fields} or w.table is not None else .3):
            free = [n for n in ["debug", "_encoding", *fields] if n != "_idle_responses"]
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[n](w)))(r.choice([*free, *(n for n in free if n in DICTS)] * 2))])]
            if w.table is not None:
                w.sets.append((V, "", [another]))
        if f in OUTSIDE:
            w.sets = [*w.sets, *sets]

        def run():
            with Patch(*names):
                x = (REAL.get(f) or getattr(cls, f))(o, *a, **kw)
            if f == "__init__" and cls is E:
                again = Machine.__new__(Machine)
                vars(again)["w"] = Quiet()
                E.__init__(again)
                assert all(vars(o)[n] is not vars(again)[n] for n in ("tagged_commands", "untagged_responses", "_idle_responses", "_readbuf"))  # not shared
            return x
        return a, run, attrs, left, (o, KEPT)
    return op


TABLED = ("uid", "xatom")


def named(w):
    r = w.rng
    return r.choice(["NOOP", "NOOP", "FETCH", "FETCH", "LOGIN", "XTRA", "nope", "é"]) if r.random() < .85 else r.choice([b"X", value(w), Word(w, "NOOP") if w.op == "command" else Tool(w)])


def argument(w):
    r = w.rng
    w.octets = lambda w: r.choice([b"a", b"\r", b"", b"a b"])
    return r.choice([None, "INBOX", "é", "\ud800", "a\nb", b"1:*", b"\x00", b"", b"a\r", bytearray(b"(x)"), "a b", b"\xff"]) if r.random() < .93 else r.choice([5, (b"a",), tool(w), Word(w, "a")])


def typ(w):
    r = w.rng
    return r.choice(["FETCH", "OK", "NO", "BYE", "a"]) if r.random() < .75 else value(w)


UR, TC = "untagged_responses", "tagged_commands"
MACHINE = {"match": machine("_match", lambda w: [tool(w), bits(w)], ["mo"]), "newTag": machine("_new_tag", lambda w: [], ["tagpre", "tagnum", TC]), "getLine": machine("_get_line", lambda w: [], []),
           "append": machine("_append_untagged", lambda w: [typ(w), dataish(w)], [UR, "_idle_capture", "_idle_responses"]), "checkBye": machine("_check_bye", lambda w: [], [UR]),
           "command": machine("_command", lambda w: [named(w), *(argument(w) for _ in range(w.rng.choice([0, 0, 1, 1, 2, 3])))], [UR, TC, "state", "literal", "is_readonly", "utf8_enabled", "continuation_response"]),
           "complete": machine("_command_complete", lambda w: ["LOGOUT" if w.rng.random() < .4 else named(w), tool(w)], []), "simple": machine("_simple_command", lambda w: [named(w), *(argument(w) for _ in range(w.rng.randrange(3)))], []),
           "getCaps": machine("_get_capabilities", lambda w: [], []), "refresh": machine("_refresh_capabilities", lambda w: [], [UR], [("consume", X.truth)]),
           "response": machine("_get_response", lambda w: [], [TC, "mo", "tagre", "Literal", "Untagged_status", "sock"], [("start_timeout", lambda w: w.rng.choice([None, 5, 0, -1, False, True, 1]) if w.rng.random() < .9 else value(w))]),
           "tagged": machine("_get_tagged_response", lambda w: [w.rng.choice([b"AA1", b"AA2"]) if w.rng.random() < .8 else value(w)], [UR, TC], [("expect_bye", X.truth)]), "untagged": machine("_untagged_response", lambda w: [typ(w), dataish(w), w.rng.choice(KEYS) if w.rng.random() < .65 else Word(w, w.rng.choice(KEYS)) if w.rng.random() < .3 else pair_key(w) if w.rng.random() < .5 else value(w)], [UR])}


def words_of(n):
    """n things for a command"""
    return lambda w: [thing(w) if w.rng.random() < .6 else tool(w) for _ in range(n)]


def and_more(n):
    return lambda w: words_of(n)(w) + words_of(w.rng.randrange(3))(w)


def perhaps(n):
    """The first of the n things is None now and then."""
    return lambda w: [None if w.rng.random() < .3 else thing(w)] + and_more(n - 1)(w)


def cased(w):
    """The name of a command as a caller writes it"""
    r = w.rng
    return r.choice(["copy", "Fetch", "STORE", "sort", "thread", "SEARCH", "search", "expunge", "nope", "\ufb01", ""]) if r.random() < .93 else r.choice([b"copy", None, 5, tool(w)])


def uid_args(w):
    r = w.rng
    c = cased(w)
    n = {"copy": 2, "Fetch": 2, "STORE": 3, "sort": 3, "thread": 3}.get(c, 1) if type(c) is str else 1
    n = n if r.random() < .8 else r.randrange(5)
    return [c, *([thing(w), None if r.random() < .5 else thing(w), *words_of(3)(w)][:n])]


def message(w):
    r = w.rng
    w.octets = lambda w: b"".join(r.choice([b"a", b"\r", b"\n", b"\r\n", b"", b"\xff"]) for _ in range(r.randrange(8)))
    return w.octets(w) if r.random() < .8 else bytearray(w.octets(w)) if r.random() < .4 else r.choice(["a\r", None, tool(w), Word(w, "a")])


def upper_name(w):
    r = w.rng
    return r.choice(["flags", "RECENT", "\ufb01\xdf", "", b"flags", bytearray(b"a")]) if r.random() < .85 else tool(w)


CALLS = {n: (n, k, []) for k, l in {0: "check capability expunge namespace recent logout close unselect", 1: "create delete proxyauth subscribe unsubscribe getacl getquota myrights getquotaroot", 2: "copy deleteacl rename fetch setquota status login", 3: "setacl getannotation store", 4: "partial"}.items() for n in l.split()}
for _n, (_f, _k, _s) in CALLS.items():
    MACHINE[_n] = machine(_f, words_of(_k), _s)
MACHINE |= {"noop": machine("noop", lambda w: [], [UR]), "enable": machine("enable", lambda w: [w.rng.choice(["UTF8=ACCEPT", "utf8=accept", "x utf8=accept y", "CONDSTORE", b"UTF8=ACCEPT", None, {}]) if w.rng.random() < .85 else tool(w)], ["capabilities"]),
            "cram": machine("_CRAM_MD5_AUTH", words_of(1), ["user", "password"]), "loginCram": machine("login_cram_md5", words_of(2), []), "authenticate": machine("authenticate", lambda w: [upper_name(w), thing(w)], []), "responseC": machine("response", lambda w: [upper_name(w)], []),
            "appendC": machine("append", lambda w: [*words_of(3)(w), message(w)], []), "setannotation": machine("setannotation", and_more(1), []), "search": machine("search", perhaps(1), ["utf8_enabled"]), "sort": machine("sort", lambda w: [thing(w), *perhaps(1)(w)], []),
            "thread": machine("thread", lambda w: [thing(w), *perhaps(1)(w)], []), "uid": machine("uid", uid_args, ["state"]), "xatom": machine("xatom", lambda w: [cased(w), *words_of(w.rng.randrange(3))(w)], ["state"]),
            "list": machine("list", lambda w: [], [], [("directory", thing), ("pattern", thing)]), "lsub": machine("lsub", lambda w: [], [], [("directory", thing), ("pattern", thing)]), "idle": machine("idle", lambda w: [], [], [("duration", thing)]),
            "select": machine("select", lambda w: [], [UR, "is_readonly", "state"], [("mailbox", thing), ("readonly", X.truth)]), "starttls": machine("starttls", lambda w: [], ["_tls_established", "capabilities", "sock", "host"], [("ssl_context", lambda w: None if w.rng.random() < .3 else tool(w))])}


STATE |= {"command": thing} | {n: tool for n in ("ssl_context", "readfile", "writefile", "process")}
OTHERS = ["command", "ssl_context", "readfile", "writefile", "process", "port"]
KEPT += OTHERS
ADDRESS = [("host", thing), ("port", thing)]
def index(w):
    return w.rng.randrange(6) if w.rng.random() < .75 else w.rng.choice([True, Tool(w), Tool(w), None, "a"])


def lines(w):
    r = w.rng
    return {i: (r.choice(["< %r", "x"]), r.choice([5, Tool(w)])) if r.random() < .85 else r.choice([None, 5, "ab", [], [1, 2, 3], {"a": 1}, Tool(w)]) for i in r.sample(range(7), r.randrange(6))}


STATE |= {"_readbuf": lambda w: [chunk(w) for _ in range(w.rng.choice([0, 0, 1, 1, 2, 3]))], "_cmd_log": lines, "_cmd_log_idx": index, "_cmd_log_len": lambda w: w.rng.randrange(7) if w.rng.random() < .95 else w.rng.choice([True, Tool(w), None]), "_imaplib_file": lambda w: None if w.rng.random() < .2 else tool(w),
          "port": thing, "versions": lambda w: tuple(w.rng.sample(["IMAP4REV1", "IMAP4", "STARTTLS", "imap4"], w.rng.randrange(4))) if w.rng.random() < .9 else w.rng.choice([(), ["IMAP4"], "xIMAP4", "", None, {"IMAP4": 1}, b"IMAP4", tool(w)])}
KEPT += ["_readbuf", "_cmd_log", "_cmd_log_idx", "_cmd_log_len", "welcome", "PROTOCOL_VERSION"]
FIRST = [("host", thing), ("port", thing), ("timeout", thing)]
MACHINE |= {"init": machine("__init__", lambda w: [], [], FIRST), "modeAscii": machine("_mode_ascii", lambda w: [], ["utf8_enabled"]), "modeUtf8": machine("_mode_utf8", lambda w: [], ["utf8_enabled"]), "connect": machine("_connect", lambda w: [], [UR, "capabilities", "mo", "state"]),
            "imapGetattr": machine("__getattr__", lambda w: [w.rng.choice(["FETCH", "NOOP", "fetch", "FETC\u03a3", "\u03a3A", "\xc9A", "a", b"X", None, (), ("a",), ("a", "b"), [], {}, 5, "it's", 10 ** 4300, b"x'"]) if w.rng.random() < .9 else Tool(w)], []), "imapEnter": machine("__enter__", lambda w: [], []),
            "imapExit": machine("__exit__", lambda w: [thing(w) for _ in range(w.rng.randrange(4))], ["state"]), "createSocket": machine("_create_socket", words_of(1), ["host", "port"]), "open": machine("open", lambda w: [], [], FIRST),
            "fileGet": machine("file get", lambda w: [], ["_imaplib_file"]), "fileSet": machine("file set", words_of(1), ["_imaplib_file"]), "closeFile": machine("_close_imaplib_file", lambda w: [], ["_imaplib_file"]),
            "read": machine("read", lambda w: [w.rng.choice([0, 1, 2, 3, 4, 5, 7, 10, -1, True, 10 ** 20]) if w.rng.random() < .9 else thing(w)], ["_readbuf", "sock"]), "readline": machine("readline", lambda w: [], ["_readbuf", "sock"]), "send": machine("send", words_of(1), ["sock"]),
            "shutdown": machine("shutdown", lambda w: [], ["sock", "_imaplib_file"]), "socket": machine("socket", lambda w: [], ["sock"]), "mesg": machine("_mesg", words_of(1), [], [("secs", lambda w: w.rng.choice([None, 5, 0, -3, 10 ** 30, True]) if w.rng.random() < .5 else Tool(w))]),
            "dump": machine("_dump_ur", lambda w: [kept(w) if w.rng.random() < .8 else tool(w)], []), "log": machine("_log", words_of(1), ["_cmd_log", "_cmd_log_idx", "_cmd_log_len"]), "printLog": machine("print_log", lambda w: [], ["_cmd_log", "_cmd_log_idx", "_cmd_log_len"]),
            "run": machine("run", lambda w: [w.rng.choice(["select", "it's", "\xe9"]) if w.rng.random() < .8 else tool(w), w.rng.choice([(), ("a",), (None, "b"), ("1", "(FLAGS)")]) if w.rng.random() < .85 else thing(w)], [])}
MACHINE |= {"sslInit": machine("__init__", lambda w: [], [], [*ADDRESS, ("ssl_context", lambda w: None if w.rng.random() < .3 else tool(w)), ("timeout", thing)], SSL), "sslSocket": machine("_create_socket", words_of(1), ["ssl_context", "host"], (), SSL),
            "sslOpen": machine("open", lambda w: [], [], [*ADDRESS, ("timeout", thing)], SSL), "streamInit": machine("__init__", words_of(1), [], (), STREAM), "streamOpen": machine("open", lambda w: [], ["command"], [*ADDRESS, ("timeout", thing)], STREAM),
            "streamRead": machine("read", words_of(1), ["readfile"], (), STREAM), "streamReadline": machine("readline", lambda w: [], ["readfile"], (), STREAM), "streamSend": machine("send", words_of(1), ["writefile"], (), STREAM),
            "streamShutdown": machine("shutdown", lambda w: [], ["readfile", "writefile", "process"], (), STREAM)}


class Quiet:
    gives, fresh = lambda self, *a: None, set()


class Client(It):
    """The M of the program at the end of the file"""
    _mesg = lambda self, *a: self.w.call("M._mesg", a, {}, thing)


class Thrown(Tool, ValueError):
    """An object that can be raised"""
    __str__ = ValueError.__str__

    def __init__(self, w):
        super().__init__(w)
        self.args = (w.rng.choice(["", "m", "\xe9"]),)
        w.more.append(["raised by %d" % self.n, [[k.__name__ for k in type(self).__mro__], self.args[0]]])


def chunk(w):
    """What the socket gives"""
    r = w.rng
    if w.op == "readline" and r.random() < .004:
        return b"a" * r.choice([999999, 1000000, 1000001]) + r.choice([b"", b"\n", b"\nb"])
    return b"".join(r.choice([b"a", b"bcd", b"\n", b"\r\n", b"ef"]) for _ in range(r.choice([0, 1, 1, 2, 3, 5]))) if r.random() < .93 else r.choice([bytearray(b"ab\nc"), "ab", "", None, 5, ("a", b"b"), [b"a", 1], tool(w), tool(w), tool(w)])


def pairs(w):
    r = w.rng
    return [r.choice([("a", [b"x"]), (tool(w), dataish(w)), ("b", None)]) if r.random() < .85 else r.choice([(), ("a",), "ab", 5, tool(w)]) for _ in range(r.randrange(4))] if r.random() < .8 else thing(w)


class Out(Tool):
    """The file for what is told: write is looked up before the text is made"""
    write = property(lambda self: self.w.call(".write", (self,), {}, wrapper, [AttributeError]))


def out(w):
    return Out(w) if w.rng.random() < .93 else w.rng.choice([None, 5, "a"])


def clocks(w):
    s = types.SimpleNamespace(stderr=out(w))
    return [(V, "sys", s), (V, "time", types.SimpleNamespace(time=w.fn("time.time", lambda w: Tool(w) if w.rng.random() < .8 else w.rng.choice([5, 0, True])), localtime=w.fn("time.localtime", thing), strftime=w.fn("time.strftime", lambda w: w.rng.choice(["00:00", "", "59:01"]) if w.rng.random() < .8 else thing(w))))], [["sys.stderr", val(s.stderr)]], [(s, "sys.", [lambda w: ("stderr", out(w))])]


def network(w):
    return [(V, "sys", types.SimpleNamespace(audit=w.fn("sys.audit", thing))), (V, "socket", types.SimpleNamespace(create_connection=w.fn("socket.create_connection", tool), SHUT_RDWR=V.socket.SHUT_RDWR))], [], []


def deprecated(w):
    return [(warnings, "_deprecated", w.fn("warnings._deprecated", thing))], [], []


def debugging(w):
    if w.rng.random() < .5:
        return [], [], []
    x = w.rng.choice([1, 5, 0, thing(w)])
    return [(V, "Debug", x)], [["Debug", val(x)]], []


def chance(w):
    whole = lambda x: int(x) if isinstance(x, int) else w.call("int", (x,), {}, lambda w: w.rng.choice([0, 1, 16, w.rng.getrandbits(40)]))
    return [(V, "random", types.SimpleNamespace(randint=w.fn("random.randint", lambda w: w.rng.randint(4096, 65535) if w.rng.random() < .9 else w.rng.choice([0, True, 10 ** 30, None, It(w), It(w), It(w)])))), (V, "int", whole)], [], []


def commands(w):
    table = {n: V.Commands[n] for n in ("FETCH", "NOOP")} | {b"X": ("AUTH",), None: (), "\xc9A": (), "a": ()}
    return [(V, "Commands", table), (V, "getattr", w.fn("getattr", thing))], [["Commands", val(table)]], []


def client(w):
    return [(V, "M", Client(w)), (V, "getattr", w.fn("getattr", tool))], [], []


OUTSIDE = {"_mesg": clocks, "_log": clocks, "print_log": clocks, "_create_socket": network, "send": network, "file get": deprecated, "file set": deprecated, "__init__": debugging, "_connect": chance, "__getattr__": commands, "run": client}
REAL = {"file get": E.file.fget, "file set": E.file.fset, "run": lambda o, *a: V.run(*a)}


class Idling(V.Idler):
    """_pop and __next__ as calls, where the other methods use them"""
    _pop = lambda self, *a: self.w.call("idler._pop", a, {}, response)
    __next__ = lambda self: self.w.call("next", (self,), {}, response, [StopIteration, StopIteration, E.error, OSError])


Idling.__name__ = "Idler"
IDLER = ["_duration", "_deadline", "_imap", "_tag", "_saved_state"]


def response(w):
    """What is in _idle_responses"""
    r = w.rng
    return (r.choice(["FETCH", "OK", "", None, "EXISTS"]) if r.random() < .93 else tool(w), [dataish(w) for _ in range(r.randrange(4))] if r.random() < .9 else tool(w)) if r.random() < .93 else r.choice([(), ("a",), ("a", "b", "c"), ("a", 5), ("a", "bc"), None, 5, "ab", "", b"ab", b"", bytearray(b"a"), bytearray(b""), {0: "x"}, {"a": 1}, tool(w), tool(w), tool(w)])


def waiting(w):
    return [response(w) for _ in range(w.rng.choice([0, 0, 1, 1, 2, 3]))]


def seconds(w):
    """A timeout or a duration; float() of it is a call"""
    return w.rng.choice([None, None, 5, 1, 0, -1, True, False]) if w.rng.random() < .6 else tool(w) if w.rng.random() < .85 else known(w)


def idling(f, args, defaults=()):
    def op(w):
        r = w.rng
        w.__class__, w.short, w.part, w.member, w.octets, w.words = Socketed, False, part_of(f), dataish, bits, False
        w.right = None
        o, i = Machine.__new__(Machine), Idling.__new__(Idling)
        vars(o)["w"] = vars(i)["w"] = w
        state = STATE | {"_idle_responses": waiting, "_idle_capture": lambda w: r.random() < .5, "state": lambda w: r.choice(["IDLING", "IDLING", "IDLING", "AUTH"]) if r.random() < .95 else tool(w)}
        if f == "__enter__":
            state |= {"_idle_responses": lambda w: [] if r.random() < .93 else waiting(w), "_idle_capture": lambda w: False if r.random() < .93 else X.truth(w),
                      TC: lambda w: {b"AA1": None if r.random() < .5 else result(w)} | ({b"AA2": None} if r.random() < .3 else {}) if r.random() < .95 else {}}
        if f == "__init__":
            state |= {"capabilities": lambda w: tuple(r.sample(["IDLE", "STARTTLS", "IMAP4REV1"], r.randrange(1, 4))) if r.random() < .9 else r.choice([(), ["IDLE"], "xIDLE", b"IDLE", {"IDLE": 1}, None, tool(w)])}
        fields = {"__init__": ["capabilities", "sock"], "__enter__": ["debug", "_idle_responses", "_idle_capture", "state", TC, "continuation_response"], "__exit__": ["debug", "_idle_responses", "_idle_capture", "state"],
                  "_pop": ["debug", "_idle_responses", "state"], "__next__": ["debug"], "burst": ["sock"]}.get(f, [])
        for n in fields:
            if r.random() < .985:
                vars(o)[n] = state[n](w)
        if f != "__init__":
            own = {"_duration": seconds, "_deadline": lambda w: tool(w) if r.random() < .8 else seconds(w), "_imap": lambda w: o, "_tag": lambda w: b"AA1" if r.random() < .95 else r.choice([None, b"no", tool(w)]), "_saved_state": lambda w: r.choice(["AUTH", "SELECTED", None])}
            for n, g in own.items():
                if r.random() < .985:
                    vars(i)[n] = g(w)
        attrs = [["self." + n, val(v)] for n, v in vars(o).items() if n != "w"] + [["idler." + n, val(v)] for n, v in vars(i).items() if n != "w"]
        a, kind = args(w), Idling
        if r.random() < .15:
            kind = type(r.choice(NAMES), (Idling,), {})
            i.__class__ = kind
            attrs.append(["self.__class__.__name__", kind.__name__])
        left = [None if r.random() < .4 else [g(w)] for _, g in defaults]
        kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
        if r.random() < .3 and fields:
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, state[n](w)))(r.choice(fields))])]
        shown = list(a)
        if f == "burst":
            place, thrown = a
            shown = [place] + ([] if thrown is None else [[str(thrown), *[k.__name__ for k in type(thrown).__mro__]]])

        def run():
            with Patch((V, "float", w.fn("float", tool)), (V, "time", types.SimpleNamespace(monotonic=w.fn("time.monotonic", tool)))):
                if f == "burst":
                    return turn(w, V.Idler.burst(i, **kw), place, thrown)
                return getattr(V.Idler, f)(i, *([o] if f == "__init__" else []), *a, **kw)
        return shown, run, attrs, left, (o, KEPT), (i, IDLER)
    return op


def turn(w, g, place, thrown):
    """One turn of the generator, which is brought to its place by answers that are not in the log; the place behind it is that of its yield"""
    i = g.gi_frame.f_locals["self"]
    kept = dict(vars(i))
    if place != "start":
        vars(i)["_imap"] = types.SimpleNamespace(sock=True)
        w.easy = True
        try:
            next(g)
            if place == "more":
                next(g)
        finally:
            w.easy = False
        vars(i).clear()
        vars(i).update(kept)
    try:
        x = next(g) if thrown is None else g.throw(thrown)
    except StopIteration as e:
        if e is thrown:
            raise
        assert e.value is None
        return None
    body = V.Idler.burst.__code__.co_firstlineno
    return x, "first" if g.gi_frame.f_lineno - body < 17 else "more"


def easily(f):
    return lambda self, *a: (1, 2) if self.w.easy else f(self, *a)


Idling._pop, Idling.__next__ = easily(Idling._pop), easily(Idling.__next__)
M.World.easy = False


def throws(w):
    r = w.rng
    return [r.choice(["start", "first", "more"]), None if r.random() < .6 else r.choice([StopIteration, GeneratorExit, ValueError, KeyboardInterrupt, OSError])(r.choice(["", "m"]))]


MACHINE |= {"idlerInit": idling("__init__", lambda w: [], [("duration", seconds)]), "idlerIter": idling("__iter__", lambda w: []), "idlerEnter": idling("__enter__", lambda w: []), "idlerExit": idling("__exit__", lambda w: [None if w.rng.random() < .5 else ValueError if w.rng.random() < .5 else thing(w), None, None]),
            "idlerPop": idling("_pop", lambda w: [seconds(w)], [("default", thing)]), "idlerNext": idling("__next__", lambda w: []), "burst": idling("burst", throws, [("interval", seconds)])}


def quotable(w):
    w.octets = bytes_of
    return data(w)


OPS = {"parenDepth": op_parenDepth, "atom": helper("_atom", thing), "sequenceSet": helper("_sequence_set", thing), "setQuote": helper("_set_quote", letters), "fetchParts": helper("_fetch_parts", letters), "quote": helper("_quote", quotable), "astring": helper("_astring", quotable), "listMailbox": helper("_list_mailbox", quotable),
       "authInit": auth("__init__", thing), "authProcess": auth("process", thing), "authEncode": auth("encode", sent), "authDecode": auth("decode", thing), "internaldate": op_internaldate, "int2AP": op_int2AP, "parseFlags": op_parseFlags, "reads": op_reads, "time2": op_time2, "getattr": op_getattr, **MACHINE}
WEIGHTS = {"read": 14, "readline": 12, "connect": 14, "shutdown": 7, "mesg": 7, "dump": 7, "log": 5, "printLog": 7, "run": 7, "imapGetattr": 5, "createSocket": 5, "modeAscii": 1, "modeUtf8": 1, "imapEnter": 1, "socket": 1, "idlerEnter": 14, "idlerExit": 12, "idlerPop": 12, "burst": 7, "idlerNext": 6, "idlerIter": 1, "uid": 14, "starttls": 7, "select": 8, "appendC": 7, "cram": 5, "enable": 5, "login": 5, "authenticate": 5, "atom": 1, "sequenceSet": 1, "authInit": 1, "authDecode": 1, "time2": 14, "internaldate": 7, "parenDepth": 6, "astring": 6, "listMailbox": 6, "parseFlags": 5, "reads": 14, "authEncode": 5, "response": 16, "command": 14, "append": 7, "tagged": 5, "complete": 4, "getLine": 4}


def gen_case(rng):
    op = rng.choices(list(OPS), [WEIGHTS.get(n, 3) for n in OPS])[0]
    w = X.NOW[0] = M.World(rng)
    w.table, w.fresh = None, set()
    w.op, w.once, w.words, w.pair, w.octets, w.part, w.member = op, False, False, None, bytes_of, flat, letters
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    args, run, attrs, left, *holder = OPS[op](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left]
    attrs, w.more = attrs + [x for e in w.script for x in e[2]] + w.more, []
    missing = None
    w.log.clear()
    w.script.clear()
    w.bad = bad
    w.hashes = w.unm = op in MACHINE
    sys.set_int_max_str_digits(4300)
    try:
        r = ["ok", val(run())]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        if type(e) is KeyError and e.args and type(e.args[0]) is slice:
            return None  # a slice of a dict, which is a limit of the entry
        own = op in MACHINE and type(e) is KeyError and not hasattr(e, "known")
        missing = [val(e.args[0])] if own else None
        r = ["exc", [k.__name__ for k in type(e).__mro__], "" if own else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    names, now = w.ends_of()
    if op in ("select", "connect", "init"):
        which = {p: i for p, i, _ in w.formers}
        for n in DICTS:
            names.append("the dict self." + n)
            now.append([{"m": "a new dict"}] if n in w.fresh else [{"i": which["self." + n]}] if "self." + n in which else None)
    if op in MACHINE:
        names.append("the missing key")
        now.append(missing)
    if w.table is not None:
        names.append("Commands")
        now.append([val(w.table)])
    for o, fields in holder:
        names += [("idler." if isinstance(o, IDLE) else "self.") + n for n in fields]
        now += [[val(vars(o)[n])] if n in vars(o) else None for n in fields]
    return {"mod": "textlibs", "fn": "im.run", "op": op, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
