"""Differential test of Lib/smtplib.py.

    python3 difftest/textlibs_smtplib.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_unittest.py: each method runs as it is with an object of the test for self, whose attributes and methods the outside gives, and with socket, ssl, email, hmac, io, sys and the
other modules as calls of the outside. No connection is opened and no server is started.
"""

import smtplib as S
import sys
import types

import common
import textlibs_unittest as U
import textlibs_unittest_mock as K
from textlibs_pdbout import LEFT, Left, Patch, given
from textlibs_unittest import Ob, boolish

DEFAULT_TIME = S.socket._GLOBAL_DEFAULT_TIMEOUT
gaierror = S.socket.gaierror


class Token:
    def __init__(self, name):
        self.name = name


STDERR, AF, STREAM = Token("sys.stderr"), Token("socket.AF_UNIX"), Token("socket.SOCK_STREAM")
old_val = U.val


def val(x):
    if x is DEFAULT_TIME:
        return {"m": "socket._GLOBAL_DEFAULT_TIMEOUT"}
    if type(x) is Token:
        return {"m": x.name}
    if type(x) is float:
        return {"m": repr(x)}
    return old_val(x)


U.val = U.P.val = val


def binary(name, back=False):
    return lambda self, other: self.w.call(name, (other, self) if back else (self, other), {}, boolish if name in ("<", ">", "in", "==") else None, [TypeError])


class Each(Ob):
    """An object that has each operator, but no len()"""

    def __init__(self, w, gives={}, ret=None, items=None):
        super().__init__(w, gives, ret)
        object.__setattr__(self, "items_", items)
        w.kinds.setdefault(self.n, (self, None))

    def __getattribute__(self, n):
        return object.__getattribute__(self, n) if n == "items_" else super().__getattribute__(n)

    __gt__, __lt__, __eq__ = binary(">"), binary("<"), binary("==")
    __add__, __radd__, __iadd__ = binary("+"), binary("+", True), binary("+=")
    __hash__ = object.__hash__

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish)

    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, self.items_, [KeyError])

    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v))

    def __delitem__(self, k):
        self.w.call("del []", (self, k))

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: [some_address(w, False) for _ in range(w.rng.randrange(3))]))


class X(Each):
    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4))


class Ctx(X):
    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([None, *[X(w, {"getvalue": meth(lambda w: b"flat")})] * 9]))

    def __exit__(self, *a):
        return self.w.call("__exit__", (self, *a), {}, boolish)


X.__name__ = Each.__name__ = "AnObject"


class World(U.World):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.births = {}
        K.with_kinds(self)

    def obj(self):
        return X(self)

    def some(self):
        r = self.rng
        return r.choice([None, True, False, 0, 1, -7, 10 ** 4300, "", "x", "é\n", *[(Each if self.no_len else X)(self)] * 4])

    def born(self, x):
        """The name of a list or dict that the function made: how many calls there were then"""
        if type(x) in (list, dict) and id(x) not in U.NEW and id(x) not in self.mine:
            t = type(x).__name__
            if t in self.births or t == "dict":
                U.NEW[id(x)] = self.births.get(t, len(self.log)), 0, x
        return x

    def call(self, name, args=(), kw={}, give=None, exc=None):
        for x in args:
            self.born(x)
        return super().call(name, args, kw, give, exc)

    def real(self, name, f, *args):
        """The call of a builtin, with its own answer"""
        try:
            v = f(*args)
        except (ValueError, TypeError) as e:
            self.log.append([name, [val(a) for a in args], []])
            self.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], []])
            e.known = True
            raise
        return self.call(name, args, {}, lambda w: v)


U.World = World
World.no_len = False      # `[*x]` asks an object with a len() for it too, which the entry leaves out
World.plain_options = False       # whether each member is only joined
SMTP = S.SMTP
WORDS = ["", "x", "a@b", "<a@b>", " <a@b>", "é@b", "a b", "\ta\x85", "a\r", "a\nb", "q" * 90, "\ud800", "smtputf8", "SMTPUTF8", "auth", "SIZE", "\u0130", "%s", "٣"]
CODES = [250, 250, 250, 251, 220, 221, 354, 235, 503, 334, 421, 421, -1, 500, 199, 200, 299, 300]


def word(w):
    return w.rng.choice(WORDS)


def texts(w):
    return w.rng.choice([w.some(), *[word(w)] * 9])


def some_address(w, odd=True):
    if odd and w.rng.random() < .08:
        return w.rng.choice([(1,), (True,), ("a",), (K.Texts(w, "a"),), K.Texts(w, "a"), K.Tuples(w, (1,)), K.bad_hash(X, w), K.bad_hash(X, w), K.bad_hash(K.Texts, w, "a"), (1, K.bad_hash(X, w)), K.buffer(w, b"a")])
    return w.rng.choice([word(w), word(w), word(w), word(w), "a", "b", w.some()])


def fail(w):
    return [S.SMTPServerDisconnected, OSError, BrokenPipeError, gaierror, S.SMTPAuthenticationError, UnicodeEncodeError, ValueError, StopIteration]


def meth(ret=None, exc=None):
    """A method: an object whose calls give what ret makes. Now and then it is something else."""
    def give(w):
        if w.rng.random() < .03:
            return w.rng.choice([None, 5, "x"])
        x = X(w, {}, ret)
        x.__dict__["named"] = exc       # for a World that is aimed (textlibs_cpprocess.py)
        return x
    return give


def body(w):
    r = w.rng
    lines = [b"", b"x", b"SIZE 100", b"size", b"AUTH PLAIN  LOGIN ", b"auth=PLAIN x", b"AUTH=LOGIN", b"Auth= a", b"auth", b"-x", b"8BITMIME", b"a-b_c d", b"STARTTLS\t", b"X\xa0 y\x85", b"\xe9a", b" auth=x", b"A  b c", b"auth\xff=q", b"AUTH=", b"0-Z  "]
    return b"\n".join(r.choice(lines) for _ in range(r.randrange(6)))


def answer(*codes, msg=None):
    def give(w):
        r = w.rng
        return r.choice(codes if codes and r.random() < .75 else CODES), (msg or (lambda w: r.choice([b"", b"ok", body(w), w.some()])))(w)
    return give


ok_reply = answer(250)


def level(w):
    return w.rng.choice([0, 0, 0, 0, 1, 1, 2, 3, -1, True, None, "a", X(w), X(w)])


def table(w):
    return X(w, {"get": meth(lambda w: w.rng.choice(["", " PLAIN", "x", w.some()]))}, items=lambda w: w.rng.choice(["", "PLAIN", " LOGIN  PLAIN", "CRAM-MD5 LOGIN", "cram-md5", "PLAINx", "LOGIN\x85CRAM-MD5\x1fPLAIN", "x-LOGIN"]))


def a_socket(w):
    return X(w, {n: meth() for n in ("sendall", "close", "connect", "settimeout")} | {"makefile": meth(a_file)})


def a_file(w):
    return X(w, {"readline": meth(line), "close": meth()})


def line(w):
    r = w.rng
    if r.random() < .06:
        return r.choice([b"", b"250", b"250-", b"250-" + b"a" * 8188, b"250 " + b"a" * 8189, b"250-" + b"a" * 8189, b"\n", b"2", b"25"])
    return r.choice([b"250", b"250", b"220", b" 25", b"2_5", b"-1 ", b"+12", b"xyz", b"\xb2\xb2\xb2", b"2\x0025", b"1__"]) + r.choice([b"-", b"-", b"-", b" ", b"_", b""]) + r.choice([b"ok", b" \t ok\x0b\r\n", b"\r\n", b"a'b\"\\", b"it's\x7f\x1f\xff", b"--", b" "]) + r.choice([b"\r\n", b"\n", b""])


NO = lambda w: w.rng.choice([None, None, None, X(w)])
ATTRS = {
    "debuglevel": level, "esmtp_features": table, "sock": lambda w: w.rng.choice([None, *[a_socket(w)] * 9]), "file": lambda w: w.rng.choice([None, None, a_file(w), a_file(w), a_file(w)]),
    "command_encoding": lambda w: w.rng.choice(["ascii", "utf-8"]), "local_hostname": texts, "ehlo_msg": lambda w: w.rng.choice(["ehlo", "lhlo", w.some()]), "does_esmtp": boolish, "helo_resp": NO, "ehlo_resp": NO,
    "timeout": lambda w: w.rng.choice([DEFAULT_TIME, DEFAULT_TIME, 5, None, 0, X(w)]), "default_port": lambda w: w.rng.choice([25, 465]), "source_address": lambda w: w.rng.choice([None, ("a", 0)]), "_host": word,
    "_auth_challenge_count": lambda w: w.rng.choice([0, 1, 1, 2, 3, 5, 6, True, None, "a", X(w)]), "user": texts, "password": texts, "context": lambda w: X(w, {"wrap_socket": meth(a_socket)}),
    "putcmd": meth(), "getreply": meth(ok_reply), "docmd": meth(ok_reply), "_print_debug": meth(), "close": meth(), "_get_socket": meth(a_socket), "send": meth(), "has_extn": meth(boolish), "rset": meth(), "_rset": meth(),
    "ehlo": meth(ok_reply), "helo": meth(ok_reply), "ehlo_or_helo_if_needed": meth(), "mail": meth(ok_reply), "rcpt": meth(answer(250, 250, 251, 550, 421)), "data": meth(ok_reply), "connect": meth(answer(220)), "sendmail": meth(),
    "auth": meth(answer(235, 503, 535)), "auth_plain": meth(), "auth_login": meth(), "auth_cram_md5": meth(),
}


def me(w, cls=X, bad=(0, 0, .02, .02, .1), **gives):
    w.bad = w.rng.choice(bad)
    return cls(w, {**ATTRS, **gives})


def raising(w, *names):
    """The exceptions of the module are made by the outside; what it gives has a text of its own."""
    def made(c):
        def give(w):
            return U.P.make(c, w.rng.choice(["m", "", "é %s"]))
        return give
    return [(S, n, w.fn(n, made(getattr(S, n)))) for n in names]


def addresses(w):
    """What parseaddr gives"""
    r = w.rng
    return r.choice([("", ""), ("", ""), ("", ""), ("n", ""), ("", "a@b"), ("", "a@b"), ("é", "x y"), ("", "a@b\n")])


def outside(w):
    NS, r = types.SimpleNamespace, w.rng
    pairs = lambda w: [(word(w), word(w)) for _ in range(r.choice([0, 1, 1, 1, 1, 2, 2, 3]))]
    generator = lambda w: X(w, {"flatten": meth()})
    return Patch(
        (S, "socket", NS(getfqdn=w.fn("socket.getfqdn", lambda w: r.choice(["", "a", "a.b", "."])), gethostname=w.fn("socket.gethostname", None, [gaierror, OSError]), gethostbyname=w.fn("socket.gethostbyname", lambda w: r.choice(["1.2.3.4", "", "%s"]), [gaierror, OSError]),
                         gaierror=gaierror, create_connection=w.fn("socket.create_connection", a_socket), socket=w.fn("socket.socket", a_socket, [OSError]), AF_UNIX=AF, SOCK_STREAM=STREAM, _GLOBAL_DEFAULT_TIMEOUT=DEFAULT_TIME)),
        (S, "email", NS(utils=NS(parseaddr=w.fn("email.utils.parseaddr", addresses), getaddresses=w.fn("email.utils.getaddresses", pairs)), generator=NS(BytesGenerator=w.fn("email.generator.BytesGenerator", generator)))),
        (S, "sys", NS(stderr=STDERR, audit=w.fn("sys.audit"))), (S, "datetime", NS(datetime=NS(now=w.fn("datetime.datetime.now", lambda w: X(w))))), (S, "print", w.fn("print")), (S, "repr", w.fn("repr", lambda w: U.P.word(r))),
        (S, "len", lambda x: w.call("len", (x,), {}, lambda w: len(x)) if type(x) in (memoryview, K.array.array) else len(x)), (S, "int", lambda x: w.real("int", int, x)), (S, "encode_base64", w.fn("encode_base64", lambda w: r.choice(["", "eA==", "YWI="]))), (S, "base64", NS(decodebytes=w.fn("base64.decodebytes", lambda w: r.choice([b"", b"c"])))),
        (S, "hmac", NS(HMAC=w.fn("hmac.HMAC", lambda w: X(w)))), (S, "ssl", NS(_create_stdlib_context=w.fn("ssl._create_stdlib_context", ATTRS["context"]))), (S, "copy", NS(copy=w.fn("copy.copy", lambda w: r.choice([None, 5, *[X(w)] * 20])))), (S, "io", NS(BytesIO=w.fn("io.BytesIO", Ctx))))


def flags(w, *names):
    l = [(n, w.rng.choice([True, True, True, False, None, X(w)])) for n in names]
    return [(S, n, v) for n, v in l], [[n, val(v)] for n, v in l]


OPS = {}


def op(name, raises=(), weight=1, glob=()):
    def deco(make):
        def run_op(w):
            args, left, thunk = make(w)
            patches, attrs = flags(w, *glob)

            def run():
                with outside(w), Patch(*raising(w, *raises), *patches):
                    return w.born(thunk())
            return Left(args, *left), None, [], run, attrs
        OPS[name] = run_op
        U_WEIGHTS[name] = weight
        return make
    return deco


U_WEIGHTS = {}
ARG = lambda w, n: {"name": texts, "args": texts, "options": options, "mail_options": options, "rcpt_options": options, "host": lambda w: w.rng.choice(HOSTS), "port": lambda w: w.rng.choice([0, 0, 0, 25, None, "", X(w)]), "source_address": lambda w: w.rng.choice([None, None, ("h", 0), (), X(w)]),
                    "challenge": lambda w: w.rng.choice([None, b"", b"x", X(w)]), "initial_response_ok": boolish, "context": lambda w: w.rng.choice([None, ATTRS["context"](w), ATTRS["context"](w), 5]), "local_hostname": lambda w: w.rng.choice([None, None, None, word(w), X(w)]),
                    "timeout": lambda w: w.rng.choice([None, 0, 5, X(w)]), "from_addr": texts, "to_addrs": to_addrs}.get(n, lambda w: w.some())(w)
HOSTS = ["", "h", "h:25", "h:", ":25", "h:x", "::1", "[::1]:25", "a:b:1", "h: 26 ", "é:2_5", "h:-1", "h:0", "/run/x", "/", "h:٣"]


def options(w):
    r = w.rng
    l = [r.choice(["smtputf8", "SMTPUTF8", "BODY=8BITMIME", "x", "é", "", "SMTPUTF\u212a", K.Texts(w, "a") if w.plain_options else "z", w.some() if r.random() < .3 else "y"]) for _ in range(r.choice([0, 1, 1, 2, 3]))]
    if r.random() < .5:
        w.put_there(l)
        return l
    return r.choice([w.some(), *[tuple(l)] * 6, "ab"])


def to_addrs(w):
    r = w.rng
    l = [some_address(w) for _ in range(r.choice([0, 1, 2, 2, 3, 4]))]
    if r.random() < .05:
        l.append(r.choice([U.lis(w, 1), (1, U.lis(w, 2)), {}, (1, 2), 1, True, bytearray(b"q")]))
        w.put_there(l[-1])
    w.put_there(l)
    return r.choice([l, l, l, tuple(l), tuple(l), word(w), K.Texts(w, "a@b"), w.some(), b"ab"])


def given_(w, *names):
    return given(w, *names, some=ARG)


def exc_op(name, cls, *names):
    @op(name, weight=.3)
    def make(w):
        o, a = X(w), [w.some() for _ in names]
        w.bad = w.rng.choice([0, .2])
        return [o, *a], [], lambda: cls.__init__(o, *a)


exc_op("responseX", S.SMTPResponseException, "code", "msg")
exc_op("senderX", S.SMTPSenderRefused, "code", "msg", "sender")
exc_op("recipientsX", S.SMTPRecipientsRefused, "recipients")


class Stripped(K.Tuples):
    """A tuple with strip(): `%` takes it for its arguments"""

    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, meth(lambda w: w.rng.choice(["", "<x", "a"])), [AttributeError]) if n == "strip" else super().__getattribute__(n)

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: U.P.word(w.rng))


def address(w):
    stripped = lambda w: w.rng.choice(["", "<x", " <x", X(w, {"startswith": meth(boolish)}), None])
    if w.rng.random() < .15:
        return Stripped(w, [w.rng.choice([word(w), 5, None, X(w)]) for _ in range(w.rng.choice([0, 1, 1, 1, 2, 3]))])
    return w.rng.choice([None, 5, True, X(w, {"strip": meth(stripped)}), X(w, {"strip": meth(stripped)}), *[word(w)] * 9, "\x85 <a>", " \u3000<", "\u200b<a>"])


def module_op(name, f, arg, weight=1):
    @op(name, weight=weight)
    def make(w):
        a = arg(w)
        w.bad = w.rng.choice([0, .1])
        return [a], [], lambda: f(a)


def message(w):
    r = w.rng
    t = "".join(r.choice([".", ".", "a", "\r", "\n", "\r\n", "\n.", "..", "é" if r.random() < .1 else "b", "\x85", "\u2028" if r.random() < .05 else " ", "\r\r\n"]) for _ in range(r.randrange(9)))
    b = t.encode("latin-1", "replace")
    return r.choice([t, t, t, b, b, bytearray(b), K.Texts(w, t), K.buffer(w, b), K.buffer(w, b), w.some()])


module_op("quoteaddr", S.quoteaddr, address, 2)
module_op("addrOnly", S._addr_only, address)
module_op("quotedata", S.quotedata, message, 2)
module_op("quotePeriods", S._quote_periods, message, 2)
module_op("fixEols", S._fix_eols, message)


def simple(name, f, *fixed, left=(), raises=(), weight=1, glob=(), cls=X, gives={}, by_name=False, plain=False):
    """fixed are functions that make the arguments"""
    @op(name, raises, weight, glob)
    def make(w):
        o, a = me(w, cls, **gives), [g(w) for g in fixed]
        w.plain_options = plain
        l, call = given_(w, *left)
        n = 1 + len(a)
        g = (lambda *b, **k: f(*b[:n], **dict(zip(left, b[n:])), **k)) if by_name else f       # an argument that has to be given by its name
        return [o, *a], l, lambda: call(g, o, *a)


class Ssl(X, S.SMTP_SSL):
    pass


class Lmtp(X, S.LMTP):
    pass


INIT = ("host", "port", "local_hostname", "timeout", "source_address")


def init_op(name, f, names, cls=X):
    @op(name, ("SMTPConnectError",), 2)
    def make(w):
        o = me(w, cls)
        values = {n: LEFT if w.rng.random() < .45 else ARG(w, n) for n in names}
        k = {n: v for n, v in values.items() if v is not LEFT}
        return [o], list(values.values()), lambda: f(o, **k)


init_op("init", SMTP.__init__, INIT)
init_op("lmtpInit", S.LMTP.__init__, INIT, Lmtp)
init_op("sslInit", S.SMTP_SSL.__init__, (*INIT, "context"), Ssl)
def again(w):
    """self.ehlo_resp: what is bytes the first time is so the second time, too; the entry says it"""
    if w.seen:
        return body(w)
    x = w.rng.choice([None, X(w), *[body(w)] * 12])
    w.seen = type(x) is bytes
    return x


World.seen = False
simple("enter", SMTP.__enter__, weight=.2)


@op("exit", ("SMTPResponseException",))
def _(w):
    o, a = me(w, docmd=meth(answer(221))), [w.some() for _ in range(3)]
    return [o, a], [], lambda: SMTP.__exit__(o, *a)


simple("setDebug", SMTP.set_debuglevel, lambda w: w.some(), weight=.2)


@op("printDebug", weight=.7)
def _(w):
    o, a = me(w), [w.some() for _ in range(w.rng.randrange(3))]
    return [o, a], [], lambda: SMTP._print_debug(o, *a)


HOST, PORT, TIME = (lambda w: w.rng.choice(HOSTS)), (lambda w: w.rng.choice([25, 0, X(w)])), lambda w: w.rng.choice([DEFAULT_TIME, None, 0, 5, False, X(w), ""])
simple("getSocket", SMTP._get_socket, HOST, PORT, TIME)
simple("sslSocket", S.SMTP_SSL._get_socket, HOST, PORT, TIME, cls=Ssl)
simple("connect", SMTP.connect, left=("host", "port", "source_address"), weight=4)
simple("lmtpConnect", S.LMTP.connect, left=("host", "port", "source_address"), weight=5, cls=Lmtp)
simple("send", SMTP.send, lambda w: w.rng.choice([word(w), word(w), "é\u20ac\ud800\ud801x", "ab\ud800", b"x", X(w), K.Texts(w, w.rng.choice(["", "x", "é"])), K.Texts(w, "a"), K.buffer(w, b"q"), bytearray(b"r"), b""]), weight=2)
simple("putcmd", SMTP.putcmd, lambda w: w.rng.choice(["x", "", "a\r", "é\n\r", "q\n"]), left=("args",))
simple("getreply", SMTP.getreply, raises=("SMTPResponseException",), weight=6)
simple("docmd", SMTP.docmd, word, left=("args",), weight=.4)
simple("helo", SMTP.helo, left=("name",))
simple("ehlo", SMTP.ehlo, left=("name",), weight=5, gives={"getreply": meth(answer(250, 250, 250, 250, -1, msg=lambda w: w.rng.choice([b"", X(w), body(w), body(w)]))), "ehlo_resp": again})
simple("hasExtn", SMTP.has_extn, texts, weight=.7)
simple("help", SMTP.help, left=("args",), weight=.4)
simple("rset", SMTP.rset, weight=.3)
simple("rsetSafe", SMTP._rset, weight=.5)
simple("noop", SMTP.noop, weight=.2)
simple("mail", SMTP.mail, address, left=("options",), weight=4)
simple("rcpt", SMTP.rcpt, address, left=("options",), plain=True, weight=2)
simple("data", SMTP.data, message, raises=("SMTPDataError",), weight=3, gives={"getreply": meth(answer(354))})
simple("verify", SMTP.verify, address, weight=.5)
simple("expn", SMTP.expn, address, weight=.5)
simple("ifNeeded", SMTP.ehlo_or_helo_if_needed, raises=("SMTPHeloError",), weight=2)
AUTHOBJ = lambda w: X(w, {}, lambda w: w.rng.choice([None, texts(w), "a", "é", X(w)]))
simple("auth", SMTP.auth, texts, AUTHOBJ, left=("initial_response_ok",), by_name=True, raises=("SMTPAuthenticationError",), weight=4, gives={"docmd": meth(answer(334, 334, 235, 503, 535))})
simple("cram", SMTP.auth_cram_md5, left=("challenge",), glob=("_have_cram_md5_support",))
simple("plain", SMTP.auth_plain, left=("challenge",), weight=.4)
simple("loginName", SMTP.auth_login, left=("challenge",), weight=.7)
simple("tls", SMTP.starttls, left=("context",), by_name=True, raises=("SMTPResponseException",), weight=3, glob=("_have_ssl",), gives={"docmd": meth(answer(220))})
simple("close", SMTP.close)
simple("quit", SMTP.quit)


def failing(w):
    """Often the mechanism is refused with an exception; one is known from another by its text."""
    def give(w):
        return w.rng.choice([235, 503, 535, 334]), b"m"
    return give


class Auth(X):
    """self.auth: now and then it raises"""

    def __call__(self, *a, **k):
        old, self.w.__dict__["bad"] = self.w.bad, .5
        try:
            return self.w.call("()", (self, *a), k, failing(self.w), [S.SMTPAuthenticationError] * 5)
        finally:
            self.w.bad = old


ONLY = {"auth": lambda w: Auth(w), "esmtp_features": lambda w: w.rng.choice([*[table(w)] * 9, "auth PLAIN", None, 5])}
simple("login", SMTP.login, lambda w: w.some(), lambda w: w.some(), left=("initial_response_ok",), by_name=True, weight=5, glob=("_have_cram_md5_support",), gives=ONLY)


def marked(ret, kind):
    """A method behind whose call the function makes a list or dict"""
    def give(w):
        def after(w):
            w.births[kind] = len(w.log)
            return ret(w) if ret else w.some()
        return X(w, {}, after)
    return give


simple("sendmail", SMTP.sendmail, address, to_addrs, message, left=("mail_options", "rcpt_options"), raises=("SMTPSenderRefused", "SMTPRecipientsRefused", "SMTPDataError"), weight=8,
       gives={"ehlo_or_helo_if_needed": marked(None, "list"), "mail": marked(ok_reply, "dict")})


def a_message(w):
    r = w.rng
    dates = lambda w: r.choice([*[None] * 8, [], *[["d"]] * 6, ("d", "e"), "q", 5, X(w)])
    header = lambda w: r.choice([None, "a", "b, c", X(w)])
    return X(w, {"get_all": meth(dates), "policy": lambda w: X(w, {"clone": meth()})}, items=header)


@op("sendMessage", (), 8)
def _(w):
    o, m = me(w), a_message(w)
    w.no_len = w.plain_options = True
    l, call = given_(w, "from_addr", "to_addrs", "mail_options", "rcpt_options")
    w.no_len = False
    return [o, m], l, lambda: call(SMTP.send_message, o, m)


def prompt_function():
    """The function of the script part of the module, made from its source"""
    import ast
    tree = ast.parse(open(S.__file__).read())
    f = next(n for part in tree.body if isinstance(part, ast.If) for n in part.body if isinstance(n, ast.FunctionDef) and n.name == "prompt")
    space = {}
    exec(compile(ast.Module([f], []), S.__file__, "exec"), space)
    return space["prompt"]


PROMPT = prompt_function()


@op("prompt", weight=.6)
def _(w):
    a = texts(w)
    w.bad = w.rng.choice([0, .1])
    PROMPT.__globals__["sys"] = types.SimpleNamespace(stdout=types.SimpleNamespace(write=w.fn("sys.stdout.write"), flush=w.fn("sys.stdout.flush")), stdin=types.SimpleNamespace(readline=w.fn("sys.stdin.readline", texts)))
    return [a], [], lambda: PROMPT(a)


U.OPS.clear()
U.OPS.update(OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(U_WEIGHTS)
U.ERR += [getattr(S, n) for n in S.__all__ if n.endswith(("Error", "Exception", "Disconnected", "Refused"))] + [OSError, IndexError]
U.P.EXC += [S.SMTPServerDisconnected, S.SMTPServerDisconnected, S.SMTPAuthenticationError, gaierror, BrokenPipeError, UnicodeEncodeError]


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "smtp.run"
    return c


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
