"""Lib/ftplib.py: the connection, the data connections, FTP_TLS, ftpcp and test, in the way of textlibs_ftplib.py.

The functions of the module run unchanged; sockets, files, callbacks, the other methods of self and the objects of the command line are
calls that are written down and answered at random. No connection is opened, and nothing listens.
"""

import collections
import ftplib as V
import ssl
import sys
import types

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

FTP, FTP_TLS, TEST, COPY = V.FTP, V.FTP_TLS, V.test, V.ftpcp
old_val = F.val
LISTS = {"nlst": "files.append", "mlsd": "lines.append"}


def val(x):
    if type(x) is types.BuiltinMethodType and x.__name__ == "append":
        return {"m": LISTS[X.NOW[0].op]}
    if isinstance(x, V.Error) and x.args and type(x.args[0]) is not str:
        return [[k.__name__ for k in type(x).__mro__], ""]  # its text is made when it is asked for, as the entry says
    if isinstance(x, KeyError) and not hasattr(x, "known"):
        return [[k.__name__ for k in type(x).__mro__], ""]
    return old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = val
thing, known, one, words = I.thing, I.known, F.one, F.words
JOINS = {"sendport", "mlsd"}


def method(name, give=None):
    return I.method(name, give)


def look(name, give):
    """An attribute whose look-up is a step of its own"""
    return property(lambda self: self.w.call(name, (self,), {}, give, [AttributeError]))


def quiet(w, f):
    """A call that does not raise StopIteration, which list() would take for the end"""
    P.EXC[:], old = [e for e in P.EXC if not issubclass(e, StopIteration)], P.EXC[:]
    try:
        return f()
    finally:
        P.EXC[:] = old


def texts(w):
    r = w.rng
    l = [r.choice(["type", "size", "", "a", "é", "1"]) if r.random() < .93 else r.choice([None, 5, b"a", ["a"], I.Word(w, "a"), tool(w)]) for _ in range(r.randrange(4))]
    return l


class Once:
    """The iterator that join makes a list of, in one step"""

    def __new__(cls, w):
        o = type("Once", (P.Obj,), {"__iter__": lambda self: self, "__next__": Once.step})(w.obj().n)
        o.w, o.left = w, None
        return o

    def step(self):
        if self.left is None:
            self.left = quiet(self.w, lambda: self.w.call("list", (self,), {}, texts))[::-1]
        if not self.left:
            raise StopIteration
        return self.left.pop()


old_iter = X.Asked.__iter__


def iterate(self):
    if self.w.op in JOINS:
        return self.w.call("iter", (self,), {}, Once, [TypeError])
    return old_iter(self)


I.It.__iter__ = iterate


def number(w):
    return w.rng.choice([0, 5, 200, 255, True, 10 ** 4300]) if w.rng.random() < .7 else thing(w)


I.It.__floordiv__ = method("//", number)
I.It.__mod__ = lambda self, o: self.w.call("%", (self, o), {}, number)


def truth_or_none(w):
    return w.rng.choice([None, None, None, False, 0, True, 1, "x"])


def leave(self, t, e, tb):
    if type(e) is KeyError and not hasattr(e, "known") and e.args and type(e.args[0]) is slice:
        self.w.hid = True  # a slice of a dict, which is a limit of the entry; __exit__ may raise, so before the call
    v = self.w.call("__exit__", (self, e), {}, truth_or_none if self.w.op in ("ntransfer", "tlsntransfer") else lambda w: None if w.rng.random() < .6 else X.truth(w))
    if e is not None and self.w.op in ("ntransfer", "tlsntransfer") and v:
        self.w.hid = True
    return v


def piece(w):
    r = w.rng
    return r.choice([b"", b"ab", b"a", b"x\r\n", bytearray(b"ab"), bytearray(b""), b"", b"", "ab", "", None, 0, [1]]) if r.random() < .92 else tool(w)


def address(w):
    r = w.rng
    return r.choice([("h", 5), ("1.2.3.4", 1286), ("::1", 5, 0, 0), ["h", 6], ("h",), "ab", "a", b"ab", None, 5, {0: "h", 1: 7}, {}]) if r.random() < .9 else tool(w)


def pair(w):
    return (tool(w), address(w)) if w.rng.random() < .85 else F.two(w)


class Tool(F.Tool):
    """A socket, a file, a context"""
    __hash__ = F.Tool.__hash__
    family, makefile, settimeout, protocol = look(".family", lambda w: STATE["af"](w)), look(".makefile", F.wrapper), look(".settimeout", F.wrapper), look(".protocol", lambda w: w.rng.choice([2, 16, 17, 1, 0, -1, True, ssl.PROTOCOL_TLS_CLIENT, None, "a", [2]]) if w.rng.random() < .9 else tool(w))
    getsockname, getpeername, accept = method("getsockname", address), method("getpeername", address), method("accept", pair)
    recv, read = method("recv", piece), method("read", piece)
    unwrap = method("unwrap", lambda w: tool(w))
    __enter__, __exit__ = method("__enter__", lambda w: tool(w)), leave
    split = method("split", lambda w: texts(w) if w.rng.random() < .8 else thing(w))
    __ge__ = lambda self, o: self.w.call(">=", (self, o), {}, X.truth)
    __index__ = lambda self: self.w.call("index", (self,), {}, lambda w: w.rng.choice([13, 10, 13, 10, 97, 0, 255, 256, 300, -1, 10 ** 30, "a", None, b"\n"])) if self.w.op == "storlines" else super().__index__()


def tool(w):
    return Tool(w) if w.rng.random() < .95 else known(w)


F.Tool, F.tool = Tool, tool
F.Wrapper.__call__ = method("call", lambda w: w.made(w))
wrapper = F.wrapper


def word(w):
    x = I.Word(w, "\n")
    w.more.append(["type of %d" % x.n, "Word"])
    return x


def line(w):
    """What readline gives: a text for retrlines, bytes for storlines"""
    r = w.rng
    k = r.random()
    if k < .3:
        return r.choice(["", b"", None, [], ()]) if r.random() < .2 else "" if w.op == "retrlines" else b""
    if k < .9:
        s = r.choice(["", "a", "ab", "é'", "a" * r.choice([3, 4, 5, 6, 7, 8190, 8192, 8193]), "\r", "a\r"]) + r.choice(["\r\n", "\r\n", "\n", "\r", "", "\n\r"])
        return s if (w.op == "retrlines") == (r.random() < .95) else s.encode("latin-1") if r.random() < .8 else bytearray(s, "latin-1")
    return r.choice([["a"], ["a", "\n"], [b"\r", b"\n"], [13, 10], [10], [300], [-1], ("\n",), (b"\r\n",), (b"a",), ([1],), (None,), (True,), None, 5, [tool(w)], (tool(w),), [b"a", tool(w)], [word(w)]]) if k < .95 else tool(w)


F.Reader.__call__ = method("call", line)


class World(F.World):
    def gives(self, o, n, a, k):
        w, r = self, self.rng
        give = {"makepasv": F.two, "makeport": tool, "transfercmd": tool, "connect": thing, "login": thing, "sendport": thing, "sendeprt": thing, "auth": thing}.get(n)
        if give is None and n != "retrlines":
            return super().gives(o, n, a, k)
        bad, w.bad = w.bad, max(w.bad, .05)
        try:
            if n != "retrlines":
                return w.call("self." + n, a, k, give, [*F.ERRS, OSError, EOFError, ValueError])
            told = w.op in LISTS
            w.kept = a[1] if w.op == "mlsd" else None
            for _ in range(r.randrange(5) if told else 0):
                a[1](fact(w) if w.op == "mlsd" else r.choice(["a", "", "é b", b"a", None]))
            try:
                return w.call("self.retrlines", a, k, thing, [*F.ERRS, OSError])
            finally:
                if told:
                    w.script[-1][2].append([LISTS[w.op][:-7], val(a[1].__self__)])
        finally:
            w.bad = bad


def fact(w):
    r = w.rng
    one = lambda: r.choice(["type", "Type", "SIZE", "size", "\u0130x", "", "perm", "\xc9", "\u03a3", "A\u03a3", "A\u03a3b", "a.\u03a3", "\u03a3\u0301 \u03a3".replace(" ", "."), "a"]) + r.choice(["=", "=", "=", "=", "", "=="]) + r.choice(["dir", "5", "", "a=b", "É", "A\u03a3"])
    return r.choice([";", ";", ";", ";", ""]).join(one() for _ in range(r.randrange(5))) + r.choice([";", ";", ";", "", ";;"]) + r.choice([" ", " ", " ", "", "  "]) + r.choice(["name", "a b", "", "é;x=y", "."]) + r.choice(["", "", "\r\n", "\n", "\r", "\r\r"])


class Plain(FTP):
    w = None


class Secure(FTP_TLS):
    w = None


for _c in Plain, Secure:
    for _n in ("connect", "login", "makepasv", "makeport", "sendport", "sendeprt", "transfercmd", "retrlines", "auth", "voidresp", "getresp", "sendcmd", "voidcmd", "getmultiline"):
        setattr(_c, _n, I.called(_n))
Plain.__name__, Secure.__name__ = "FTP", "FTP_TLS"
TIMES = lambda w: w.rng.choice([None, 0, 5, 30, False, "", V._GLOBAL_DEFAULT_TIMEOUT, V._GLOBAL_DEFAULT_TIMEOUT]) if w.rng.random() < .85 else thing(w)
STATE = {**F.STATE, "timeout": TIMES, "source_address": lambda w: w.rng.choice([None, None, ("", 0)]) if w.rng.random() < .8 else thing(w), "context": tool, "_prot_p": X.truth,
         "maxline": lambda w: w.rng.choice([8192, 8192, 8192, 6, 5, True, 0]) if w.rng.random() < .85 else F.STATE["maxline"](w), "encoding": lambda w: w.rng.choice(["utf-8", "latin-1", None])}
KEPT = [*F.KEPT, "af", "timeout", "source_address", "context", "_prot_p"]


class Peer(Tool):
    """One of the two servers of ftpcp"""
    sendcmd, sock = look(".sendcmd", wrapper), look(".sock", tool)
    trust_server_pasv_ipv4_address = look(".trust_server_pasv_ipv4_address", X.truth)
    voidcmd, sendport, voidresp = method("voidcmd"), method("sendport"), method("voidresp")


class Client(Tool):
    """The FTP object of the program"""
    set_debuglevel, login, dir, sendcmd, quit = (method(n) for n in ("set_debuglevel", "login", "dir", "sendcmd", "quit"))
    set_pasv, retrbinary, passiveserver = look(".set_pasv", wrapper), look(".retrbinary", wrapper), look(".passiveserver", X.truth)


class Out(Tool):
    """sys.stdout and its buffer"""
    buffer, write, flush = look(".buffer", lambda w: Out(w) if w.rng.random() < .97 else known(w)), look(".write", wrapper), method("flush")


class Netrc(Tool):
    authenticators = method("authenticators", lambda w: w.rng.choice([("u", "a", "p")] * 4 + [None, None, ("u", "a"), ("u", None, "p"), ["u", "a", "p", "x"], "uap", {}, 5]) if w.rng.random() < .93 else tool(w))


def peer(w):
    return Peer(w) if w.rng.random() < .96 else known(w)


def argv(w):
    r = w.rng
    l = ["ftplib"] * (r.random() < .97) + ["-d"] * r.choice([0, 0, 0, 1, 2]) + r.choice([[], [], [], ["-r"], ["-rfile"], ["-rx", "-r"]]) + r.choice([["host"], ["host"], ["host"], ["-d"], ["é"], []])
    return l + [r.choice(["-l", "-ldir", "-d", "-dsub", "-p", "-px", "file", "", "-", "l-"]) for _ in range(r.randrange(4))]


def none(w):
    return []


def callback(w):
    return F.Wrapper(w) if w.rng.random() < .85 else known(w)


def back(w):
    return F.Wrapper(w) if w.rng.random() < .7 else known(w)


def rest(w):
    return one(w)[0] if w.rng.random() < .7 else w.rng.choice([("a",), ("a", "b"), 10 ** 4300, "5", 5])


def fields(w):
    r = w.rng
    return [r.choice(["a", "", "é b", "-l", b"a", None, 5, 0, ["a"], ("a",), I.Word(w, "a")]) if r.random() < .85 else thing(w) for _ in range(r.randrange(4))]


HOSTS = lambda w: w.rng.choice(["h", "h", "", None, 5, b"h", ("h",)]) if w.rng.random() < .85 else thing(w)
INIT = [("host", HOSTS), ("user", words("u", "u", "é")), ("passwd", words("p")), ("acct", words("x"))]
STREAM = ["debugging", "maxline", "encoding"]
CTX = lambda w: None if w.rng.random() < .4 else tool(w)
OPS = {"init": (FTP, "__init__", none, [], [*INIT, ("timeout", TIMES), ("source_address", thing), ("encoding", thing)]),
       "connect": (FTP, "connect", none, ["host", "port", "timeout", "source_address", "encoding", "sock"], [("host", HOSTS), ("port", lambda w: w.rng.choice([0, 0, 21, 2121, -1, True, False, None, "21"]) if w.rng.random() < .85 else thing(w)), ("timeout", lambda w: -999 if w.rng.random() < .2 else TIMES(w)), ("source_address", STATE["source_address"])]),
       "sendport": (FTP, "sendport", lambda w: [w.rng.choice(["1.2.3.4", "h", "", ".", "a.b", b"1.2", None, 5, ["1"]]) if w.rng.random() < .75 else tool(w), w.rng.choice([1286, 0, 255, 256, 65535, 70000, -1, 256 * 10 ** 4300, -10 ** 4301, True, None, "5", [5]]) if w.rng.random() < .8 else tool(w)], [], []),
       "sendeprt": (FTP, "sendeprt", lambda w: [w.rng.choice(["1.2.3.4", "::1", "", b"h", None, 5, ["h"], I.Word(w, "::1")]) if w.rng.random() < .85 else thing(w), w.rng.choice([1286, 0, 10 ** 4300, "5", None, True, [5]]) if w.rng.random() < .85 else thing(w)], ["af"], []),
       "makeport": (FTP, "makeport", none, ["af", "sock", "timeout"], []),
       "ntransfer": (FTP, "ntransfercmd", one, ["passiveserver", "timeout", "source_address"], [("rest", rest)]),
       "retrbinary": (FTP, "retrbinary", lambda w: [one(w)[0], callback(w)], [], [("blocksize", thing), ("rest", rest)]),
       "retrlines": (FTP, "retrlines", one, STREAM, [("callback", back)]),
       "storbinary": (FTP, "storbinary", lambda w: [one(w)[0], tool(w)], [], [("blocksize", thing), ("callback", back), ("rest", rest)]),
       "storlines": (FTP, "storlines", lambda w: [one(w)[0], tool(w)], STREAM, [("callback", back)]),
       "nlst": (FTP, "nlst", fields, [], []), "dir": (FTP, "dir", lambda w: fields(w) + ([callback(w)] if w.rng.random() < .4 else []), [], []),
       "mlsd": (FTP, "mlsd", none, [], [("path", lambda w: rest(w) if w.rng.random() < .8 else ""), ("facts", lambda w: texts(w) if w.rng.random() < .6 else tuple(texts(w)) if w.rng.random() < .3 else w.rng.choice(["ab", b"ab", {"a": 1}, None, 5, 0, "", {}, tool(w), tool(w), tool(w)]))]),
       "tlsinit": (FTP_TLS, "__init__", none, [], [*INIT, ("context", CTX), ("timeout", TIMES), ("source_address", thing), ("encoding", thing)]),
       "tlslogin": (FTP_TLS, "login", none, ["sock"], [*INIT[1:], ("secure", X.truth)]),
       "tlsauth": (FTP_TLS, "auth", none, ["sock", "context", "host", "encoding"], []), "tlsccc": (FTP_TLS, "ccc", none, ["sock"], []), "protp": (FTP_TLS, "prot_p", none, ["_prot_p"], []), "protc": (FTP_TLS, "prot_c", none, ["_prot_p"], []),
       "tlsntransfer": (FTP_TLS, "ntransfercmd", one, ["passiveserver", "timeout", "source_address", "context", "host", "_prot_p"], [("rest", rest)]), "tlsabort": (FTP_TLS, "abort", none, ["sock"], []),
       "ftpcp": (None, COPY, lambda w: [peer(w), one(w)[0], peer(w)], [], [("targetname", lambda w: one(w)[0]), ("type", words("A", "I"))]), "test": (None, TEST, none, [], [])}
WEIGHTS = {"connect": 8, "ntransfer": 12, "retrlines": 10, "storlines": 12, "mlsd": 8, "ftpcp": 7, "test": 14, "tlsntransfer": 6, "tlsauth": 5, "makeport": 5, "sendport": 7, "dir": 4, "nlst": 3, "protp": 2, "protc": 2}
CHOICES = [o for o in OPS for _ in range(WEIGHTS.get(o, 4))]
F.WANTS.update({o: lambda w: w.rng.choice(["150 x (5 bytes)", "150", "125 x", "200 ok", "226", "2", "1", "500 no"]) for o in ("ntransfer", "tlsntransfer")})
F.WANTS.update({"tlsabort": lambda w: w.rng.choice(["426", "225", "226 x", "227", "125"])})
SEEN = collections.Counter()


def made(w):
    """What a call of a method gives"""
    if w.op == "ftpcp":
        return w.rng.choice(["150 x", "125", "150", "125 x", "227 x", "226", "", None]) if w.rng.random() < .93 else tool(w)
    return tool(w)


def drive(w, g):
    """All that a loop over the generator does; what the loop raises goes into it"""
    while True:
        try:
            v = next(g)
        except StopIteration:
            return None
        try:
            try:
                w.call("yield", (v,), {}, None)
            finally:
                if w.kept is not None and w.rng.random() < .25:  # a callback that was kept adds a line, or takes some away
                    if w.rng.random() < .8:
                        w.kept(fact(w))
                    else:
                        del w.kept.__self__[w.rng.randrange(3):]
                    w.script[-1][2].append(["lines", val(w.kept.__self__)])
        except BaseException as e:
            g.throw(e)


def gen_case(rng):
    op = rng.choice(CHOICES)
    cls, f, args, own, options = OPS[op]
    sys.set_int_max_str_digits(0)
    w = X.NOW[0] = World(rng)
    w.table, w.op, w.once, w.words, w.pair, w.right, w.code, w.lines, w.hid, w.made = None, op, True, True, None, None, None, [], False, made
    w.octets, w.part = lambda w: rng.choice([b"a", b""] if op != "storlines" else [b"a", b"", b"\r\n", b"\r", b"\n", b"\n\r", bytearray(b"\n")]), lambda w: rng.choice(["150", "125", "227", "226", "\r\n", "\n", "a", b"\r\n", b"\n", b"a", "", None, 5]) if rng.random() < .9 else tool(w)
    w.member = lambda w: rng.choice([13, 10, 97, 300, -1, True, "\n", b"\n", b"\r\n", b"ab", None, [], tool(w), tool(w), word(w)]) if op == "storlines" else rng.choice(["1", "2", "3", "", 5, None, tool(w)])
    w.kept = None
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    o, attrs = None, []
    if cls:
        c = M.subclass(w, Plain if cls is FTP else Secure)
        o = c.__new__(c)
        o.w = w
        for n in own:
            if rng.random() < .8 if n in F.CLASS else M.there(w, o, .97):
                vars(o)[n] = STATE[n](w)
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
    a = args(w)
    left = [None if rng.random() < .4 else [g(w)] for _, g in options]
    kw = {n: x[0] for (n, _), x in zip(options, left) if x}
    if own and rng.random() < .25:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[n](w)))(rng.choice(own))])]
    world = types.SimpleNamespace(audit=w.fn("sys.audit"))
    if op == "test":
        world = types.SimpleNamespace(argv=argv(w), exit=w.fn("sys.exit", None, [SystemExit]), stdout=Out(w), stderr=Out(w))
        attrs = [["sys." + n, val(getattr(world, n))] for n in ("argv", "stdout", "stderr")]
        if rng.random() < .2:
            w.sets = [(world, "sys.", [lambda w: ("argv", argv(w)), lambda w: ("stdout", Out(w) if rng.random() < .9 else known(w)), lambda w: ("stderr", known(w))])]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    names = [(V, "print", w.fn("print")), (V, "sys", world), (V, "isinstance", I.isinstance_(w)), (V, "print_line", w.fn("print_line")), (V, "parse150", w.fn("parse150", lambda w: rng.choice([5, None]))), (V, "parse227", w.fn("parse227", F.two)),
             (V, "socket", types.SimpleNamespace(AF_INET=2, AF_INET6=10, create_connection=w.fn("socket.create_connection", tool, [OSError]), create_server=w.fn("socket.create_server", tool, [OSError]))),
             (V, "ssl", types.SimpleNamespace(SSLSocket=ssl.SSLSocket, PROTOCOL_TLS=ssl.PROTOCOL_TLS, _create_stdlib_context=w.fn("ssl._create_stdlib_context", tool)))]
    if op == "test":
        names += [(V, "FTP", w.fn("FTP", lambda w: Client(w) if rng.random() < .97 else known(w), [OSError]))]
    missing = refusal = None
    kept = sys.modules.get("netrc")
    sys.modules["netrc"] = types.SimpleNamespace(netrc=w.fn("netrc.netrc", lambda w: Netrc(w) if rng.random() < .95 else known(w), [OSError, OSError, FileNotFoundError, ValueError]))
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            x = f(*a, **kw) if cls is None else getattr(cls, f)(o, *a, **kw)
            if op == "mlsd":
                assert not w.log  # a generator does nothing before it is asked
                x = drive(w, x)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        if w.hid:
            return None  # told below: limits of the entry
        own_ = not hasattr(e, "known") and bool(e.args)
        if own_ and type(e) is KeyError and type(e.args[0]) is slice:
            return None  # a slice of a dict, which is a limit of the entry
        plain, c = val(e)[1] == "" and own_, e
        while c is not None:  # the exception that comes out, and those during which it was raised
            if not hasattr(c, "known") and c.args and type(c) is KeyError:
                missing = missing or [val(c.args[0])]
            elif not hasattr(c, "known") and c.args and type(c) in F.ERRS and type(c.args[0]) is not str:
                refusal = refusal or [val(c.args[0])]
            c = c.__context__
        r = ["exc", [k.__name__ for k in type(e).__mro__], "" if plain else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
        if kept is None:
            del sys.modules["netrc"]
        else:
            sys.modules["netrc"] = kept
    if w.hid:
        return None  # an __exit__ of the listening socket that hides an exception, or one that gets the slice of a dict, which are limits of the entry
    now = [missing, refusal] + [[val(vars(o)[n])] if o is not None and n in vars(o) else None for n in KEPT] + [[val(world.argv)] if op == "test" else None]
    return {"mod": "textlibs", "fn": "ft.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["the missing key", "the refusal"] + ["self." + n for n in KEPT] + ["sys.argv"], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
