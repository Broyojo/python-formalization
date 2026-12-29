"""Lib/poplib.py: every method of POP3 and POP3_SSL as it is, over calls of the outside that are written down and answered at random.

The functions of the module run unchanged. The other methods of self, the socket, its file, print, hashlib, ssl and the questions
to an object are calls (see textlibs_imaplib.py); the model gets the answers, and must make the same calls with the same arguments,
leave the same attributes and come to the same result. No connection is opened.
"""

import collections
import hashlib
import poplib as V
import socket
import sys
import types

import common
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

POP3, POP3_SSL, ERR = V.POP3, V.POP3_SSL, V.error_proto
im_val = I.val


def val(x):
    if x is socket._GLOBAL_DEFAULT_TIMEOUT:
        return {"m": "_GLOBAL_DEFAULT_TIMEOUT"}
    return {"m": "self"} if issubclass(type(x), POP3) else im_val(x)


P.val = Q0.val = M.val = X.val = I.val = val
thing, known, WORDS = I.thing, I.known, ["", "a", "é b", "'", "%s", "x\ry", "1", "\ud800"]


def line_end(w):
    r = w.rng
    return r.choice([b"\r\n"] * 4 + [b"\n", b"\n", b"", b"\r", b"\n\r", b"\n\n", b"\r\n\r\n"])


def raw_line(w):
    """What the file gives: ends of all kinds, lengths about the limit, the end of the connection"""
    r = w.rng
    k = r.random()
    if k < .06:
        return b"a" * r.choice([2045, 2046, 2047, 2048]) + line_end(w)
    if k < .85:
        return r.choice([b"", b"", b"\r", b"\ra", b"+OK", b"-ERR x", b"..", b".", b"it's \xff", b"a\x00"]) + line_end(w)
    return r.choice([bytearray(b"+OK\r\n"), bytearray(b"\rab\n"), "+OK\r\n", "", ["a", "\r\n"], ("a",), None, 5]) if k < .92 else tool(w)


class Tool(I.Tool):
    """A socket, a file, a line of the server, a hash"""
    __hash__ = I.Tool.__hash__
    sendall = property(lambda self: self.w.call(".sendall", (self,), {}, wrapper, [AttributeError]))
    readline = I.method("readline", raw_line)
    split = I.method("split", lambda w: words(w))
    decode = I.method("decode", lambda w: w.rng.choice([*WORDS, "TOP", "SASL PLAIN\x1cX"]) if w.rng.random() < .85 else tool(w))
    startswith = I.method("startswith", X.truth)
    __len__ = I.method("len", lambda w: w.rng.choice([0, 1, 2, 3, 4, 2047, 2048, 2049]))
    __int__ = I.method("int", lambda w: w.rng.choice([0, 5]))


class Wrapper(Tool):
    """A method or a wrap_socket"""
    __call__ = I.method("call", lambda w: tool(w))


def wrapper(w):
    return Wrapper(w) if w.rng.random() < .93 else known(w)


def tool(w):
    return Tool(w) if w.rng.random() < .9 else known(w)


I.Tool, I.Wrapper, I.tool, I.wrapper = Tool, Wrapper, tool, wrapper
M.Thing.split = Tool.split  # every object of the frame is asked for it, that of a decode too


def number(w):
    r = w.rng
    return r.choice([b"0", b"2", b"320", b"0012", b"1_0", b"1__0", b"_1", b"1_", b"+5", b"-7", b"+-5", b"-", b"x", b"1.5", b"9" * 4300, b"9" * 4301, b"1_" * 4299 + b"1", b"1_" * 4300 + b"1", b"\xb2", b"0x1"])


def words(w):
    """What a split gives"""
    r = w.rng
    one = lambda: number(w) if r.random() < .7 else r.choice([" 5\n", "7", "\x1c8", "x", "-3", b" 12\t", bytearray(b"4 "), b"\x1c5", None, 5, True, [], tool(w)])
    return [one() for _ in range(r.choice([0, 2, 3, 3, 3, 4]))] if r.random() < .85 else r.choice([(b"a", b"1", b"2"), "123", b"123", b"12", "12", {1: b"5", 2: "6"}, {}, None, {0: "a", 1: b"5"}, 5, tool(w)])


def stat(w):
    """The answer to STAT"""
    r = w.rng
    gap = lambda: r.choice([b" ", b" ", b"  ", b"\t", b"\x0b\x0c", b"\x1c", b"\xa0"])
    s = b"+OK" + gap() + number(w) + gap() + number(w) + r.choice([b"", b" ", b" x y"])
    k = r.random()
    return s if k < .7 else r.choice([b"+OK", b"+OK 1", b"", b" + 1 2"]) if k < .78 else bytearray(s) if k < .84 else s.decode("latin-1").replace("\xb2", "\x1f") if k < .9 else tool(w)


def served(w):
    """A line without its end"""
    r = w.rng
    return r.choice([b".", b".", b".", b"..", b"..a", b"...", b"a", b"", b".a", b"+OK", b"+", b"-ERR it's", b"+OK \xff"]) if r.random() < .88 else r.choice([bytearray(b"."), bytearray(b"..b"), bytearray(b"+a"), ".", "+OK", None, 5, [], tool(w), tool(w), tool(w)])


def cap(w):
    r = w.rng
    return r.choice([b"TOP", b"TOP", b"STLS", b"SASL PLAIN LOGIN", b" IMPLEMENTATION a  b ", b"EXPIRE\t60\x1cUSER", b"X\x0b1"]) if r.random() < .8 else r.choice([b"", b" ", b"\xff", b"a \x80", bytearray(b"UIDL 1"), "TOP", None, 5, tool(w), tool(w)])


def greeting(w):
    r = w.rng
    s = r.choice([b"+OK", b"+OK", b"+OK", b"+OK", b"+O", b" +OK"]) + b"".join(r.choice([b" ", b"<", b"<1.2@x>", b"<a", b">", b"\n", b"x", b"\r", b"<>"]) for _ in range(r.randrange(6)))
    k = r.random()
    w.octets = lambda w: s
    return s if k < .85 else r.choice([bytearray(s), "+OK <a>", None, 5, tool(w), tool(w), I.Word(w, "+OK <a>")])


class World(M.World):
    def gives(self, o, n, a, k):
        w, r = self, self.rng
        exc = [ERR, ERR, OSError, ValueError, TimeoutError]
        both = lambda w: (served(w), r.choice([1, 3, 5])) if r.random() < .9 else r.choice([(b"a", None), (b"..", tool(w)), (b"..", "x"), (b".",), (), None, [b".", 3], "ab", tool(w)])
        give = {"_getline": both, "_getresp": served, "_shortcmd": stat if w.op == "stat" else served, "_create_socket": tool,
                "_longcmd": lambda w: (served(w), [cap(w) for _ in range(r.randrange(5))] if r.random() < .85 else r.choice([None, (b"TOP",), "ab", tool(w), {b"A": 1}]), 5) if r.random() < .92 else r.choice([(), [b"a", [b"TOP"]], None, {1: [b"UIDL"]}, {}, "ab", tool(w)]),
                "capa": lambda w: {"STLS": [], "TOP": []} if r.random() < .8 else r.choice([{}, {"TOP": []}, ["STLS"], "STLS", None, b"STLS", tool(w)])}.get(n, thing)
        bad, w.bad = w.bad, max(w.bad, .06)
        try:
            return w.call("self." + n, a, k, give, exc)
        finally:
            w.bad = bad


class Machine(POP3):
    """Its methods that others of its methods call are calls"""
    w = None


class Secured(POP3_SSL):
    w = None


for _c in Machine, Secured:
    for _n in ("_create_socket", "_putline", "_putcmd", "_getline", "_getresp", "_getlongresp", "_shortcmd", "_longcmd", "close", "capa"):
        setattr(_c, _n, I.called(_n))
Machine.__name__, Secured.__name__ = "POP3", "POP3_SSL"
STATE = {"_debugging": lambda w: w.rng.choice([0, 0, 0, 1, 2, 2, True, False]) if w.rng.random() < .95 else thing(w), "sock": lambda w: None if w.rng.random() < .1 else tool(w), "file": lambda w: None if w.rng.random() < .1 else tool(w), "welcome": greeting, "host": thing, "port": thing,
         "_tls_established": lambda w: False if w.rng.random() < .8 else X.truth(w), "encoding": lambda w: w.rng.choice(["UTF-8", "latin-1", "ascii", I.spelled(w), I.spelled(w), "cp1252", "utf-16", "u8", "iso-8859-15"]) if w.rng.random() < .8 else w.rng.choice([5, None, "a\0", "\ud800", "x\ud800\udc00\0", b"UTF-8", [], (), True, tool(w)]), "context": tool}
KEPT = list(STATE)


def one(w):
    return [thing(w) if w.rng.random() < .6 else w.rng.choice([I.Word(w, "a"), "é", "joe", 7, (), ("a", "b"), (("a",),), [1, "'"], {"a": b"b"}, b"x", 10 ** 4300, tool(w)])]


def sent(w):
    return [w.rng.choice(["USER é", "PASS a\nb", "\x7f", "a\x00", "\x1f", "\x20 ok", "\x80\x9f", "it's", "\ud800", "", "a\r\n"]) if w.rng.random() < .7 else thing(w) if w.rng.random() < .5 else I.Word(w, "a")]


def sslctx(w):
    return None if w.rng.random() < .3 else tool(w)


def none(w):
    return []


TIMES = lambda w: w.rng.choice([None, 0, 5, False, "", socket._GLOBAL_DEFAULT_TIMEOUT]) if w.rng.random() < .8 else thing(w)
OPS = {"init": ("__init__", one, ["_debugging"], [("port", thing), ("timeout", TIMES)]), "socket": ("_create_socket", lambda w: [TIMES(w)], ["host", "port"], []), "putline": ("_putline", lambda w: [w.rng.choice([b"QUIT", b"", bytearray(b"a"), "a", None, 5, [b"a"]]) if w.rng.random() < .75 else thing(w)], ["_debugging", "sock"], []),
       "putcmd": ("_putcmd", sent, ["_debugging"], []), "getline": ("_getline", none, ["_debugging", "file"], []), "getresp": ("_getresp", none, ["_debugging"], []), "getlong": ("_getlongresp", none, [], []), "shortcmd": ("_shortcmd", one, [], []), "longcmd": ("_longcmd", one, [], []),
       "getwelcome": ("getwelcome", none, ["welcome"], []), "setdebug": ("set_debuglevel", one, ["_debugging"], []), "user": ("user", one, [], []), "pass": ("pass_", one, [], []), "stat": ("stat", none, ["_debugging"], []), "list": ("list", none, [], [("which", lambda w: one(w)[0])]), "retr": ("retr", one, [], []), "dele": ("dele", one, [], []),
       "noop": ("noop", none, [], []), "rset": ("rset", none, [], []), "quit": ("quit", none, [], []), "close": ("close", none, ["file", "sock"], []), "rpop": ("rpop", one, [], []), "apop": ("apop", lambda w: [*one(w), sent(w)[0]], ["welcome"], []), "top": ("top", lambda w: [*one(w), *one(w)], [], []), "uidl": ("uidl", none, [], [("which", lambda w: one(w)[0])]),
       "utf8": ("utf8", none, [], []), "capa": ("capa", none, [], []), "stls": ("stls", none, ["_tls_established", "sock", "host"], [("context", sslctx)]),
       "sslInit": ("__init__", one, [], [("port", thing), ("timeout", TIMES), ("context", sslctx)]), "sslSocket": ("_create_socket", lambda w: [TIMES(w)], ["context", "host"], []), "sslStls": ("stls", none, ["_tls_established"], [("context", sslctx)])}
WEIGHTS = {"getline": 10, "getlong": 8, "getresp": 5, "putcmd": 6, "putline": 5, "stat": 14, "close": 7, "apop": 14, "capa": 9, "stls": 7, "init": 4, "socket": 4, "sslInit": 3, "sslSocket": 3}
CHOICES = [o for o in OPS for _ in range(WEIGHTS.get(o, 2))]
SEEN = collections.Counter()


def bytes_(w):
    def f(x, e):
        if issubclass(type(e), P.Obj) or type(e) is str and not any("\ud800" <= c < "\ue000" for c in e) and "\0" not in e and (issubclass(type(x), P.Obj) or type(x) is str and e not in I.SPELLINGS):
            return w.call("bytes", (x, e), {}, lambda w: w.rng.choice([b"a", b"\x00", b"", bytearray(b"b"), "a", None, tool(w)]))
        return bytes(x, e)
    return f


def int_(w):
    def f(x):
        if type(x) is str and not x.isascii():
            raise Limit
        return w.call("int", (x,), {}, lambda w: w.rng.choice([0, 7, 10 ** 4300])) if issubclass(type(x), P.Obj) else int(x)
    return f


class Limit(BaseException):
    """A case that the entry leaves out by name"""


def gen_case(rng):
    op = rng.choice(CHOICES)
    f, args, fields, defaults = OPS[op]
    sys.set_int_max_str_digits(0)
    w = X.NOW[0] = World(rng)
    w.table, w.op, w.once, w.words, w.pair, w.right = None, op, op == "apop", True, None, None
    w.octets, w.part, w.member = lambda w: rng.choice([b"a", b"+OK <x>", b"\x7f", b""]), lambda w: served(w), lambda w: number(w) if rng.random() < .7 else thing(w)
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    base = POP3_SSL if op.startswith("ssl") else POP3
    cls = M.subclass(w, Secured if base is POP3_SSL else Machine)
    o = cls.__new__(cls)
    o.w = w
    for n in fields:
        if M.there(w, o, .98):
            vars(o)[n] = STATE[n](w)
    if rng.random() < .15:
        o.encoding = STATE["encoding"](w)
    have = rng.random() < .95
    attrs = [["self.__class__.__name__", cls.__name__], ["HAVE_SSL", have], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
    a = args(w)
    left = [None if rng.random() < .4 else [g(w)] for _, g in defaults]
    kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
    if fields and rng.random() < .25:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[n](w)))(rng.choice(fields))])]
    w.log.clear()
    w.script.clear()
    given = [val(x) for x in a], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    names = [(V, "print", w.fn("print")), (V, "bytes", bytes_(w)), (V, "int", int_(w)), (V, "sys", types.SimpleNamespace(audit=w.fn("sys.audit"))), (V, "HAVE_SSL", have), (V, "ssl", types.SimpleNamespace(_create_stdlib_context=w.fn("ssl._create_stdlib_context", tool))),
             (V, "socket", types.SimpleNamespace(create_connection=w.fn("socket.create_connection", tool), SHUT_RDWR=socket.SHUT_RDWR)), (hashlib, "md5", w.fn("hashlib.md5", tool))]
    if base is POP3_SSL:
        names.append((V, "POP3", types.SimpleNamespace(__init__=w.fn("POP3.__init__"), _create_socket=w.fn("POP3._create_socket", tool))))
    missing = refusal = None
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            x = getattr(base, f)(o, *a, **kw)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except Limit:
        return None
    except BaseException as e:
        w.bad = 0
        own = not hasattr(e, "known") and bool(e.args)
        if own and type(e) is KeyError and type(e.args[0]) is slice:
            return None  # a slice of a dict, which is a limit of the entry
        if own and type(e) is KeyError:
            missing = [val(e.args[0])]
        elif own and type(e) is ERR and type(e.args[0]) is not str:
            refusal = [val(e.args[0])]
        r = ["exc", [k.__name__ for k in type(e).__mro__], "" if missing or refusal else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    now = [missing, refusal] + [[val(vars(o)[n])] if n in vars(o) else None for n in KEPT]
    return {"mod": "textlibs", "fn": "po.run", "op": op, "args": given[0], "left": given[1], "attrs": attrs, "script": w.script, "names": ["the missing key", "the refusal"] + ["self." + n for n in KEPT], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
