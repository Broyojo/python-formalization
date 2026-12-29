"""Lib/ftplib.py: its functions as they are, over calls of the outside that are written down and answered at random.

The functions of the module run unchanged. The other methods of self, the socket, its file, print and the questions to an object
are calls (see textlibs_imaplib.py and textlibs_poplib.py); the model gets the answers, and must make the same calls with the same
arguments, leave the same attributes and come to the same result. No connection is opened.
"""

import collections
import ftplib as V
import sys
import types

import common
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

FTP = V.FTP
pop_val = L.val
PARSERS = {n: getattr(V, n) for n in ("parse150", "parse227", "parse229", "parse257", "print_line")}
ERRS = [V.error_reply, V.error_temp, V.error_perm, V.error_proto, V.Error]


def val(x):
    return {"m": "self"} if issubclass(type(x), FTP) else pop_val(x)


P.val = Q0.val = M.val = X.val = I.val = L.val = val
thing, known = I.thing, I.known
ENDS = ["\r\n"] * 4 + ["\n", "\r", "", "\n\r", "\r\r\n", "\n\n"]


def code(w):
    r = w.rng
    return r.choice(["150", "200", "213", "225", "226", "227", "229", "230", "250", "257", "331", "426", "500", "501", "550", "125", "", "2", "x", "é", "900"])


def reply(w):
    """An answer of the server, as a text without its end"""
    r = w.rng
    s = code(w) + r.choice(["", " ok", "-first", " ", "-", "x", ' "a""b" c', "\n200 x"])
    if w.op in WANTS and r.random() < .7:
        s = WANTS[w.op](w)
    return s if r.random() < .9 else r.choice([None, 5, b"200 ok", bytearray(b"2"), [], ["2"], ("2", "0"), "", tool(w), tool(w), tool(w)])


def part(w):
    r = w.rng
    if w.op == "getmultiline":  # two containers are compared by a call, as the entry says
        return r.choice(["200", "-", "", " ", "2", b"200", None, 5, tool(w)])
    return r.choice([code(w), "PASS ", "pass ", "-", "2", "4", "5", "\r\n", "\n", "\r", "\r\n", "ab", "1"]) if r.random() < .85 else r.choice([None, 5, b"2", [], ["2"], bytearray(b"2"), {}, (), ("2",), tool(w), thing(w)])


def raw_line(w):
    r = w.rng
    k = r.random()
    if k < .1:
        return "a" * r.choice([3, 4, 5, 6, 7, 8190, 8191, 8192, 8193]) + r.choice(ENDS)
    return r.choice(["", "200 ok", "200-x", "é'", "a", "PASS x"]) + r.choice(ENDS) if k < .88 else r.choice([b"200\r\n", b"", ["a"], [], None, 5, ("\r\n",)]) if k < .93 else tool(w)


class Tool(L.Tool):
    """A socket, a file, an answer"""
    __hash__ = L.Tool.__hash__
    readline = property(lambda self: self.w.call(".readline", (self,), {}, reader, [AttributeError]))


class Reader(Tool):
    """The method readline of a file"""
    __call__ = I.method("call", raw_line)


def reader(w):
    return Reader(w) if w.rng.random() < .95 else known(w)


class Wrapper(Tool):
    __call__ = I.method("call", lambda w: tool(w))


def tool(w):
    return Tool(w) if w.rng.random() < .9 else w.rng.choice([None, 0, "a", b"a", ("a", "b"), 5])


def wrapper(w):
    return Wrapper(w) if w.rng.random() < .93 else known(w)


I.Tool = L.Tool = Tool
I.tool, L.tool, I.wrapper, L.wrapper, L.Wrapper = tool, tool, wrapper, wrapper, Wrapper
M.Thing.rstrip = I.method("rstrip", lambda w: w.rng.choice(["PASS abc", "", "PASS", "pass 1234567", ("a",) * 9]) if w.rng.random() < .9 else tool(w))
M.Thing.strip = I.method("strip", lambda w: number(w) if w.rng.random() < .9 else tool(w))
M.Thing.startswith, M.Thing.split = I.method("startswith", X.truth), L.Tool.split
M.Thing.readline = Tool.readline
I.It.encode = X.Asked.encode = property(lambda self: self.w.call(".encode", (self,), {}, wrapper, [AttributeError]))
M.Thing.getpeername = I.method("getpeername", lambda w: peer(w))
plain_compare = I.It.compare


def compare(self, sign, o):
    w = self.w
    if sign == "<":  # n > v with the object on the right
        return w.call(">", (o, self), {}, X.truth)
    if sign == "==" and w.op == "getmultiline" and self is w.code:
        return w.call("==", (o, self), {}, X.truth)
    return plain_compare(self, sign, o)


I.It.compare = compare


def number(w):
    r = w.rng
    d = r.choice(["0", "5", "12", "007", "1_000", "1__0", "_1", "1_", "x", "", "1 2", "4.5", "9" * 4300, "9" * 4301, "9" * 4301 + "x", "1_" * 4300 + "1", "9" * 4301 + "_", "9" * 4305 + "__1", "é", "\u0663", "it's", "x" * 300, "é'" * 120])
    return r.choice(["", "", " ", "\t\n", "\x1c", "\u3000"]) + r.choice(["", "", "", "+", "-", "+-"]) + d + r.choice(["", "", " ", "\n", "\x1f"])


def digits(w):
    return w.rng.choice(["0", "5", "12", "255", "007", "1024", "9" * 4300, "9" * 4301]) if w.rng.random() < .3 else str(w.rng.randrange(300))


def size150(w):
    r = w.rng
    one = lambda: r.choice([" (", " (", " (", "(", "  (", " ( "]) + r.choice([digits(w), digits(w), "", "1,2", "\u0663"]) + r.choice([" bytes)", " bytes)", " BYTES)", " byteS)", " byte)", " bytes", " byte\u017f)"])
    return r.choice(["150", "150", "150", "125"]) + r.choice(["", " ", " Opening", " a b", " \n", " x\ny"]) + "".join(one() for _ in range(r.choice([0, 1, 1, 2]))) + r.choice(["", ".", "\n (7 bytes)", " (x)"])


def six(w):
    r = w.rng
    return r.choice(["227", "227", "227", "226"]) + r.choice([" ", " (", " 9 (", "", " 1,2,", " 1,2,3,(", " \u0663,"]) + ",".join(digits(w) for _ in range(r.choice([5, 6, 6, 6, 6, 7]))) + r.choice([")", "", ",", " x", ".5"])


def port229(w):
    r = w.rng
    c = r.choice(["|", "|", "|", "|", "!", "1", ")", "("])
    f = lambda: r.choice(["", "", "", "1", "a", "(", ")"]) if r.random() < .15 else ""
    p = str(r.randrange(65536)) if r.random() < .7 else number(w)
    return r.choice(["229", "229", "229", "229", "200"]) + r.choice([" x ", "", " ) "]) + r.choice(["(", "(", "(", "(", ""]) + c + f() + c + f() + c + p + c + r.choice(["", "", "", "", "", c, "x"]) + r.choice([")", ")", ")", ")", ""]) + r.choice(["", " x)", "."])


def name257(w):
    r = w.rng
    return r.choice(["257", "257", "257", "250"]) + r.choice([' "', ' "', ' "', '"', ' ', ""]) + "".join(r.choice(['"', '""', "a", "/", "é", " ", '"']) for _ in range(r.randrange(7)))


def size213(w):
    return w.rng.choice(["213", "213", "213", "213 ", "213-", "214 "]) + number(w)


WANTS = {"login": lambda w: w.rng.choice(["331 x", "331", "332 a", "230 ok", "2", "530 no", "150"]), "abort": lambda w: w.rng.choice(["426", "225", "226 x", "227"]), "delete": lambda w: w.rng.choice(["250 ok", "200", "213"]), "rename": lambda w: w.rng.choice(["350 ok", "3", "250"]), "size": size213, "parse150": size150, "parse227": six, "parse229": port229, "parse257": name257}


def welcome(w):
    return reply(w)


class World(M.World):
    def call(self, name, args=(), *a, **k):
        v = super().call(name, args, *a, **k)
        if name == "self.getline" and not self.lines:
            self.lines = [v]
        if name == "[:3]" and self.lines and args[0] is self.lines[0] and self.code is None:
            self.code = v
        return v

    def gives(self, o, n, a, k):
        w, r = self, self.rng
        give = {"sanitize": lambda w: r.choice(["'x'", "'PASS ***'"]) if r.random() < .9 else thing(w), "getline": reply, "getmultiline": reply, "getresp": reply, "voidresp": reply, "sendcmd": reply, "voidcmd": reply, "ntransfercmd": two}.get(n, thing)
        bad, w.bad = w.bad, max(w.bad, .4 if w.op in ("cwd", "exit") else .05)
        try:
            return w.call("self." + n, a, k, give, [*ERRS, V.error_perm, OSError, EOFError, ValueError] if w.op != "cwd" else [V.error_perm] * 6 + [V.error_temp])
        except V.error_perm as e:
            if w.op == "cwd":
                e.args = r.choice([("500 no",), ("500",), ("550 x",), ("50",), (), (None,), (5,), ("500", "a"), (b"500",), (["5"],), (tool(w),)])
                w.script[-1][1][1] = str(e) if len(e.args) == 1 and type(e.args[0]) is str else ""
                w.script[-1][2] = w.script[-1][2] + [["error.args", val(e.args)]] + w.more
                w.more = []
                e.told = True
            raise
        finally:
            w.bad = bad


class Machine(FTP):
    """Its methods that others of its methods call are calls"""
    w = None


ALL = ["sanitize", "putline", "putcmd", "getline", "getmultiline", "getresp", "voidresp", "sendcmd", "voidcmd", "quit", "close", "ntransfercmd"]
for _n in ALL:
    setattr(Machine, _n, I.called(_n))
Machine.__name__ = "FTP"
STATE = {"debugging": lambda w: w.rng.choice([0, 0, 1, 2, 2, 3, True, False]) if w.rng.random() < .95 else thing(w), "host": thing, "port": thing,
         "maxline": lambda w: w.rng.choice([5, 5, 0, -1, 8192, True]) if w.rng.random() < .8 else w.rng.choice([-10 ** 4300, None, "a", 4, thing(w), I.It(w)]), "sock": lambda w: None if w.rng.random() < .15 else tool(w), "file": lambda w: None if w.rng.random() < .1 else tool(w), "welcome": welcome,
         "passiveserver": X.truth, "trust_server_pasv_ipv4_address": X.truth, "encoding": lambda w: w.rng.choice(["utf-8", "utf-8", "latin-1", "ascii", I.spelled(w), I.spelled(w)]) if w.rng.random() < .9 else w.rng.choice([None, 5, b"utf-8", []]), "lastresp": lambda w: "200"}
KEPT = list(STATE)
STATE |= {"af": lambda w: w.rng.choice([2, 2, 2, 10, 10, 1, True, None, "2", [2]]) if w.rng.random() < .9 else thing(w)}
CLASS = {"debugging", "host", "port", "maxline", "sock", "file", "welcome", "passiveserver", "trust_server_pasv_ipv4_address"}


def one(w):
    r = w.rng
    return [r.choice(["a", "", "é b", "x\ry", "..", b"a", None, 5, ["a"], ("a",), tool(w)]) if r.random() < .7 else thing(w)]


def sent(w):
    r = w.rng
    return [r.choice(["USER é", "PASS abc", "a\r", "a\nb", "\ud800", "\u20ac", "", "\x85", b"a", None, 5, ["\n"], ["a"], ("\r",)]) if r.random() < .75 else thing(w)]


def dirty(w):
    r = w.rng
    return [r.choice(["PASS ", "pass ", "Pass ", "PASS", "PASS\r\n", "pass \r\n", "USER "]) + r.choice(["", "abc", "a\r\n", "é'\n\r\n", "x\r\ny", "\r", "  \t"]) if r.random() < .75 else r.choice([b"PASS a", None, 5, ["a"], (), ("a",), bytearray(b"a"), tool(w), tool(w), tool(w)])]


def peer(w):
    return w.rng.choice([("h", 5), ("::1", 5, 0, 0), ["h"], (), "ab", "", b"ab", None, 5, {0: "h"}, {}]) if w.rng.random() < .85 else tool(w)


def none(w):
    return []


def answer(f):
    return lambda w: [f(w) if w.rng.random() < .88 else w.rng.choice([None, 5, b"150 (5 bytes)", b"227 1,2,3,4,5,6", b"229", ["2"], [], (), "", bytearray(b"257"), tool(w), tool(w), tool(w)])]


OPS = {"enter": ("__enter__", none, ["sock"]), "exit": ("__exit__", lambda w: [thing(w) for _ in range(w.rng.choice([0, 3]))], ["sock"]), "getwelcome": ("getwelcome", none, ["debugging", "welcome"]), "setdebug": ("set_debuglevel", one, ["debugging"]), "setpasv": ("set_pasv", one, ["passiveserver"]),
       "sanitize": ("sanitize", dirty, []), "putline": ("putline", sent, ["debugging", "sock", "encoding"]), "putcmd": ("putcmd", sent, ["debugging"]), "getline": ("getline", none, ["debugging", "file", "maxline"]), "getmultiline": ("getmultiline", none, []),
       "getresp": ("getresp", none, ["debugging", "lastresp"]), "voidresp": ("voidresp", none, []), "abort": ("abort", none, ["debugging", "sock"]), "sendcmd": ("sendcmd", one, []), "voidcmd": ("voidcmd", one, []), "acct": ("acct", one, []), "rmd": ("rmd", one, []), "rename": ("rename", lambda w: one(w) + one(w), []),
       "delete": ("delete", one, []), "cwd": ("cwd", lambda w: [w.rng.choice(["..", "..", "..", "", "."])] if w.rng.random() < .7 else one(w), []), "size": ("size", one, []), "mkd": ("mkd", one, []), "pwd": ("pwd", none, []), "quit": ("quit", none, []), "close": ("close", none, ["file", "sock"]),
       "parse150": ("parse150", answer(size150), []), "parse227": ("parse227", answer(six), []), "parse229": ("parse229", lambda w: [answer(port229)(w)[0], peer(w)], []), "parse257": ("parse257", answer(name257), []), "printLine": ("print_line", one, [])}


def two(w):
    """An address, or what stands for one"""
    r = w.rng
    return r.choice([("h", 5), ("h", 5), ("1.2.3.4", 1286), ["h", 5], (), ("h",), ("h", 5, 6), ["h"], "ab", "a", b"ab", {"h": 5, "g": 6}, {0: "h"}, None, 5]) if r.random() < .85 else tool(w)


def words(*l):
    return lambda w: w.rng.choice([*l, "", None, 5, 0, [], b"a", ["a"], ("a",)]) if w.rng.random() < .93 else tool(w)


OPS |= {"login": ("login", none, []), "makepasv": ("makepasv", none, ["af", "sock", "trust_server_pasv_ipv4_address"]), "transfercmd": ("transfercmd", one, [])}
OPTIONS = {"login": [("user", words("anonymous", "anonymous", "é b", "Anonymous")), ("passwd", words("-", "-", "a", "\r")), ("acct", words("x", "y"))], "transfercmd": [("rest", lambda w: one(w)[0])]}
WEIGHTS = {"login": 9, "makepasv": 9, "transfercmd": 4, "sanitize": 7, "putline": 8, "getline": 12, "getmultiline": 9, "getresp": 7, "abort": 5, "cwd": 8, "size": 9, "parse150": 9, "parse227": 7, "parse229": 9, "parse257": 7, "close": 4, "exit": 4}
SEEN = collections.Counter()
Limit = L.Limit


def gen_case(rng, ops=OPS, choices=[o for o in OPS for _ in range(WEIGHTS.get(o, 2))]):
    op = rng.choice(choices)
    f, args, fields = ops[op]
    sys.set_int_max_str_digits(0)
    w = X.NOW[0] = World(rng)
    w.table, w.op, w.once, w.words, w.pair, w.right, w.code, w.lines = None, op, True, True, None, None, None, []
    w.octets, w.part, w.member = lambda w: rng.choice([b"a", b"150 x (5 bytes)", b""]), part, lambda w: rng.choice(["1", "2", "3", "", 5, None, tool(w)])
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    cls = M.subclass(w, Machine)
    o = cls.__new__(cls)
    o.w = w
    for n in fields:
        if (rng.random() < .8 if n in CLASS else M.there(w, o, .97)):
            vars(o)[n] = STATE[n](w)
    attrs = [["self.__class__.__name__", cls.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
    a = args(w)
    options = OPTIONS.get(op, [])
    left = [None if rng.random() < .4 else [g(w)] for _, g in options]
    kw = {n: x[0] for (n, _), x in zip(options, left) if x}
    if fields and rng.random() < .25:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[n](w)))(rng.choice(fields))])]
    if op == "getline" and rng.random() < .25:  # maxline is another value when the text of the error is made
        o.maxline = I.It(w)
        attrs = [["self.__class__.__name__", cls.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
        w.sets = [(o, "self.", [lambda w: ("maxline", rng.choice([None, "a", b"a", [1], {}, {"a": 1}, (), (5,), (True,), ("a",), (None, 2), (1, 2), (1, "a", 3), ((1,),), 7, -3, thing(w), (I.It(w),), (I.It(w), 1), (10 ** 4300, 1)]))])]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    names = [(V, "print", w.fn("print")), (V, "int", L.int_(w)), (V, "sys", types.SimpleNamespace(audit=w.fn("sys.audit")))]
    if op == "makepasv":
        names += [(V, "socket", types.SimpleNamespace(AF_INET=2, AF_INET6=10)), (V, "parse227", w.fn("parse227", two)), (V, "parse229", w.fn("parse229", two))]
    if op in ("mkd", "pwd"):
        names.append((V, "parse257", w.fn("parse257", lambda w: rng.choice(["/a", ""]))))
    missing = refusal = None
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            x = PARSERS[f](*a) if f in PARSERS else getattr(FTP, f)(o, *a, **kw)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except Limit:
        return None
    except BaseException as e:
        w.bad = 0
        own = not hasattr(e, "known") and bool(e.args)
        if own and type(e) is KeyError and type(e.args[0]) is slice:
            return None  # a slice of a dict, which is a limit of the entry
        if op in ("parse229", "parse257") and isinstance(a[0], P.Obj) and (type(e) is AttributeError or {c[0] for c in w.log} - {"[:3]", "!=", "bool"}):
            return None  # an object that has the code, which is a limit of the entry
        if own and type(e) is KeyError:
            missing = [val(e.args[0])]
        elif own and type(e) in ERRS and type(e.args[0]) is not str:
            refusal = [val(e.args[0])]
        plain = missing or refusal or (hasattr(e, "told") and not (len(e.args) == 1 and type(e.args[0]) is str))
        r = ["exc", [k.__name__ for k in type(e).__mro__], "" if plain else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if op in ("parse229", "parse257") and isinstance(a[0], P.Obj):
        return None
    now = [missing, refusal] + [[val(vars(o)[n])] if n in vars(o) else None for n in KEPT]
    return {"mod": "textlibs", "fn": "ft.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["the missing key", "the refusal"] + ["self." + n for n in KEPT], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
