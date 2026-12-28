"""Differential test: the message classes of Lib/mailbox.py, against lean/PyLean/TextLibs/Mb/Msg.lean.

The classes run as they are, on real `email.message.Message` objects with the policy compat32. The parser of email (`message_from_bytes` and the others), `time`, `calendar.timegm` and `float` are steps, which now and then raise.
A message is made from nothing, from what the parser takes, from a message of email or of any class of the module, or from something else; then its methods are called, also `_explain_to` of a message of each class with it. After each call come its outcome and all attributes of the message.

Usage: python3 difftest/textlibs_mbmsg.py --cases 20000 --seed 1
"""

import builtins
import email._policybase
import email.header
import email.message
import io
import mailbox as M
import random
from types import SimpleNamespace as NS

import common
from textlibs_mbfile import S, T, U, outcome, step
import textlibs_mbfile as F

E = email.message.Message
RealHeader = email.header.Header


class Header(RealHeader):
    """The class with what it was made of"""

    def __init__(self, value, charset=None, header_name=None):
        assert charset == email.charset.UNKNOWN8BIT
        self.of = (header_name, value)
        super().__init__(value, charset=charset, header_name=header_name)


email._policybase.header = NS(Header=Header)
CLS = {"plain": [M.Message], "maildir": [M.MaildirMessage], "mbox": [M.mboxMessage, M.MMDFMessage], "mh": [M.MHMessage], "babyl": [M.BabylMessage]}
KIND = {c: k for k, l in CLS.items() for c in l}
READ = ("ValueError", "OSError", "KeyboardInterrupt", "UnicodeError")


def parse(how):
    def f(x):
        a = {"message_from_bytes": lambda: ([x.decode("latin-1")], []), "message_from_string": lambda: ([x], []), "message_from_file": lambda: ([], [x.n]), "message_from_binary_file": lambda: ([], [x.n])}[how]()
        assert type(x) is {"message_from_bytes": bytes, "message_from_string": str, "message_from_file": Text, "message_from_binary_file": Odd}[how]
        return fill(E(), step(how, *a, make=lambda: base(S.rng), raises=READ))
    return f


class Text(io.TextIOWrapper):
    def __init__(self, n):
        super().__init__(io.BytesIO())
        self.n = n


M.email = NS(message=email.message, **{n: parse(n) for n in ("message_from_bytes", "message_from_string", "message_from_file", "message_from_binary_file")})
M.time = NS(time=lambda: step("now", make=lambda: S.rng.randrange(99), raises=READ), gmtime=lambda *a: step("gmtime", ints=[1, a[0]] if a else [0], make=lambda: S.rng.randrange(9), raises=("OverflowError", "ValueError")),
            asctime=lambda c: U(step("asctime", ints=[c], make=lambda: T(S.rng.choice(["Thu Jan  1 00:00:05 1970", "x"])), raises=("ValueError",))), strptime=lambda t, f: step("strptime", [t, f], make=lambda: S.rng.randrange(9), raises=("ValueError", "ValueError", "OverflowError", "KeyboardInterrupt")))
M.calendar = NS(timegm=lambda c: step("timegm", ints=[c], make=lambda: S.rng.randrange(99), raises=("OverflowError", "TypeError")))
M.float = lambda d: step("float", ints=[d], make=lambda: d + S.rng.randrange(2), raises=("ValueError", "UnicodeError", "OverflowError", "TypeError"))


class Odd:
    """An object that is no text; it is known by its number. Whether it has `read` is a step."""

    def __init__(self, n):
        self.n = n
    __eq__ = lambda s, o: type(o) is Odd and s.n == o.n
    __hash__ = lambda s: s.n

    def __getattr__(self, name):
        if name != "read" or not step("hasread", ints=[self.n], make=lambda: S.rng.random() < .7, raises=("OSError", "KeyboardInterrupt")):
            raise AttributeError(name)


ODD = str(Odd)
item = lambda x: x if type(x) is str else Odd(x)
itemj = lambda x: T(x) if type(x) is str else [T(ODD), x.n if type(x) is Odd else x]


def hv(j):
    if len(j) == 3 and j[2] is None:
        return Header(U(j[1]), charset=email.charset.UNKNOWN8BIT, header_name=U(j[0]))
    return U(j)


def hvj(v):
    return [T(v.of[0]), T(v.of[1]), None] if type(v) is Header else T(v)


def fill(m, j):
    m._headers, m._unixfrom, m._payload = [(U(k), hv(v)) for k, v in j[0]], None if j[1] is None else U(j[1]), j[2] or None
    return m


def basej(m):
    return [[[T(k), hvj(v)] for k, v in m._headers], None if m._unixfrom is None else T(m._unixfrom), m._payload or 0]


def msgj(m):
    k = KIND[type(m)]
    more = {"plain": lambda: [], "maildir": lambda: [T(m._subdir), T(m._info), m._date], "mbox": lambda: [T(m._from)], "mh": lambda: [[itemj(x) for x in m._sequences]],
            "babyl": lambda: [[itemj(x) for x in m._labels], basej(m._visible)]}[k]()
    own = {"plain": [], "maildir": ["_subdir", "_info", "_date"], "mbox": ["_from"], "mh": ["_sequences"], "babyl": ["_labels", "_visible"]}[k]
    assert set(m.__dict__) == set(E().__dict__) | set(own), m.__dict__
    return [k, basej(m)] + more


def build(j):
    k = j[0]
    m = fill(CLS[k][len(j[1][0]) % len(CLS[k])].__new__(CLS[k][len(j[1][0]) % len(CLS[k])]), j[1])
    for n, v in E().__dict__.items():
        m.__dict__.setdefault(n, v)
    un = lambda x: Odd(x[1]) if len(x) == 2 and type(x[0]) is list else U(x)
    if k == "maildir":
        m._subdir, m._info, m._date = U(j[2]), U(j[3]), j[4]
    elif k == "mbox":
        m._from = U(j[2])
    elif k == "mh":
        m._sequences = [un(x) for x in j[2]]
    elif k == "babyl":
        m._labels, m._visible = [un(x) for x in j[2]], fill(M.Message.__new__(M.Message), j[3])
        for n, v in E().__dict__.items():
            m._visible.__dict__.setdefault(n, v)
    return m


def src(j):
    k = j[0]
    if k == "email":
        return fill(E(), j[1])
    if k == "msg":
        return build(j[1])
    return {"bytes": lambda: bytes(j[1]), "str": lambda: U(j[1]), "text": lambda: Text(j[1]), "none": lambda: None, "obj": lambda: Odd(j[2])}[k]()


class New(list):
    """The identities of the objects that `Message(...)` makes in `get_visible`"""
    on = False


NEW = New()


def new(cls, *a):
    if NEW.on:
        NEW.on = False  # the next one is the copy that `Message.__init__` makes of its argument
        NEW.append(step("new", make=lambda: S.rng.randrange(1, 9), raises=("OSError", "KeyboardInterrupt")))
    return object.__new__(cls)


M.Message.__new__ = new


def op(m, o):
    n, a = o[0], o[1:]
    un = lambda x: Odd(x[1]) if len(x) == 2 and type(x[0]) is list else U(x)
    if n == "become":
        return m._become_message(fill(E(), a[0]))
    if n == "tell":
        return build(a[0])._explain_to(m)
    if n == "tellother":
        return m._explain_to(Odd(1))
    if n in ("set_subdir", "set_flags", "add_flag", "remove_flag"):
        return getattr(m, n)(U(a[0]))
    if n == "set_date":
        return m.set_date(a[0])
    if n == "set_info":
        return m.set_info(Odd(1) if len(a[0]) == 1 and type(a[0][0]) is list else U(a[0]))
    if n == "set_from":
        return m.set_from(U(a[0]), a[1]) if a[1] is not None else m.set_from(U(a[0]))
    if n in ("add_sequence", "remove_sequence", "add_label", "remove_label"):
        return getattr(m, n)(un(a[0]))
    if n in ("set_sequences", "set_labels"):
        return getattr(m, n)(None if a[0] is None else iter([un(x) for x in a[0]]))
    if n == "set_visible":
        return m.set_visible(src(a[0]))
    if n == "update_visible":
        return m.update_visible()
    NEW.on = n == "get_visible"
    try:
        r = getattr(m, n)()
    finally:
        NEW.on = False
    if n in ("get_sequences", "get_labels"):
        assert r is not getattr(m, "_" + n[4:])
        return [itemj(x) for x in r]
    if n == "get_visible":
        assert type(r) is M.Message
        return [0 if r is m._visible else NEW.pop(), msgj(r)]
    return T(r) if type(r) is str else r


def call(c):
    S.log = []

    def go():
        m = CLS[c["kind"]][len(c["ops"]) % len(CLS[c["kind"]])](src(c["src"]))
        r = [msgj(m)]
        for o in c["ops"]:
            r.append([outcome(lambda: op(m, o)), msgj(m)])
        return r
    return [outcome(go), S.log]


FLAGS = "RODFASTPX\ud800é"
flags = lambda r: "".join(r.choice(FLAGS[:9] if r.random() < .97 else FLAGS) for _ in range(r.choice([0, 1, 2, 3, 6])))


def base(r):
    names = ["Status", "status", "X-Status", "X-STATUS", "Subject", "subject", "To", "From", "Date", "CC", "Reply-To", "X", "a b", "é"]
    val = lambda: T(flags(r)) if r.random() < .8 else T(r.choice(["\udc80", "hello", ""])) if r.random() < .9 else [T("Subject"), T("\udc81"), None]
    return [[[T(r.choice(names[:4] if r.random() < .4 else names)), val()] for _ in range(r.choice([0, 1, 2, 4]))], r.choice([None, None, T("From me  Thu Jan  1 00:00:05 1970"), T("From"), T("From "), T("x")]), r.randrange(5)]


def items(r):
    return [r.choice([lambda: T(r.choice(["unseen", "replied", "flagged", "answered", "deleted", "forwarded", "resent", "x"]))] * 12 + [lambda: [T(ODD), r.randrange(2)]])() for _ in range(r.choice([0, 1, 2, 4]))]


def msg(r):
    k = r.choice(["plain", "maildir", "maildir", "mbox", "mbox", "mh", "babyl"])
    return [k, base(r)] + {"plain": lambda: [], "maildir": lambda: [T(r.choice(["new", "cur", "cur"] + ["tmp"] * (r.random() < .1))), T(r.choice(["", "2,", "2," + flags(r), "2," + flags(r), "1,x", "2"])), r.randrange(99)],
                           "mbox": lambda: [T(r.choice(["", "MAILER-DAEMON Thu Jan  1 00:00:05 1970", "a b", " a  b c\td e f\u3000g "]))], "mh": lambda: [items(r)], "babyl": lambda: [items(r), base(r)]}[k]()


def source(r):
    return r.choice([lambda: ["msg", msg(r)]] * 5 + [lambda: ["email", base(r)]] * 2 + [lambda: r.choice([["bytes", [r.randrange(256) for _ in range(r.randrange(3))]], ["str", T(r.choice(["", "a", "\u0416", "To: x\n"]))], ["text", r.randrange(9)], ["obj", T(ODD), r.randrange(9)], ["obj", T(ODD), r.randrange(9)]]), lambda: ["none"]])()


def gen_case(r):
    k = r.choice(["plain", "maildir", "maildir", "mbox", "mbox", "mbox", "mh", "babyl", "babyl"])
    text = lambda: T(flags(r))
    one = lambda: (items(r) + [T("unseen")])[0]
    own = {"plain": [], "maildir": [lambda: ["get_subdir"], lambda: ["set_subdir", T(r.choice(["new", "cur", "tmp", ""]))], lambda: ["get_info"], lambda: ["set_info", r.choice([T("2,FS"), T(""), T("1,"), [T(ODD)]])], lambda: ["get_date"], lambda: ["set_date", r.randrange(99)]],
           "mbox": [lambda: ["get_from"], lambda: ["set_from", T("me"), r.choice([None, True, 3])]],
           "mh": [lambda: ["get_sequences"], lambda: ["set_sequences", r.choice([None, items(r), items(r)])], lambda: ["add_sequence", one()], lambda: ["remove_sequence", one()]],
           "babyl": [lambda: ["get_labels"], lambda: ["set_labels", r.choice([None, items(r), items(r)])], lambda: ["add_label", one()], lambda: ["remove_label", one()], lambda: ["get_visible"], lambda: ["set_visible", source(r)], lambda: ["update_visible"], lambda: ["update_visible"]]}[k]
    if k in ("maildir", "mbox"):
        own = own + [lambda: ["get_flags"], lambda: ["set_flags", text()], lambda: ["add_flag", text()], lambda: ["remove_flag", text()]]
    own = own + [lambda: ["become", base(r)], lambda: ["tell", msg(r)], lambda: ["tell", msg(r)], lambda: ["tellother", T(ODD)] if r.random() < .3 else ["tell", msg(r)]]
    c = {"mod": "textlibs", "fn": "mb.msg", "kind": k, "src": source(r), "ops": [r.choice(own)() for _ in range(r.randrange(6))]}
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .03, .15]), None, []
    F.G.nxt = F.new
    try:
        call(c)
    except SystemExit:
        return None
    finally:
        F.G.nxt = F.REAL
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
