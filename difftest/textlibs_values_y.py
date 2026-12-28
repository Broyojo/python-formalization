"""Differential test: more bodies of the text libraries run in the world of values, as difftest/textlibs_values_x.py.

Each case calls the function of CPython directly, on real objects, and the mirrored body on
the same values. An exception is compared with its class and its arguments; a
UnicodeDecodeError, whose arguments are five, with its class and its text.

Usage: python3 difftest/textlibs_values_y.py --cases 20000 --seed 1
"""

import codecs
import datetime as DT
import email._parseaddr as P
import email.utils as U
import sys

import common
import textlibs_values_x as X
from textlibs_values_v import case, text

# email._parseaddr

PIECES = ["a", "b.c", "@", "@", "a@b", "a@b", ",", ", ", ":", ";", "<", ">", "<a@b>", "A B <c@d>", "(x)", "(a(b)c)", "(", ")", "\"q\"", "\"q\\\"r\"", "\"", "\\", ".", " . ", "[", "]", "[1.2]", "[a\\]b]", " ", "\t", "\r\n ", "\n", "\r", "g: a@b, c@d;",
          "g:;", "<@x,@y:a@b>", "<@x>", "<>", "\u00e9", "\u00a0", "\u2003", "\x00", "$", "x y", "a (c) @ (d) b", "a@b@c", "a@b.c."]


def field(rng, most=8):
    if rng.random() < 0.15:
        return text(rng, 14, "ab@<>(),:;.\\\"[] \t\r\n\u00e9")
    return "".join(rng.choice(PIECES) for _ in range(rng.randrange(most)))


METHODS = ["gotonext", "getaddrlist", "getaddress", "getrouteaddr", "getaddrspec", "getdomain", "getdelimited", "getquote", "getcomment", "getdomainliteral", "getatom", "getphraselist"]
OPENS = {"getquote": '"', "getcomment": "(", "getdomainliteral": "[", "getrouteaddr": "<"}


def addr(rng):
    name = rng.choice(METHODS)
    f = field(rng)
    args = []
    if name == "getdelimited":
        b = rng.choice('"([<a')
        args = [b, rng.choice(['"\r', ")\r", "]\r", ">", "", "(", "ab", "\\"])] + rng.choice([[], [True], [False]])
        if rng.random() < 0.8:
            f = b + f
    elif name == "getatom" and rng.random() < 0.6:
        args = [rng.choice(["", " ", ".", "@,", None, "()<>@,:;\"[] \t\r\n", "a"])]
    elif name in OPENS and rng.random() < 0.8:
        f = OPENS[name] + f
    pos = rng.choice([0, 0, 0, 0, len(f), rng.randrange(len(f) + 1), len(f) + 2])
    p = P.AddrlistClass(f)
    p.pos = pos
    com = [rng.choice(["x", "", "y z"]) for _ in range(rng.choice([0, 0, 1, 2]))]
    p.commentlist = list(com)

    def go():
        v = getattr(p, name)(*args)
        return (v, p.pos, list(p.commentlist))
    return case([f, pos, com] + args, go, x=[name])


# email.utils


def getaddresses(rng):
    strict = rng.random() < 0.6
    l = [field(rng, 6) for _ in range(rng.choice([0, 1, 1, 2, 3, 4]))]
    return case([l, strict], lambda: U.getaddresses(l, strict=strict))


def todatetime(rng):
    y, m, d = rng.choice([1, 49, 50, 68, 69, 99, 100, 999, 1900, 1999, 2000, 2024, 9999, 0, 10000, 2**31, rng.randrange(1, 10000)]), rng.randrange(1, 13), rng.choice([1, 28, 29, 30, 31, 0, 32, rng.randrange(1, 29)])
    h, mi, s = rng.choice([0, 23, 24, 12, rng.randrange(24)]), rng.choice([0, 59, 60, rng.randrange(60)]), rng.choice([0, 59, 60, 61, rng.randrange(60)])
    zone = rng.choice(["", "-0000", "+0000", "GMT", "UT", "EST", "PDT", "Z", "+0100", "-0130", "+2359", "-2359", "+2400", "-2400", "+9999", "-9999", "+99999999999999", "+00000000001", "x", "+1", "-1", "0530", "(c)",
                       "%+05d" % rng.randrange(-2400, 2401)])
    if rng.random() < 0.3 and 1 <= y <= 9999 and h < 24 and mi < 60 and s < 60 and 1 <= d <= 28:
        off = rng.choice([None, 0, rng.randrange(-1439, 1440)])
        t = U.format_datetime(DT.datetime(y, m, d, h, mi, s, tzinfo=None if off is None else DT.timezone(DT.timedelta(minutes=off))))
    else:
        month = rng.choice(["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][m - 1:m] * 6 + ["february", "Foo", str(m)])
        clock = rng.choice(["%02d:%02d:%02d" % (h, mi, s)] * 6 + ["%d:%d" % (h, mi), "%d.%d.%d" % (h, mi, s), "%d" % h, "", "%d:%d:%d:1" % (h, mi, s), "12345678901:0:0"])
        t = rng.choice(["%s%d %s %s %s %s", "%s%d-%s-%s %s %s", "%s%d  %s %s %s %s "]) % (rng.choice(["", "", "Mon, ", "Fri,", "Mon "]), d, month, rng.choice([str(y), "%02d" % (y % 100), "%04d" % y]), clock, zone)
        if rng.random() < 0.1:
            t = rng.choice(["", " ", "x", ",", "Mon", "1 2 3", "1 Jan 2000", text(rng, 9), t[:rng.randrange(len(t) + 1)]])

    def go():
        r = U.parsedate_to_datetime(t)
        return ((r.replace(tzinfo=None) - DT.datetime(1970, 1, 1)) // DT.timedelta(seconds=1), None if r.tzinfo is None else r.utcoffset() // DT.timedelta(seconds=1))
    return case([t], go)


def value(rng):
    return rng.choice(["x", "", "\"q r\"", "<a>", "a\"b", "\\", "\"a\\\"b\\\\\"", "%41", "%e9%", "%4", "%zz%20", "us-ascii'en'x", "utf-8''%e2%82%ac", "'", "''", "'''", "\"us'en'%22\"", "\u00e9", text(rng, 9, "%4aF'\"\\<> \u20ac")])


def params(rng):
    names = ["a", "n", "n", "n", "\u00e9", "a_1", "", "a-b", "\u0660"]
    ends = ["", "", "*", "*0", "*1", "*2", "*10", "*0*", "*1*", "*2*", "*3*", "*10*", "*01", "*\u0663", "**", "*x", "*1\n", "*1*\n", "*0*\n", "\n", "* ", "*\n", "*-1", "*1**"]
    l = [(rng.choice(names) + rng.choice(ends), value(rng)) for _ in range(rng.choice([1, 2, 3, 4, 5, 6, 9]))]
    return case([l], lambda: U.decode_params(list(l)))


class UnicodeDecodeError_(Exception):
    pass


UnicodeDecodeError_.__name__ = "UnicodeDecodeError"


def collapse(rng):
    t = rng.choice([value(rng), text(rng, 8, "a\"<>\u00e9\u00ff\u0100\u20ac\uffff\U00010000\U0010ffff\\u'")])
    errors, fallback = rng.choice([("replace", "us-ascii")] * 3 + [("strict", "utf-8"), ("ignore", "latin-1"), ("bogus", "us-ascii"), ("strict", "x-no"), ("replace", "utf-16")])
    charset = rng.choice([None, "us-ascii", "utf-8", "latin-1", "x-no", "", "a\0b", "utf-16-le", "raw-unicode-escape", "rot13", "\u00e9"])
    if rng.random() < 0.2:
        v = t
    else:
        v = (charset, rng.choice([None, "en", ""]), t)
    c = fallback if charset is None else charset
    raw = t.encode("raw-unicode-escape")

    def plain(go):
        def run():
            try:
                return go()
            except UnicodeDecodeError as e:
                raise UnicodeDecodeError_(str(e)) from None
        return run

    def tried(go):
        try:
            return plain(go)()
        except Exception as e:
            return shown(e)

    def shown(e):
        kind = type(type(e).__name__, (Exception,), {})
        return kind(str(e))

    look = tried(lambda: codecs.lookup(c) and "")
    dec = tried(lambda: str(raw, c, errors)) if look == "" else ""
    use = (lambda: U.collapse_rfc2231_value(v)) if (errors, fallback) == ("replace", "us-ascii") else (lambda: U.collapse_rfc2231_value(v, errors, fallback))
    return case([v, errors, fallback], plain(use), x=[look, raw, c, errors, dec])


GEN = {"addr": addr, "getaddresses": getaddresses, "todatetime": todatetime, "params": params, "collapse": collapse}


def gen_case(rng):
    fn = rng.choice(X.ONLY or list(GEN))
    return {"mod": "textlibs", "fn": "rty." + fn, **GEN[fn](rng)}


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
