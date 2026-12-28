"""Differential test: get_parameter, get_qcontent, get_bare_quoted_string, get_dtext, get_no_fold_literal, get_section, parse_mime_version, get_msg_id, parse_message_id and parse_message_ids of
email._header_value_parser, and the parse methods of MIMEVersionHeader, UnstructuredHeader, ContentTransferEncodingHeader, ContentTypeHeader, ContentDispositionHeader, MessageIDHeader and ReferencesHeader,
decode_header on texts and on Header objects, Header.encode, Compat32._fold, Message.set_charset, FeedParser._parsegen, Address(), AddressHeader.value_parser, AddressHeader.parse on texts and on Address and Group objects, DateHeader.parse on texts, None and datetimes, parse_content_type_header, parse_content_disposition_header, parse_mime_parameters, TokenList.startswith_fws, and display_name and value of DisplayName.

Token, rest, defects, attributes and exceptions are compared, for texts made for each function. The kwds are compared in their order,
with defects that were there before. The bodies are in lean/PyLean/TextLibs/EmailMime.lean, EmailLex.lean, Em/HvMime.lean, Em/HvMsg.lean, Em/HvAddr.lean, Em/HvQuo.lean, Em/HvDisp.lean, Em/HvParam.lean, Em/HvAddrHd.lean and Em/HvDate.lean.
The outcome of get_parameter for the forms of RFC 2045 and 2231 is also compared with FormLaw of Em/GetParW.lean, here on the interpreter;
so is the outcome of decode_header for encoded words with ReadBack of Em/DecHeadW.lean, and that of Header.encode for one chunk with the text that was given.

Usage: python3 difftest/textlibs_email_hv.py --cases 20000 --seed 1
"""

import io
import ast
import datetime
import sys

import common
from email import _policybase, base64mime, charset, errors, feedparser, header, headerregistry, message, quoprimime, utils

import textlibs_diff as T

sys.setrecursionlimit(5000)
A = T.EmailArea
CF = [" ", "\t", "(c)", " (a\\)b) ", "(", "(x(y)) ", "  ", " \x0b", " \n"]
LEX = ["a", "b", "\\", "\\\\", '\\"', "\\ ", '"', "[", "]", "\\]", " ", "\t", "\x00", "\x7f", "\n", "\udc80", "é", "@", "z."]
NUM = ["1", "0", "10", "01", "007", "²", "٣", "1²", "x", "-1", "", "", "12a", "9" * 20, "1", "0"]
MSG = ["<", ">", "@", "a", "b.c", "[1.2]", "[", "]", "(c)", " ", ",", "a@b", "<a@b>", "<a.b@[x]>", '"q"', "a .b", "=?utf-8?q?b?=", "<a@b", "<a>", "x"]
REST = [' filename="x.pdf"', ' "x"', " .", " .a", " @ (c)", " (c)", ' "a" "b', " (c).", '"x"; a="b"', " . ; a=b", " , ;", ' =?utf-8?q?b?= "c"']
CTE = ["7bit", "base64", "Quoted-Printable", ";", " ", "(c)", "x y", "a;b", "=", "é", "\x00", ",", '"q"', "="]

QUO = ["a", " ", "  ", "\t \x0b", "=?utf-8?q?b?=", "=?utf-8?q?b?=", "=?utf-8?b?YQ==?=", "=?u", "=?x?q?a?=", '\\"', "=?utf-8?q?c d?=", "\\"]


def cf(r):
    return r.choice(CF) if r.random() < 0.3 else ""


def number(r):
    x = r.random()
    return "1" * r.choice([640, 4300, 4301]) if x < 0.01 else r.choice(NUM)


PART = ["utf-8", "x", "a b", "", "'", "''", "utf-8''b", "us'en'c d", "'en'e", "%41", "u'", "a%20'x'", "(c)", " ", "\\\"", "\\", "@", ";", "é", "\udc80", "\t", "=", "*", "u'(c)'b", "a (c)'d'e", '"', "=?utf-8?q?b?="]


def parameter(r):
    """name, section, `*`, `=`, and a value of any kind; each may be missing"""
    v = cf(r) + r.choice(["a", "name", "a%", "é", "\udc80", "", "a"]) + cf(r)
    if r.random() < 0.6:
        v += "*" + r.choice(["", "", "0", "0", "1", "2", number(r)]) + r.choice(["", "*", "*", "*"])
    v += r.choice(["=", "=", "=", "=", "=", "=", "", "x"]) + cf(r)
    body = "".join(r.choice(PART) for _ in range(r.randint(0, 3)))
    x = r.random()
    v += f'"{body}"' if x < 0.4 else f'"{body}' if x < 0.45 else body
    return v + r.choice(["", "", cf(r), ";", "; b=c", " x", "'", "'l'z", '"q"'])


NAMES, VALS = "abz-_.!#$&+^`{|}~09", "abz-_.!#$&+^`{|}~09%"


def forms(r):
    """FormLaw of Em/GetParW.lean, on the interpreter: the texts, and what each must give"""
    P = T.HVP
    m = "".join(r.choice(NAMES) for _ in range(r.randint(1, 4)))
    x = "".join(r.choice(VALS) for _ in range(r.randint(1, 5)))
    cs, lg = ("".join(r.choice(NAMES) for _ in range(r.choice([0, 0, 1, 3]))) for _ in range(2))
    d = r.choice(["0", "00", "1", "7", "10", "01", "9" * 50])
    end = r.choice(["", ";", "; b=c", ";;"])
    q = '"' + r.choice(["", "a b", "x;y", 'c\\"d', "é"]) + '"'
    first = int(d) == 0
    delims = ["RFC2231-delimiter"] + ["attrtext"] * bool(lg) + ["RFC2231-delimiter"]
    ini = ["attribute"] * bool(cs) + delims + ["value"]
    want = [(f"{m}={x}", ["value"], x, None, None, 0, False), (f"{m}={q}", ["value"], q, None, None, 0, False), (f"{m}*={cs}'{lg}'{x}", ["star"] + ini, x, cs, lg, 0, True),
            (f"{m}*{d}={x}", ["section", "value"], x, None, None, int(d), False),
            (f"{m}*{d}*={cs}'{lg}'{x}" if first else f"{m}*{d}*={x}", ["section", "star"] + (ini if first else ["value"]), x, cs if first else None, lg if first else None, int(d), True)]
    for v, tys, val, c, l, num, ext in want:
        p, rest = P.get_parameter(v + end)
        sec = [t for t in tys if t == "section"]
        marks = sec + ["extended-parameter-marker"] * ("star" in tys)
        assert [t.token_type for t in p] == ["attribute"] + marks + ["parameter-separator"] + [t for t in tys if t not in ("section", "star")], v
        assert rest == end and str(p) == v and str(p[-1]) == val and not p.defects, v
        assert (p.section_number, p.extended, p.sectioned, p.charset, getattr(p, "lang", None)) == (num, ext, bool(sec), c or "us-ascii", l or None), v
    p, rest = P.get_parameter(m + end)
    assert [t.token_type for t in p] == ["attribute"] and rest == end and [str(e) for e in p.defects] == [f"Parameter contains name ({m}) but no value"]


def text(r, fn):
    if r.random() < 0.15:
        return T.email_text(r, r.choice([3, 6, 10]))
    if fn in ("get_qcontent", "get_dtext", "get_no_fold_literal"):
        return ("[" if fn == "get_no_fold_literal" and r.random() < 0.9 else "") + "".join(r.choice(LEX if r.random() < 0.6 else LEX[:2]) for _ in range(r.randint(0, 9))) + r.choice(["", "", "]"])
    if fn == "get_bare_quoted_string":
        return ('"' if r.random() < 0.95 else "") + "".join(r.choice(QUO if r.random() < 0.7 else LEX) for _ in range(r.randint(0, 7))) + r.choice(['"', '"', '" x', ""])
    if fn == "get_section":
        return ("*" if r.random() < 0.9 else "") + "".join(number(r) for _ in range(r.randint(1, 2))) + r.choice(["", "=x", "*=x", " "])
    if fn in ("parse_mime_version", "emh.mv"):
        return cf(r) + number(r) + cf(r) + ("." if r.random() < 0.8 else "") + cf(r) + number(r) + cf(r) + r.choice(["", "", "", ".1", "x", " y"])
    if fn == "get_parameter":
        return parameter(r)
    if fn == "parse_mime_parameters":
        return "".join((r.choice([T.emp_param(r), T.emp_param(r), "", " ", "(c) ", "@x", " x y", "a=b c", "a=b (c)", "(", '"q;r"', "a=\"b;c\"", "=?utf-8?q?b?=", ".a", "\udc80", "a*=b'c"]) + r.choice([";", ";", "; ", "", " ;"])) for _ in range(r.randint(0, 5)))
    if fn in ("emh.ct", "emh.cd") and r.random() < 0.8:
        v = cf(r) + r.choice(["text/plain", "Attachment", "a/b", "x"]) + cf(r) + ";" + r.choice(["; ", ";", " ; "]).join(T.emp_param(r) for _ in range(r.randint(1, 4)))
        x = r.random()
        return v if x > 0.2 else v.replace(r.choice("abxyn1="), r.choice(["\udcc3\udca9", "\ud800", "\udc80", "\udfff\ud801", "A", "\u212a"]), r.choice([1, 9]))
    if fn in ("emh.ct", "emh.cd", "parse_content_type_header", "parse_content_disposition_header"):
        good = ["text", "Plain", " a ", "(c)b", "x-Y"]
        v = r.choice(good) + ("/" + r.choice(good) if r.random() < 0.8 else "") + (r.choice(REST) if r.random() < 0.3 else "")
        for _ in range(r.randint(0, 3)):
            v += r.choice(["; a=b", ";a*=u''b", ';c="d e"', ";", "@", " x", "/", "=?utf-8?q?b?=", ",y", "; q", ";a*1=b;a*0=c", "\"", "\udc80"])
        return v if r.random() < 0.8 else "".join(r.choice(CTE + ["/", "a"]) for _ in range(r.randint(0, 6)))
    if fn == "emh.cte":
        return cf(r) + "".join(r.choice(CTE if r.random() < 0.6 else CTE[:3]) for _ in range(r.randint(0, 3))) + (r.choice(REST) if r.random() < 0.3 else cf(r))
    if fn == "emh.un":
        return "".join(r.choice(LEX + MSG) for _ in range(r.randint(0, 8)))
    if r.random() < 0.4:
        return cf(r) + "<" + r.choice(["a", "b.c", '"q"', "a .b", "", "a."]) + r.choice(["@", "@", "@", ""]) + r.choice(["b", "b.c", "[1.2]", "[ 1]", "[1", "b .c", "[1 ]", "", "(c)b"]) + r.choice([">", ">", ">", ""]) + cf(r) + r.choice(["", "", ",", "x", "<a@b>"])
    return "".join(r.choice(MSG) for _ in range(r.randint(0, 6)))


LEXERS = ["get_parameter", "get_parameter", "get_parameter", "get_qcontent", "get_bare_quoted_string", "get_bare_quoted_string", "get_dtext", "get_no_fold_literal", "get_section", "parse_mime_version", "get_msg_id", "parse_message_id", "parse_message_ids", "parse_content_type_header", "parse_content_disposition_header", "parse_mime_parameters", "parse_mime_parameters"]
CLS = {"emh.mv": headerregistry.MIMEVersionHeader, "emh.un": headerregistry.UnstructuredHeader, "emh.cte": headerregistry.ContentTransferEncodingHeader,
       "emh.mid": headerregistry.MessageIDHeader, "emh.ct": headerregistry.ContentTypeHeader, "emh.cd": headerregistry.ContentDispositionHeader, "emh.ref": headerregistry.ReferencesHeader}


def kwds(fn, v, d0):
    kw = {"defects": [errors.HeaderDefect(m) for m in d0]}
    exc = None
    try:
        CLS[fn].parse(v, kw)
    except Exception as e:
        exc = T.email_exc_j(e)

    def enc(k, x):
        if k == "params":
            return [[T.cps(a), T.cps(b)] for a, b in x.items()]
        if k == "defects":
            return [T.email_defect_j(d) for d in x]
        if x is None:
            return None
        return T.email_tok_j(x) if k == "parse_tree" else T.email_av(x)["s"] if isinstance(x, str) else T.email_av(x)
    return {"ok": [[[k, enc(k, x)] for k, x in kw.items()], exc]}


SPEC = ["a", "b.c", "@", "@", "d", "[1.2]", "[ 1", '"q r"', "(c)", " ", ">", "<", ".", "\x0b", "\x01", "é", ",", "=?utf-8?q?b?=", "\\", "a@b", "x.y@z.w"]


def address(args):
    try:
        a = headerregistry.Address(*args)
        return {"ok": [None if x is None else T.cps(x) for x in (a.display_name, a.username, a.domain)]}
    except (errors.MessageError, ValueError, TypeError, IndexError, AttributeError, UnboundLocalError) as e:
        return {"ok": [T.email_exc_j(e)]}


def tree(r, depth):
    if depth and r.random() < 0.6:
        kids = [tree(r, depth - 1) for _ in range(r.choice([0, 1, 1, 2, 3]))]
        return ["L", [k[0] for k in kids]], T.HVP.TokenList([k[1] for k in kids])
    c, cls = r.choice([("val", T.HVP.ValueTerminal), ("ws", T.HVP.WhiteSpaceTerminal), ("ws", T.HVP.WhiteSpaceTerminal), ("ewws", T.HVP.EWWhiteSpaceTerminal)])
    t = r.choice(["", " ", "\t a", "a ", "\n", "x"])
    return [c, T.cps(t)], cls(t, "t")


def starts(r):
    j, x = tree(r, r.randint(0, 4))
    try:
        got = x.startswith_fws()
        out = got if isinstance(got, bool) else ["self", T.cps(str(got))]
    except IndexError as e:
        out = T.email_exc_j(e)
    return {"mod": "textlibs", "fn": "emh.sw", "v": [], "maxd": 4300, "d0": [], "dec": [], "tree": j, "_py": {"ok": out}}


NAME = ["a", "b", " ", "(c)", "(c) ", ".", '"q r"', '"q\\"s"', '""', " ", "=?utf-8?q?b?=", '"', "\\", "é", "("]


def outcome(f):
    try:
        return T.cps(f())
    except Exception as e:
        return [T.email_exc_j(e)]


def display(v, name_addr, clear, cut):
    """display_name and value of the DisplayName in v; with its defects cleared, or its first elements cut off"""
    try:
        t = (T.HVP.get_name_addr if name_addr else T.HVP.get_display_name)(v)[0]
    except Exception as e:
        return {"ok": T.email_exc_j(e)}
    if name_addr:
        t = t[0]
    if not isinstance(t, T.HVP.DisplayName):
        return {"ok": None}
    del t[:cut]
    if clear:
        t.defects = []
    return {"ok": [outcome(lambda: t.display_name), outcome(lambda: t.value), True]}


PART = ["", "a", "b.c", "J. X", 'q"r', "x y", "é", ",", "@", "(c)", "\\", "d", "a\udc80", "=?utf-8?q?b?="]


def group_j(g):
    return [None if g.display_name is None else T.cps(g.display_name), [[T.cps(x) for x in (a.display_name, a.username, a.domain)] for a in g.addresses]]


def heads(r):
    """What AddressHeader.parse gets: a text, one object, or an iterable of objects; as JSON and as it is"""
    how = r.choice(["text", "text", "text", "one", "many", "many"])
    if how == "text":
        x = r.random()
        v = "".join(r.choice(A.FRAGS + SPEC) for _ in range(r.randint(0, 8))) if x < 0.5 else r.choice([", ", ",", " , "]).join(r.choice(["a@b", "Foo <a@b>", '"J. X" <a.b@c>', "g: a@b, X <c@d>;", "g:;", "x y", '"a b"@c', "<a@b>", "", "(c) a@[1.2]", "é <a@b>", '"q\\"r": e@f;', "=?utf-8?q?b=0A?= <a@b>", "=?utf-8?q?b?= c: a@b;", "a@b x"]) for _ in range(r.randint(1, 4)))
        return how, [], v, v
    items, objs = [], []
    for _ in range(1 if how == "one" else r.randint(0, 3)):
        parts = [[r.choice(PART if r.random() < 0.6 else PART[:3]) for _ in range(3)] for _ in range(1 if r.random() < 0.5 else r.randint(0, 3))]
        ad = [headerregistry.Address(*p) for p in parts]
        if len(ad) == 1 and r.random() < 0.7:
            items.append(["addr", [T.cps(x) for x in parts[0]]])
            objs.append(ad[0])
        else:
            name = r.choice([None, "g", "", "J. X", "x y", ":"])
            items.append(["group", None if name is None else T.cps(name), [[T.cps(x) for x in p] for p in parts]])
            objs.append(headerregistry.Group(name, r.choice([list, tuple, iter])(ad)) if parts else headerregistry.Group(name))
    return how, items, "", objs[0] if how == "one" else r.choice([list, tuple, iter])(objs)


def head_kwds(value, d0):
    kw = {"defects": [errors.HeaderDefect(m) for m in d0]}
    exc = None
    try:
        headerregistry.AddressHeader.parse(value, kw)
    except Exception as e:
        exc = T.email_exc_j(e)
    enc = {"defects": lambda x: [T.email_defect_j(d) for d in x], "parse_tree": T.email_tok_j, "decoded": T.cps, "groups": lambda x: [group_j(g) for g in x]}
    return {"ok": [[[k, enc[k](x)] for k, x in kw.items()], exc]}


DAYS = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
ZONES = ["-0000", "+0000", "GMT", "UT", "EST", "PDT", "+0100", "-0530", "+2359", "-2359", "+2400", "-2400", "+0060", "+12345", "XYZ", "", "+99999999999999999999", "-0001", "+01:00", "gmt", "Z"]


def date_text(r):
    """A date text: mostly as RFC 5322 has it, with numbers in and out of their ranges, and now and then with a change"""
    y = r.choice([1, 99, 100, 999, 1970, 2000, 2001, 2024, 9999, 10000, 0, 68, 69, r.randint(1, 9999)])
    ys = r.choice(["%04d", "%04d", "%d"]) % y
    d = r.choice([1, 9, 28, 29, 30, 31, 32, 0, r.randint(1, 28), r.randint(1, 28)])
    t = "%02d:%02d" % (r.choice([0, 23, 24, r.randint(0, 23)]), r.choice([0, 59, 60, r.randint(0, 59)])) + (r.choice([":%02d", ":%02d", ".%02d"]) % r.choice([0, 59, 60, r.randint(0, 59)]) if r.random() < 0.7 else "")
    w = [r.choice(["", r.choice(DAYS) + ", ", r.choice(DAYS) + " ", r.choice(DAYS).lower() + ","]) + r.choice(["%d", "%02d"]) % d, r.choice(MONTHS) if r.random() < 0.9 else r.choice(["january", "DEC", "Foo", "Sept"]), ys, t, r.choice(ZONES)]
    if r.random() < 0.1:
        r.shuffle(w)
    if r.random() < 0.1:
        del w[r.randrange(5)]
    v = r.choice([" ", " ", " ", "  ", "-", "\t"]).join(w)
    if r.random() < 0.15:
        k = r.randint(0, len(v))
        v = v[:k] + r.choice(["x", " ", ",", "+", "-", ":", "é", "\n", "(c)", "\u0663", "9" * 20, "\udc80"]) + v[k + r.randint(0, 2):]
    return v


def dates(r):
    """What DateHeader.parse gets: a text, None, or a datetime; as JSON and as it is"""
    x = r.random()
    if x < 0.7:
        v = date_text(r) if x < 0.66 else r.choice(["", " ", "x", "=?utf-8?q?b?="])
        return None, v, v
    if x < 0.72:
        return "none", "", None
    off = r.choice([None, None, 0, 60, -60, 3600, -18000, 19800, 86399, -86399, 1, -1, 3661, r.randint(-86399, 86399)])
    y = r.choice([1, 999, 1970, 2000, 2024, 9999, r.randint(1, 9999)])
    f = [y, r.randint(1, 12), r.randint(1, 28), r.randint(0, 23), r.randint(0, 59), r.randint(0, 59)]
    if r.random() < 0.2:
        f[1:3] = r.choice([[1, 31], [12, 31], [2, 28], [3, 1]])
    tz = None if off is None else r.choice([datetime.timezone.utc, datetime.timezone(datetime.timedelta(0), "x")]) if off == 0 else datetime.timezone(datetime.timedelta(seconds=off))
    return f + [off], "", datetime.datetime(*f, r.choice([0, 0, 5, 999999]), tzinfo=tz)


def date_kwds(value, d0):
    kw = {"defects": [errors.HeaderDefect(m) for m in d0]}
    exc = None
    try:
        headerregistry.DateHeader.parse(value, kw)
    except Exception as e:
        exc = T.email_exc_j(e)

    def when(t):
        if t is None:
            return None
        o = t.utcoffset()
        return [t.year, t.month, t.day, t.hour, t.minute, t.second, None if o is None else o.days * 86400 + o.seconds]
    enc = {"defects": lambda x: [T.email_defect_j(d) for d in x], "parse_tree": T.email_tok_j, "decoded": T.cps, "datetime": when}
    return {"ok": [[[k, enc[k](x)] for k, x in kw.items()], exc]}


DH = ["=?", "?=", "?", "=", "=?utf-8?q?", "=?UTF-8?Q?", "=?utf-8?b?", "=?iso-8859-1?B?", "=?x?z?", "a", "_", "=C3=A9", "=4", "YQ", "YWI=", "YQ==", "YWJj", " ", "  ", "\t", "\n", "\n ", "\r\n ", "\r", "\x0b", "\x1c", "\x85", "\u2028", "\xa0", "\u3000", "\xe9", "\u20ac", "\U0001f600", "\udc80", "b c", "!"]
WORDS = ["=?utf-8?q?a?=", "=?utf-8?b?YWI=?=", "=?Utf-8?Q?=C3=A9_x?=", "=?iso-8859-1?q?=E9?=", "=?u?b?YQ?=", "=?u?q??=", "=?u?b??=", "=?u?q? ?=", "=?u?b?Y?=", "=?\u0130\u212a?q?x?=", "=?a\nb?q?x?=", "=??q?a??="]
CHARSETS = ["utf-8", "iso-8859-1", "us-ascii", "koi8-r", "euc-jp", "unknown-8bit", "utf-16"]


def read_back(r):
    """ReadBack on the interpreter"""
    items, runs = [], []
    t = ""
    for k in range(r.randint(1, 5)):
        cs, d = r.choice(["utf-8", "u", "", "x\xe9 y", "iso-8859-1"]), bytes(r.randrange(256) for _ in range(r.randint(0, 5)))
        if k:
            t += r.choice([" ", "\t ", "\xa0", "\n", "\n ", "\n\t \u3000"])
        if r.random() < 0.5:
            w = quoprimime.header_encode(d, "@@") if d else "=?@@?q??="
        else:
            w = base64mime.header_encode(d, "@@") if d else "=?@@?b??="
        t += w.replace("@@", cs)
        if runs and runs[-1][1] == cs:
            runs[-1] = (runs[-1][0] + d, cs)
        else:
            runs.append((d, cs))
    assert header.decode_header(t) == runs, (t, runs, header.decode_header(t))


def decode(r):
    c = {"mod": "textlibs", "fn": "emh.dh", "v": [], "maxd": 4300, "d0": [], "dec": [], "codec": []}
    if r.random() < 0.3:
        read_back(r)
    if r.random() < 0.25:
        h = header.Header()
        for _ in range(r.randint(0, 4)):
            try:
                h.append("".join(r.choice(["a", "\xe9", " ", "\u20ac", "\udc80", "\u0416", "b"]) for _ in range(r.randint(0, 3))), r.choice(CHARSETS))
            except UnicodeError:
                pass
        if r.random() < 0.3:
            h._chunks.append((r.choice(["\u20ac", "\udc80", "z"]), charset.Charset(r.choice(CHARSETS))))
        c["chunks"] = [[T.cps(s), T.cps(str(k))] for s, k in h._chunks]
        for s, k in h._chunks:
            try:
                o = list(charset._encode(s, str(k)))
            except Exception as e:
                o = repr(e)
            c["codec"].append([T.cps(s), T.cps(str(k)), o])
    else:
        x = r.random()
        h = "".join(r.choice(DH) for _ in range(r.randint(0, 9))) if x < 0.4 else "".join(r.choice(WORDS if r.random() < 0.6 else DH) for _ in range(r.randint(0, 7)))
        c["v"] = T.cps(h)
    try:
        c["_py"] = {"ok": [[["s", T.cps(a)] if type(a) is str else ["b", list(a)], None if b is None else T.cps(b)] for a, b in header.decode_header(h)]}
    except errors.HeaderParseError as e:
        c["_py"] = {"ok": ["HeaderParseError", *e.args]}
    except Exception as e:
        c["_py"] = {"ok": repr(e)}
    return c


PARTS = ["a", "bb", "ccc;", "dd,", " ", "  ", "\t", "eeeeee", "ffffffffffff", "(x)", ")", "\\", "x:", "; ", ", ", "\xa0", "\n", "\n ", "\r\n\t", "\nab:", "\n:", "\x1c", " word", " word", " another"]


def encode(r):
    """Header.encode on actual chunks; what _encode gives is noted"""
    c = {"mod": "textlibs", "fn": "emh.he", "v": [], "maxd": 4300, "d0": [], "dec": []}
    h = header.Header(maxlinelen=r.choice([None, 0, 1, 10, 20, 30, 40, -1]), header_name=r.choice([None, None, "", "Subject", "X" * 25]), continuation_ws=r.choice([" ", " ", " ", "\t", "  ", ""]))
    for _ in range(r.choice([0, 1, 1, 1, 2, 2, 3, 4])):
        cs = r.choice(["us-ascii", "us-ascii", "utf-8", "UTF8", "iso-8859-1", "koi8-r", "euc-jp", "unknown-8bit", "utf-16", "gb2312", "big5"])
        s = "".join(r.choice(PARTS if cs == "us-ascii" or r.random() < 0.6 else ["\xe9", "\u0416", "\u3042", "\udc80", "\U0001f600", "\u4e00\u4e01"]) for _ in range(r.choice([0, 1, 3, 6, 12, 25])))
        try:
            h.append(s, cs)
        except UnicodeError:
            continue
    kw = {}
    if r.random() < 0.6:
        kw["maxlinelen"] = r.choice([None, 0, 1, 8, 12, 20, 30, 40, 76, -5])
    if r.random() < 0.4:
        kw["splitchars"] = r.choice(["", " ", ";", ", ", "\t ;", "a", "\xa0c", ";, \t"])
    if r.random() < 0.3:
        kw["linesep"] = r.choice(["\r\n", "", "\n", "|"])
    henc = lambda k: k.header_encoding
    c["chunks"] = [[T.cps(s), T.cps(str(k)), T.cps(k.get_output_charset()), T.cps(k.output_codec or "us-ascii"), henc(k)] for s, k in h._chunks]
    c["hl"], c["own"], c["ws"], c["splits"], c["max"], c["sep"] = h._headerlen, h._maxlinelen, T.cps(h._continuation_ws), T.cps(kw.get("splitchars", ";, \t")), kw.get("maxlinelen"), T.cps(kw.get("linesep", "\n"))
    tab, orig = {}, charset._encode

    def rec(string, codec):
        try:
            tab[string, codec] = b = orig(string, codec)
        except Exception as e:
            tab[string, codec] = repr(e)
            raise
        return b
    charset._encode = rec
    one = len(h._chunks) == 1 and h._chunks[0]
    try:
        try:
            v = h.encode(**kw)
        except errors.HeaderParseError as e:
            a = "header value appears to contain an embedded header: "
            assert e.args[0].startswith(a)
            v = [ast.literal_eval(e.args[0][len(a):])]
            assert repr(v[0]) == e.args[0][len(a):]
        except UnicodeError as e:
            v, one = e, None
    finally:
        charset._encode = orig
    c["enc"] = [[T.cps(s), T.cps(k), b if type(b) is str else list(b)] for (s, k), b in tab.items()]
    c["_py"] = {"ok": [[[T.cps(s), T.cps(str(k))] for s, k in h._chunks], ["embedded", T.cps(v[0])] if type(v) is list else T.cps(v) if type(v) is str else repr(v)]}
    if one and len(one[0].splitlines()) == 1 and one[0].splitlines()[0] == one[0]:
        x = v[0] if type(v) is list else v
        s, k = one
        if k.header_encoding is None:
            sep = kw.get("linesep", "\n")
            if sep in ("\n", "\r\n", "|"):
                assert x.replace(sep, "") in (s, " " + s), (s, x)
        elif kw.get("linesep", "\n") == "\n" and type(v) is str and h._continuation_ws and k.output_codec not in ("utf-16", "iso-2022-jp", "eucgb2312_cn", "big5_tw"):
            assert header.decode_header(v) == [(orig(s, k.output_codec), k.output_codec)], (s, v)
    return c


def compat_fold(r):
    """Compat32._fold on texts and Header objects"""
    c = {"mod": "textlibs", "fn": "emh.cf", "v": [], "maxd": 4300, "d0": [], "dec": [], "enc": []}
    name, sanitize = r.choice(["Subject", "a", "", "X-Long-Name-Of-A-Header"]), r.random() < 0.6
    p = _policybase.Compat32(max_line_length=r.choice([None, 78, 78, 0, 20, 30, 12, 1, -3]), linesep=r.choice(["\n", "\n", "\r\n", "", "|"]))
    c["name"], c["sanitize"], c["max"], c["sep"] = T.cps(name), sanitize, p.max_line_length, T.cps(p.linesep)
    h = None
    if r.random() < 0.2:
        h = header.Header(maxlinelen=r.choice([None, 10, 30]), header_name=r.choice([None, "Subject"]), continuation_ws=r.choice([" ", "\t"]))
        for _ in range(r.randint(0, 3)):
            try:
                h.append("".join(r.choice(PARTS + ["\xe9", "\u0416", "\udc80"]) for _ in range(r.choice([0, 1, 5, 12]))), r.choice(["us-ascii", "utf-8", "iso-8859-1", "unknown-8bit"]))
            except UnicodeError:
                pass
        c["chunks"] = [[T.cps(s), T.cps(str(k)), T.cps(k.get_output_charset()), T.cps(k.output_codec or "us-ascii"), k.header_encoding] for s, k in h._chunks]
        c["hl"], c["own"], c["ws"] = h._headerlen, h._maxlinelen, T.cps(h._continuation_ws)
        value = h
    else:
        x = r.random()
        more = [] if x < 0.4 else ["\xe9", "\u0416", "\u3042", "\U0001f600"] * 2 if x < 0.6 else ["\udc80", "\udcff", "\udcc3\udca9"] * 3 if x < 0.85 else ["\udc80", "\xe9", "\ud800", "\udfff", "\u0416", "\U0001f600", "\udc7f"]
        value = "".join(r.choice(PARTS + more * 2) for _ in range(r.choice([0, 1, 2, 4, 8, 16, 30])))
        c["v"] = T.cps(value)
    tab, orig = {}, charset._encode

    def rec(string, codec):
        try:
            tab[string, codec] = b = orig(string, codec)
        except Exception as e:
            tab[string, codec] = repr(e)
            raise
        return b
    if h is not None:
        charset._encode = rec
    try:
        out = T.cps(v := p._fold(name, value, sanitize))
    except errors.HeaderParseError as e:
        a = "header value appears to contain an embedded header: "
        out = ["embedded", T.cps(ast.literal_eval(e.args[0][len(a):]))]
    except UnicodeError as e:
        out = [type(e).__name__, str(e)] if h is None else repr(e)
    else:
        if h is None and value and value.splitlines() == [value]:
            body = v[len(name) + 2:len(v) - len(p.linesep)]
            if value.isascii():
                if p.linesep:
                    assert body.replace(p.linesep, "") in (value, " " + value), (value, v)
            elif p.linesep == "\n" and not any(0xd800 <= ord(x) < 0xe000 for x in value):
                assert header.decode_header(body) == [(value.encode(), "utf-8")], (value, v)
            elif p.linesep == "\n" and sanitize:
                assert header.decode_header(body) == [(value.encode("ascii", "surrogateescape"), "unknown-8bit")], (value, v)
    finally:
        charset._encode = orig
    c["enc"] = [[T.cps(s), T.cps(k), b if type(b) is str else list(b)] for (s, k), b in tab.items()]
    c["_py"] = {"ok": [None if h is None else [[T.cps(s), T.cps(str(k))] for s, k in h._chunks], out]}
    return c


CT = ["text/plain", "text/plain; charset=us-ascii", "text/plain; charset=\"x y\"; a=b", "TEXT/html; Charset=utf-8", "text/plain; charset=\"\"", "multipart/mixed; boundary=x", "", "text/plain; charset*=utf-8''%C3%A9; n=1", "a=b; charset=x; charset=y", "text/plain; a*=latin-1'en'%E9", "text/plain; charset=\"utf-8\"", "x; q=\"\\\"\\\\\""]
KNOWN = {"", None, "ascii", "us-ascii", "utf-8", "iso-8859-1", "latin-1"}


def set_charset(r):
    """Message.set_charset; _payload is None, a text or a list of messages"""
    m = message.Message()
    for _ in range(r.choice([0, 0, 1, 2, 3])):
        n = r.choice(["MIME-Version", "mime-version", "Content-Type", "Content-Type", "CONTENT-TYPE", "Content-Transfer-Encoding", "content-transfer-encoding", "Subject"])
        m._headers.append((n, r.choice(CT) if n.lower() == "content-type" else r.choice(["1.0", "7bit", "base64", "x"])))
    x = r.random()
    chars = ["a", "b c", "=", "\n", "\r\n", "x" * 80, " ", "."] + ([] if x < 0.4 else ["\xe9", "\xff"] * 2 if x < 0.55 else ["\u3042", "\u0416", "\u20ac"] * 2 if x < 0.7 else ["\udc80", "\udcff"] * 2 if x < 0.85 else ["\udc80", "\xe9", "\ud800", "\u3042", "\U0001f600"])
    m._payload = None if r.random() < 0.08 else [message.Message() for _ in range(r.randint(0, 2))] if r.random() < 0.1 else "".join(r.choice(chars) for _ in range(r.choice([0, 1, 3, 8, 20])))
    pay = lambda p: None if p is None else len(p) if type(p) is list else T.cps(p)
    prm = m.get_params([], unquote=True)
    if any(type(v) is tuple and v[0] not in KNOWN for _, v in prm):
        return None
    c = {"mod": "textlibs", "fn": "emh.sc", "v": [], "maxd": 4300, "d0": [], "dec": [], "heads": [[T.cps(a), T.cps(b)] for a, b in m._headers], "pay": pay(m._payload)}
    c["prm"] = [[T.cps(k), T.cps(v) if type(v) is str else [None if y is None else T.cps(y) for y in v]] for k, v in prm]
    name = arg = r.choice([None, "us-ascii", "utf-8", "UTF-8", "latin-1", "iso-8859-2", "koi8-r", "euc-jp", "shift_jis", "utf-16", "gb2312", "no-such", 'a"b\\', "\xe9", "iso-2022-jp", "utf-8", "us-ascii"])
    c["cs"] = None
    if name is not None:
        try:
            k = charset.Charset(name)
        except errors.CharsetError as e:
            c["cs"] = str(e)
        else:
            if r.random() < 0.3:
                k.body_encoding = r.choice([None, charset.QP, charset.BASE64])
            if r.random() < 0.1:
                k.output_charset = r.choice(["UTF-8", "latin-1", "us-ascii"])
            if r.random() < 0.8 or k.body_encoding != charset.Charset(name).body_encoding or k.output_charset != charset.Charset(name).output_charset:
                arg = k
            try:
                b = list(m._payload.encode(k.output_charset)) if type(m._payload) is str else None
            except Exception as e:
                b = [type(e).__name__, str(e)]
            c["cs"] = [T.cps(k.input_charset), T.cps(k.get_output_charset()), k.body_encoding, b]
    fresh = not {"mime-version", "content-type", "content-transfer-encoding"} & {a.lower() for a, _ in m._headers}
    old, before = m._payload, list(m._headers)
    try:
        m.set_charset(arg)
        e = None
    except (errors.CharsetError, UnicodeError, LookupError) as x:
        e = [type(x).__name__, str(x)]
    except Exception as x:
        e = [type(x).__name__, str(x)]
    if fresh and e is None and type(old) is str and old and c["cs"] and str(m._charset) == m._charset.get_output_charset().lower():
        try:
            b = old.encode("ascii", "surrogateescape")
        except UnicodeError:
            b = old.encode(m._charset.output_charset) if m._charset.body_encoding else None
        enc = m._charset.body_encoding
        new = [("MIME-Version", "1.0"), ("Content-Type", 'text/plain; charset="%s"' % utils.quote(m._charset.get_output_charset()))]
        assert m._headers[:-1] == before + new
        if enc == charset.BASE64:
            assert m["Content-Transfer-Encoding"] == "base64" and base64mime.decode(m._payload) == b
        elif enc == charset.QP:
            lines = b.decode("latin1").replace("\r\n", "\n").replace("\r", "\n")
            assert m["Content-Transfer-Encoding"] == "quoted-printable" and quoprimime.decode(m._payload) == lines
        else:
            assert m._payload == old and (not old.isascii() or m["Content-Transfer-Encoding"] == "7bit")
    c["_py"] = {"ok": [e, [[T.cps(a), T.cps(b)] for a, b in m._headers], pay(m._payload), None if m._charset is None else T.cps(m._charset.input_charset)]}
    return c


PH = ["Content-Type: multipart/mixed; boundary=a", "Content-Type: multipart/mixed; boundary=\"b c\"", "Content-Type: multipart/digest; boundary=ab", "content-type: multipart/x", "Content-Type: message/rfc822", "Content-Type: message/delivery-status", "Content-Type: message/partial", "Content-Type: text/plain", "Content-Type: x", "Subject: hi", "Content-Transfer-Encoding: base64", "Content-Transfer-Encoding: 8BIT", "content-transfer-encoding: 7Bit", "Content-Transfer-Encoding: Binary", "Content-Transfer-Encoding:", "Content-Transfer-Encoding: 7bit;", "Content-Transfer-Encoding: x\xe9", " more", "\tc: d", "From x y", ": z", "A:", "Content-Type: multipart/mixed; boundary=\"\""]
PB = ["--a", "--a--", "--b c", "--b c--", "--ab", "--ab--", "--a \t", "--a-- ", "--a-", "--", "----", "--a x", "text", "", "", "", " ", "From z", "no head", "a b: c", "\xe9: x"]


def parse_text(r):
    """FeedParser on any text, in any feeds, against the tree that _parsegen makes of its lines"""
    end = r.choice(["\n", "\r\n", "\n", "\r"])
    nl = lambda: end if r.random() < 0.9 else r.choice(["\n", "\r", "\r\n"])
    out = []

    def head():
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            out.append(r.choice(PH))
        if r.random() < 0.9:
            out.append("")

    def entity(depth):
        kind = r.random()
        if kind < 0.5 and depth:
            b, h = r.choice([("a", PH[0]), ("b c", PH[1]), ("ab", PH[2])])
            out.append(h)
            if r.random() < 0.4:
                out.append(r.choice(PH))
            out.append("")
            for _ in range(r.choice([0, 0, 1, 2])):
                out.append(r.choice(PB))
            for _ in range(r.choice([1, 2, 2, 3])):
                out.append("--" + b)
                entity(depth - 1)
            if r.random() < 0.8:
                out.append("--" + b + "--")
            for _ in range(r.choice([0, 0, 1, 2])):
                out.append(r.choice(PB))
        elif kind < 0.65 and depth:
            out.extend([r.choice(PH[4:7]), ""])
            entity(depth - 1)
        else:
            head()
            for _ in range(r.choice([0, 1, 2, 3])):
                out.append(r.choice(PB))
    entity(r.choice([0, 1, 2, 3]))
    if r.random() < 0.2:
        r.shuffle(out)
    text = "".join(x + nl() for x in out)
    if r.random() < 0.4:
        text = text.rstrip("\r\n")
    p = feedparser.FeedParser()
    only = r.random() < 0.1
    if only:
        p._set_headersonly()
    fed, real = [], p._input.pushlines
    p._input.pushlines = lambda ls: (fed.append(list(ls)), real(ls))
    i = 0
    while i < len(text):
        n = r.choice([1, 2, 5, 20, len(text)])
        p.feed(text[i:i + n])
        i += n
    root = p.close()
    assert [x for f in fed for x in f] == list(io.StringIO(text, newline=""))
    if root.defects and type(root.defects[-1]).__name__ == "MultipartInvariantViolationDefect":
        root.defects.pop()
    info = []

    def tree(m):
        dig = m.get_default_type() == "message/rfc822"
        raws = [["raw", T.cps(a), T.cps(b)] for a, b in m._headers]
        cte = m.get("content-transfer-encoding")
        info.append([[dig, raws], T.cps(m.get_content_type()), T.cps(m.get_content_maintype()), None if m.get_boundary() is None else T.cps(m.get_boundary()), None if cte is None else T.cps(str(cte))])
        o = lambda t: None if t is None else T.cps(t)
        u = m.get_unixfrom()
        return [raws, [] if u is None else [["unix", T.cps(u)]], dig, [type(d).__name__ for d in m.defects], [tree(x) for x in m._payload] if type(m._payload) is list else o(m._payload), o(m.preamble), o(m.epilogue)]
    t = tree(root)
    return {"mod": "textlibs", "fn": "emh.pg", "v": [], "maxd": 4300, "d0": [], "dec": [], "lines": [[T.cps(x) for x in f] for f in fed], "info": info, "only": only, "_py": {"ok": t}}


def step(r):
    x = r.random()
    if x < 0.1:
        return decode(r)
    if x < 0.25:
        return encode(r)
    if x < 0.4:
        return compat_fold(r)
    if x < 0.5:
        return set_charset(r)
    if x < 0.65:
        return parse_text(r)
    if r.random() < 0.2:
        forms(r)
    if r.random() < 0.06:
        return starts(r)
    fn = r.choice(LEXERS + list(CLS) * 2 + ["emh.addr", "emh.addr", "emh.addr", "emh.vp", "emh.vp", "emh.ah", "emh.ah", "emh.ah", "emh.date", "emh.date", "emh.date", "emh.dn", "emh.dn", "emh.dn"])
    args = None
    if fn == "emh.addr":
        v = "".join(r.choice(SPEC if r.random() < 0.6 else ["a", "@", "x.y@z.w", "a@b"]) for _ in range(r.randint(0, 5)))
        x = r.random()
        args = [r.choice(["", "N", None, "N M", "a\nb"] if r.random() < 0.2 else ["", "N", None])] + ([r.choice(["", None]), r.choice(["", None])] if x < 0.7 else [r.choice(["", None, "u", "u\r"]), r.choice(["", None, "d", "\n"])])
        args.append(None if x > 0.85 else v + ("\n" if r.random() < 0.03 else ""))
    elif fn == "emh.dn":
        args = [r.random() < 0.4, r.random() < 0.4, r.choice([0, 0, 0, 1])]
        v = "".join(r.choice(NAME if r.random() < 0.7 else NAME[:4]) for _ in range(r.randint(1, 6))) + ("<a@b>" if args[0] or r.random() < 0.2 else "")
    elif fn == "emh.date":
        date, v, value = dates(r)
    elif fn == "emh.ah":
        how, items, v, value = heads(r)
    elif fn == "emh.vp":
        v = "".join(r.choice(A.FRAGS + SPEC) for _ in range(r.randint(0, 8)))
    else:
        v = text(r, fn)
    d0 = r.choice([[], [], ["before"]])
    table, orig, codec, lookup, unquote, last = {}, T._EW.decode, {}, T._codecs.lookup, T._uparse.unquote_to_bytes, [None]

    def u2b(x):
        last[0] = b = unquote(x)
        return b

    def look(cs):
        if last[0] is not None:
            codec[cs, last[0]] = None
        return lookup(cs)

    def rec(s):
        try:
            out = orig(s)
        except (ValueError, KeyError):
            table[s] = {"caught": 0}
            raise
        except Exception as e:
            table[s] = {"raise": [type(e).__name__, T.cps(str(e))]}
            raise
        table[s] = {"ok": [T.cps(out[0]), T.cps(out[1]), T.cps(out[2]), [T.email_defect_j(d) for d in out[3]]]}
        return out
    c = {"mod": "textlibs", "fn": fn if fn in CLS else "email." + fn, "v": T.cps(v), "maxd": 4300, "d0": [T.cps(d) for d in d0]}
    T._EW.decode = rec
    if fn in ("emh.ct", "emh.cd"):
        T._codecs.lookup, T._uparse.unquote_to_bytes = look, u2b
    try:
        if fn == "emh.addr":
            c["fn"] = fn
            c["args"] = [None if x is None else T.cps(x) for x in args]
            c["_py"] = address(args)
        elif fn == "emh.dn":
            c["fn"] = fn
            c["how"] = args
            c["_py"] = display(v, *args)
        elif fn == "emh.date":
            c["fn"], c["date"] = fn, date
            c["_py"] = date_kwds(value, d0)
        elif fn == "emh.ah":
            c["fn"], c["how"], c["items"] = fn, how, items
            c["_py"] = head_kwds(value, d0)
        elif fn == "emh.vp":
            c["fn"] = fn
            try:
                c["_py"] = {"ok": T.email_tok_j(headerregistry.AddressHeader.value_parser(v))}
            except Exception as e:
                c["_py"] = {"ok": [T.email_exc_j(e)]}
        else:
            c["_py"] = kwds(fn, v, d0) if fn in CLS else A.run(c)
    finally:
        T._EW.decode, T._codecs.lookup, T._uparse.unquote_to_bytes = orig, lookup, unquote
    rows = []
    for cs, b in codec:
        try:
            lookup(cs)
            o = {"ok": T.cps(b.decode(cs, "surrogateescape"))}
        except (LookupError, UnicodeEncodeError):
            o = {"caught": 0}
        except Exception as e:
            o = {"raise": [type(e).__name__, T.cps(str(e))]}
        rows.append([T.cps(cs), list(b), o])
    if rows:
        c["codec"] = rows
    c["dec"] = [[T.cps(k), o] for k, o in table.items()]
    return c


if __name__ == "__main__":
    common.main(step, lambda c: c["_py"])
