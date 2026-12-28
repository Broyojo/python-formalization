"""Differential test: more bodies of the text libraries run in the world of values, as difftest/textlibs_values_x.py.

Each case calls the function of CPython directly, on real objects, and the mirrored body on
the same values. An exception is compared with its class and its arguments; a
UnicodeDecodeError, whose arguments are five, with its class and its text.

Usage: python3 difftest/textlibs_values_y.py --cases 20000 --seed 1
"""

import codecs
import datetime as DT
import email._parseaddr as P
import email.generator
import email.utils as U
import io
import importlib.machinery
import importlib.resources.readers
import os
import re
import sys
import logging
import mailbox
import struct
import traceback
import types
import warnings
import zipfile
import xml.etree.ElementTree as ET

import common
import textlibs_values_x as X
from textlibs_values_v import Name, case, text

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


# xml.etree.ElementTree

HTML = ["p", "b", "br", "BR", "img", "script", "Script", "style", "plaintext", "div", "x:y", "{u}t", "{u}script", "\u00e9", "xmp", "col", "a"]


def tree(rng, names, depth=3):
    """A tree of ElementTree, and the same as a value for the model"""
    some = lambda: rng.choice([None, None, "", "a<b", "x & y > \"z\"", "\n", "a\r\n", "</script>", "\u00e9", text(rng, 6, "<>&\"\n a")])
    t, tail = some(), some()
    r = rng.random()
    if r < 0.12:
        e = ET.Comment(t) if r < 0.06 else ET.ProcessingInstruction("pi")
        e.text, e.tail = t, tail
        return e, (r < 0.06, t, tail, [], [])

    def key(l):
        k = rng.choice(l)
        names.add(k)
        return (ET.QName(k), (k,)) if rng.random() < 0.15 else (k, k)
    tag = (None, None) if rng.random() < 0.08 else key(HTML)
    e = ET.Element("x")
    e.tag, e.text, e.tail = tag[0], t, tail
    attrs = []
    if tag[0] is not None:
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            k = key(["class", "id", "checked", "{u}k", "href", "\u00e9"])
            v = rng.choice([(None, None), key(HTML), ("a\"b<c>&\n", "a\"b<c>&\n"), ("", ""), ("v", "v")])
            if k[0] not in e.attrib:
                e.attrib[k[0]] = v[0]
                attrs.append((k[1], v[1]))
    kids = [tree(rng, names, depth - 1) for _ in range(rng.choice([0, 0, 1, 2, 3]) if depth else 0)]
    for k, _ in kids:
        e.append(k)
    return e, (tag[1], t, tail, attrs, [k for _, k in kids])


def html(rng):
    names = set()
    e, m = tree(rng, names)
    q = {n: n if n[:1] != "{" and rng.random() < 0.9 else rng.choice(["ns0:t", "p", "script", "br", "x:BR"]) for n in sorted(names)}
    ns = rng.choice([None, None, {}, {u: p for u, p in zip(rng.sample(["u", "v&\"\n", "w<", "z"], 4), rng.sample(["", "a", "ab", "ns0", "ns10", "b", "\u00e9"], rng.randrange(5)))}])

    def go():
        out = []
        ET._serialize_html(out.append, e, {None: None, **q}, ns)
        return "".join(out)
    return case([m, None if ns is None else list(ns.items())], go, x=list(q.items()))


class After(Exception):
    pass


After.__name__ = "after"


def twrite(rng):
    e, _ = tree(rng, set(), 1)
    if rng.random() < 0.15:
        e = ET.Element("{u}a", {"k": "v"})
    absent = Name("absent")
    enc = rng.choice([absent, absent, None, "", "utf-8", "UTF-8", "us-ascii", "US-ASCII", "unicode", "Unicode", "latin-1", "utf-16", "utf8", "iso-8859-1"])
    decl, dflt = rng.choice([absent, absent, None, True, False]), rng.choice([absent, absent, None, "", "u"])
    method = rng.choice([absent, absent, None, "", "xml", "html", "text", "c14n", "XML", "it's"])
    short = rng.choice([True, True, False])
    for x in e.iter():
        for a in ("text", "tail"):
            if getattr(x, a) and "\u00e9" in getattr(x, a):
                setattr(x, a, "e")
    if not isinstance(e.tag, (str, type(None))) or "\u00e9" in repr([(x.tag, x.items()) for x in e.iter()]) or rng.random() < 0.02:
        e = ET.Element("a")
        e.text = "t"
    root = rng.random() > 0.05
    used = method if method and method is not absent else "xml"
    encoding = enc if enc and enc is not absent else "us-ascii"
    as_text = encoding.lower() == "unicode"
    d = None if dflt is absent else dflt
    shown = lambda x: type(type(x).__name__, (Exception,), {})(str(x))
    fail, end, out, plain = None, None, [], []
    try:
        q, ns = ET._namespaces(e, d)
    except Exception as x:
        fail = shown(x)
    if fail is None and used in ("xml", "html"):
        try:
            ET._serialize[used](out.append, e, q, ns, short_empty_elements=short)
        except Exception as x:
            end = shown(x)
    ET._serialize_text(plain.append, e)
    kw = {k: v for k, v in (("encoding", enc), ("xml_declaration", decl), ("default_namespace", dflt), ("method", method)) if v is not absent}
    f = io.StringIO() if as_text else io.BytesIO()

    def go():
        t = ET.ElementTree(e if root else None)
        read = lambda: f.getvalue() if as_text else f.getvalue().decode(encoding)
        try:
            t.write(f, short_empty_elements=short, **kw)
        except Exception as x:
            raise After(read(), shown(x)) from None
        return read()
    return case([enc, decl, dflt, method, short], go, x=["utf-8" if as_text else encoding, fail, "".join(out), end, "".join(plain), root])


# traceback


class Odd:
    """An object whose str() or repr() may raise"""

    def __init__(self, s, r):
        self.s, self.r = s, r

    def __str__(self):
        if self.s is None:
            raise ValueError("no")
        return self.s

    def __repr__(self):
        if self.r is None:
            raise ValueError("no")
        return self.r


def note(rng):
    """An object for a note, and what str() and repr() give"""
    some = lambda: rng.choice(["", "a", "a\nb", "\n", "x\r\ny\n", " \u00e9 ", text(rng, 5, "ab\n ")])
    r = rng.random()
    if r < 0.6:
        v = some()
        return v, (v, repr(v))
    if r < 0.7:
        return 7, ("7", "7")
    v = Odd(rng.choice([None, some()]), rng.choice([None, some()]))
    return v, (v.s, v.r)


def exc(rng, depth=2):
    r = rng.random()
    msg = rng.choice(["", "m", "a\nb", "a\n", "\n", "two words", "\u00e9\r\nx", text(rng, 6, "ab\n :")])
    if r < 0.25:
        e = SyntaxError(msg, rng.choice([("f.py", 1, 2, "a b\n"), ("f.py", 2, 1, "x\n", 2, 3), (None, None, None, None), ("g", 1, None, " y")]))
    elif r < 0.55 and depth:
        e = ExceptionGroup(msg or "g", [exc(rng, depth - 1) for _ in range(rng.choice([1, 1, 2, 3]))])
    else:
        name = rng.choice(["ValueError", "KeyError", "Own", "OSError"])
        e = type(name, (Exception,), {"__module__": rng.choice(["__main__", "m.n", "builtins"])})(Odd(None, "x") if rng.random() < 0.08 else msg)
    r = rng.random()
    if r < 0.4:
        e.__notes__ = rng.choice([list, tuple])(note(rng)[0] for _ in range(rng.choice([0, 1, 2, 3])))
    elif r < 0.55:
        e.__notes__ = rng.choice([note(rng)[0], b"by", {"a"}])
    return e


def shown(te, color):
    both = lambda o: tuple(call(o) for call in (lambda o: safe(str, o), lambda o: safe(repr, o)))
    n = te.__notes__
    if isinstance(n, (list, tuple)):
        n = [both(o) for o in n]
    elif n is not None:
        n = both(n)
    syn = list(te._format_syntax_error(te.exc_type_str, colorize=color)) if te._is_syntax_error else None
    return te.exc_type_str, te._str, syn, n, [shown(x, color) for x in te.exceptions or []]


def safe(f, o):
    try:
        return f(o)
    except Exception:
        return None


def exconly(rng):
    te = traceback.TracebackException(None, None, None) if rng.random() < 0.05 else traceback.TracebackException.from_exception(exc(rng))
    group, color, depth = rng.choice([None, True, True, False]), rng.choice([None, None, False, True]), rng.choice([0, 0, 1, 2, 5])
    kw = {k: v for k, v in (("show_group", group), ("colorize", color)) if v is not None}
    themes = []
    for t in (traceback._safe_get_theme(force_no_color=True).traceback, traceback._safe_get_theme(force_color=True).traceback):
        themes.append((t.type, t.message, t.note, t.reset))
    return case([shown(te, bool(color)), group, color, depth], lambda: list(te.format_exception_only(_depth=depth, **kw)), x=themes)


class Folder:
    def __init__(self, names):
        self.names = names

    def iterdir(self):
        if isinstance(self.names, Exception):
            raise self.names
        return iter([types.SimpleNamespace(name=n) for n in self.names])


def findext(rng):
    """The directories are stand-ins; the rest is the real function."""
    suffixes = rng.choice([[".cpython-315-x86_64-linux-gnu.so", ".abi3.so", ".so"], ["_d.cp315-win_amd64.pyd", "_d.pyd"], [".cp315-win_amd64.pyd", ".pyd"], [".so"], ["_d"], []])
    nt = rng.random() < 0.4
    parent = rng.choice(["", "", "p", "p.q", ".", "a."])
    child = rng.choice(["a", "ab", "_a", "", "a_d", "\u00e9"])
    name = parent + "." + child if parent or rng.random() < 0.2 else child
    ends = suffixes + [".so", ".pyd", "_d.pyd", ".py", ".", "", ".so.1", ".abi4.so"]
    names = [rng.choice(["a", "ab", "_a", "", "a_d", "b", "a.b", "\u00e9"]) + rng.choice([".", "", ".cp39", ".x."]) + rng.choice(ends) for _ in range(rng.choice([0, 1, 3, 6, 9]))]
    if rng.random() < 0.08:
        names = rng.choice([ModuleNotFoundError, TypeError, NotADirectoryError])()

    def files(p):
        assert p == parent and p
        return Folder(names)

    def go():
        old = importlib.machinery.EXTENSION_SUFFIXES, importlib.resources.files, importlib.resources.readers.MultiplexedPath, traceback.os
        importlib.machinery.EXTENSION_SUFFIXES, importlib.resources.files = suffixes, files
        importlib.resources.readers.MultiplexedPath = lambda *a: Folder(names)
        traceback.os = types.SimpleNamespace(name="nt" if nt else "posix", path=os.path)
        try:
            return traceback._find_incompatible_extension_module(name)
        finally:
            importlib.machinery.EXTENSION_SUFFIXES, importlib.resources.files, importlib.resources.readers.MultiplexedPath, traceback.os = old
    return case([name], go, x=[suffixes, nt, parent, names])


def brace(rng):
    names = ["", "a", "message", "0", "12", "a.b", "a[0]", "a[b c].d", "a.", "a[]", "a b", "\u00e9", "\u0663", "a-b", ".a", "[0]", "a[0]b", "1a", "a.b[1][2]", "a\n", "_", "a.b\n", "\u00b2", "a[[]", "'", "a[\n]"]
    specs = ["", "", ">8", "*^10", "<", "=", "+08.3f", "#x", "08d", ",", "_d", ".3", ".", "{w}", "{w}.{p}", ">{w}.{p}f", "zz", "s", "S", "\u017f", "k", "10\n", "\n>3", "8,.2f", " d", "-", "%", "%Y-%m", "\u0663", "{}", "{w", "{a.b}", "00", "d3", ">>", ">>>", "\u00e9^5", "10s\n", "<\n"]
    def spec():
        if rng.random() < 0.6:
            return rng.choice(specs)
        return "".join(rng.choice(c) for c in (["", "", "*<", ">", "=", "\n^", "<<"], ["", "", "+", "-", " "], ["", "#"], ["", "0"], ["", "5", "{w}", "12"], ["", ",", "_", ",,"], ["", ".2", ".{p}", ".", ".x"], ["", "d", "F", "s", "y", "%", "\u017f"], ["", "", "", "\n", "\n\n"]))
    def piece():
        k = rng.random()
        if k < 0.25:
            return rng.choice(["", " ", "x", "{{", "}}", "\n", "%(a)s", "\u20ac"])
        if k < 0.32:
            return rng.choice(["{", "}", "{a", "{a!}", "{a!r", "{a!rs}", "{a:", "{!}", "{a!r:"])
        return "{" + rng.choice(names if rng.random() < 0.5 else ["message", "a", ""]) + rng.choice(["", "", "", "!r", "!s", "!a", "!x", "!R", "!\u017f"]) + (":" + spec() if rng.random() < 0.6 else "") + "}"
    fmt = "".join(piece() for _ in range(rng.choice([0, 1, 1, 1, 2, 3, 4])))
    items, end = [], None
    try:
        for item in logging._str_formatter.parse(fmt):
            items.append(tuple(item))
    except ValueError as e:
        end = str(e)
    style = logging.StrFormatStyle(fmt)
    style._fmt = fmt  # the constructor puts the default format in place of ''
    return case([fmt], style.validate, x=[items, end])


def zipglob(rng):
    parts = ["a", "b", "ab", "a.txt", "b.txt", "", "a\nb", "*", "a?", "[x]", "\u00e9", ".", "(", "a b", "+", "**", "z"]
    names = list(dict.fromkeys("/".join(rng.choice(parts) for _ in range(rng.choice([1, 1, 2, 2, 3, 4]))) + rng.choice(["", "", "", "/"]) for _ in range(rng.randrange(7))))
    segments = ["*", "**", "*", "**", "?", "a", "b", "*.txt", "a*", "*b", "a?", "?*", "", "a**", "***", "(", ".", "a.txt", "*a*", "+", "\\", "\u00e9", "?\n?", "]", "z", "**b",
                "[ab]", "[!a]", "[^a]", "[a-z]", "*[.]txt", "[*]", "[**]", "[?]", "a[^/b", "[", "[[]", "[a-]", "[-a]", "[!]", "[z-a]", "a[b-a]", "[a^]", "[ab]*", "[ab]?", "[ab]+", "[ab]{", "[ab][!z]", "[%-0]", "[--z]", "[a-c-e]", "\u00e9[\u00e0-\u00ff]", "[^^]", "[ab"]
    while True:
        pat = "/".join(rng.choice(segments) for _ in range(rng.choice([1, 1, 1, 2, 2, 3])))
        # sets that the law leaves out: with a slash, a line feed or a backslash, and [] and [^]
        if not any(b in ("", "^") or set(b) & set("/\n\\") for b in re.findall(r"\[([^\]]*)\]", pat)):
            break
    if rng.random() < 0.03:
        pat = ""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        z = zipfile.ZipFile(io.BytesIO(), "w")
        for n in names:
            z.writestr(n, b"")
    names = [i.filename for i in z.filelist]
    at = rng.choice(["", "", "a", "a/", "b/", "ab/", "a", "[x]/", "a?/", "+/", "a.", "/", *(n + "/" for n in names[:1]), *(n[: n.rfind("/") + 1] for n in names)])
    path = zipfile.Path(z, at)


    def go():
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            try:
                return [p.at for p in path.glob(pat)]
            except re.PatternError as e:  # which range it is, and where, is not said
                raise re.PatternError(e.args[0][:len("bad character range")])
    return case([names, at, pat], go)


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


class Disk:
    """The files in memory: what Maildir.add takes of `os`, `open`, `time` and `socket`"""
    O_CREAT, O_WRONLY = os.O_CREAT, os.O_WRONLY

    def __init__(self, now, host, pid, there):
        self.now, self.host, self.pid = now, host, pid
        self.files = {p: [b"\x01", 0.0, 0.0] for p in there}
        self.names, self.times = [], {}
        self.path = types.SimpleNamespace(isdir=lambda p: False, join=os.path.join, basename=os.path.basename, dirname=os.path.dirname, split=os.path.split, exists=self.files.__contains__, getatime=lambda p: self.at(p)[1], getmtime=lambda p: self.times[p] if p in self.times else self.at(p)[2])

    def at(self, p):
        if p not in self.files:
            raise FileNotFoundError(2, "No such file or directory", p)
        return self.files[p]

    stat = at

    def listdir(self, d):
        return [n for n in self.names if os.path.join(d, n) in self.files]

    def getpid(self):
        return self.pid

    def fsync(self, n):
        pass

    def link(self, a, b):
        x = self.at(a)
        if b in self.files:
            raise FileExistsError(17, "File exists", a, None, b)
        self.files[b] = x

    def rename(self, a, b):
        x = self.at(a)
        del self.files[a]
        self.files[b] = x

    def remove(self, a):
        self.at(a)
        del self.files[a]

    def utime(self, p, times):
        self.at(p)[1:] = times

    def open(self, p, mode):
        assert mode == "xb+"
        if p in self.files:
            raise FileExistsError(17, "File exists", p)
        self.files[p] = x = [b"", self.now, self.now]

        def write(b):
            x[0] += b
        return types.SimpleNamespace(name=p, write=write, flush=lambda: None, fileno=lambda: 3, close=lambda: None)


def mdmessage(rng):
    now = rng.choice([0.0, 0.5, 1.0, 1e9 + 0.1, 1735344000.999999, 1735344000.9999998, 86400.25, rng.random() * 2e9, rng.random() * 2e9, rng.random(), 4e9 + 1e-6, 0.000001, 2.0 ** 53])
    host = rng.choice(["h", "h.example.org", "a/b", "a:b", "/:/:", "", "\u00e9", "\\057", "a\\072:"])
    pid, count = rng.choice([1, 7, 4194304]), rng.choice([1, 1, 2, 10, 99999])
    path = rng.choice(["/m", "/m/", "/", "p", "a b/c", "/m//", "p:q", "/tmp/new"])
    raw = rng.choice([b"", b"a", b"a\n", b"Subject: x\n\nbody\n", b"From x\n\nFrom y\r\n", b"\xff\n\n", b"a: b\n\n" + bytes(rng.randrange(256) for _ in range(5)).replace(b"\r", b"r")])
    kind = rng.choice([0, 1, 2, 2, 2])
    md = None
    message = raw
    if kind:
        message = email.message_from_bytes(raw)
        if kind == 2:
            message = mailbox.MaildirMessage(message)
            message.set_subdir(rng.choice(["new", "cur"]))
            message.set_info(rng.choice(["", "", "2,", "2,S", "2,FRS", "1,x:y", ":", "x", "2,\u00e9", "."]))
            message.set_date(rng.choice([0, 1.5, now, 1e9, -1, 123456789.123]))
            md = (message.get_subdir(), message.get_info(), bits(message.get_date()))
        else:
            md = True
        buffer = io.BytesIO()
        email.generator.BytesGenerator(buffer, False, 0).flatten(message)
        raw = buffer.getvalue()
    return now, host, pid, count, path, raw, kind, md, message


def mdadd(rng):
    now, host, pid, count, path, raw, kind, md, message = mdmessage(rng)
    # the names that the call will take, to put files there
    micro = int(now % 1 * 1e6)
    key = f"{int(now)}.M{micro}P{pid}Q{count}." + host.replace("/", "\\057").replace(":", "\\072")
    names = [os.path.join(path, "tmp", key), os.path.join(path, "new", key)]
    if kind == 2:
        names.append(os.path.join(path, md[0], key + (":" + md[1] if md[1] else "")))
    others = [os.path.join(path, "new", "x"), os.path.join(path, "cur", key), os.path.join(path, "cur", key + ":2,S"), os.path.join(path, "tmp", "y")]
    there = list(dict.fromkeys(p for p in names + others if rng.random() < 0.15))

    def go():
        disk = Disk(now, host, pid, there)
        box = mailbox.Maildir.__new__(mailbox.Maildir)
        box._path = path
        keep = mailbox.os, mailbox.time, mailbox.socket
        mailbox.os, mailbox.open = disk, disk.open
        mailbox.time, mailbox.socket = types.SimpleNamespace(time=lambda: now), types.SimpleNamespace(gethostname=lambda: host)
        mailbox.Maildir._count = count
        try:
            try:
                r = box.add(message)
            except mailbox.ExternalClashError as e:
                r = (type(e).__name__, *e.args)
            after = mailbox.Maildir._count
        finally:
            mailbox.os, mailbox.time, mailbox.socket = keep
            del mailbox.open
        assert set(disk.files) <= set(there + names)
        return (r, after, [(p, disk.files[p][0], bits(disk.files[p][1]), bits(disk.files[p][2])) if p in disk.files else p for p in there + names])
    return case([bits(now), host, pid, count, path, raw, md, there], go)


def mdset(rng):
    now, host, pid, count, path, raw, kind, md, message = mdmessage(rng)
    key = f"{int(now)}.M{int(now % 1 * 1e6)}P{pid}Q{count}." + host.replace("/", "\\057").replace(":", "\\072")
    names = [key + (":" + md[1] if kind == 2 and md[1] else "")]
    names += [n for n in ["a", "a:2,S", "a:2,", "b:2,RS", "b", ".a", "c:1,x:y", "", ":2,S", "a.b:", key + ":2,T"] if rng.random() < (0.05 if n.startswith(key) else 0.5)]
    rng.shuffle(names)
    names = list(dict.fromkeys(names))
    there = [os.path.join(path, d, n) for d in ("new", "cur", "tmp") for n in names if n and rng.random() < (0.02 if n.startswith(key) else 0.1 if d == "tmp" else 0.4)]
    k = rng.choice(["a", "a", "b", "c", "a.b", "", key, "z", *(n.split(":")[0] for n in names if not n.startswith(key))])
    # when the table was read, and the times of cur and new that it has noted, and that they have after `add`
    read = rng.choice([now, now, now - 1, now - 2, now - 2.5, now - 100, 0.0, now + 5])
    old = [rng.choice([0.0, 5.0, now]) for _ in range(2)]
    # a mailbox that was just opened: nothing read yet, and what __init__ notes
    opened = rng.random() < 1 / 3
    if opened:
        read, old = 0.0, [0.0, 0.0]
    times = [t + rng.choice([0.0, 1.0, 1.0]) for t in old]

    def go():
        disk = Disk(now, host, pid, there)
        disk.names = names
        cur, new = os.path.join(path, "cur"), os.path.join(path, "new")
        disk.times = {cur: times[0], new: times[1]}
        box = mailbox.Maildir.__new__(mailbox.Maildir)
        box._path, box._paths = path, {"tmp": os.path.join(path, "tmp"), "new": new, "cur": cur}
        box._toc, box._toc_mtimes, box._last_read, box._skewfactor = {}, {"cur": 0, "new": 0}, now, 0.1
        keep = mailbox.os, mailbox.time, mailbox.socket
        mailbox.os, mailbox.open = disk, disk.open
        mailbox.time, mailbox.socket = types.SimpleNamespace(time=lambda: now), types.SimpleNamespace(gethostname=lambda: host)
        mailbox.Maildir._count = count
        try:
            if not opened:
                box.keys()
            box._last_read, box._toc_mtimes = read, {"cur": old[0], "new": old[1]}
            seen = [os.path.join(path, d, n) for d in ("tmp", "new", "cur") for n in [*names, k, *(k + ":" + n.split(":")[-1] for n in names)]]
            try:
                box[k] = message
            except (mailbox.ExternalClashError, KeyError, FileNotFoundError) as e:
                # the model's text of a FileNotFoundError has no path
                raise type(e)(f"[Errno {e.errno}] {e.strerror}" if isinstance(e, OSError) else str(e), [p for p in seen if p in disk.files])  # str() of a KeyError is the repr of its text
        finally:
            mailbox.os, mailbox.time, mailbox.socket = keep
            del mailbox.open
        assert set(disk.files) <= set(seen)
        return [(p, disk.files[p][0], bits(disk.files[p][1]), bits(disk.files[p][2])) for p in seen if p in disk.files]
    return case([bits(now), host, pid, count, path, raw, md, names, there, k, (bits(read), *map(bits, old), *map(bits, times), opened)], go)


GEN = {"mdset": mdset, "mdadd": mdadd, "zipglob": zipglob, "brace": brace, "addr": addr, "getaddresses": getaddresses, "todatetime": todatetime, "params": params, "collapse": collapse, "html": html, "twrite": twrite, "exconly": exconly, "findext": findext}


def gen_case(rng):
    fn = rng.choice(X.ONLY or list(GEN))
    return {"mod": "textlibs", "fn": "rty." + fn, **GEN[fn](rng)}


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
