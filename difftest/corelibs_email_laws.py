"""Direct tests of the laws of the email package that are proven in lean/PyLean/CoreLibs/EmailMod (HeadLaws, PushLaws, ReadLaw, BoundaryLaws, WalkLaw, ParamLaw) and EmailRest (PieceLaw, SmallLaws, EwLaws, WordLaw, LinesLaw), and tests of statements that have no proof (named `...-unproved`); corelibs_laws.py runs them. No model is used."""

import base64
import email.generator
import email.mime.audio
import email.mime.image
import io
import re
from email import _encoded_words as ew
from email import encoders, errors
from email._policybase import Compat32
from email.charset import Charset
from email.feedparser import BufferedSubFile, FeedParser, NeedMoreData
from email.generator import Generator
from email.message import EmailMessage, Message, _parseparam
from email.mime.application import MIMEApplication
from email.mime.audio import MIMEAudio
from email.mime.image import MIMEImage
from email.mime.message import MIMEMessage
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.utils import quote
from unittest import mock

NAMES = ["Subject", "subject", "SUBJECT", "To", "tO", "X-a", "x-A", "X-b", "", "ß", "İ"]


class Own(Compat32):
    """A policy of our own that takes every name"""

    def header_max_count(self, name):
        return [None, 0, 1, 2][len(name) % 4]

    def header_store_parse(self, name, value):
        return name, (value, "stored")

    def header_fetch_parse(self, name, value):
        return name + value[0]


def law_headers(rng):
    """For any headers of a message: what del, get, get_all, in, keys, values, items, a new header and replace_header give, raise and leave is what the functions of HeadLaws.lean on the list say."""
    m = rng.choice([lambda: Message(Own()), EmailMessage])()
    p = m.policy
    names = NAMES if type(m) is Message else NAMES[:8]
    m._headers = l = [p.header_store_parse(rng.choice(names), rng.choice(["v", "a b", "x@y"])) for _ in range(rng.randrange(7))]
    l = list(l)
    name, v = rng.choice(names), rng.choice(["new", "n@w"])

    def isn(q):
        return q[0].lower() == name.lower()

    every = [p.header_fetch_parse(*q) for q in l if isn(q)]
    fail = object()
    assert m.get_all(name, fail) == (every or fail) and m.get(name, fail) == (every + [fail])[0] and (m.get(name) is None or every)
    assert (name in m) is any(map(isn, l)) and m.keys() == [q[0] for q in l]
    assert m.values() == [p.header_fetch_parse(*q) for q in l] and m.items() == [(q[0], p.header_fetch_parse(*q)) for q in l]
    k = rng.randrange(3)
    if k == 0:
        del m[name]
        assert m._headers == [q for q in l if not isn(q)] and m.get_all(name) is None
    elif k == 1:
        most = p.header_max_count(name)
        try:
            m[name] = v
            assert (not most or len(every) < most) and m._headers == l + [p.header_store_parse(name, v)]
        except ValueError:
            assert most and len(every) >= most and m._headers == l
    else:
        try:
            m.replace_header(name, v)
            i = [isn(q) for q in l].index(True)
            assert m._headers == l[:i] + [p.header_store_parse(l[i][0], v)] + l[i + 1:]
        except KeyError as e:
            assert not every and e.args == (name.lower(),) and m._headers == l


def pieces(rng, t):
    most, out = rng.choice([1, 2, 5, 30]), []
    while t:
        n = rng.randrange(most + 1)
        out.append(t[:n])
        t = t[n:]
    return out


def law_push(rng):
    """The lines that push and close put on the list are those of the whole text, whatever its pieces and whatever a reader does to the list between them."""
    t = "".join(rng.choice(["\n", "\r", "\r\n", "a", "bc", "\x0b", "\u2028", "\x85", "é"]) for _ in range(rng.randrange(20)))
    f, got = BufferedSubFile(), []
    for d in pieces(rng, t):
        if rng.random() < 0.5:  # a reader takes some, and puts lines of its own at the front
            f._lines.clear()
            own = ["own"] * rng.randrange(3)
            f._lines.extend(own)
        before = list(f._lines)
        f.push(d)
        now = list(f._lines)
        assert now[:len(before)] == before
        got += now[len(before):]
    before = list(f._lines)
    f.close()
    now = list(f._lines)
    assert now[:len(before)] == before and f._closed and f._partial.getvalue() == ""
    got += now[len(before):]
    assert got == re.findall(r"[^\r\n]*(?:\r\n|\r|\n)|[^\r\n]+", t) and "".join(got) == t


def law_read(rng):
    """A read that feeds the next piece at each NeedMoreData, and closes after the last, gives the next line of the whole text, or '' at its end or for a line that a matcher takes, which stays."""
    t = "".join(rng.choice(["\n", "\r", "\r\n", "a", "b", "é"]) for _ in range(rng.randrange(20)))
    lines, later, f = re.findall(r"[^\r\n]*(?:\r\n|\r|\n)|[^\r\n]+", t), pieces(rng, t), BufferedSubFile()
    stops = []
    for _ in range(len(lines) + 4):
        k = rng.randrange(5)
        if k == 0:
            stops.append(rng.choice([lambda l: l[0] == "b", lambda l: l.endswith("\r"), lambda l: False]))
            f.push_eof_matcher(stops[-1])
        elif k == 1 and stops:
            stops.pop()
            f.pop_eof_matcher()
        while (l := f.readline()) is NeedMoreData:
            f.push(later.pop(0)) if later else f.close()
        if not lines or any(s(lines[0]) for s in stops):
            assert l == ""
        else:
            assert l == lines.pop(0)


def law_quoted(rng):
    """_parseparam finds two parameters that are written after each other, if the first value, quoted by utils.quote, does not end in a backslash."""
    v = "".join(rng.choice('ab;"\\= é') for _ in range(rng.randrange(9))).rstrip("\\")
    a = f'a="{quote(v)}"'
    assert _parseparam(a + '; b="y"') == [a, 'b="y"']


def law_boundary(rng):
    """_make_boundary gives the first of the candidates (the token between = signs, then with .0, .1 and so on) for which no line of the text is `--b` or `--b--`, with or without a carriage return after it."""
    token = rng.randrange(1000)
    first = "=" * 15 + email.generator._fmt % token + "=="
    cand = [first] + [f"{first}.{i}" for i in range(12)]
    lines = [pre + b + post for b in cand[:rng.randrange(12)] for pre, post in [(rng.choice(["--"] * 9 + ["-", " --"]), rng.choice(["", "--", "\r", "--\r"] * 3 + [" ", "--\r\r", "x"]))]]
    rng.shuffle(lines)
    text = "\n".join(lines + ["x"] * rng.randrange(2))
    with mock.patch("random.randrange", lambda n: token):
        b = Generator._make_boundary(text)
        assert Generator._make_boundary() == first

    def taken(b):
        return any(l in (f"--{b}", f"--{b}--", f"--{b}\r", f"--{b}--\r") for l in text.split("\n"))

    assert b == next(c for c in cand if not taken(c))


def law_walk(rng):
    """walk gives each message of the tree once, a message before its parts and the parts in their order."""
    n = [0]

    def make(d):
        m = Message()
        me = (n[0], m)
        n[0] += 1
        if d and rng.random() < 0.6:
            m._payload = []
            out = [me]
            for _ in range(rng.randrange(4)):
                p = make(d - 1)
                m._payload.append(p[0][1])
                out += p
            return out
        m._payload = rng.choice([None, "text"])
        return [me]

    want = make(4)
    got = list(want[0][1].walk())
    assert len(got) == len(want) and all(a is b[1] for a, b in zip(got, want))


def law_related(rng):
    """iter_attachments of a multipart/related with one or more parts and without a parameter start gives all parts but the first."""
    m = EmailMessage()
    m.make_related()
    parts = [EmailMessage() for _ in range(rng.randrange(1, 5))]
    for p in parts:
        m.attach(p)
    got = list(m.iter_attachments())
    assert len(got) == len(parts) - 1 and all(a is b for a, b in zip(got, parts[1:]))
    assert len(m.get_payload()) == len(parts)


BITS = ["\n", "\r\n", "\r", "Subject: x", "From a", "From ", ": x", " cont", "--b", "--b--", "--b \n", "--c", "--c--", "body", "x\n", "\n\n", "\n--b\n", "\n--b--\n", "\n--c\n", "\n--c--\n", "Content-Type: multipart/mixed; boundary=b\n",
        "Content-Type: multipart/mixed; boundary=c\n", "Content-Type: message/rfc822\n", "Content-Type: message/delivery-status\n", "Content-Type: multipart/digest; boundary=b\n", "Content-Type: multipart/mixed\n"]


def dump(m):
    return (type(m), m.get_unixfrom(), m._headers, m.preamble, m.epilogue, [(type(d), getattr(d, "line", None)) for d in m.defects], m.get_default_type(), [dump(x) for x in m._payload] if isinstance(m._payload, list) else m._payload)


def parse(ds):
    f = FeedParser()
    for d in ds:
        f.feed(d)
    return f.close()


def law_pieces(rng):
    """Feeding a text in any pieces gives the message that feeding it at once gives, with the same defects."""
    t = "".join(rng.choice(BITS) for _ in range(rng.randrange(16)))
    assert dump(parse(pieces(rng, t))) == dump(parse([t]))


def law_lossless(rng):
    """Each word of a text is in a header, an envelope line, a payload, a preamble, an epilogue or the line of a defect of the result, if no part has a StartBoundaryNotFoundDefect and no line begins with a colon. (Both lose text: corelibs-email-epilogue-lost, and feedparser.py:519-522, which drops a header line without a name.)"""
    n = [0]

    def word():
        n[0] += 1
        return f"w{n[0]}w"

    t = ""
    for _ in range(rng.randrange(20)):
        t += rng.choice(["\n", "\n", f"H{word()}: {word()}\n", f" {word()}\n", f"{word()}\n", f"{word()} {word()}\n", f"From {word()}\n", "--b\n", "--b--\n", "--c\n", "--c--\n", "Content-Type: multipart/mixed; boundary=b\n", "Content-Type: multipart/mixed; boundary=c\n", "Content-Type: message/rfc822\n", "Content-Type: message/delivery-status\n"])
    m = parse([t])
    if any(isinstance(d, errors.StartBoundaryNotFoundDefect) for p in m.walk() for d in p.defects):
        return
    r = repr(dump(m))
    lost = [w for w in re.findall(r"w\d+w", t) if w not in r]
    assert not lost, (t, lost)


def law_roundtrip(rng):
    """For a message in normal form: parse after flatten gives the same tree, and flatten after parse the same text. Normal: one-line headers of printable ascii, boundaries that differ and of which no line begins with `--` and one, no carriage returns, each multipart with one part or more and a boundary, the message of a message/rfc822 without an envelope line; the epilogue is a text, and not None, which parses as an empty text."""
    n = [0]

    def text():
        return "".join(rng.choice(["\n", "a", "b c", " x", "-", "X-h: v\n", "--\n", "From a\n"]) for _ in range(rng.randrange(6)))

    def make(d):
        m = Message()
        for _ in range(rng.randrange(3)):
            m[rng.choice(["X-a", "x-A", "Subject"])] = rng.choice(["v", "a b", "x; y=1", "é".encode().hex()])
        k = rng.randrange(4) if d else 0
        if k <= 1:
            m._payload = text()
        elif k == 2:
            m["Content-Type"] = "message/rfc822"
            m._payload = [make(d - 1)]
        else:
            n[0] += 1
            m["Content-Type"] = f'multipart/mixed; boundary="b{n[0]}b"'
            m._payload = [make(d - 1) for _ in range(rng.randrange(1, 4))]
            m.preamble = rng.choice([None, text()])
            m.epilogue = text()
        return m

    def flat(m):
        s = io.StringIO()
        Generator(s, mangle_from_=False).flatten(m)
        return s.getvalue()

    def tree(m):
        return m._headers, m.preamble, m.epilogue, [tree(x) for x in m._payload] if isinstance(m._payload, list) else m._payload

    m = make(3)
    t = flat(m)
    back = parse([t])
    assert tree(back) == tree(m), (t, tree(m), tree(back))
    assert not any(p.defects for p in back.walk())
    assert flat(back) == t


def law_params(rng):
    """What set_param writes, get_param reads, after any other set_param and del_param, if no value ends in a backslash."""
    m, want = Message(), {}
    m["Content-Type"] = "text/plain"
    for _ in range(rng.randrange(1, 6)):
        n = rng.choice(["foo", "bar", "baz"])
        if rng.random() < 0.2:
            m.del_param(n)
            want.pop(n, None)
        else:
            v = "".join(rng.choice('ab;"\\= -') for _ in range(rng.randrange(1, 7))).rstrip("\\") or "v"
            m.set_param(n, v)
            want[n] = v
        assert {n: m.get_param(n) for n in ("foo", "bar", "baz")} == {"foo": None, "bar": None, "baz": None} | want


def law_mime(rng):
    """The headers, the payload and the default type of a new message of each class of email.mime, and what the encoders add and change."""
    data = bytes(rng.choice([0, 9, 10, 32, 61, 65, 127, 128, 255]) for _ in range(rng.randrange(80)))
    sub, params = rng.choice(["x", "X-y", "plain"]), rng.choice([{}, {"name": "a b"}, {"x_y": None}, {"a": "1", "b": '"'}])
    par = "".join("; " + (k.replace("_", "-") + ("" if v is None else '="%s"' % quote(v))) for k, v in params.items())
    b64 = base64.encodebytes(data).decode()
    head = lambda main, sub, *more: [("Content-Type", f"{main}/{sub}{par}"), ("MIME-Version", "1.0"), *more]
    is_64 = ("Content-Transfer-Encoding", "base64")
    m = MIMEApplication(data, **params)
    assert m._headers == head("application", "octet-stream", is_64) and m._payload == b64 and m.get_default_type() == "text/plain"
    m = MIMEApplication(data, sub, **params)
    assert m._headers == head("application", sub, is_64) and m._payload == b64 and m.get_payload(decode=True) == data
    raises(TypeError, lambda: MIMEApplication(data, None))
    for c, what, main in (MIMEAudio, email.mime.audio._what, "audio"), (MIMEImage, email.mime.image._what, "image"):
        assert c(data, sub, **params)._headers == head(main, sub, is_64)
        d = rng.choice([b"", b".snd", b"GIF89a", b"BM", b"RIFF1234WAVEfmt ", b"RIFF1234WEBP", b"FORM1234AIFC", b"P4\n", b"P5", b"\x89PNG\r\n\x1a\n", b"xxxxxxExif", b"II"]) + data
        if what(d) is None:
            raises(TypeError, lambda: c(d))
        else:
            m = c(d, rng.choice([None]), **params)
            assert m._headers == head(main, what(d), is_64) and m._payload == base64.encodebytes(d).decode()
    inner = Message()
    m = MIMEMessage(inner)
    par = ""
    assert m._headers == head("message", "rfc822") and m._payload == [inner] and m.get_default_type() == "message/rfc822" and MIMEMessage(inner, sub)._headers == head("message", sub)
    raises(TypeError, lambda: MIMEMessage("x"))
    raises(errors.MultipartConversionError, lambda: m.attach(inner))
    t = "".join(rng.choice("ab \n\xe9\u20ac") for _ in range(rng.randrange(5)))
    for m, s, c in (MIMEText(t), "plain", "us-ascii" if t.isascii() else "utf-8"), (MIMEText(t, sub, "utf-8"), sub, "utf-8"):
        assert m._headers[:2] == [("Content-Type", f'text/{s}; charset="{c}"'), ("MIME-Version", "1.0")] and str(m.get_charset()) == c
    parts = [Message() for _ in range(rng.randrange(4))]
    m = MIMEMultipart(sub, None, parts)
    assert m._headers == head("multipart", sub) and m._payload == parts and m._payload is not parts and MIMEMultipart()._payload == [] and MIMEMultipart()._headers == head("multipart", "mixed")
    for f, name, pay in (encoders.encode_base64, "base64", b64), (encoders.encode_quopri, "quoted-printable", encoders._qencode(data)), (encoders.encode_7or8bit, "7bit" if data.isascii() else "8bit", data):
        m = Message()
        m["A"] = "1"
        m.set_payload(data)
        f(m)
        assert m._headers == [("A", "1"), ("Content-Transfer-Encoding", name)] and m._payload == (pay if isinstance(pay, str) else pay.decode("ascii", "surrogateescape"))
    m = Message()
    encoders.encode_7or8bit(m)
    assert m._headers == [("Content-Transfer-Encoding", "7bit")] and m._payload is None


PHRASE = set(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!*+-/=_")


def law_coders(rng):
    """decode_q and decode_b give back what encode_q and encode_b took, without a defect; the lengths; the characters."""
    d = bytes(rng.choice([rng.randrange(256), 32, 95, 61, 63, 65]) for _ in range(rng.choice([0, 1, 2, 3, 4, 5, rng.randrange(300)])))
    for enc, dec, length in (ew.encode_q, ew.decode_q, ew.len_q), (ew.encode_b, ew.decode_b, ew.len_b):
        if rng.random() < .1:
            ew._q_byte_map.clear(), ew._q_byte_map.__setitem__(32, "_")
        e = enc(d)
        assert dec(e.encode()) == (d, []) and length(d) == len(e) and set(e.encode()) <= PHRASE, d


CHARSETS = ["utf-8", "us-ascii", "ascii", "latin-1", "UTF-8", "koi8-r", "utf-16", "iso-2022-jp", "euc-jp", "cp1252", "big5"]


def some_text(rng, charset, n):
    t = "".join(rng.choice(["a", "b", " ", "?", "=", "_", "*", "\n", "\r", "\t", "\0", "\x7f", "\xe9", "\u20ac", "\u3042", "\u0416", "\U0001f600"]) for _ in range(n))
    return "".join(c for c in t if c.isascii() or can(c, charset))


def can(c, charset):
    try:
        return c.encode(charset).decode(charset) == c
    except UnicodeError:
        return False


def law_word(rng):
    """`decode` of `encode` gives the text, the charset, the language and no defect."""
    c, l, e = rng.choice(CHARSETS), rng.choice(["", "", "en", "EN-us", "a*b", "*", " "]), rng.choice([None, "q", "b"])
    s = some_text(rng, c, rng.choice([0, 1, 2, rng.randrange(60)]))
    assert ew.decode(ew.encode(s, c, e, l)) == (s, c, l, []), (s, c, e, l)
    if c == "utf-8" and e is None and not l:
        assert ew.encode(s) == ew.encode(s, c, e, l)


def law_lines(rng):
    """The parts of `header_encode_lines` put together are the text; each fits or is one character; None stands before them if the first character does not fit."""
    c = Charset(rng.choice(["utf-8", "latin-1", "euc-jp", "koi8-r", "big5", "shift_jis"]))
    s = some_text(rng, c.output_codec, rng.choice([0, 1, 2, rng.randrange(80)]))
    room = [rng.choice([5, 10, 15, 20, 30, 40, 76]) for _ in range(len(s) + 2)]
    r = c.header_encode_lines(s, iter(room))
    m = c._get_encoder(s.encode(c.output_codec))
    extra = len(c.get_output_charset()) + 7
    size = lambda t: m.header_length(t.encode(c.get_output_charset()))
    none = r[0] is None
    parts = [ew.decode(w)[0] if w else "" for w in r[none:]]
    assert "".join(parts) == s and all(isinstance(w, str) for w in r[none:]) and none == bool(s and size(s[0]) > room[0] - extra), (s, r)
    if s:
        assert all(parts)
    for j, p in enumerate(parts):
        assert len(p) <= 1 or size(p) <= room[j + none] - extra
        assert r[j + none] == m.header_encode(p.encode(c.output_codec), c.output_codec)


def raises(e, f):
    try:
        f()
    except e:
        return
    raise AssertionError(e)


LAWS = {"email-mime-law": (law_mime, 1), "email-ew-coders-law": (law_coders, 1), "email-ew-word-law": (law_word, 1), "email-charset-lines-law": (law_lines, 1), "email-headers-law": (law_headers, 1), "email-push-law": (law_push, 1), "email-read-law": (law_read, 1), "email-quoted-law": (law_quoted, 1), "email-boundary-law": (law_boundary, 1), "email-walk-law": (law_walk, 1), "email-related-law": (law_related, 1),
        "email-pieces-law": (law_pieces, 1), "email-lossless-unproved": (law_lossless, 1), "email-roundtrip-unproved": (law_roundtrip, 1), "email-params-unproved": (law_params, 1)}
