"""Direct tests of the laws of the email package that are proven in lean/PyLean/CoreLibs/EmailMod (HeadLaws, PushLaws, ReadLaw, BoundaryLaws, WalkLaw, ParamLaw) and EmailRest (PieceLaw, SmallLaws, EwLaws, WordLaw, LinesLaw, FoldLaw, FeedLaw, ContentLaw, TextLaw, BytesLaw, RegistryLaw), and tests of statements that have no proof (named `...-unproved`); corelibs_laws.py runs them. No model is used."""

import base64
import email.generator
import email.mime.audio
import email.mime.image
import io
import quopri
import re
from email import _encoded_words as ew
from email import encoders, errors, policy
from email._header_value_parser import get_mailbox
from email._policybase import Compat32
from email.charset import Charset
from email.contentmanager import _encode_text
from email.feedparser import BufferedSubFile, FeedParser, NeedMoreData
from email.generator import Generator
from email.header import Header, _ValueFormatter, decode_header, make_header
from email.headerregistry import Address, BaseHeader, HeaderRegistry, UnstructuredHeader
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


def some_words(rng, k):
    return "".join(rng.choice(["a", "bcd", ";", ",", "x" * 7, ".", " ", "  ", "\t", "\xe9"]) for _ in range(rng.randrange(k)))


def formatter(rng, init):
    return _ValueFormatter(init, rng.choice([5, 10, 20, 40]), rng.choice([" ", "\t", "   "]), rng.choice([";, \t", " ", "", ",", "a;"]))


def law_fold(rng):
    """`_append_chunk` loses and adds only blanks, whatever was appended before, and between calls of `newline`."""
    f, want = formatter(rng, rng.choice([0, 0, 3, 12])), ""
    for _ in range(rng.randrange(12)):
        if rng.random() < .2:
            f.newline()
        elif rng.random() < .1:
            f.add_transition()
        else:
            ws, t = rng.choice(["", " ", "\t", " \t "]), some_words(rng, 5)
            before = "".join(f._lines) + str(f._current_line)
            assert before.replace(" ", "") == want
            f._append_chunk(ws, t)
            want += (ws + t).replace(" ", "")
            assert ("".join(f._lines) + str(f._current_line)).replace(" ", "") == want


def law_feed(rng):
    """`feed` with a charset that has an encoding: each word has a line of its own; the last is the current line."""
    init, m = rng.choice([0, 1, 5, 9]), rng.choice([9, 20, 30])
    f = _ValueFormatter(init, m, rng.choice([" ", "\t", "  "]), ";, \t")
    ws = f._continuation_ws
    word = lambda k: "".join(rng.choice("ab?=;, ") for _ in range(k)) + "z"
    fws = rng.choice(["", " "])
    first = rng.choice([None, word(rng.randrange(max(1, m - init - len(fws) - 1)))])
    if first and init + len(fws) + len(first) > m:
        first = None
    rest = [word(rng.randrange(m + 3)) for _ in range(rng.randrange(5))]
    f.feed(fws, "text", mock.Mock(header_encoding=1, header_encode_lines=lambda s, room: [first, *rest]))
    head = [fws + first] if first is not None else [""] if init else []
    if rest:
        assert f._lines == head + [ws + w for w in rest[:-1]] and list(f._current_line) == [(ws, rest[-1])], (init, first, rest, f._lines)
        assert any(len(ws + w) > m for w in rest[:-1]) or all(len(x) <= m for x in f._lines)
    else:
        assert f._lines == [] and list(f._current_line) == ([(fws, first)] if first is not None else [])


def law_header(rng):
    """A Header of one text and a charset that is encoded is read back by `decode_header`, and each line is within `maxlinelen`; no proof."""
    c = rng.choice(["utf-8", "latin-1", "koi8-r"])
    s = "".join(ch for ch in some_text(rng, c, rng.choice([1, 2, 5, 40, 120])) if ch not in "\n\r\0\x7f") or "a"
    m, name = rng.choice([21, 24, 30, 40, 76, 78, 0]), rng.choice([None, "To", "Subject", "X-A-very-long-name-of-a-header"])
    e = Header(s, c, maxlinelen=m, header_name=name).encode()
    assert str(make_header(decode_header(e))) == s, (s, c, e)
    if m:
        first, *rest = e.split("\n")
        assert all(len(x) <= m for x in rest) and (not first or len(first) + (len(name) + 2 if name else 0) <= m), (s, c, m, name, e)


CTES = [None, None, "7bit", "8bit", "quoted-printable", "base64"]


def body_text(rng, c):
    return "".join(ch for x in range(rng.choice([0, 1, 3, 8, 30])) for ch in rng.choice(["a", "b c", "\n", "\r\n", "\r", "=", " ", "\t", "x" * 90, "\x0b", "\x85", "\u2028", "\0", ".\n", "From ", "\xe9", "\u20ac", "\u0416"]) if ch.isascii() or can(ch, c))


def ends(s, sep="\n"):
    lines = re.split("\r\n|\r|\n", s)
    return "".join(x + sep for x in (lines[:-1] if not lines[-1] and len(lines) > 1 else lines))


def law_picks(rng):
    """`_encode_text` without `cte`: which encodings can be picked, and all lines of the payload are within the limit of the policy."""
    c = rng.choice(["utf-8", "us-ascii", "latin-1", "koi8-r", "utf-16", "utf-7", "euc-jp"])
    m = rng.choice([None, 0, 4, 5, 20, 30, 78])
    p = policy.default.clone(max_line_length=m, cte_type=rng.choice(["7bit", "8bit"]), linesep=rng.choice(["\n", "\r\n"]))
    s = body_text(rng, c)
    if rng.random() < .3:
        s = s.encode("ascii", "ignore").decode()
    cte, payload = _encode_text(s, c, None, p)
    normal = b"\n".join(s.encode(c).splitlines()) + b"\n"
    assert not m or all(len(x) <= m for x in payload.split("\n")), (s, c, m, cte, payload)
    if cte in ("7bit", "8bit"):
        assert payload.encode("ascii", "surrogateescape") == normal and normal.isascii() == (cte == "7bit") and (cte == "7bit" or p.cte_type == "8bit")
    else:
        assert cte in ("quoted-printable", "base64")


def law_text(rng):
    """`_encode_text` with each `cte` is undone by the decoders; `set_content` and then `get_content` give the lines of the text."""
    c, cte = rng.choice(["utf-8", "latin-1", "koi8-r", "cp1252", "us-ascii"]), rng.choice(CTES)
    s = body_text(rng, c)
    p = policy.default.clone(max_line_length=rng.choice([None, 0, 4, 20, 78]), cte_type=rng.choice(["7bit", "8bit"]), linesep=rng.choice(["\n", "\r\n"]))
    if cte == "7bit" and not s.isascii():
        return raises(UnicodeDecodeError, lambda: _encode_text(s, c, cte, p))
    got, payload = _encode_text(s, c, cte, p)
    raw = payload.encode("ascii", "surrogateescape")
    back = {"base64": base64.b64decode, "quoted-printable": quopri.decodestring}.get(got, bytes)(raw).decode(c)
    assert cte in (None, got) and back in (ends(s), ends(s, p.linesep)), (s, c, cte, payload)
    m = EmailMessage(p)
    m.set_content(s, charset=c, cte=cte)
    assert m.get_content() == back, (s, c, cte)


def law_bytes(rng):
    """Bytes that are set are read back, for each `cte`, if the limit of the policy is not None."""
    d = bytes(rng.choice([0, 9, 10, 13, 32, 46, 61, 65, 127, 200, 255]) for _ in range(rng.choice([0, 1, 2, 5, 100])))
    cte = rng.choice(["base64", "quoted-printable", "7bit", "8bit", "binary"])
    m = EmailMessage(policy.default.clone(max_line_length=rng.choice([0, 4, 20, 78]), linesep=rng.choice(["\n", "\r\n"])))
    if cte == "7bit" and not d.isascii():
        return raises(UnicodeDecodeError, lambda: m.set_content(d, "application", "x", cte=cte))
    m.set_content(d, "application", "x", cte=cte)
    assert m.get_content() == d and m["content-transfer-encoding"] == cte


def law_address(rng):
    """`str` of an Address is read back with the same three parts; no proof."""
    word = lambda al, k: "".join(rng.choice(al) for _ in range(rng.randrange(1, k)))
    plain, special = "abZ9!'#", rng.choice(["", ".,;@\"\\()<>[]:"])
    d = " ".join(word(plain + special, 5) for _ in range(rng.randrange(4)))
    u = ".".join(word(plain + special.replace(".", ""), 4) for _ in range(rng.randrange(1, 3)))
    h = ".".join(word("abz9-", 5) for _ in range(rng.randrange(1, 4)))
    a = Address(d, u, h)
    m, rest = get_mailbox(str(a))
    assert rest == "" and (m.display_name, m.local_part, m.domain) == (d or None, u, h), (d, u, h, str(a))
    assert HeaderRegistry()("To", str(a)).addresses == (a,)


def law_registry(rng):
    """The class for a name is that mapped last to the same lower-case name, else that of the default map, else the default class; before BaseHeader."""
    class Base: pass
    class Default(UnstructuredHeader): pass
    use, base = rng.random() < .6, rng.choice([Base, BaseHeader])
    r, last = HeaderRegistry(base, Default, use), {}
    start = dict(HeaderRegistry().registry)
    names = ["subject", "Subject", "SUBJECT", "to", "To", "x-a", "X-A", "date", "Message-ID", "\u0130", "\xdf", ""]
    for _ in range(rng.randrange(6)):
        n = rng.choice(names)
        c = type("C", (UnstructuredHeader,), {})
        r.map_to_type(n, c)
        last[n.lower()] = c
    n = rng.choice(names)
    want = last.get(n.lower()) or (use and start.get(n.lower())) or Default
    got = r[n]
    assert got.__bases__ == (want, base) and got.__name__ == "_" + want.__name__


def raises(e, f):
    try:
        f()
    except e:
        return
    raise AssertionError(e)


LAWS = {"email-append-law": (law_fold, 1), "email-feed-law": (law_feed, 1), "email-encode-text-law": (law_picks, 1), "email-text-back-law": (law_text, 1), "email-registry-law": (law_registry, 1), "email-header-back-unproved": (law_header, 1), "email-bytes-back-law": (law_bytes, 1), "email-address-back-unproved": (law_address, 1),
        "email-mime-law": (law_mime, 1), "email-ew-coders-law": (law_coders, 1), "email-ew-word-law": (law_word, 1), "email-charset-lines-law": (law_lines, 1), "email-headers-law": (law_headers, 1), "email-push-law": (law_push, 1), "email-read-law": (law_read, 1), "email-quoted-law": (law_quoted, 1), "email-boundary-law": (law_boundary, 1), "email-walk-law": (law_walk, 1), "email-related-law": (law_related, 1),
        "email-pieces-law": (law_pieces, 1), "email-lossless-unproved": (law_lossless, 1), "email-roundtrip-unproved": (law_roundtrip, 1), "email-params-unproved": (law_params, 1)}
