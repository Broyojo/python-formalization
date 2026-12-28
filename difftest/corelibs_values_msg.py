"""Cases of email.message and email.charset on actual values, see corelibs_values.py"""

import codecs
from email import base64mime, charset, encoders, header, message, quoprimime

from valueslib import Named, Obj, mutate, word

TYPES = ["text/plain", "TEXT/Html", "multipart/mixed", "text", "a/b/c", "/", "a/", "", " text/plain ", "message/rfc822", "\u0130/x", "inline", "Attachment", "text/\xa0plain"]
TAILS = ["", ";", "; charset=utf-8", ";a;b", " ; x", "\t;", ";;", " ", "\x1f;", "\u2003;q=\"a;b\""]
HEADS = ["Content-Type", "content-type", "CONTENT-TYPE", "Content-Disposition", "content-disposition", "X", "Content-Type ", ""]


def ctype(rng):
    return mutate(rng, rng.choice(TYPES) + rng.choice(TAILS), "a/; =\tA\"", .3)


def heads(rng):
    return [(rng.choice(HEADS), ctype(rng)) for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]


def msg(h, d):
    m = message.Message()
    m._headers = list(h)
    m.set_default_type(d)
    return m


def of(name):
    return lambda h, d: getattr(msg(h, d), name)()


def headed(rng):
    return heads(rng), rng.choice(["text/plain", "message/rfc822", "text", "", "a/b/c"])


CODECS = ["ascii", "us-ascii", "utf-8", "iso-8859-1", "latin-1"]
CHARS = 'ab z09_-.~ ;"\\/[]?=()<>@,:\'%\t\n\r+'
WIDE = CHARS + "\x7f\x80\xe9\xff\u0100\u20ac\ud7ff\ue000\U0001f600"
SURR = WIDE + "\udc80\udcff\udc7f\ud800\udfff"


def text(rng, most=8):
    return word(rng, rng.choice([CHARS, "abc", WIDE, WIDE, SURR]), most)


def param(rng):
    k = rng.random()
    v = None if k < .05 else (rng.choice(CODECS), rng.choice(["", "en", "x'y"]), text(rng)) if k < .4 else text(rng)
    a = (rng.choice(["a", "filename", "", "x*"]), v)
    return a[:1] if rng.random() < .03 else a + ((rng.random() < .5,) if rng.random() < .7 else ())


NAMES = sorted(set(charset.CHARSETS) | set(charset.ALIASES) | set(charset.ALIASES.values())) + ["utf8", "UTF-8", "U8", "latin1", "l1", "sjis", "ujis", "unknown-8bit", "x-none", "", "koi8_r", "646", "cp65001", "mac_cyrillic", "ISO8859_2", "EUC_JP"]


def name(rng):
    n = mutate(rng, rng.choice(NAMES), "aA-_18", .15)
    if rng.random() < .3:
        n = n.upper()
    if rng.random() < .1:
        n = mutate(rng, n, "\x80\xe9\u20ac\udcff", .6)
    v = None if rng.random() < .03 else n if rng.random() < .6 else n.encode("utf-8", "surrogatepass")
    low = "" if v is None else v.lower() if isinstance(v, str) else v.decode("latin1").lower()
    try:
        look = codecs.lookup(low).name
    except (LookupError, ValueError):
        look = None
    return v, look


def init(v, _):
    c = charset.Charset() if v is None else charset.Charset(v)
    return c.input_charset, c.header_encoding, c.body_encoding, c.output_charset, c.input_codec, c.output_codec


FIELDS = ["input_charset", "header_encoding", "body_encoding", "output_charset", "input_codec", "output_codec"]


def cset(rng):
    """A charset of a name, or with other encodings"""
    c = charset.Charset(rng.choice(["us-ascii", "utf-8", "iso-8859-1", "latin-1", "ascii", "latin_1"]))
    if rng.random() < .5:
        c.header_encoding = rng.choice([None, 1, 2, 3])
        c.body_encoding = rng.choice([None, 1, 2])
    if rng.random() < .2:
        c.output_codec = rng.choice(["unknown-8bit", None, "", "us-ascii"])
    return Obj("Charset", {n: getattr(c, n) for n in FIELDS}, c)


def raw(rng, most):
    return bytes(rng.choice(rng.choice([b"abc =_\t", b"a", bytes(range(256)), b"\r\n a", b"\xff\x80=?_"])) for _ in range(rng.choice([rng.randrange(most), rng.randrange(8)])))


def encoder(c, b):
    m = c.real._get_encoder(b)
    return None if m is None else Named("email.base64mime") if m is base64mime else Named("email.quoprimime") if m is quoprimime else m


def body(rng):
    c = cset(rng)
    if rng.random() < .5:
        return c, raw(rng, 120)
    pool = rng.choice([CHARS, "ab \t\r\n=", "ab\n", "a", WIDE, SURR, "a\xe9\n\r", "\xe9\xff"])
    return c, word(rng, pool, rng.choice([4, 30, 180]))


FNS = {
    "_splitparam": (lambda rng: (ctype(rng),), message._splitparam),
    "Message.get_content_type": (headed, of("get_content_type")),
    "Message.get_content_maintype": (headed, of("get_content_maintype")),
    "Message.get_content_subtype": (headed, of("get_content_subtype")),
    "Message.get_content_disposition": (headed, of("get_content_disposition")),
    "_formatparam": (param, message._formatparam),
    "charset._encode": (lambda rng: (text(rng), rng.choice(CODECS + ["unknown-8bit"] * 3)), charset._encode),
    "Charset.__init__": (name, init),
    "Charset._get_encoder": (lambda rng: (cset(rng), raw(rng, 40)), encoder),
    "Charset.header_encode": (lambda rng: (cset(rng), text(rng, 20)), lambda c, t: c.real.header_encode(t)),
    "Charset.body_encode": (body, lambda c, v: c.real.body_encode(v)),
}


SETS = ["us-ascii", "utf-8", "US-ASCII", "UTF-8", "iso-8859-1", "unknown-8bit", "unknown-8bit"]


def chunks(rng):
    """Chunks of a Header; a charset is its name, without the aliases of Charset()"""
    some = rng.sample(SETS, rng.choice([1, 2, 2, 3]))
    one = lambda: word(rng, rng.choice(["ab ", " ()\\\t\n", "a\xe9\u2003\x1f(", "a\udc80\udcff "] + ["ab\xe9\udc7f"] * (rng.random() < .1)), rng.choice([1, 3]))
    return [(one(), rng.choice(some)) for _ in range(rng.randrange(6))]


def made(l):
    h = header.Header()
    for t, n in l:
        c = charset.Charset()
        c.input_charset = n
        h._chunks.append((t, c))
    return h


def normal(l):
    h = made(l)
    h._normalize()
    return [(t, c.input_charset) for t, c in h._chunks]


def equal(rng):
    l = chunks(rng)
    try:
        t = str(made(l))
    except UnicodeEncodeError:
        t = "a"
    return l, mutate(rng, t, "aA ", .5)


def ascii_split(fws, t):
    f = header._ValueFormatter(0, 78, " ", ";, \t")
    out = []
    f._append_chunk = lambda a, b: out.append((a, b))
    f._ascii_split(fws, t, ";, \t")
    return out


def quoted(rng):
    return bytes(rng.choice(rng.choice([b"a ", b" \t\n", b"\r\n a", b"=_.\n", bytes(range(256))])) for _ in range(rng.choice([rng.randrange(6), rng.randrange(30), rng.randrange(200)]))),


FNS |= {
    "Header._normalize": (lambda rng: (chunks(rng),), normal),
    "Header.__str__": (lambda rng: (chunks(rng),), lambda l: str(made(l))),
    "Header.__eq__": (equal, lambda l, t: made(l) == t),
    "_ValueFormatter._ascii_split": (lambda rng: (rng.choice(["", " ", "\t", " \t"]), word(rng, rng.choice(["ab ", " \t", "a,;\n\x0b\xa0 \t"]), 10)), ascii_split),
    "encoders._qencode": (quoted, encoders._qencode),
}
