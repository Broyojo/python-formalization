"""Cases of the parameters of a header in email.message on actual values, see corelibs_values.py

The model is given what _parseparam, utils.decode_params, get_params and str of a tuple say of the header."""

import base64
import binascii
import quopri
from email import message, policy, utils

from corelibs_values_gen import exc
from valueslib import mutate, word

NAMES = ["Content-Type", "content-type", "CONTENT-TYPE", "X", "x", "Content-Disposition", ""]
PARTS = ["text/plain", "multipart/mixed", "a=b", "A=\"b c\"", "a=\"\"", "a=", "a", "b=c=d", "boundary=x", "BOUNDARY=\"y z\"", "Boundary", "a*=utf-8''%C3%A9", "a*0=x", "a*1=y", "a*0*=utf-8'en'x%20", "n*=''", "name*=latin-1'fr'%E9", " a = b ", "b=\"\\\"q\\\\\"", "c=\";\"", "a=\xe9", "=x", "\tb=\u2003c ", "", "b=<u>"]
KEYS = ["a", "A", "b", "boundary", "text/plain", "Text/Plain", "n", "c", "", "name"]


# The model of _formatparam knows these charsets of an RFC 2231 value (entry values-formatparam); a header with another one is drawn again.
KNOWN = {"", None, "ascii", "us-ascii", "utf-8", "iso-8859-1", "latin-1"}


def heads(rng):
    while True:
        h = drawn(rng)
        if all(v[0] in KNOWN for t in h for q in (True, False) for _, v in msg([("content-type", t[1])]).get_params(unquote=q) if isinstance(v, tuple)):
            return h


def drawn(rng):
    one = lambda: rng.choice(["; ", ";", " ;\t"]).join(rng.choice(PARTS) for _ in range(rng.choice([0, 1, 2, 2, 3, 4, 5])))
    return [(rng.choice(NAMES), mutate(rng, one(), "a;=\"* '", .15)) for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]


def msg(h):
    m = message.Message()
    m._headers = list(h)
    return m


def value(rng):
    return word(rng, rng.choice(["ab", "a \"\\;", "a\xe9", "\tx=<"]), 4)


def kept(rng):
    h, n = heads(rng), rng.choice(NAMES)
    t = msg(h).get(n)
    given, real = [], utils.decode_params
    utils.decode_params = lambda l: given.append(list(l)) or real(l)
    try:
        r = msg(h)._get_params_preserve(None, n)
    finally:
        utils.decode_params = real
    return h, n, rng.choice([None, "d", []]), [] if t is None else list(message._parseparam(t)), (given[0], r) if given else ([], [])


def setter(rng):
    h, n, m = heads(rng), rng.choice(NAMES), None
    m = msg(h)
    t = m.get(n)
    k = rng.choice(KEYS)
    v = value(rng) if rng.random() < .85 else (rng.choice(["utf-8", "ascii"]), "", value(rng))
    if t is not None and rng.random() < .3:
        some = m.get_params(header=n, unquote=True)
        if some:
            k, v = rng.choice(some)
    c = rng.choice([None, None, "", "utf-8", "ascii", "latin-1"])
    return h, k, v, n, rng.random() < .6, c, rng.choice(["", "", "en"]), rng.random() < .4, m.get_params([], n, True), m.get_params([], n, False)


def set_param(h, k, v, n, q, c, l, r, *_):
    m = msg(h)
    e = exc(lambda: m.set_param(k, v, n, q, c, l, r))
    return e, m._headers


def deleter(rng):
    h, n, q = heads(rng), rng.choice(NAMES), rng.random() < .6
    return h, rng.choice(KEYS), n, q, msg(h).get_params([], n, q)


def del_param(h, k, n, q, _):
    m = msg(h)
    e = exc(lambda: m.del_param(k, n, q))
    return e, m._headers


def bound(rng):
    h = heads(rng)
    p = msg(h)._get_params_preserve([], "content-type")
    return h, value(rng), p, [(v, str(v)) for _, v in p if isinstance(v, tuple)]


def set_boundary(h, b, *_):
    m = msg(h)
    e = exc(lambda: m.set_boundary(b))
    return e, m._headers


CODECS = ["", None, "ascii", "us-ascii", "utf-8", "iso-8859-1", "latin-1", "UTF-8", "utf-16", "none", "cp1252", "utf-7", "\udc80", "koi8-r"]


def charset(rng):
    """What get_param gives for charset, in a list or an empty one; for a codec that the model does not know, also what it makes of the bytes"""
    if rng.random() < .1:
        return [], None, None
    t = word(rng, rng.choice(["utf-8", "UTF_a", "aZ[@`{", "a\x7f\x80", "\xc3\xa9A", "A\u0100\u20ac\U0001f600\udc80\U0010ffff\ud7ff", "\xff\xfea\0", "\\u004"]), 6)
    if rng.random() < .3:
        return [t], rng.choice([None, "x", 0]), None
    c = rng.choice(CODECS)
    try:
        said = str(t.encode("raw-unicode-escape"), c or "us-ascii")
    except UnicodeEncodeError:
        said = None
    except LookupError:
        said = None
    except UnicodeError:
        said = True
    return [(c, rng.choice(["", None, "en"]), t)], rng.choice([None, "x"]), said


def content_charset(p, d, _):
    m = message.Message()
    m.get_param = lambda n, d=None, *a: p[0] if p and n == "charset" else d
    return m.get_content_charset(d)


def some(rng, most=12):
    return bytes(rng.choice(rng.choice([b"abc ", bytes(range(256)), b"\r\n a", b"=3D_\n"])) for _ in range(rng.randrange(most)))


def uufile(rng):
    """A file of uuencode, often broken"""
    nl = rng.choice([b"\n", b"\n", b"\r\n", b"\r"])
    begin = rng.choice([b"begin 644 a", b"begin 666 a b", b"begin 7", b"begin 0o17 x", b"begin 8 x", b"begin  6 x", b"begin 1_0 x", b"begin \t6 x", b"begin -6 x", b"begin 6\x1c x", b"begin x", b"begin ", b"Begin 6", b"begin"])
    lines = [rng.choice([b"", b"text", b"begin y"])] * (rng.random() < .3) + [begin]
    for _ in range(rng.randrange(4)):
        l = binascii.b2a_uu(some(rng, rng.choice([5, 46])), backtick=rng.random() < .5)[:-1]
        k = rng.random()
        lines.append(l if k < .7 else l + rng.choice([b"X", b"  ", b"``", b"\t"]) if k < .8 else l.rstrip() if k < .85 else bytes([rng.randrange(256)]) + l[1:] if k < .9 else l[:rng.randrange(len(l) + 1)] if k < .95 else b"")
    lines += [rng.choice([b"`", b" ", b""])] * (rng.random() < .3) + [rng.choice([b"end", b"end", b"end", b" end\t", b"END", b"end x", b"\x0cend", b"\x0bend"])] * (rng.random() < .8) + [b"rest"] * (rng.random() < .3)
    t = nl.join(lines) + nl * (rng.random() < .7)
    if rng.random() < .1 and t:
        i = rng.randrange(len(t))
        t = t[:i] + bytes([rng.choice(b"\n\r a\xff\0e")]) + t[i + 1:]
    return t


CTES = ["quoted-printable", "base64", "x-uuencode", "uuencode", "uue", "x-uue", "7bit", "8bit", "", "binary", "Base64", " BASE64\t", "Quoted-Printable ", "UUENCODE", "base64;", "\u2003uue"]


def payload(rng):
    c = None if rng.random() < .1 else rng.choice(CTES)
    k = (c or "").strip().lower()
    if k == "base64" and rng.random() < .9:
        b = rng.choice([base64.encodebytes, base64.b64encode])(some(rng, 70))
        if rng.random() < .5 and b:
            i = rng.randrange(len(b))
            b = b[:i] + rng.choice([b"", b"=", b"\n", b"\r\n", b"!", b"\xff", b"A", b" "]) + b[i + rng.randrange(2):]
    elif k == "quoted-printable" and rng.random() < .8:
        b = quopri.encodestring(some(rng, 90), rng.random() < .5)
    elif "u" in k and k != "quoted-printable" and rng.random() < .9:
        b = uufile(rng)
    else:
        b = some(rng)
    j = rng.random()
    p = b.decode("ascii", "surrogateescape") if j < .75 else b if j < .85 else text(rng) if j < .92 else None if j < .95 else [text(rng) for _ in range(rng.randrange(4))]
    n = rng.choice([c for c in CODECS[2:] if c.isascii()])  # get_content_charset gives only ASCII
    said = None
    if isinstance(p, str):
        try:
            said = str(p.encode("ascii", "surrogateescape"), n, "replace")
        except UnicodeEncodeError:
            pass
        except LookupError:
            pass
        except UnicodeError:
            said = True
    return p, c, n, said, rng.choice([None] * 9 + [0, 1, -1, -2, 5]), rng.random() < .65


def text(rng):
    return word(rng, rng.choice(["ab", "a\xe9", "\udc80\udcffa", "\udcc3\udca9a", "a\ud800", "\udc7f\udc80", "\U0001f600\u20ac"]), 5)


def get_payload(p, c, n, _, i, d):
    seen = []

    class Policy(policy.Compat32):
        def handle_defect(self, obj, defect):
            seen.append(type(defect).__name__)

    m = message.Message(Policy())
    if c is not None:
        m._headers.append(("Content-Transfer-Encoding", c))
    m._payload = p
    m.get_content_charset = lambda failobj=None: n
    return m.get_payload(i, d), seen


FNS = {
    "_decode_uu": (lambda rng: (uufile(rng),), message._decode_uu),
    "Message.get_payload": (payload, get_payload),
    "Message.get_content_charset": (charset, content_charset),
    "Message._get_params_preserve": (kept, lambda h, n, d, *_: msg(h)._get_params_preserve(d, n)),
    "Message.set_param": (setter, set_param),
    "Message.del_param": (deleter, del_param),
    "Message.set_boundary": (bound, set_boundary),
}
