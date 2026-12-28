"""Cases of email.generator on actual values, see corelibs_values.py"""

import copy
import io
from email import generator, message, policy

from corelibs_values_msg import headed, msg
from valueslib import mutate, word

METHODS = ["_handle_text", "_handle_message", "_handle_multipart", "_handle_multipart_signed", "_handle_message_delivery_status", "_writeBody"]


def exc(f, *a):
    """The exception of a call, as a tuple of its class and arguments"""
    try:
        f(*a)
    except Exception as e:
        return (type(e).__name__, *e.args)


def dispatched(rng):
    h, d = headed(rng)
    t = rng.choice(["multipart/signed", "Message/Delivery-Status", "message-delivery/status", "multipart/x-signed", "multipart-signed/x", "message/rfc822", "text/x", "image/png", "Multipart/Mixed", "text-x/y", "a_b/c"])
    return ([("Content-Type", mutate(rng, t, "-_/a", .2))] if rng.random() < .7 else h), d


def dispatch(h, d):
    g, called = generator.Generator(None), []
    for n in METHODS:
        assert hasattr(g, n)
        setattr(g, n, lambda m, n=n: called.append(n))
    g._dispatch(msg(h, d))
    return called[0]


def make(nl, binary, **k):
    out = io.BytesIO() if binary else io.StringIO()
    g = (generator.BytesGenerator if binary else generator.Generator)(out, policy=policy.compat32, **k)
    g._NL = nl
    return g, out


def headers(rng):
    binary, nl = rng.random() < .5, rng.choice(["\n", "\n", "\r\n", "\r", "", "ab"])
    l, seen = [], set()
    for _ in range(rng.randrange(4)):
        h, v = rng.choice(["A", "Subject", "x"]), word(rng, "ab \t\n\r" + "\xe9" * (rng.random() < .1), 7)
        if (h, v) in seen:
            continue
        seen.add((h, v))
        p = rng.choice([policy.compat32, policy.default]).clone(linesep=nl)
        k, t = rng.random(), h + ": " + v
        if k < .3:
            try:
                f = p.fold(h, v)
            except Exception:
                f = t
        else:
            f = t + (nl if k < .9 else "\n")
        l.append((h, v, ("ValueError", "no", v) if rng.random() < .05 else f.encode("utf-8", "surrogateescape") if binary else f))
    return l, nl, rng.random() < .8, binary


def write_headers(l, nl, verify, binary):
    class P:
        linesep = nl
        verify_generated_headers = verify

        def fold(self, h, v):
            f = next(f for a, b, f in l if (a, b) == (h, v))
            if isinstance(f, tuple):
                raise ValueError(*f[1:])
            return f

        fold_binary = fold
    g, out = make(nl, binary)
    g.policy = P()
    m = message.Message()
    m._headers = [(h, v) for h, v, _ in l]
    return exc(g._write_headers, m), out


def body(rng):
    pools = ["ab\n\r", "F\n>", "a\udc80\udcff\n", "a\udc80\n", "a\xe9\n", "a\n\r\u2028\x85\xe9\udc80\ud800"]
    s = "".join(rng.choice(["From ", "\n", "\r\n", "\r", ">", "From", "a From ", word(rng, rng.choice(pools), 3)]) for _ in range(rng.randrange(7)))
    return s


def write_lines(t, nl, binary):
    g, out = make(nl, binary)
    return exc(g._write_lines, t), out


def text(rng):
    p = rng.choice([None, [], ["a"], b"ab", b""]) if rng.random() < .08 else body(rng)
    c = rng.choice([None, "utf-8", "us-ascii", "iso-8859-1", "ISO-2022-JP", "koi8-r", "nothing"])
    a = p, rng.choice(["\n", "\r\n"]), rng.random() < .5, rng.random() < .6, rng.random() < .4, c
    q = None
    if c is not None and isinstance(p, str):
        m = copy.deepcopy(texted(p, c))
        del m["content-transfer-encoding"]
        q = exc(m.set_payload, p, c)
        if q is None:
            q = [m.get_payload(), m["content-transfer-encoding"], m["content-type"]]
    return *a, q


def texted(p, c):
    m = message.Message()
    if c is not None:
        m["Content-Type"] = f'text/plain; charset="{c}"'
    m["Content-Transfer-Encoding"] = "8bit"
    m._payload = p
    return m


def handle_text(p, nl, binary, mangle, seven, c, q):
    g, out = make(nl, binary, mangle_from_=mangle)
    g.policy = policy.compat32.clone(cte_type="7bit" if seven else "8bit")
    g._munge_cte = None
    m = texted(p, c)
    e = exc(g._handle_text, m)
    return out.getvalue(), e, m._payload, g._munge_cte


def written(f):
    def run(*a):
        e, out = f(*a)
        return out.getvalue(), e
    return run


def with_source(cls):
    return type(cls.__name__, (cls,), {})


# What a clone writes for a part (or its exception), with the part as `source`
Text, Bytes, Tuple = map(with_source, (str, bytes, tuple))


def part(rng, nl, binary, mangle):
    m = message.Message()
    for _ in range(rng.randrange(3)):
        m["A"] = word(rng, "ab", 3)
    m._payload = 5 if rng.random() < .04 else rng.choice([None, "", "x", "a\n", "a\r\n\r\n", "\n", "From b\n\n", "--b", "\r", "\udce9\n"])
    g, out = make(nl, binary, mangle_from_=mangle)
    e = exc(lambda: g.flatten(m, unixfrom=False, linesep=nl))
    t = Tuple(e) if e else (Bytes if binary else Text)(out.getvalue())
    t.source = m
    return t


def edge(rng):
    return None if rng.random() < .4 else body(rng)


def multi(rng):
    nl, binary, mangle = rng.choice(["\n", "\r\n"]), rng.random() < .5, rng.random() < .6
    k = rng.random()
    v = None if k < .05 else body(rng) if k < .1 else [part(rng, nl, binary, mangle) for _ in range(rng.randrange(4))]
    if k > .95:
        p = part(rng, nl, binary, mangle)
        v = Tuple(p if isinstance(p, Tuple) else (p,))
        v.source = p.source
    b = rng.choice([None, None, "", "b", "a b", "=_x", "b\xe9", "b\udce9"])
    return v, nl, binary, mangle, b, rng.choice(["new", "N="]), edge(rng), edge(rng)


def sources(v):
    return [p.source for p in v] if isinstance(v, list) else getattr(v, "source", v)


def handle_multipart(v, nl, binary, mangle, b, new, pre, epi):
    g, out = make(nl, binary, mangle_from_=mangle)
    g._encoded_NL = g._encode(nl)
    g._make_boundary = lambda t: new + str(len(t))
    m = message.Message()
    m["Content-Type"] = "multipart/mixed" + ("" if b is None else f'; boundary="{b}"')
    m.get_boundary = lambda: b
    m.set_boundary = (found := []).append
    m._payload, m.preamble, m.epilogue = sources(v), pre, epi
    e = exc(g._handle_multipart, m)
    return out.getvalue(), e, found[0] if found else None


def status(rng):
    nl, binary = rng.choice(["\n", "\r\n", "\r"]), rng.random() < .5
    return [part(rng, nl, binary, False) for _ in range(rng.randrange(5))], nl, binary


def handle_status(v, nl, binary):
    g, out = make(nl, binary, mangle_from_=False)
    g._encoded_NL, g._encoded_EMPTY = g._encode(nl), g._encode("")
    m = message.Message()
    m._payload = sources(v)
    return exc(g._handle_message_delivery_status, m), out


FNS = {
    "_handle_multipart": (multi, handle_multipart),
    "_handle_message_delivery_status": (status, written(handle_status)),
    "Generator._dispatch": (dispatched, dispatch),
    "_write_headers": (headers, written(write_headers)),
    "_write_lines": (lambda rng: (body(rng), rng.choice(["\n", "\r\n", "", "--"]), rng.random() < .6), written(write_lines)),
    "_handle_text": (text, handle_text),
}
