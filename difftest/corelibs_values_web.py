"""Cases of urllib.request and urllib.robotparser on actual values, see corelibs_values.py"""

import urllib.request
import urllib.robotparser

from valueslib import Obj, mutate, word

MGR = urllib.request.HTTPPasswordMgr()
SCHEMES = [None, "http", "https", ""]


def path(rng):
    return rng.choice(["", "/", "a", "/a", "/a/", "//", "/a/b"]) + rng.choice(["", "", "b", "/", "/b"])


def below(rng, scheme=False):
    a, p = rng.choice(["h", "h:80", ""]), path(rng)
    b, q = rng.choice([a, a, a, "h", "H"]), rng.choice([p, p + path(rng), p + "/" + path(rng), mutate(rng, p, "/a"), path(rng)])
    if rng.random() < .2:
        (a, p), (b, q) = (b, q), (a, p)
    return ((rng.choice(SCHEMES), a, p), (rng.choice(SCHEMES), b, q)) if scheme else ((a, p), (b, q))


def url(rng):
    scheme = rng.choice(["http:", "https:", "HTTP:", "ftp:", "", "x"])
    host = rng.choice(["h", "a.b", "", "u@h", "[::1]", "[::1", "h\u2100", "\u00e9"]) + rng.choice(["", ":", ":80", ":x", ":8:0", ":\u0661", "::"])
    u = rng.choice([scheme + "//" + host, scheme + "//" + host, host]) + rng.choice(["", "/", "/p", "/p/q", "?a", "#f", "/p?q#f", ";x"])
    return mutate(rng, u, ":/@80 \t[]", .15), rng.random() < .5


def hdrs(rng):
    names = ["Host", "host", "A", "Content-type", "X"]
    a, b = ({rng.choice(names): word(rng, "ab", 2) for _ in range(rng.choice([0, 1, 2, 4]))} for _ in range(2))
    return Obj("Request", {"headers": a, "unredirected_hdrs": b}), rng.choice(names)


def req(r):
    q = urllib.request.Request("http://h/")
    q.headers, q.unredirected_hdrs = r.fields["headers"], r.fields["unredirected_hdrs"]
    return q


def rule(rng):
    while True:
        p = rng.choice(["", "/"]) + "".join(rng.choice(["a", "b", "ab", "/", "*", "*", ".", "%41", "\u00e9", "?a=b"]) for _ in range(rng.randrange(7))) + rng.choice(["", "", "$", "*", "*$"])
        try:
            r = urllib.robotparser.RuleLine(p, rng.random() < .5)
        except ValueError:
            continue
        return Obj("RuleLine", {"path": r.path, "fullmatch": r.fullmatch, "allowance": r.allowance, "matcher": r.matcher and True}, r)


def applied(rng):
    r = rule(rng)
    t = "".join(word(rng, "ab/.\n", 3) if c == "*" else c for c in r.real.path)
    return r, rng.choice([t, t, t + word(rng, "ab/", 3), mutate(rng, t, "ab/*.")])


def entry(rng):
    names = ["*", "a", "A", "bot", "Bot/1", "", "**", "\u0130", "ab"]
    l = [rng.choice(names) for _ in range(rng.choice([0, 1, 1, 2, 4]))]
    e = urllib.robotparser.Entry()
    e.useragents = l
    return Obj("Entry", {"useragents": l, "rulelines": []}, e), rng.choice([None, "x", "*", "Bot/1", "my-BOT", "a/b", "/a", "", "i\u0307", "x/bot", "CAB/2.0"])


FNS = {
    "HTTPPasswordMgr.is_suburi": (below, MGR.is_suburi),
    "HTTPPasswordMgr._is_suburi_with_scheme": (lambda rng: below(rng, True), MGR._is_suburi_with_scheme),
    "HTTPPasswordMgr.reduce_uri": (url, MGR.reduce_uri),
    "HTTPPasswordMgr._reduce_uri_with_scheme": (url, MGR._reduce_uri_with_scheme),
    "Request.has_header": (hdrs, lambda r, k: req(r).has_header(k)),
    "Request.get_header": (lambda rng: (*hdrs(rng), rng.choice([None, "", "d"])), lambda r, k, d: req(r).get_header(k, d)),
    "Request.header_items": (lambda rng: hdrs(rng)[:1], lambda r: req(r).header_items()),
    "RuleLine.applies_to": (applied, lambda r, t: r.real.applies_to(t)),
    "RuleLine.__str__": (lambda rng: (rule(rng),), lambda r: str(r.real)),
    "Entry.applies_to": (entry, lambda e, u: e.real.applies_to(u)),
}
