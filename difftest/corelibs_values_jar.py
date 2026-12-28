"""Cases of http.cookiejar on actual cookies, jars and headers, see corelibs_values.py"""

import os
import shutil
import tempfile
import time
from http import cookiejar as C

from valueslib import Obj, mutate, word

WORDS = ["foo", "bar", "a", "b c", "x=y", "é", "", '"', "\\", 'q"q', "a;b", "1,2", "v-1", "_", "path", "expires", "Version", "٣", "a\tb", " ", "\n"]
NAMES = ["foo", "bar", "a", "é", "n1", "", "_", "a b", "x-y", "$x"]
DOMAINS = [".acme.com", "acme.com", "www.acme.com", "a", ".", "", "é.x"]
PATHS = ["/", "/a", "/a/b", "/acme", "", "/é", "/b", '/"q']
PORTS = [None, None, "80", "80,8080", ""]
DAY = 86400
HEAD = ["foo", "bar=1", 'a="x y"', 'a="x\\"y"', "a = b", "=", ";", ",", " ", "a=", 'a="', "é", "a=b,c", '"', "\\", "x==y", "a;b", 'k="1,2;3"', "\n", "port", "\xa0"]
PARAMS = ["foo=bar", "foo", "", " ", "expires=Wed, 09 Feb 1994 22:23:32 GMT", "expires=01 Jan 2040 22:23:32 GMT", "Expires=x", "expires", 'expires="Wed, 09-Feb-1994 22:23:32 GMT"', "expires=Wed, 09 Xyz 1994 22:23:32 GMT", "expires=", "domain=.acme.com", "Domain = x ", "Path=/", "path", "secure", "SECURE=1", "version=1", 'Version="1"', "version", "port", 'port="80,81"', "max-age=3", 'a="b"', "a=b=c", "=x", " = ", 'foo="', "İ=1", "\u212a=1", "=", '"x"="y"', "\x1f"]


def text(rng, pool):
    return mutate(rng, rng.choice(pool), 'a1 ;,="\\é\n\t', .1)


def expiry(rng):
    return rng.choice([None, None, 0, -1, 1, 5 * DAY, 1_000_000_000, 951_782_400, 253402300799, rng.randrange(0, 4 * 10**9)])


def fields(c):
    """The attributes in the order of the model"""
    names = ["version", "name", "value", "port", "port_specified", "domain", "domain_specified", "domain_initial_dot", "path", "path_specified", "secure", "expires", "discard", "comment", "comment_url", "_rest", "rfc2109"]
    return {n: getattr(c, n) for n in names} | {"__class__": Obj("type", {"__name__": type(c).__name__})}


class Sub(C.Cookie):
    pass


class Eq(Obj):
    """A cookie: its attributes as the model has them, and the real one"""

    def __init__(self, c):
        Obj.__init__(self, "Cookie", fields(c), c)


def cookie(rng):
    rest = {rng.choice(["HTTPOnly", "HttpOnly", "a", "b", "aa", "é", "Z", "", "SameSite"]): rng.choice([None, "", "x", "x y", 'q"']) for _ in range(rng.choice([0, 0, 1, 2, 4]))}
    port = rng.choice(PORTS)
    return Eq(rng.choice([C.Cookie] * 9 + [Sub])(rng.choice([0, 0, 0, 1, 1, 2, -1]), text(rng, NAMES), rng.choice([None, "no"] + [text(rng, WORDS)] * 6), port, port is not None and rng.random() < .5, rng.choice(DOMAINS), rng.random() < .5, rng.random() < .5,
                                                       rng.choice(PATHS), rng.random() < .5, rng.random() < .5, expiry(rng), rng.random() < .4, rng.choice([None, None, "", "c", "a b"]), rng.choice([None, None, "", "http://x/"]), rest, rng.random() < .3))


def cookies(rng):
    return [cookie(rng) for _ in range(rng.choice([0, 1, 1, 2, 3, 6]))]


class Jars(C.CookieJar):
    pass


def jar(kind=None, filename=False):
    def make(rng):
        j = (kind or rng.choice([C.CookieJar, Jars, C.LWPCookieJar]))()
        for c in cookies(rng):
            j.set_cookie(c.real)
        if rng.random() < .1:
            j._cookies.setdefault(rng.choice(DOMAINS), {})
        if rng.random() < .1:
            j._cookies.setdefault(rng.choice(DOMAINS), {}).setdefault(rng.choice(PATHS), {})
        f = {"_cookies": {d: {p: {n: Eq(c) for n, c in v.items()} for p, v in w.items()} for d, w in j._cookies.items()}, "__class__": Obj("type", {"__name__": type(j).__name__}), "_policy": Obj("Policy", {})}
        if filename:
            j.filename = rng.choice([None, "own"])
            f["filename"] = j.filename
        return Obj("CookieJar", f, j)
    return make


def table(cs):
    """repr of all values that Cookie.__repr__ writes"""
    return [(v, repr(v)) for c in cs for n, v in fields(c).items() if n != "__class__"]


def tree(rng, depth=3):
    return {rng.choice("abcdef"): cookie(rng) if depth == 0 or rng.random() < .4 else tree(rng, depth - 1) for _ in range(rng.randrange(4))}


def real(t):
    return {k: real(v) if isinstance(v, dict) else v.real for k, v in t.items()}


def rows(rng):
    return [[(text(rng, WORDS + NAMES), rng.choice([None, text(rng, WORDS), "ok"])) for _ in range(rng.choice([0, 1, 2, 4]))] for _ in range(rng.randrange(4))]


def join(ls):
    t = C.join_header_words(ls)
    if all(n and not any(c.isspace() or c in "=;," for c in n) for l in ls for n, _ in l):
        assert C.split_header_words([t]) == [l for l in ls if l], t
    return t


class Policy(C.CookiePolicy):
    def __init__(self, d, p):
        self.d, self.p = d, p

    def domain_return_ok(self, d, request):
        return d in self.d

    def path_return_ok(self, p, request):
        return p in self.p

    def return_ok(self, cookie, request):
        return cookie.value != "no"


def asked(rng):
    return jar()(rng), rng.sample(DOMAINS, rng.randrange(2, 8)), rng.sample(PATHS, rng.randrange(3, 9))


def for_domain(j, d, p, t):
    j.real._policy = Policy(d, p)
    return [Eq(c) for c in j.real._cookies_for_domain(t, None)]


def for_request(j, d, p):
    j.real._policy = Policy(d, p)
    return [Eq(c) for c in j.real._cookies_for_request(None)]


def at(now, f):
    """`f()` when the clock says `now`"""
    old = time.time
    time.time = lambda: float(now)
    try:
        return f()
    finally:
        time.time = old


def clock(rng):
    return rng.choice([0, 1, 5 * DAY, 1_000_000_000, 10**10])


def lwp_str(c):
    t = C.lwp_cookie_str(c.real)
    c = c.real
    names = [c.name, *c._rest]
    if all(n and not any(x.isspace() or x in "=;," for x in n) for n in names):
        back, = C.split_header_words([t])
        assert back[0] == (c.name, c.value) and back[-1] == ("version", str(c.version)) and dict(back[1:])["path"] == c._rest.get("path", c.path), t
    return t


def simple(c):
    """The cookies that a Mozilla file keeps: no version, port or comment, `discard` just without an expiry (0 is read as none), texts without tabs and line ends"""
    c = c.real
    return (c.version == 0 and c.name and c.port is None and c.domain and c.domain_specified == c.domain_initial_dot == c.domain.startswith(".") and not c.path_specified
            and c.discard == (c.expires is None) and c.expires != 0 and c.comment is None and c.comment_url is None and not any(x in "\t\r\n" for t in (c.name, c.value or "", c.domain, c.path) for x in t) and c._rest in ({}, {"HTTPOnly": ""}) and not c.rfc2109)


def save(j, name, d, e, now):
    top = tempfile.mkdtemp(dir=os.environ.get("VALUES_TMP"))
    here = os.getcwd()
    os.chdir(top)
    try:
        r = at(now, lambda: j.real.save(name, d, e))
        f, = os.listdir()
        with open(f, newline="") as g:
            t = g.read()
        if all(simple(Eq(c)) for c in j.real) and d and e:
            k = C.MozillaCookieJar()
            k.load(f, True, True)
            want = [vars(c) for c in j.real]
            assert [vars(c) for c in k] == want, (t, want, [vars(c) for c in k])
        return r, (f, t), True
    finally:
        os.chdir(here)
        shutil.rmtree(top)


def tidy(rng):
    """A jar whose cookies a Mozilla file can keep"""
    j = C.MozillaCookieJar()
    for _ in range(rng.randrange(4)):
        d, x = rng.choice([".acme.com", "acme.com", "a"]), rng.choice([None, 1, 10**9])
        j.set_cookie(C.Cookie(0, rng.choice(["foo", "a b", "é"]), rng.choice([None, "x", "x y", ""]), None, False, d, d[0] == ".", d[0] == ".", rng.choice(["/", "/a", ""]), False, rng.random() < .5, x, x is None, None, None, rng.choice([{}, {"HTTPOnly": ""}])))
    return Obj("CookieJar", {"_cookies": {d: {p: {n: Eq(c) for n, c in v.items()} for p, v in w.items()} for d, w in j._cookies.items()}, "filename": None}, j)


def saved(rng):
    j = tidy(rng) if rng.random() < .3 else jar(C.MozillaCookieJar, True)(rng)
    return j, rng.choice([None, "given", "given"]), rng.random() < .5, rng.random() < .5, clock(rng)


def with_table(rng):
    j = jar()(rng)
    return j, table(j.real)


def one_table(rng):
    c = cookie(rng)
    return c, table([c.real])


FNS = {
    "split_header_words": (lambda rng: (["".join(rng.choice(HEAD) for _ in range(rng.randrange(7))) for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))],), C.split_header_words),
    "join_header_words": (lambda rng: (rows(rng),), join),
    "parse_ns_headers": (lambda rng: (time.localtime()[0], [";".join(mutate(rng, rng.choice(PARAMS), ' ="a;', .05) for _ in range(rng.randrange(6))) for _ in range(rng.choice([0, 1, 1, 1, 2]))]), lambda _, h: C.parse_ns_headers(h)),
    "deepvalues": (lambda rng: (tree(rng),), lambda t: [Eq(c) for c in C.deepvalues(real(t))]),
    "CookieJar.__iter__": (lambda rng: (jar()(rng),), lambda j: [Eq(c) for c in j.real]),
    "CookieJar.__len__": (lambda rng: (jar()(rng),), lambda j: len(j.real)),
    "CookieJar.__repr__": (with_table, lambda j, _: repr(j.real)),
    "CookieJar.__str__": (lambda rng: (jar()(rng),), lambda j: str(j.real)),
    "Cookie.__repr__": (one_table, lambda c, _: repr(c.real)),
    "CookieJar._cookies_for_domain": (lambda rng: (*asked(rng), rng.choice(DOMAINS)), for_domain),
    "CookieJar._cookies_for_request": (asked, for_request),
    "CookieJar._cookie_attrs": (lambda rng: (cookies(rng),), lambda l: C.CookieJar()._cookie_attrs([c.real for c in l])),
    "lwp_cookie_str": (lambda rng: (cookie(rng),), lwp_str),
    "LWPCookieJar.as_lwp_str": (lambda rng: (jar(C.LWPCookieJar)(rng), rng.random() < .5, rng.random() < .5, clock(rng)), lambda j, d, e, now: at(now, lambda: j.real.as_lwp_str(d, e))),
    "MozillaCookieJar.save": (saved, save),
}
