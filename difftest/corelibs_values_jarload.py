"""MozillaCookieJar._really_load, LWPCookieJar._really_load and CookieJar.make_cookies on actual lines and headers.

The file is an object whose readline gives the lines, or raises; a part of the files is what save of a real jar
writes. The real constructor Cookie runs; the calls of set_cookie, clear, readline, time.time and
_warn_unhandled_exception are recorded in their order. int(text), iso2time and escape_path go to the model as tables
of their real answers for the texts that the real function asks for.
"""
import http.client
import io
import time
import urllib.request
from http import cookiejar

from corelibs_values_ins import patched
from corelibs_values_jartuple import SPACES, URLS

NOW = 1000
cookiejar.int, cookiejar.float = int, float  # names that `patched` can replace
SMALL = ["a", "b", "A", "x y", "é", "", "1", "a=b", "É"]


def attrs(c):
    return (c.version, c.name, c.value, c.port, c.port_specified, c.domain, c.domain_specified, c.domain_initial_dot, c.path, c.path_specified,
            c.secure, c.expires, c.discard, c.comment, c.comment_url, list(c._rest.items()))


class File:
    def __init__(self, reads, log):
        self.reads, self.log = iter(reads), log

    def readline(self):
        self.log.append("read")
        x = next(self.reads, "")
        if isinstance(x, tuple):
            raise ValueError(*x)
        if isinstance(x, int):
            raise OSError(x)
        return x


def table(f, seen):
    """`f`, with its answer for every text noted: the number made an int as Cookie does, None, or False for an exception"""
    def g(x):
        if not isinstance(x, str):
            return f(x)
        seen[x] = False
        r = f(x)
        try:
            seen[x] = None if r is None else int(r)
        except (ValueError, OverflowError):
            pass
        return r
    return g


def load(cls, reads, name, d, e, **patches):
    log = []

    def now():
        log.append("now")
        return NOW + .5
    j = cls()
    j.set_cookie = lambda c: log.append(attrs(c))
    try:
        with patched(cookiejar, _warn_unhandled_exception=lambda: log.append("warn"), **patches), patched(time, time=now):
            r = j._really_load(File(reads, log), name, d, e)
        assert r is None
        end = None
    except Exception as x:
        end = (type(x).__name__, *(() if isinstance(x, UnboundLocalError) else x.args))
    return log, end


def written(rng, cls):
    """What save writes for a jar"""
    j = cls()
    for _ in range(rng.randrange(5)):
        dom = rng.choice([".a.com", "a.com", "b.org", ".B.org"])
        port = rng.choice([None, None, "80", "80,81"])
        value = rng.choice(["1", "v w", "", "q\"r", "a\\b", "é", None])
        flag = lambda: rng.random() < .5
        j.set_cookie(cookiejar.Cookie(rng.choice([0, 1]), rng.choice(["n", "m", "k y", "Path"]), value, port, port is not None and flag(), dom, dom[0] == ".", flag(), rng.choice(["/", "/a b", "/x"]), flag(),
                                      flag(), rng.choice([None, 5, NOW, NOW + 1, 2 * 10**9]), flag(), rng.choice([None, "c c"]), rng.choice([None, "http://u/"]), rng.choice([{}, {"HTTPOnly": ""}, {"Foo": "1"}, {"z": None, "Y": "2"}])))
    out = io.StringIO()
    out.close = lambda: None

    class Os:
        O_CREAT = O_WRONLY = O_TRUNC = 0
        open = staticmethod(lambda *a: 0)
        fdopen = staticmethod(lambda *a: out)
    with patched(cookiejar, os=Os), patched(time, time=lambda: NOW + .5):
        j.save("f", rng.random() < .8, rng.random() < .8)
    return out.getvalue().splitlines(True)


def spoil(rng, lines):
    """The answers of readline: the lines, sometimes with one changed, with an exception, or without the last line end"""
    lines = list(lines)
    r = rng.random()
    if r < .1:
        lines.insert(rng.randrange(len(lines) + 1), rng.choice([5, (7,)]))
    elif r < .13:
        lines.insert(rng.randrange(len(lines) + 1), "")
    elif r < .3 and lines:
        i = rng.randrange(len(lines))
        k = rng.randrange(len(lines[i]) + 1)
        lines[i] = lines[i][:k] + rng.choice(["", "\t", "#", " ", "\"", ";", ",", "="]) + lines[i][k + rng.randrange(2):]
        lines = [x for x in lines if x]
    elif r < .4 and lines:
        lines[-1] = lines[-1].rstrip("\n") or "x"
    return lines


def moz_line(rng):
    if rng.random() < .15:
        return rng.choice(["\n", "  \n", "# c\n", " $x\n", "#HttpOnly_\n", "#HttpOnly_# c\n", "\t\n", "\x1c\n", "x\n", "a\tb\n", "\t\t\t\t\t\t\n", "#HttpOnly_#HttpOnly_.a\tTRUE\t/\tTRUE\t\tn\tv\n", "\r\n"])
    dom = rng.choice([".a.com", "a.com", ".É", "", " .a", ".", "B.C"])
    dot = "TRUE" if dom[:1] == "." else "FALSE"
    f = [dom, dot if rng.random() < .93 else rng.choice(["TRUE", "FALSE", "true"]), rng.choice(["/", "", "/a b"]), rng.choice(["TRUE", "FALSE", "true", ""]),
         rng.choice(["", "0", "5", "1000", "1001", "1000", "1001.9", "00", "2e3", "2000", "-1", " 7 ", "1_0", "-0.5"] * 4 + ["nan", "inf", "x", "0x1", "1e400", "٣"]), rng.choice(SMALL), rng.choice(SMALL + ["v\r", "\u2028"])]
    if rng.random() < .04:
        f = rng.choice([f[:-1], [*f, ""]])
    return rng.choice(["", "", "#HttpOnly_", "#httponly_"] if rng.random() < .4 else [""]) + "\t".join(f) + rng.choice(["\n"] * 12 + ["\n\n", ""])


NAMES = ["f", "it's", "é\n", "", "a\"'b", "\ud800"]


def moz_gen(rng):
    if rng.random() < .3:
        lines = written(rng, cookiejar.MozillaCookieJar)
    else:
        head = rng.choice(["# Netscape HTTP Cookie File\n"] * 8 + ["# HTTP Cookie File\n", "# netscape http COOKIE file x\n", "#Netscape HTTP Cookie File\n", " # HTTP Cookie File\n", "# HTTP Cookie Fil\n", "# HTTP Coo\u212aie File\n", "\n"])
        lines = [head, *(x for x in (moz_line(rng) for _ in range(rng.randrange(6))) if x)]
    a = [spoil(rng, lines), rng.choice(NAMES), rng.random() < .7, rng.random() < .7]
    seen = {}
    load(cookiejar.MozillaCookieJar, *a, float=table(float, seen))
    return [*a, NOW, list(seen.items())]


def moz_call(reads, name, d, e, now, num):
    return load(cookiejar.MozillaCookieJar, reads, name, d, e)


ISO = ["1970-01-01 00:16:40Z", "1970-01-01 00:16:41Z", "2030-01-02 03:04:05Z", "19700101T001641", "x", "", "2030-13-01", "2030-01-01 00:00:00.5Z", "2030-01-01 00:00:.", "20300101000000+0100", "2030-1-1 25:00"]


def lwp_attr(rng):
    k = rng.choice(["path", "domain", "domain", "port", "expires", "expires", "version", "comment", "commenturl", "port_spec", "path_spec", "domain_dot", "secure", "discard", "Foo", "foo", "HttpOnly", "É", "é"])
    v = {"path": ["/", "/a b"], "domain": [".a.com", "B.org", "", "x"], "port": ["80", "80,81"], "expires": ISO, "version": ["0", "1", "1", " 2 ", "x", "", "-1"]}.get(k.lower(), ["1", "", "x y", "None", "False"])
    k = rng.choice([k, k, k, k.upper(), k.title()])
    r = rng.random()
    v = rng.choice(v)
    if r < (.35 if k.lower() in ("port_spec", "path_spec", "domain_dot", "secure", "discard") else .04):
        return k
    return f'{k}="{v}"' if r < .85 or not v.isalnum() else f"{k}={v}"


def lwp_line(rng):
    if rng.random() < .1:
        return rng.choice(["\n", "Set-Cookie3:\n", "Set-Cookie3: \n", "set-cookie3: a=1; domain=x\n", " Set-Cookie3: a=1\n", "Set-Cookie3 a=1\n", "Set-Cookie3:;;,\n", "Set-Cookie3: =1; domain=x\n", "# c\n"])
    one = lambda: "; ".join([rng.choice(["a=1", "a", "n=\"v w\"", "n=\"q\\\"r\"", "domain=z", "é=É"]), *(["domain=\"a.b\""] if rng.random() < .8 else []), *(lwp_attr(rng) for _ in range(rng.randrange(5)))])
    return rng.choice(["Set-Cookie3: "] * 6 + ["Set-Cookie3:", "Set-Cookie3:  \t"]) + ", ".join(one() for _ in range(rng.choice([1, 1, 1, 2, 3]))) + rng.choice(["\n"] * 9 + [" \n"])


def lwp_gen(rng):
    if rng.random() < .3:
        lines = written(rng, cookiejar.LWPCookieJar)
    else:
        head = rng.choice(["#LWP-Cookies-2.0\n"] * 8 + ["#LWP-Cookies-10.25x\n", "#LWP-Cookies-2\n", "#LWP-Cookies-2.\n", "#LWP-Cookies-.0\n", " #LWP-Cookies-2.0\n", "#LWP-Cookies-٢.0\n", "#LWP-Cookies-2.0", "#lwp-cookies-2.0\n"])
        lines = [head, *(lwp_line(rng) for _ in range(rng.randrange(5)))]
    a = [spoil(rng, lines), rng.choice(NAMES), rng.random() < .7, rng.random() < .7]
    iso, ints = {}, {}
    load(cookiejar.LWPCookieJar, *a, iso2time=table(cookiejar.iso2time, iso), int=table(int, ints))
    return [*a, NOW, list(iso.items()), list(ints.items())]


def lwp_call(reads, name, d, e, now, iso, ints):
    return load(cookiejar.LWPCookieJar, reads, name, d, e)


# make_cookies

DATES = ["Wed, 09 Feb 2094 22:23:32 GMT", "Thu, 01 Jan 1970 00:16:40 GMT", "Thu, 01-Jan-70 00:16:41 GMT", "x", "", "09 Foo 2094 22:23:32 GMT", "Wed, 09 Foo 2094 22:23:32 GMT", "1970-01-01"]


def header(rng, ns):
    k = rng.choice(["path", "path", "domain", "port", "version", "version", "max-age", "expires", "secure", "discard", "comment", "HttpOnly", "Foo", "SameSite"])
    v = {"path": ["/", "/a", "/a b", "", "%zz"], "domain": [".Example.com", "example.com", "", "x"], "port": ["80", "80, 81", ""], "version": ["0", "1", "1", "1", "2", "-1", "x"], "max-age": ["0", "10", "x", "-5"],
         "expires": DATES}.get(k, ["1", "", "Lax"])
    k = rng.choice([k, k, k.title(), k.upper()])
    if rng.random() < (.6 if k.lower() in ("secure", "discard", "httponly") else .04):
        return k
    v = rng.choice(v)
    return f'{k}="{v}"' if rng.random() < (.3 if ns else .9) else f"{k}={v}"


def cookie_text(rng, ns):
    first = rng.choice(["a=1", "a=2", "b=1", "a", "b=\"x y\"", "", "=1", "é=1", "a=1=2"])
    return rng.choice(["; ", "; ", ";", " ; "]).join([first, *(header(rng, ns) for _ in range(rng.choice([0, 1, 1, 2, 3])))])


class Response:
    def __init__(self, h2, h1):
        self.m = http.client.HTTPMessage()
        for n, l in (("Set-Cookie2", h2), ("set-cookie", h1)):
            for v in l:
                self.m[n] = v

    def info(self):
        return self.m


def make(h2, h1, r, n, as2109, url, **patches):
    class Jar(cookiejar.CookieJar):
        def clear(self, domain=None, path=None, name=None):
            log.append((domain, path, name))
            super().clear(domain, path, name)
    log = []
    p = cookiejar.DefaultCookiePolicy(rfc2965=r, netscape=n, rfc2109_as_netscape=as2109)
    if as2109 is None and len(h1) % 2:
        del p.rfc2109_as_netscape
    j = Jar(p)
    with patched(cookiejar, _warn_unhandled_exception=lambda: log.append("warn"), **patches), patched(time, time=lambda: NOW + .5):
        out = j.make_cookies(Response(h2, h1), urllib.request.Request(url))
    assert type(out) is list and j._now == p._now == NOW and not len(j)
    return log, [(attrs(c), c.rfc2109) for c in out]


def make_gen(rng):
    h2 = [", ".join(cookie_text(rng, False) for _ in range(rng.choice([1, 1, 2]))) for _ in range(rng.choice([0, 0, 1, 1, 2]))]
    h1 = [cookie_text(rng, True) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    a = [h2, h1, rng.random() < .6, rng.random() < .8, rng.choice([None, None, False, True])]
    url = rng.choice(URLS)
    ints, paths = {}, {}
    esc = cookiejar.escape_path

    def escape(p):
        paths[p] = esc(p)
        return paths[p]
    make(*a, url, int=table(int, ints), escape_path=escape)
    q = urllib.request.Request(url)
    return [*a, NOW, time.localtime(NOW).tm_year, list(ints.items()), (cookiejar.request_path(q), cookiejar.eff_request_host(q)[1], cookiejar.request_port(q), list(paths.items()), SPACES), url]


def make_call(h2, h1, r, n, as2109, now, year, ints, q, url):
    return make(h2, h1, r, n, as2109, url)


FNS = {
    "MozillaCookieJar._really_load": (moz_gen, moz_call),
    "LWPCookieJar._really_load": (lwp_gen, lwp_call),
    "CookieJar.make_cookies": (make_gen, make_call),
}
