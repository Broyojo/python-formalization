"""CookieJar._normalized_cookie_tuples, _cookie_from_cookie_tuple and _cookies_from_attrs_set on actual pairs.

lower, int, escape_path and the white space of re go to the model as tables of their real answers; the path,
the host and the port come from a real request. The arguments of Cookie are recorded, and those of clear.
"""
import re
import urllib.request
from email import policy
from http import cookiejar

from corelibs_values_url import patched

KNOWN = ["version", "expires", "max-age", "domain", "path", "port", "comment", "commenturl", "discard", "secure"]
OTHER = ["foo", "Foo", "FOO", "httponly", "max age", "", "é", "É", "SameSite", "ſecure", "dıscard"]
NOW = 1000

SPACES = "".join(c for c in map(chr, range(0x3001)) if re.match(r"\s", c))


def key(rng):
    k = rng.choice(KNOWN) if rng.random() < .8 else rng.choice(OTHER)
    return rng.choice([k, k, k.upper(), k.title()])


def value(rng, k):
    """A value as split_header_words and parse_ns_headers give it: only expires is a number"""
    r, k = rng.random(), k.lower()
    if r < .12:
        return None
    if k == "expires":
        return rng.choice([NOW - 1, NOW, NOW + 1, 0, 5000, 5000])
    if k in ("version", "max-age"):
        return rng.choice(["0", "1", "1", "2", " 3 ", "-1", "+4", "x", "", "1_0", "٣", "1.5", "0x1", "-0"])
    if k == "domain":
        return rng.choice([".Example.COM", "example.com", "", ".", "..a", "É.org", "a.b.", "İ"])
    if k == "path":
        return rng.choice(["/", "/a/b", "", "a b", "/%7e/%zz", "/é", "/a?b", "//"])
    if k == "port":
        return rng.choice(["80", "80, 81", " 80 ,\t8080\n", "", " ", "8\u00a00", "x"])
    return rng.choice(["", "v", "V é", "1", "no"])


def pairs(rng):
    n = rng.choice([0, 1, 2, 2, 3, 4, 6])
    ks = [key(rng) for _ in range(n)]
    if n > 1 and rng.random() < .35:
        ks[-1] = rng.choice([ks[0], ks[0].swapcase(), "max-age", "Max-Age"])
    return [(k, value(rng, k)) for k in ks]


def first(rng):
    return rng.choice(["a", "A", "é", "", "domain", "path"]), rng.choice(["1", "", None, "x y"])


def sets(rng):
    return [[first(rng), *pairs(rng)] for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]


def tables(sets):
    texts = sorted({t for s in sets for p in s for t in p if isinstance(t, str)})
    ints = []
    for t in texts:
        try:
            ints.append((t, int(t)))
        except ValueError:
            pass
    return [(t, t.lower()) for t in texts], ints


URLS = ["http://www.example.com/a/b/c", "http://example.com", "http://example.com/", "http://EXAMPLE.com:8080/a", "http://localhost/x/", "http://1.2.3.4:80/a?b/c", "http://h:x/a//b", "http://a.b/é/~"]


def request(url, paths):
    r = urllib.request.Request(url)
    return (cookiejar.request_path(r), cookiejar.eff_request_host(r)[1], cookiejar.request_port(r), [(p, cookiejar.escape_path(p)) for p in paths],
            SPACES)


def jar(got, cleared):
    class Jar(cookiejar.CookieJar):
        def clear(self, domain=None, path=None, name=None):
            cleared.append((domain, path, name))
            raise KeyError(domain)
    j = Jar()
    j._now = NOW
    return j


def cookie(*a):
    return (*a[:-1], list(a[-1].items()))


def norm_gen(rng):
    s = sets(rng)
    return [s, *tables(s), NOW]


def norm_call(s, lo, ints, now):
    return [(n, v, list(a.items()), list(b.items())) for n, v, a, b in jar([], [])._normalized_cookie_tuples(s)]


def std_gen(rng):
    std = {}
    for k in rng.sample([k for k in KNOWN if k != "max-age"], rng.randrange(8)):
        v = value(rng, k)
        if v is None:
            if k in ("discard", "secure"):
                v = True
            elif k not in ("port", "comment", "commenturl"):
                continue
        std[k] = v
    if rng.random() < .1:
        std["version"] = rng.choice([0, 1, -1])
    n, v = first(rng)
    rest = list(dict(p for p in pairs(rng) if p[0] in OTHER).items())
    items = list(std.items())
    url = rng.choice(URLS)
    return [n, v, items, rest, request(url, [std["path"]] if "path" in std else []), tables([items])[1], NOW, url]


def std_call(n, v, std, rest, q, ints, now, url):
    cleared = []
    with patched(cookiejar, Cookie=cookie):
        c = jar([], cleared)._cookie_from_cookie_tuple((n, v, dict(std), dict(rest)), urllib.request.Request(url))
    return c, cleared


def set_gen(rng):
    s, url = sets(rng), rng.choice(URLS)
    return [s, request(url, sorted({v for x in s for _, v in x if isinstance(v, str)})), *tables(s), NOW, url]


def set_call(s, q, lo, ints, now, url):
    cleared = []
    with patched(cookiejar, Cookie=cookie):
        r = jar([], cleared)._cookies_from_attrs_set(s, urllib.request.Request(url))
    return r, cleared


FNS = {
    "_normalized_cookie_tuples": (norm_gen, norm_call),
    "_cookie_from_cookie_tuple": (std_gen, std_call),
    "_cookies_from_attrs_set": (set_gen, set_call),
}


# DefaultCookiePolicy.set_ok_domain

HOSTS = ["http://www.example.com/", "http://example.com/", "http://a.b.example.com/", "http://localhost/", "http://1.2.3.4/", "http://x.co.uk/", "http://a.X.co.UK:80/", "http://foo.local/", "http://uk/", "http://.a.com/", "http://a.b.local/"]


def ok_gen(rng):
    url = rng.choice(HOSTS)
    host, erhn = cookiejar.eff_request_host(urllib.request.Request(url))
    r = rng.random()
    if r < .55:
        k = rng.randrange(len(erhn) + 1)
        d = rng.choice(["", ".", "."]) + rng.choice([erhn, erhn[k:], erhn.partition(".")[2], erhn.rpartition(".")[2]])
    else:
        d = rng.choice([".co.uk", ".CO.uk", ".foo.uk", "co.uk", ".co.com", ".a.co.uk", ".", "", "..", ".local", "example", ".example.com", ".www.example.com", ".3.4", ".foo", ".com.", ".ac.u"])
    version, strict, flags = rng.choice([0, 0, 1, 2]), rng.random() < .5, rng.randrange(8)
    block, allow = rng.random() < .08, rng.random() < .08
    return [(block, allow, rng.random() < .9, strict), flags, d, version, host, erhn, cookiejar.domain_match(erhn, d), bool(cookiejar.IPV4_RE.search(host)),
            [(t, t.lower()) for t in {d[i:j] for i in range(len(d) + 1) for j in range(i, len(d) + 1)} if t != t.lower()], url]


def ok_call(q, flags, d, version, host, erhn, m, ip, lo, url):
    block, allow, specified, strict = q
    p = cookiejar.DefaultCookiePolicy(blocked_domains=[d] if block else [], allowed_domains=["other.example"] if allow else None, strict_domain=strict, strict_ns_domain=flags)
    assert not allow or d != "other.example"
    c = cookiejar.Cookie(version, "a", "b", None, False, d, specified, d.startswith("."), "/", False, False, None, True, None, None, {})
    c.domain = d
    return p.set_ok_domain(c, urllib.request.Request(url))


FNS["set_ok_domain"] = (ok_gen, ok_call)


# EmailPolicy._fold: the header factory makes a recorder of the name and the text

class Folded:
    def __init__(self, text, policy=None):
        self.name, self.text, self.policy = "x", text, policy

    def fold(self, *, policy):
        assert self.policy in (None, policy)
        if self.text == "bad":
            raise LookupError("factory")
        return self.text


def factory(name, text):
    return Folded("bad" if name == "bad" else name + "\0" + text)


def fold_gen(rng):
    name = rng.choice(["Subject", "a", "", "bad", "é"])
    k = rng.choice([None, 0, 1, 5, 10, 78])
    chars = rng.choice(["ab ", "ab \n\r", "a\r\n\u2028\x0b\x85", "aé\n", "a\udc80\r\n", "a\ud800\ue000\n"])
    n = rng.choice([0, 1, 3, 8, k or 4, max(0, (k or 9) - len(name) - 2), max(0, (k or 9) - len(name) - 1)])
    text = "".join(rng.choice(chars) for _ in range(n))
    if rng.random() < .5:
        text += rng.choice(["\n", "\r", "\r\n", "\n\r"]) + rng.choice([" ", ""]) + "x" * max(0, (k or 5) + rng.choice([-2, -1, 0, 1])) + rng.choice(["", "\n", "\r\n", "é", "\udcff"])
    head = rng.random() < .1
    return [rng.choice(["long", "long", "long", "all", "none", "none"]), k, rng.choice(["\n", "\r\n", ""]), rng.random() < .5, name, head, rng.choice([text, "bad"]) if head else text, rng.random() < .5]


def fold_call(src, k, sep, utf8, name, head, text, binary):
    p = policy.EmailPolicy(refold_source=src, max_line_length=k, linesep=sep, utf8=utf8, header_factory=factory)
    v = Folded(text, p) if head else text
    return p._fold(name, v, binary) if binary or len(text) % 2 else p._fold(name, v)


FNS["EmailPolicy._fold"] = (fold_gen, fold_call)
