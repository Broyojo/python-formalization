"""Cases of Lib/http/cookiejar.py on actual values, see corelibs_values.py"""

import re
from http import cookiejar as C

from valueslib import Obj, mutate, word

LABELS = ["a", "b", "www", "acme", "com", "local", "1", "23", "4", "", "x1", "1x", "EXAMPLE", "é", "İ", "ß", "Σ", "ΑΣ", "-", "co", "uk", "٣", "²"]
ODD = "a1.:\n \t%/@\"é٣Σ\r"


def host(rng):
    k = rng.random()
    if k < .08:
        t = rng.choice(["", ".", "..", "1.2.3.4", ".1", "1.", "\n", ".1\n", "1.2.3.4\n", "a.1\n\n", ".local", "local", "a.local", "[::1]", "a.b.", "٣.٣", "a.٣", "a.²"])
    else:
        t = ".".join(rng.choice(LABELS) for _ in range(rng.randrange(1, 5)))
        if rng.random() < .15:
            t = "." + t
        if rng.random() < .08:
            t += rng.choice(["\n", ".", ".5", ".5\n"])
    if rng.random() < .3:
        t = t.upper() if rng.random() < .5 else t.title()
    return mutate(rng, t, ODD, .1)


def two(rng):
    a = host(rng)
    k = rng.random()
    if k < .15:
        return a, a.swapcase()
    if k < .55:
        i = rng.randrange(len(a) + 1)
        j = a.find(".", i)
        b = a[j:] if j >= 0 and rng.random() < .8 else a[i:]
        return a, b.lower() if rng.random() < .3 else b
    if k < .65:
        i, j = sorted(rng.randrange(len(a) + 1) for _ in range(2))
        return a, a[i:j]
    return a, host(rng)


def quoted(rng):
    return ('"' * rng.randrange(3) + word(rng, 'a"\\ ', 3) + '"' * rng.randrange(3),)


def a_match(rng):
    while True:
        t = word(rng, "ab%0fF é", 8)
        m = re.search(rng.choice(["a*", "b", "^a?", "(%)", "$", "a|é"]), t)
        if m:
            return (m,)


def esc_match(rng):
    h = "0123456789abcdefABCDEF"
    return (C.ESCAPED_CHAR_RE.search(word(rng, "a%é", 3) + "%" + rng.choice(h) + rng.choice(h) + word(rng, "a%", 3)),)


def path(rng):
    t = word(rng, "ab/%%%0aF9 é€😀~;:@&=+$,!*'()?#<>\"\\\n\x7f\x00", 12)
    return t + "\ud800" if rng.random() < .03 else t


URLS = ["http://", "https://", "//", "ftp://u:p@", "http://u@", "HTTP://", "http:", "", "/", "x", "file:///", "http://[::1]", "http://[1.2.3.4]", "http://[v1.a]", "http://[::1", "http://a]", " http://", "http://\t"]


def request(rng):
    h = host(rng) if rng.random() < .8 else ""
    url = rng.choice(URLS) + h + rng.choice(["", "", ":80", ":", ":8x", ":٣", "\u2100", "\uff1a"]) + rng.choice(["", "/", "/a b", "/%41%c3?q", "/" + path(rng).replace("\ud800", ""), "?q", "#f"])
    f = {"full_url": url,
         "host": rng.choice([h, h + ":80", h + ":", h + ":x", h + ": 8_0 ", h + ":-1", h + ":٣", h + ":1:2", h + ":1__0", h + ":+", h + ":" + word(rng, "0189_ +-x٣", 5)]),
         "origin_req_host": two(rng)[1] if rng.random() < .5 else host(rng) if rng.random() < .5 else "x." + h,
         "Host": rng.choice([None, host(rng), host(rng) + ":80", host(rng) + ":80\n", ""])}
    return (Request(f),)


class Request(Obj):
    def __init__(self, f):
        super().__init__("Request", f)
        self.host, self.origin_req_host = f["host"], f["origin_req_host"]

    def get_full_url(self):
        return self.fields["full_url"]

    def get_header(self, name, default=None):
        assert name == "Host"
        h = self.fields["Host"]
        return default if h is None else h


one = lambda g: lambda rng: (g(rng),)
FNS = {
    "is_HDN": (one(host), C.is_HDN),
    "liberal_is_HDN": (one(host), C.liberal_is_HDN),
    "domain_match": (two, C.domain_match),
    "user_domain_match": (two, C.user_domain_match),
    "reach": (one(host), C.reach),
    "strip_quotes": (quoted, C.strip_quotes),
    "unmatched": (a_match, C.unmatched),
    "uppercase_escaped_char": (esc_match, C.uppercase_escaped_char),
    "escape_path": (one(path), C.escape_path),
    "request_host": (request, C.request_host),
    "eff_request_host": (request, C.eff_request_host),
    "request_path": (request, C.request_path),
    "request_port": (request, C.request_port),
    "is_third_party": (request, C.is_third_party),
}
