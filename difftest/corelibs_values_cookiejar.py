"""Cases of Lib/http/cookiejar.py on actual values, see corelibs_values.py"""

import datetime
import re
import time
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


MON = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec Jaz jan FEB 1 02 12 13 0 +3 1_1 é ３ Januar".split()
DAY = "Mon Tue Wed Thu Fri Sat Sun Wednesday sunday SAT Wdy Wen".split()
ZONES = ["GMT", "UTC", "UT", "Z", "z", "gmt", "", "+0100", "-0800", "-1", "123", "1:", "12:", "+12:30", "1:2", "AM", "pm", "EST", "+12345", "(EST)", "GMT (x_1)", "-", "-0:30", "١"]
T0 = "0123456789:+- \n\tTZz/,.()aPmMé"


def two_digits(rng, *odd):
    return str(rng.choice(odd)) if rng.random() < .25 else "%02d" % rng.randrange(1, 29)


def clock(rng):
    h, m, s = rng.choice([0, 23, 24, 25, rng.randrange(24)]), rng.choice([0, 59, 60, rng.randrange(60)]), rng.choice([0, 59, 61, 62, rng.randrange(60)])
    return rng.choice(["%02d:%02d:%02d" % (h, m, s), "%d:%02d:%02d" % (h, m, s), "%02d%02d%02d" % (h, m, s), "%02d:%02d" % (h, m), "%d%02d" % (h, m), "%02d:%02d:%02d" % (h, m, s)])


def year(rng):
    return rng.choice(["1970", "1994", "1969", "9999", "10000", "0", "94", "70", "26", "76", "77", "99", "500", "999", "1000", str(rng.randrange(1960, 2100)), "%02d" % rng.randrange(100), "2024", "1900"])


def good(rng):
    """A date and a time in their ranges"""
    return "%02d" % rng.randrange(1, 32), rng.choice(MON[:12]), rng.choice([str(rng.randrange(1970, 2100)), "%02d" % rng.randrange(100)]), "%02d:%02d:%02d" % (rng.randrange(25), rng.randrange(60), rng.randrange(62))


def http_date(rng):
    if rng.random() < .5:
        d, m, y, c = good(rng)
        s = rng.choice("- ")
        return mutate(rng, rng.choice(DAY[:7]) + ", " + d + s + m + s + y + " " + c + " " + rng.choice(["GMT", "GMT", "GMT", rng.choice(ZONES)]), T0, .05)
    sep = rng.choice(" --/ ")
    t = rng.choice([rng.choice(DAY) + rng.choice([", ", ", ", ",", " ", ""]), ""]) + two_digits(rng, 0, 1, 31, 32, 123) + sep + rng.choice(MON) + sep + year(rng) + rng.choice([" ", " ", ":", "  ", ""]) + rng.choice([clock(rng), clock(rng), clock(rng), ""]) + rng.choice([" ", " ", ""]) + rng.choice(["GMT", "GMT", rng.choice(ZONES)])
    return mutate(rng, rng.choice(["", "", "", " ", "\u3000"]) + t + rng.choice(["", "", "", " ", "\n"]), T0, .12)


def iso_date(rng):
    if rng.random() < .5:
        d, _, _, c = good(rng)
        s = rng.choice(["-", ""])
        return mutate(rng, str(rng.randrange(1970, 2100)) + s + "%02d" % rng.randrange(1, 13) + s + d + rng.choice([" ", "T"]) + (c if s else c.replace(":", "")) + rng.choice(["Z", "", " " + rng.choice(ZONES)]), T0, .05)
    sep = rng.choice(["-", "-", "/", ""])
    t = year(rng) + sep + rng.choice(["%02d" % rng.randrange(1, 13), "1", "13", "0"]) + sep + two_digits(rng, 0, 1, 31, 32) + rng.choice([" ", "T", "t", "-", ":", "  ", ""]) + rng.choice([clock(rng), clock(rng), ""]) + rng.choice(["", "", "", ".", ".5", ".25"]) + rng.choice([" ", ""]) + rng.choice(["Z", "", rng.choice(ZONES)])
    return mutate(rng, rng.choice(["", "", "", " ", "\u3000"]) + t + rng.choice(["", "", "", " ", "\n"]), T0, .12)


def stamp(rng):
    return rng.choice([0, 1, -1, 86399, 86400, 951782399, 951782400, 253402300799, -62135596800, rng.randrange(0, 4 * 10**9), rng.randrange(-62135596800, 253402300800)])


def timetuple(rng):
    r = rng.choice
    if rng.random() < .5:
        return ((rng.randrange(1970, 10000), rng.randrange(1, 13), rng.randrange(1, 32), rng.randrange(25), rng.randrange(60), r([int, float])(rng.randrange(62))),)
    t = (r([1970, 1969, 9999, 2000, 1900, 2100, rng.randrange(1960, 2500), -5, 10000]), r([1, 12, 0, 13, 2, 3, rng.randrange(1, 13)]), r([1, 31, 0, 32, 28, 29, 30, rng.randrange(1, 32)]), r([0, 24, 25, -1, rng.randrange(24)]), r([0, 59, 60, -1, rng.randrange(60)]), r([0, 61, 62, -1, rng.randrange(60)]))
    if rng.random() < .3:
        t = (*t[:5], float(t[5]))
    return (t + r([(), (), (None,), ("UTC", 1)]),)


def str_parts(rng):
    if rng.random() < .5:
        d, m, y, c = good(rng)
        return (time.localtime()[0], d, m, y, *c.split(":"), rng.choice([None, *ZONES]))
    d = lambda *odd: two_digits(rng, *odd)
    o = lambda *odd: None if rng.random() < .2 else d(*odd)
    return (time.localtime()[0], d(0, 32, 31), rng.choice(MON), year(rng), o(0, 24, 25), o(0, 59, 60), o(0, 61, 62), rng.choice([None, *ZONES]))


def at_now(f):
    """Runs `f` with a clock that stands still"""
    class Clock(datetime.datetime):
        @classmethod
        def now(cls, tz=None):
            return cls.fromtimestamp(at_now.t, tz=tz)

    def g(now, t):
        real, at_now.t = datetime.datetime, now
        C.datetime.datetime = Clock
        try:
            return f(t) if t is not None or now % 2 else f()
        finally:
            C.datetime.datetime = real
    return g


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
    "_timegm": (timetuple, C._timegm),
    "time2isoz": (lambda rng: (stamp(rng), rng.choice([None, stamp(rng), stamp(rng), float(stamp(rng))])), at_now(C.time2isoz)),
    "time2netscape": (lambda rng: (stamp(rng), rng.choice([None, stamp(rng), stamp(rng), float(stamp(rng))])), at_now(C.time2netscape)),
    "offset_from_tz_string": (lambda rng: (mutate(rng, rng.choice(ZONES) if rng.random() < .4 else word(rng, "+-:0123456789", 6) + rng.choice(["", "\n"]), "+-:09\nZ", .2),), C.offset_from_tz_string),
    "_str2time": (str_parts, lambda _, *a: C._str2time(*a)),
    "http2time": (lambda rng: (time.localtime()[0], http_date(rng)), lambda _, t: C.http2time(t)),
    "iso2time": (lambda rng: (time.localtime()[0], iso_date(rng)), lambda _, t: C.iso2time(t)),
}
