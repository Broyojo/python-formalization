"""Cases of urllib.request and urllib.robotparser on actual values, see corelibs_values.py"""

import http.cookiejar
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
    return Obj("Entry", {"useragents": l, "rulelines": [], "delay": None, "req_rate": None}, e), rng.choice([None, "x", "*", "Bot/1", "my-BOT", "a/b", "/a", "", "i\u0307", "x/bot", "CAB/2.0"])


def group_file(rng):
    p, fields = urllib.robotparser.RobotFileParser(), {}
    p.last_checked = rng.choice([0, 1, 9, 9])
    for k in range(rng.choice([0, 1, 2, 4])):
        o, _ = entry(rng)
        name = rng.choice(["*", "bot", "bot/1", "a", "i\u0307"])
        o.real.delay, o.real.req_rate = o.fields["delay"], o.fields["req_rate"] = rng.choice([(None, None), (k, None), (None, k), (k, k + 5)])
        p.groups[name], fields[name] = o.real, o
    names = {id(o.real): o for o in fields.values()}
    f = Obj("RobotFileParser", {"groups": fields, "last_checked": p.last_checked}, p)
    f.names = names
    return f, rng.choice(["x", "*", "Bot/1", "BOT", "my-BOT", "a/b", "", "\u0130", "ab"])


def find(f, u):
    e = f.real._find_entry(u)
    return e and f.names[id(e)]


def cookie(rng):
    text = lambda: word(rng, "ab%s=;\u00e9", 3)
    c = {"name": text(), "value": rng.choice([None, "", text()]), "domain": text(), "path": text(), "port": rng.choice([None, "", "80", "80,81"])}
    return (Obj("Cookie", c),)


def real_cookie(c):
    f = c.fields
    r = http.cookiejar.Cookie(0, f["name"], f["value"], f["port"], f["port"] is not None, f["domain"], False, False, f["path"], True, False, None, True, None, None, {})
    r.port, r.domain = f["port"], f["domain"]
    return r


def full(rng):
    u = rng.choice(["http:", "HTTP:", "file:", "a.b+c:", "\u0130:", ":", "", "a/b:", "mailto:"]) + rng.choice(["//", "//", "/", ""]) + rng.choice(["h", "", "u%40x", "h%zz", "%C3%A9", "%ff", "\u00e9%41", "a:80"]) + rng.choice(["", "/", "/p%20", "?q", "#f", "/a//b:c", "\n/x"])
    u, whole = mutate(rng, u, "/:?#%4a", .2), word(rng, "ab'#", 3)
    return u, whole, repr(whole)


def parse(u, whole, _):
    r = object.__new__(type("Request", (), {"full_url": whole, "_parse": urllib.request.Request._parse}))
    r._full_url = u
    r._parse()
    return r.type, r.host, r.selector


FNS = {
    "Request._parse": (full, parse),
    "RobotFileParser._find_entry": (group_file, find),
    "RobotFileParser.crawl_delay": (group_file, lambda f, u: f.real.crawl_delay(u)),
    "RobotFileParser.request_rate": (group_file, lambda f, u: f.real.request_rate(u)),
    "Cookie.__str__": (cookie, lambda c: str(real_cookie(c))),
    "parse_http_list": (lambda rng: (word(rng, "ab \t,,\"\"\\\u00a0=", rng.choice([4, 12, 24])),), urllib.request.parse_http_list),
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
