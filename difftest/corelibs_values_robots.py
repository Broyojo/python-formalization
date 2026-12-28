"""Cases of urllib.robotparser on actual values, see corelibs_values.py: whole files, from the lines to the answer of can_fetch"""

import urllib.robotparser as rp

from valueslib import Obj, mutate, word

NAMES = ["*", "a", "A", "bot", "Bot", "BOT/1", "ab", "", "\u0130", "**", "my bot"]
PIECES = ["a", "b", "ab", "/", "/", "*", "*", "$", ".", "%41", "%2f", "%2F", "%3f", "%zz", "%", "%2a", "%24", "\u00e9", "%c3%a9", "%C3%A9", "%ff", "\udcff", "\udcc3\udca9", "?", "?", "=", "&", "a=b", "\U0001f600", " ", "~", "+", "%3D", "%26"]
SPACE = ["", " ", " ", "\t", "\u00a0", "  "]


def text(rng):
    return "".join(rng.choice(PIECES) for _ in range(rng.choice([0, 1, 2, 4, 9])))


def pattern(rng):
    return rng.choice(["", "/", "/"]) + text(rng) + rng.choice(["", "", "$", "*", "*$", "$$", "$*$"])


def flat(x):
    if isinstance(x, rp.RuleLine):
        return x.path, x.fullmatch, x.allowance, x.matcher and True
    if isinstance(x, rp.Entry):
        return flat(x.useragents), flat(x.rulelines), x.delay, x.req_rate and tuple(x.req_rate)
    if isinstance(x, dict):
        return [(k, flat(v)) for k, v in x.items()]
    if isinstance(x, (list, tuple)):
        return type(x)(flat(v) for v in x)
    return x


def entry(rng, numbers=False):
    e = rp.Entry()
    e.useragents = [rng.choice(NAMES) for _ in range(rng.choice([0, 1, 1, 2, 4]))]
    e.delay, e.req_rate = rng.choice([None, 0, 5, 10**20]), rng.choice([None, (0, 1), (3, 60)])
    if numbers:
        rules = e.rulelines = [rng.randrange(9) for _ in range(rng.randrange(4))]
    else:
        rules = []
        for _ in range(rng.choice([0, 0, 1, 3])):
            try:
                e.rulelines.append(rp.RuleLine(pattern(rng), rng.random() < .5))
            except ValueError:
                continue
            r = e.rulelines[-1]
            rules.append(Obj("RuleLine", {"path": r.path, "fullmatch": r.fullmatch, "allowance": r.allowance, "matcher": r.matcher and True}, r))
    o = Obj("Entry", {"useragents": e.useragents, "rulelines": rules, "delay": e.delay, "req_rate": e.req_rate}, e)
    if e.req_rate:
        e.req_rate = rp.RequestRate(*e.req_rate)
    return o


def number(rng):
    return rng.choice(["0", "5", " 7", "007", "\u0665", "1.5", "-1", "+1", "1_0", "", "\u00b2", "x", "9" * 25, "\u00a03"])


def line(rng):
    k = rng.choice(["User-agent", "User-agent", "user-AGENT", "Disallow", "Disallow", "Allow", "allow", "Crawl-delay", "Request-rate", "Sitemap", "Foo", ""])
    low = k.lower()
    v = {"user-agent": rng.choice(NAMES), "crawl-delay": number(rng), "request-rate": number(rng) + rng.choice(["/", "/", "", "//"]) + number(rng), "sitemap": "http://h/" + word(rng, "a:?", 3)}.get(low)
    if v is None:
        v = pattern(rng)
    s = rng.choice(SPACE) + k + rng.choice(SPACE[:3]) + rng.choice([":", ":", ":", ":", ":", ":", "", "::"]) + rng.choice(SPACE) + v + rng.choice(SPACE) + rng.choice(["", "", "", "#", "# x: y"])
    return rng.choice(["", "", "#c", s, s, s, s, s, s, s, s, s, mutate(rng, s, ":# \t*$")])


def lines(rng):
    return [line(rng) for _ in range(rng.choice([0, 1, 3, 6, 12, 20]))]


def parsed(l):
    p = rp.RobotFileParser()
    p.parse(l)
    return p


def show(l):
    p = parsed(l)
    return flat(p.entries), flat(p.groups), p.sitemaps, bool(p.last_checked)


def added(l):
    p = rp.RobotFileParser()
    for e in l:
        p._add_entry(e.real)
    return flat(p.entries), flat(p.groups)


def file_text(l, d):
    p = parsed(l)
    p.default_entry = d and d.real
    s = str(p)
    if d is None and p.entries and not any(chr(10) in a or a != a.strip() for e in p.entries for a in e.useragents):
        # the law: what is written is read back; an entry without rules is written with `Allow:`, which is a rule
        want = [(a, r or [("", False, True, None)], c, q) for a, r, c, q in flat(p.entries)]
        assert flat(parsed(s.split("\n")).entries) == want, s
    return s


def query(rng):
    l = ["User-agent: *"] * (rng.random() < .6) + [x for x in lines(rng)]
    pats = [x.partition(":")[2].strip() for x in l if "llow" in x] or [pattern(rng)]
    p = "".join(word(rng, "ab/?", 2) if c in "*$" else c for c in rng.choice(pats))
    host = rng.choice(["", "http://h", "http://h", "//h", "HTTP://u@h:80", "x:", " http://h", "http://[::1", "http://h\u2100"])
    u = host + rng.choice([p, p, p, "/" + p, p + "/", mutate(rng, p, "/?#%a\n"), "/robots.txt", "/robots.txt?", "/%72obots.txt", ""]) + rng.choice(["", "", "", "#f", "?", "?a=b"])
    return l, rng.choice(["x", "*", "Bot/1", "BOT", "my-BOT", "a/b", "", "\u0130", "ab"]), u, rng.random() < .05, rng.random() < .05, rng.choice([0] + [7] * 9)


def fetch(l, agent, url, no, yes, time):
    p = parsed(l)
    p.disallow_all, p.allow_all, p.last_checked = no, yes, time
    return p.can_fetch(agent, url)


FNS = {
    "normalize": (lambda rng: (text(rng),), rp.normalize),
    "normalize_uri": (lambda rng: (text(rng),), rp.normalize_uri),
    "normalize_pattern": (lambda rng: (pattern(rng),), rp.normalize_pattern),
    "translate_pattern": (lambda rng: (pattern(rng),), rp.translate_pattern),
    "RuleLine.__init__": (lambda rng: (pattern(rng), rng.random() < .5), lambda p, a: flat(rp.RuleLine(p, a))),
    "merge_entries": (lambda rng: (entry(rng, True), entry(rng, True)), lambda a, b: flat(rp.merge_entries(a.real, b.real))),
    "RobotFileParser._add_entry": (lambda rng: ([entry(rng, True) for _ in range(rng.randrange(6))],), added),
    "RobotFileParser.parse": (lambda rng: (lines(rng),), show),
    "Entry.__str__": (lambda rng: (entry(rng),), lambda e: str(e.real)),
    "RobotFileParser.__str__": (lambda rng: (lines(rng), rng.choice([None, None, entry(rng)])), file_text),
    "RobotFileParser.can_fetch": (query, fetch),
}
