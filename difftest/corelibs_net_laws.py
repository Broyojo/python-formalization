"""Direct tests of the laws of lean/PyLean/CoreLibs/NetMod/LawEntries.lean on the real modules; corelibs_laws.py runs them. No model is used, no network."""

import http.cookiejar as C
import re
import urllib.request
import urllib.robotparser as R
from unittest import mock

HOSTS = ["", ".", "a", "a.b", ".a.b", "local", "a.local", ".local", "x.y.com", ".y.com", "y.com", "1.2.3.4", ".4", "a..b", "a.b.", "A.B", "\u0130.b", "a.b.c.b.c", "b.c", ".b.c", "\n", "a.1\n"]


def text(rng):
    return rng.choice(HOSTS) if rng.random() < .3 else "".join(rng.choice(["a", "b", "A", ".", ".", "1", "local", "com", "\n", "\u0130"]) for _ in range(rng.randrange(7)))


def hdn(t):
    return not re.search(r"\.[0-9]+$", t) and t != "" and t[0] != "." and t[-1] != "."


def matches(a, b):
    return a == b or hdn(a) and any(a.startswith(b, i) for i in range(1, len(a) + 1)) and b[:1] == "." and hdn(b[1:])


def law_host(rng):
    a, b = text(rng), text(rng)
    if rng.random() < .4:
        b = "." + a.partition(".")[2]
    if rng.random() < .3:
        a = text(rng) + b + text(rng)
    assert C.is_HDN(a) is hdn(a), a
    assert C.domain_match(a, b) is matches(a.lower(), b.lower()), (a, b)
    p, dot, q = a.partition(".")
    reaches = bool(dot) and hdn(a) and ("." in q or q == "local")
    r = C.reach(a)
    assert r == ("." + q if reaches else a), a
    assert not (reaches and hdn(q)) or matches(a, r), a


def cookie(rng, names=None):
    d, p, n = names or (rng.choice(["a.b", ".c.d", "e"]), rng.choice(["/", "/x", "/x/y"]), rng.choice("nm"))
    return C.Cookie(0, n, "v", None, False, d, True, False, p, True, False, rng.choice([None, 0, -1, 1, 5, 6, 7, 10 ** 12]), False, None, None, {})


def law_expiry(rng):
    c, now, clock = cookie(rng), rng.choice([0, -1, 1, 5, 6, 7, 10 ** 12]), rng.choice([0, 5, 6, 7])
    with mock.patch.object(C.time, "time", lambda: clock):
        assert c.is_expired(now) is (c.expires is not None and c.expires <= now)
        assert c.is_expired() is c.is_expired(None) is (c.expires is not None and c.expires <= clock)


def law_clear_expired(rng):
    jar, clock = C.CookieJar(), rng.choice([0, 5, 6, 7])
    for _ in range(rng.randrange(9)):
        jar.set_cookie(cookie(rng))
    before = list(jar)
    with mock.patch.object(C.time, "time", lambda: clock):
        assert jar.clear_expired_cookies() is None
    after = list(jar)
    want = [c for c in before if c.expires is None or c.expires > clock]
    assert len(after) == len(want) and all(x is y for x, y in zip(after, want))
    assert not jar._cookies_lock._is_owned()


def allowed(rules):
    return all(not m for m, _ in rules) or any(m and ok and all(q <= m for q, _ in rules) for m, ok in rules)


def law_allowance(rng):
    e = R.Entry()
    paths = ["", "/", "/a", "/a/", "/a/b", "/*", "/*b", "/a$", "/*$", "/b", "/a/b/c"]
    lines = [(rng.choice(paths), rng.random() < .5) for _ in range(rng.randrange(6))]
    e.rulelines = [R.RuleLine(*x) for x in lines]
    name = rng.choice(["/", "/a", "/a/b", "/a/b/c", "/b", "/ab", "/c"])
    want = allowed([(r.applies_to(name), r.allowance) for r in e.rulelines])
    assert e.allowance(name) is want, (lines, name)
    p = R.RobotFileParser()
    p.parse(["User-agent: *"] + [f"{'Allow' if ok else 'Disallow'}: {path}" for path, ok in lines])
    assert p.can_fetch("x", "http://h" + name) is want, (lines, name)


LAWS = {"cookiejar-host-law": (law_host, 1), "cookiejar-expiry-law": (law_expiry, 1), "cookiejar-clear-expired-law": (law_clear_expired, 1), "robotparser-allowance-law": (law_allowance, 1)}
