"""Cases of urllib.request (proxies, authorities, passwords, handlers) for corelibs_values.py. Nothing asks a host: socket, the settings of macOS and the environment are replaced by the case."""

import ast
import base64
import hashlib
import os
import socket
import sys
import time
import types
import urllib.error
import urllib.request as R
from fnmatch import fnmatch

from corelibs_values_ins import ERR, answer, patched


def darwin():
    """The functions that urllib.request defines on macOS only, from its source, with a `_scproxy` of the test"""
    with open(R.__file__) as f:
        tree = ast.parse(f.read())
    (node,) = [n for n in tree.body if isinstance(n, ast.If) and ast.unparse(n.test) == "sys.platform == 'darwin'"]
    old = sys.modules.get("_scproxy")
    sys.modules["_scproxy"] = types.SimpleNamespace(_get_proxy_settings=None, _get_proxies=None)
    ns = dict(vars(R))
    try:
        exec(compile(ast.Module(node.body, []), R.__file__, "exec"), ns)
    finally:
        if old is None:
            del sys.modules["_scproxy"]
        else:
            sys.modules["_scproxy"] = old
    return ns


MAC = darwin()
NAMES = ["example.com", "Example.COM", "a.b", "b", "localhost", "1.2.3.4", "é.x", "", ".", "x", "com", "ample.com"]


def host(rng):
    h = rng.choice(NAMES)
    if rng.random() < .3:
        h = rng.choice(["www.", "a.", "x", "."]) + h
    if rng.random() < .3:
        h += rng.choice([":80", ":", ":8080", ":a", ":٣", ":1:2", "\n", ":1\n", ".", "]"])
    return h


def items(rng, sep, extra=()):
    def one():
        s = rng.choice([host(rng), rng.choice(["", ".", "..", "*."]) + host(rng), rng.choice(["", " ", "*", "...", *extra])])
        return rng.choice(["", "", " ", "\t", "\u2003"]) + s + rng.choice(["", "", " ", "\n"])
    return sep.join(one() for _ in range(rng.randrange(4)))


def noproxy(rng):
    return rng.choice(["*", "", "* "]) if rng.random() < .15 else items(rng, ",")


def proxies(rng):
    d = {}
    if rng.random() < .85:
        d["no"] = noproxy(rng)
    if rng.random() < .3:
        d[rng.choice(["http", "NO", "ftp"])] = "x"
    return list(d.items())


def environ(rng):
    d = {}
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        k = rng.choice(["no_proxy", "no_proxy", "NO_PROXY", "No_Proxy", "http_proxy", "HTTP_PROXY", "REQUEST_METHOD", "_proxy", "x", "no-proxy", "a_b_proxy"])
        d[k] = rng.choice(["", noproxy(rng).replace("\0", "")])
    return list(d.items())


def with_env(env, f, *a):
    with patched(os, environ=dict(env)):
        return f(*a)


def winreg_gen(rng):
    h = host(rng)
    o = items(rng, ";", ["<local>", "<local>", "<LOCAL>", "?", "[ab]", "*.com"])
    return [h, o, [(s.strip(), fnmatch(R._splitport(h)[0], s.strip())) for s in o.split(";")]]


def mac_gen(rng):
    return [environ(rng), host(rng), ERR(1) if rng.random() < .1 else rng.random() < .5]


def mac_call(env, h, sysconf):
    def sysc(x):
        assert x == h
        return answer(sysconf)
    old = MAC["proxy_bypass_macosx_sysconf"]
    MAC["proxy_bypass_macosx_sysconf"] = sysc
    try:
        return with_env(env, MAC["proxy_bypass"], h)
    finally:
        MAC["proxy_bypass_macosx_sysconf"] = old


def get_gen(rng):
    return [environ(rng), ERR(2) if rng.random() < .1 else proxies(rng)]


def get_call(env, m):
    old = MAC["_get_proxies"]
    MAC["_get_proxies"] = lambda: dict(answer(m)) if isinstance(m, list) else answer(m)
    try:
        return sorted(with_env(env, MAC["getproxies"]).items())
    finally:
        MAC["_get_proxies"] = old


ADDR = ["127.0.0.1", "1.2.3.4", "::1", "5.6.7.8"]


def local_gen(rng):
    a = rng.choice(["", "localhost", "LOCALHOST", "me", "Me", "h", "localhost:80", "é", rng.choice(ADDR)])
    return [rng.choice([None, "me", "me", "h", ""]), [(a, rng.choice([None, *ADDR]))], rng.sample(ADDR, rng.randrange(4)), a, rng.random() < .6]


def local_call(name, table, names, a, resolve):
    def raising(v, e):
        if v is None:
            raise e
        return v
    n = len(name or "") + len(names)
    fail = [socket.gaierror, AttributeError][n % 2]
    with patched(socket, gethostname=lambda: raising(name, fail), gethostbyname=lambda x: raising(dict(table)[x], [socket.gaierror, AttributeError, UnicodeEncodeError("idna", "", 0, 1, "")][n % 3])), \
         patched(R.FileHandler, get_names=lambda self: tuple(names)):
        return R._is_local_authority(a, resolve)


def proxy_gen(rng):
    r = rng.random()
    if r < .5:
        t = rng.choice(["", "", "http:", "HTTP:", "a:", ":", "É:"]) + rng.choice(["", "/", "//", "//", "//", "///"]) + rng.choice(["", "", "u@", "u:p@", "u:p/q@", "u@v@", "u:p:q@", "u/v@", ":@", "@"]) + \
            rng.choice(["h", "h:80", "", "[::1]"]) + rng.choice(["", "", "/", "/x@y", "/x", "?q", "@"])
    else:
        t = "".join(rng.choice("//::@@au\n'") for _ in range(rng.randrange(9)))
    return [t]


# Password managers

def uri(rng):
    r = rng.random()
    if r < .04:
        return rng.choice(["http://[x]/", "//[::1", "http://a]b/", "http://\u2100/", "http://[::1]:80/"])
    a = rng.choice(["h", "h", "g", "h:80", "h:443", "h:", "H", "h:8080", "[::1]", "u@h"])
    p = rng.choice(["", "/", "/", "/a", "/a/", "/a/b", "/ab", "/a//b", "/a?q", "/a#f"])
    return a + rng.choice(["", p]) if r < .25 else rng.choice(["http:", "http:", "https:", "", "ftp:", "HTTP:"]) + "//" + a + p


def uris(rng):
    return uri(rng) if rng.random() < .6 else [uri(rng) for _ in range(rng.randrange(4))]


REALMS = [None, None, "", "r", "s"]
MGR, DEF, PRIOR = R.HTTPPasswordMgr, R.HTTPPasswordMgrWithDefaultRealm, R.HTTPPasswordMgrWithPriorAuth


def shown(m):
    return [(r, [(k, v) for k, v in d.items()]) for r, d in m.passwd.items()]


def loaded(cls, store):
    m = cls()
    m.passwd = {r: {tuple(k): v for k, v in d} for r, d in store}
    return m


def stores(rng):
    m = MGR()
    for i in range(rng.randrange(6)):
        try:
            m.add_password(rng.choice(REALMS), uris(rng), rng.choice(["u", "", None, "v"]), rng.choice([i, None, "p"]))
        except ValueError:
            pass
    return shown(m)


def auths(rng):
    m = PRIOR()
    for i in range(rng.randrange(6)):
        try:
            m.update_authenticated(uris(rng), rng.choice([True, False, i]))
        except ValueError:
            pass
    return list(m.authenticated.items())


def state(f, *a):
    try:
        f(*a)
    except ValueError as e:
        t = "does not appear to be an IPv4 or IPv6 address"
        # the project's model of urllib.parse has ~ for the repr of the host, see corelibs_values.agrees
        return type(e).__name__, ("~" + t,) if e.args[0].endswith(" " + t) else e.args


def add_call(store, *a):
    m = loaded(MGR, store)
    r = state(m.add_password, *a)
    return shown(m), r


def prior(d):
    m = PRIOR()
    m.authenticated = dict(d)
    return m


def update_call(d, u, x):
    m = prior(d)
    r = state(m.update_authenticated, u, *([] if x is False else [x]))
    return list(m.authenticated.items()), r


def is_call(d, u):
    before = list(d)
    m = prior(d)
    r = m.is_authenticated(u)
    assert list(m.authenticated.items()) == before
    return r


# Basic and digest authentication: the test records what base64 and the hashes get and give

WORDS = ["", "u", "p", "u:p", "é", "\u20ac", "\ud800", "None", " a ", "x\"y", "\U0001f600", "a" * 50]


def word(rng):
    return rng.choice(WORDS) if rng.random() < .8 else "".join(rng.choice("ab:, \"'é\udc80") for _ in range(rng.randrange(6)))


def asc(rng):
    return word(rng) if rng.random() < .05 else rng.choice(["", "u", "p", "u:p", "None", " a ", "x\"y", "a" * 50, "~!\0"])


def headers(rng, names):
    return [(n, rng.choice(["", "x", "Basic dTpw", word(rng)])) for n in rng.sample(names, rng.randrange(len(names) + 1))]


def basic(user, pw):
    try:
        b = f"{user}:{pw}".encode()
    except UnicodeEncodeError:
        return []
    return [(b.decode("latin-1"), base64.b64encode(b).decode())]


def request(h, u):
    r = R.Request("http://h/")
    r.headers, r.unredirected_hdrs, r.timeout = dict(h), dict(u), 5
    return r


class Parent:
    def __init__(self):
        self.calls = []

    def open(self, *a, **k):
        self.calls.append((a, k))
        return "opened"


class Passwords:
    def __init__(self, *found):
        self.found, self.asked = found, []

    def add_password(self):
        pass

    def find_user_password(self, *a):
        self.asked.append(a)
        return self.found


AUTH = ["Authorization", "Proxy-authorization", "X"]


def retry_gen(rng):
    user, pw = word(rng), None if rng.random() < .1 else word(rng)
    h, u = headers(rng, AUTH), headers(rng, AUTH)
    name = rng.choice(AUTH[:2] + ["proxy-AUTHORIZATION"])
    b = basic(user, pw)
    if b and rng.random() < .3:
        (h if rng.random() < .5 else u).append(("Zz", "z"))
        d = dict(u)
        d[name] = "Basic " + b[0][1]
        u = list(d.items())
    return [b, user, pw, name, h, u]


def retry_call(b, user, pw, name, h, u):
    m, r = R.AbstractBasicAuthHandler(Passwords(user, pw)), request(h, u)
    m.auth_header, m.parent = name, Parent()
    x = m.retry_http_basic_auth("host", r, "realm")
    assert m.passwd.asked == [("realm", "host")]
    assert m.parent.calls == ([] if x is None else [((r,), {"timeout": 5})]) and x in (None, "opened")
    return (list(r.headers.items()), list(r.unredirected_hdrs.items())), x is not None


def request_gen(rng):
    user, pw = rng.choice([None, word(rng)]), rng.choice([None, word(rng)])
    return [basic(user, pw), rng.choice([True, True, False, None]), str(user), str(pw), headers(rng, AUTH[rng.randrange(2):]), headers(rng, AUTH[rng.randrange(2):])]


def request_call(b, i, user, pw, h, u):
    p, r = Passwords(*(None if x == "None" and len(h) % 2 else x for x in (user, pw))), request(h, u)
    if i is not None:
        p.is_authenticated = lambda url: i if url == r.full_url else None
    assert R.AbstractBasicAuthHandler(p).http_request(r) is r
    assert p.asked in ([], [(None, r.full_url)])
    return list(r.headers.items()), list(r.unredirected_hdrs.items())


class Recorded:
    """hashlib for urllib.request, with a table of what each hash got and gave"""

    def __init__(self):
        self.tables = {n: {} for n in ("md5", "sha1", "sha256")}

    def __getattr__(self, name):
        def f(b):
            d = getattr(hashlib, name)(b)
            self.tables[name][b.decode("latin-1")] = d.hexdigest()
            return d
        return f

    def lists(self):
        return [list(self.tables[n].items()) for n in ("md5", "sha1", "sha256")]


def recording(f, *a):
    rec = Recorded()
    with patched(R, hashlib=rec):
        try:
            f(*a)
        except (ValueError, urllib.error.URLError):
            pass
    return rec


ALG = ["MD5", "MD5", "SHA", "SHA-256", "md5", "MD5-sess", "", "SHA-512", "é'"]


def impls_call(m, s, x, name, t, d):
    H, KD = R.AbstractDigestAuthHandler(Passwords()).get_algorithm_impls(name)
    return H(t), KD(t, d)


def impls_gen(rng):
    a = [rng.choice(ALG), asc(rng), asc(rng)]
    rec = Recorded()
    for t in (a[1], a[1] + ":" + a[2]):
        with patched(R, hashlib=rec):
            try:
                R.AbstractDigestAuthHandler(Passwords()).get_algorithm_impls(a[0])[0](t)
            except ValueError:
                pass
    return [*rec.lists(), *a]


def digest_handler(count, last, found=()):
    h = R.AbstractDigestAuthHandler(Passwords(*found))
    h.nonce_count, h.last_nonce = count, last
    return h


def with_clock(ctime, random, f, *a):
    def rnd(n):
        assert n == 8
        return random.encode("latin-1")
    with patched(time, ctime=lambda: ctime), patched(R, _randombytes=rnd):
        return f(*a)


def cnonce_call(s, n, nonce, ctime, random):
    return with_clock(ctime, random, digest_handler(n, None).get_cnonce, nonce)


def clock(rng):
    return time.ctime(rng.randrange(2**31)), "".join(chr(rng.randrange(256)) for _ in range(8))


def cnonce_gen(rng):
    a = [rng.choice([0, 1, 9, 10, 255, 12345678901]), asc(rng), *clock(rng)]
    return [recording(cnonce_call, None, *a).lists()[1], *a]


def auth_gen(rng):
    ch = {"realm": asc(rng), "nonce": rng.choice(["n", "n", "m", asc(rng)])}
    for k, l, p in (("qop", ["auth", "auth", "auth,auth-int", "auth-int,auth", "auth-int, auth", "auth-int", "", "Auth"], .7), ("algorithm", ALG, .4), ("opaque", ["", "o", asc(rng)], .5), ("stale", ["x"], .1)):
        if rng.random() < p:
            ch[k] = rng.choice(l)
    if rng.random() < .08:
        del ch[rng.choice(["realm", "nonce"])]
    l = list(ch.items())
    rng.shuffle(l)
    a = [l, None if rng.random() < .08 else asc(rng), asc(rng), rng.choice(["GET", "POST", "é"]) if rng.random() < .2 else "GET",
         rng.choice(["/", "/a?b=c", "", "http://h/x"]), rng.choice([0, 1, 9, 15, 254, 2**32 - 1, 2**32]), rng.choice([None, "n", "n", "m"]), *clock(rng)]
    rec = recording(auth_call, None, None, None, *a)
    return [*rec.lists(), *a]


def auth_call(m, s, x, chal, user, pw, method, selector, count, last, ctime, random):
    h = digest_handler(count, last, (user, pw))
    r = types.SimpleNamespace(full_url="http://h/", data=None if count % 2 else b"x", get_method=lambda: method, selector=selector)
    try:
        t, e = with_clock(ctime, random, h.get_authorization, r, dict(chal)), None
    except (ValueError, urllib.error.URLError) as x:
        t, e = None, (type(x).__name__, x.args)
    assert h.passwd.asked in ([], [(dict(chal).get("realm"), "http://h/")])
    return (h.nonce_count, h.last_nonce, t), e


FNS = {
    "proxy_bypass_environment": (lambda rng: [proxies(rng), host(rng), None if rng.random() < .3 else proxies(rng)],
                                 lambda env, h, p: with_env([(k + "_proxy", v) for k, v in env if k.islower() and v], R.proxy_bypass_environment, h, *([] if p is None else [dict(p)]))),
    "_proxy_bypass_winreg_override": (winreg_gen, lambda h, o, t: R._proxy_bypass_winreg_override(h, o)),
    "proxy_bypass": (mac_gen, mac_call),
    "getproxies": (get_gen, get_call),
    "_is_local_authority": (local_gen, local_call),
    "_parse_proxy": (proxy_gen, R._parse_proxy),
    "HTTPPasswordMgr.add_password": (lambda rng: [stores(rng), rng.choice(REALMS), uris(rng), rng.choice(["u", None]), rng.randrange(9)], add_call),
    "HTTPPasswordMgr.find_user_password": (lambda rng: [stores(rng), rng.choice(REALMS), uri(rng)], lambda s, r, u: loaded(MGR, s).find_user_password(r, u)),
    "HTTPPasswordMgrWithDefaultRealm.find_user_password": (lambda rng: [stores(rng), rng.choice(REALMS), uri(rng)], lambda s, r, u: loaded(DEF, s).find_user_password(r, u)),
    "HTTPPasswordMgrWithPriorAuth.update_authenticated": (lambda rng: [auths(rng), uris(rng), rng.choice([True, False, 2])], update_call),
    "HTTPPasswordMgrWithPriorAuth.is_authenticated": (lambda rng: [auths(rng), uri(rng)], is_call),
    "AbstractBasicAuthHandler.retry_http_basic_auth": (retry_gen, retry_call),
    "AbstractBasicAuthHandler.http_request": (request_gen, request_call),
    "AbstractDigestAuthHandler.get_algorithm_impls": (impls_gen, impls_call),
    "AbstractDigestAuthHandler.get_cnonce": (cnonce_gen, cnonce_call),
    "AbstractDigestAuthHandler.get_authorization": (auth_gen, auth_call),
}
