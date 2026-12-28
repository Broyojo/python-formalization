"""Cases of urllib.request (proxies, authorities, passwords, handlers) for corelibs_values.py. Nothing asks a host: socket, the settings of macOS and the environment are replaced by the case."""

import array
import ast
import base64
import email
import hashlib
import io
import os
import socket
import string
import sys
import tempfile
import time
import types
import urllib.error
import urllib.parse
import urllib.request as R
import warnings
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


# Openers and requests

class Late(R.HTTPHandler):
    pass


class Both(R.FTPHandler, R.DataHandler):
    pass


class Own(R.BaseHandler):
    pass


CLASSES = [R.ProxyHandler, R.UnknownHandler, R.HTTPHandler, R.HTTPDefaultErrorHandler, R.HTTPRedirectHandler, R.FTPHandler, R.FileHandler, R.HTTPErrorProcessor,
           R.DataHandler, R.HTTPSHandler, Late, Both, Own, R.CacheFTPHandler, R.BaseHandler, R.AbstractHTTPHandler, R.HTTPCookieProcessor, object]
SUB = [(i, j) for i, a in enumerate(CLASSES) for j, b in enumerate(CLASSES) if issubclass(a, b)]


def build_gen(rng):
    return [SUB, list(range(10)), [(rng.random() < .5, rng.randrange(len(CLASSES)), i) for i in range(rng.choice([0, 1, 1, 2, 3, 5]))]]


def build_call(sub, defaults, hs):
    class Opener:
        def __init__(self):
            self.got = []

        def add_handler(self, h):
            self.got.append(h)
    args = [CLASSES[c] if t else CLASSES[c]() for t, c, _ in hs]
    with patched(R, OpenerDirector=Opener):
        got = R.build_opener(*args).got
    return [(CLASSES.index(type(h)), next((i for i, a in enumerate(args) if a is h), -1)) for h in got]


METHODS = ["http_open", "http_open", "https_open", "http_request", "http_response", "https_request", "http_error_404", "http_error_404", "http_error_302", "http_error_30x", "http_error_auth_x",
           "http_error", "http_errors", "http_error_", "http_error_-1", "http_error_٤", "http_error_ 4", "ftp_error_1_0", "a_errors_7", "default_open", "unknown_open", "redirect_request", "do_open", "proxy_open", "do_request_", "do_request",
           "x_openx", "x_y_open", "open", "x", "_open", "__open", "x_", "x_Open", "x__open", "é_open", "proxy_response"]
BASE = set(dir(R.BaseHandler)) | {"__firstlineno__", "__static_attributes__"}


def as_int(t):
    try:
        return int(t)
    except ValueError:
        return None


def add_handler_gen(rng):
    hs = [(i, rng.choice([100, 500, 500, 500, 501, 900]), sorted(BASE | set(rng.sample(METHODS, rng.choice([0, 1, 2, 3, 6]))))) for i in range(rng.choice([1, 2, 3, 5]))]
    texts = {m[k:] for _, _, ms in hs for m in ms for k in range(len(m) + 1)}
    return [[(t, as_int(t)) for t in sorted(texts) if as_int(t) is not None], hs]


def add_handler_call(ints, hs):
    o, r = R.OpenerDirector(), []
    for i, order, ms in hs:
        d = {m: lambda self: 1 / 0 for m in ms if m not in BASE}
        h = type("H", (R.BaseHandler,), {**d, "handler_order": order})()
        assert dir(h) == ms, set(dir(h)) ^ set(ms)
        h.__dict__["#"] = i
        o.add_handler(h)
        r.append(getattr(h, "parent", None) is o)
    def ids(l):
        return [h.__dict__["#"] for h in l]
    d = {f"{n} {p}": ids(l) for n, t in (("open", o.handle_open), ("response", o.process_response), ("request", o.process_request)) for p, l in t.items()}
    d |= {f"error {p} {'i' if isinstance(k, int) else 's'}{k}": ids(l) for p, t in o.handle_error.items() for k, l in t.items()}
    return ids(o.handlers), sorted(d.items()), r


def data_gen(rng):
    return rng.choice([None, None, ("file",), ("other",), ("str", rng.randrange(3)), ("buffer", rng.choice([0, 1, 7, 100])), ("buffer", 12)])


def data_of(d):
    if d is None:
        return None
    if d[0] == "file":
        return io.BytesIO(b"abc")
    if d[0] == "other":
        return iter([b"a"])
    if d[0] == "str":
        return "é" * d[1]
    return array.array("I", [1, 2, 3]) if d[1] == 12 else bytes(d[1])


VERBS = ["GET", "POST", "PUT", "PATCH", "put", "HEAD", "DELETE", "Post", ""]
HDRS = ["Content-type", "Content-length", "Transfer-encoding", "Host", "User-agent"]


def do_request_gen(rng):
    host = rng.choice([None, "", "h", "h", "h", "h:80"])
    full = rng.choice(["http://h/", "http://g:8/x?y", "ftp://u@é/", "http://h", "http:///x"])
    sel = full if rng.random() < .5 else rng.choice(["/", "/x", ""])
    a = R._splithost(R._splittype(full)[1])[0]
    add = [(rng.choice(["User-agent", "user-AGENT", "X", "host", "content-length", "é"]), rng.choice(["a", "b"])) for _ in range(rng.randrange(4))]
    return [host, data_gen(rng), sel, full, rng.choice(VERBS), a, add, headers(rng, HDRS)[:rng.randrange(4)], headers(rng, HDRS)[:rng.randrange(4)]]


def plain(h, u, host, method, sel, full, data=None):
    r = request(h, u)
    r.host, r.method, r.selector, r._full_url, r.fragment = host, method, sel, full, None
    r._data = data
    return r


def do_request_call(host, data, sel, full, method, auth, add, h, u):
    r = plain(h, u, host, method, sel, full, data_of(data))
    m = R.AbstractHTTPHandler()
    m.parent = types.SimpleNamespace(addheaders=add)
    try:
        assert m.do_request_(r) is r
    except urllib.error.URLError as e:
        raise type("URLError", (Exception,), {})(*e.args)
    return list(r.headers.items()), list(r.unredirected_hdrs.items())


NETH = ["Host", "Connection", "connection", "Proxy-authorization", "Proxy-Authorization", "X-a", "X-A", "Transfer-encoding", "a1b", "User-agent"]


def do_open_gen(rng):
    h, u = headers(rng, NETH), headers(rng, NETH)
    q = (rng.random() < .5, rng.randrange(9)) if rng.random() < .25 else None
    return [[(n, n.title()) for n in [*NETH, "Connection"]], rng.choice([None, "", *["h", "h:80"] * 4]), rng.choice(VERBS[:-1]), rng.choice(["/", "http://h/"]), "http://h/x",
            rng.choice([None, None, "", "t", "t:443"]), h, u, q, rng.randrange(9) if rng.random() < .2 else None, rng.random() < .5]


def do_open_call(title, host, method, sel, full, tunnel, h, u, q, g, sock):
    log, data = [], object()
    r = plain(h, u, host, method, sel, full, data)
    r._tunnel_host = tunnel
    errs = [ConnectionResetError, TimeoutError, OSError, socket.gaierror] if q and q[0] else [ValueError, KeyboardInterrupt, TypeError, RuntimeError]
    response = types.SimpleNamespace(reason="why", msg="headers")

    class Http:
        def __init__(self, x, timeout, **k):
            assert (timeout, k) == (5, {"context": 1})
            log.append(("connect", x))
            self.sock = types.SimpleNamespace(close=lambda: log.append(("sock.close",))) if sock else None
            conns.append(self)

        def set_debuglevel(self, n):
            assert n == 3
            log.append(("debuglevel",))

        def set_tunnel(self, x, headers):
            log.append(("tunnel", x, list(headers.items())))

        def request(self, m, s, d, hs, *, encode_chunked):
            assert d is data
            log.append(("request", m, s, list(hs.items()), encode_chunked))
            if q:
                raise errs[q[1] % 4](q[1])

        def getresponse(self):
            log.append(("getresponse",))
            if g is not None:
                raise [OSError, ValueError, KeyboardInterrupt][g % 3](g)
            return response

        def close(self):
            log.append(("close",))
    conns = []
    try:
        x = R.AbstractHTTPHandler(3).do_open(Http, r, context=1)
        assert x is response and x.msg == "why" and conns[0].sock is None
        end = "response", x.url
    except urllib.error.URLError as e:
        end = ("no host given",) if e.reason == "no host given" else ("URLError", e.reason.args[0])
    except BaseException as e:
        if isinstance(e, AssertionError):
            raise
        end = "raises", e.args[0]
    assert (r.headers, r.unredirected_hdrs) == (dict(h), dict(u))
    return log, end


def proxy_open_gen(rng):
    t = proxy_gen(rng)[0] if rng.random() < .3 else rng.choice(["", "http://", "ftp://", "https://", "//"]) + rng.choice(["", "", "u:p@", "u%40:%C3%A9@", "u:@", ":p@", "u@"]) + rng.choice(["p", "p:80", "%70", "p%3A8"]) + rng.choice(["", "/"])
    try:
        _, u, p, h = R._parse_proxy(t)
    except ValueError:
        u = p = h = None
    unq = [(x, urllib.parse.unquote(x)) for x in (u, p, h) if x is not None]
    b = basic(*(urllib.parse.unquote(x) for x in (u, p))) if u and p else []
    r = rng.choice(["http", "http", "https", "https", "ftp"]), rng.choice(["h", "h", "h:80", ""]), rng.choice([None, None, "", "t"]), rng.choice(["/", "http://h/"]), "http://h/", headers(rng, AUTH)
    return [b, unq, rng.random() < .2, r, t]


def proxy_open_call(b, unq, bypass, req, proxy):
    t, host, tunnel, sel, full, h = req
    r = plain(h, [], host, "GET", sel, full)
    r.type, r._tunnel_host = t, tunnel
    m = R.ProxyHandler({})
    m.parent = Parent()

    def pb(x):
        assert x == host and x
        return bypass
    with patched(R, proxy_bypass=pb):
        x = m.proxy_open(r, proxy, "any")
    assert m.parent.calls == ([] if x is None else [((r,), {"timeout": 5})]) and x in (None, "opened") and not r.unredirected_hdrs
    return r.type, r.host, r._tunnel_host, r.selector, r.full_url, list(r.headers.items()), x is not None


def redirect_gen(rng):
    names = ["Content-length", "Content-type", "CONTENT-TYPE", "Content-types", "X", "Authorization", "content-length"]
    return [rng.choice([301, 302, 303, 307, 308, 300, 304, 306, 309, 200]), rng.choice(["GET", "HEAD", "POST", "PUT", "get", "DELETE", ""]), headers(rng, names),
            rng.choice(["http://h/", "", " ", "http://h/a b", "a  b ", "é %20", "+ +"]) + rng.choice(["", "", " ", "?x y"])]


def redirect_call(code, method, h, url):
    r = plain(h, [("Host", "h")], "h", method, "/", "http://h/")
    r.origin_req_host = "origin"
    with patched(R, Request=lambda u, **k: (u, k)):
        try:
            u, k = R.HTTPRedirectHandler().redirect_request(r, None, code, "msg", "hdrs", url)
        except urllib.error.HTTPError as e:
            assert (e.url, e.code, e.msg, e.hdrs) == ("http://h/", code, "msg", "hdrs")
            return "HTTPError"
    assert (k.pop("origin_req_host"), k.pop("unverifiable")) == ("origin", True) and set(k) == {"method", "headers"}
    return u, k["method"], list(k["headers"].items())


# Texts of URLs, paths, data: and urlretrieve

def url_text(rng):
    r = rng.random()
    if r < .6:
        return rng.choice(["http:", "HTTP:", "file:", "File:", "", "x:"]) + rng.choice(["//", "//", "//", "", "/"]) + \
            rng.choice(["h", "H.Example", "h:80", "h:8a", "h:", ":80", "", "[::1]:80", "[x]", "É", "h:80:90", "u@h:1", "h]", "℀"]) + rng.choice(["", "/", "/a%41", "/%C3%A9%ff", "//b", "\t/a", "/a;b"]) + rng.choice(["", "", "?q", "#f", "#f#g", "?a#b", "#"])
    return "".join(rng.choice("::///?##a%4é \t[]@") for _ in range(rng.randrange(12)))


def host_gen(rng):
    return [url_text(rng), rng.choice([None, "", host(rng), host(rng)])]


def host_call(url, h):
    r = plain([] if h is None else [("Host", h)], [], "x", "GET", "/", url)
    if h is not None and len(h) % 2:
        r.headers, r.unredirected_hdrs = r.unredirected_hdrs, r.headers
    return R.request_host(r)


def full_gen(rng):
    t = rng.choice(["a", "http://h/", "", "URL:x", "<x>", "url:x", "<", "a b"]) + rng.choice(["", "", "#", "#f", "#f#g", " #f "])
    ws = ["", "", " ", "\n", "\u3000", "\x1f\t"]
    for _ in range(rng.randrange(4)):
        t = rng.choice(["%s", " %s", "%s\t", "URL:%s", "<%s>", "<%s", "%s>", "<URL:%s>"]) % (rng.choice(ws) + t + rng.choice(ws))
    return [t]


class NoParse(R.Request):
    def _parse(self):
        self.parsed = True


def full_call(t):
    r = NoParse.__new__(NoParse)
    r.full_url = t
    assert r.parsed
    return r._full_url, r.fragment


def data_url_gen(rng):
    if rng.random() < .15:
        return ["".join(rng.choice(":,;a%") for _ in range(rng.randrange(6)))]
    media = rng.choice(["", "", "text/plain", "text/plain;charset=x", "a:b", "é/x", ";", "image/png "]) + rng.choice(["", "", "", "\x7f", "\n", "\x1f", "\x85", " "])
    body = bytes(rng.randrange(256) for _ in range(rng.randrange(8)))
    k = rng.random()
    if k < .5:
        media += rng.choice([";base64", ";base64", ";base64", ";BASE64", "base64", ";base64;", ";base64 "])
        d = base64.b64encode(body).decode()
        if rng.random() < .3:
            d = d.replace("=", "%3D")
        if rng.random() < .3:
            j = rng.randrange(len(d) + 1)
            d = d[:j] + rng.choice(["=", "\n", "%0A", "a", "-", "%2B", "é", ""]) + d[j + rng.randrange(2):]
    else:
        d = rng.choice([urllib.parse.quote(body), "a,b", "%", "%4", "%zz%41", "é%C3", "\ud800", "%25%34%31", "a#b"])
    return [rng.choice(["data:", "data:", "DATA:", ":"]) + media + "," + d]


def data_url_call(u):
    r, texts = plain([], [], None, "GET", "/", u), []
    old = R.email.message_from_string
    with patched(R.email, message_from_string=lambda t: (texts.append(t), old(t))[1]):
        x = R.DataHandler().data_open(r)
    assert x.url == u and x.headers["Content-length"] == str(len(x.file.getvalue()))
    return texts[0], x.read().decode("latin-1")


def path_gen(rng):
    p = rng.choice(["", "/", "//", "///", "a", "/a"]) + "".join(rng.choice(["a", "/", "%", "%41", "?", "#", ":", " ", "é", "\udcff", "\n", "~", ".", "|", "\U0001f600", ";"]) for _ in range(rng.randrange(6)))
    if rng.random() < .08:
        j = rng.randrange(len(p) + 1)
        p = p[:j] + rng.choice(["\ud800", "\udc80\ud800\udc80", "\udc7f"]) + p[j:]
    return [p, rng.random() < .5]


def path_call(p, add):
    u = R.pathname2url(p, add_scheme=add)
    if os.fsdecode(os.fsencode(p)) == p:
        assert R.url2pathname(u, require_scheme=add) == p
    return u


def back_gen(rng):
    need = rng.random() < .5
    u = url_text(rng) if rng.random() < .5 else rng.choice(["file:", "FILE:", "", "http:"] if need else ["", "", "a:"]) + rng.choice(["", "//", "//h", "//localhost", "/", "///"]) + rng.choice(["/a%2Fb", "/%C3%A9", "/%ff%41", "", "/a?b", "/é%C3é", "//x/y", "/a\tb#c", "/%"])
    try:
        a = urllib.parse.urlsplit(u if need else "file:" + u)[1]
    except ValueError:
        a = ""
    return [[(a, rng.random() < (.5 if a else .9))], u, need]


def back_call(loc, u, need):
    resolve = len(u) % 2 == 0

    def local(a, r):
        assert a == loc[0][0] and r is resolve
        return loc[0][1]
    with patched(R, _is_local_authority=local):
        return R.url2pathname(u, require_scheme=need, resolve_host=resolve)


RETRIEVE = [("http://h/a", "http", "//h/a"), ("file:/a/../b", "file", "/a/../b"), ("FILE:///x//y", "file", "///x//y"), ("nothing", None, "nothing")]


def retrieve_gen(rng):
    _, t, p = rng.choice(RETRIEVE)
    bs = ["".join(chr(rng.randrange(256)) for _ in range(rng.choice([1, 1, 2, 5]))) * rng.choice([1, 1, 1, 1638]) for _ in range(rng.randrange(5))]
    if rng.random() < .2:
        bs.insert(rng.randrange(len(bs) + 1), "")
    n = sum(map(len, bs[:bs.index("")] if "" in bs else bs))
    return [t, os.path.normpath(p), "/tmp/t1", rng.choice([None, "", "out", "out"]), rng.random() < .6, rng.choice([None, 0, n, n, n + 1, max(n - 1, 0), -1, -5, "x"]), bs]


def retrieve_call(t, normed, tmp, name, hook, size, blocks):
    log, left = [], [b.encode("latin-1") for b in blocks]
    url = next(u for u, x, p in RETRIEVE if x == t and os.path.normpath(p) == normed)

    class Out:
        name = tmp

        def __init__(self, n):
            log.append(("open", n))

        def __enter__(self):
            return self

        def __exit__(self, *a):
            log.append(("close file",))

        def write(self, b):
            log.append(("write", b.decode("latin-1")))

    def opened(n, mode):
        assert mode == "wb"
        return Out(n)

    def temp(delete):
        assert delete is False
        return Out(None)

    def read(n):
        assert n == 8192
        return left.pop(0) if left else b""
    headers = email.message_from_string("" if size is None else f"Content-Length: {size}\n")
    fp = types.SimpleNamespace(info=lambda: headers, read=read, close=lambda: log.append(("close",)))
    data = object()
    temps, result, e = [], None, None
    R.open = opened
    try:
        with patched(R, urlopen=lambda u, d: fp if (u, d) == (url, data) else 1 / 0, _url_tempfiles=temps), patched(tempfile, NamedTemporaryFile=temp):
            try:
                result, h = R.urlretrieve(url, name, (lambda *a: log.append(("hook", *a))) if hook else None, data)
                assert h is headers
            except urllib.error.ContentTooShortError as x:
                assert x.content[1] is headers and str(x) == f"<urlopen error {x.reason}>"
                e = "ContentTooShortError", (x.reason, x.content[0])
            except ValueError as x:
                assert size == "x"
                e = "ValueError", ("x",)
    finally:
        del R.open
    assert temps == ([tmp] if ("open", None) in log else [])
    return (log, result), e


# Redirections and realms

def location(rng):
    return url_text(rng) if rng.random() < .3 else rng.choice(["http:", "https:", "HTTP:", "ftp:", "file:", "javascript:", "", ""]) + rng.choice(["//", "//", "", "/"]) + rng.choice(["h", "g:80", "[::1]", "É", ""]) + \
        rng.choice(["", "", "/", "/a b", "/%41%", "../c", "/\xe9\x80", "/\u20ac" if rng.random() < .2 else "/~", "/a;p", ";p"]) + rng.choice(["", "", "?q r", "#f\"", "?"])


def visits(rng, full, loc):
    d = {}
    try:
        u = urllib.parse.urljoin(full, urllib.parse.quote(loc or "", encoding="iso-8859-1", safe=string.punctuation))
    except (ValueError, UnicodeError):
        u = "x"
    if rng.random() < .6:
        d[u] = d[u + "/"] = rng.choice([1, 2, 3, 3, 4, 5])
    for i in range(rng.choice([0, 1, 7, 8, 9, 10])):
        d[f"http://x/{i}"] = rng.randrange(1, 5)
    return list(d.items())


def e302_gen(rng):
    full = rng.choice(["http://h/a/b?q", "http://h/a/b?q", "https://h", "ftp://u@h/x", "http://[y/", ""])
    l, u = rng.choice([None, *[location(rng)] * 4]), rng.choice([None, location(rng)])
    return [full, rng.choice(["GET", "GET", "HEAD", "POST", "PUT"]), headers(rng, ["Content-length", "X", "Content-type"]), None if rng.random() < .3 else visits(rng, full, l if l is not None else u),
            rng.choice([301, 302, 303, 307, 308]), rng.choice(["Found", "", "é"]), l, u]


def e302_call(full, method, h, d, code, msg, loc, uri):
    r = plain(h, [], "h", method, "/", full)
    r.origin_req_host = "o"
    if d is not None:
        r.redirect_dict = old = dict(d)
    log, hd = [], {}
    if loc is not None:
        hd["location"] = loc
    if uri is not None:
        hd["uri"] = uri
    fp = types.SimpleNamespace(read=lambda: log.append("read"), close=lambda: log.append("close"))
    m = R.HTTPRedirectHandler()
    m.parent = types.SimpleNamespace(open=lambda new, timeout: (log.append("open"), new, timeout)[1:])
    with patched(R, Request=lambda u, **k: types.SimpleNamespace(url=u, **k)):
        try:
            x = m.http_error_302(r, fp, code, msg, hd)
        except urllib.error.HTTPError as e:
            assert (e.code, e.hdrs, log) == (code, hd, []) and (d is None or r.redirect_dict == dict(d))
            return "HTTPError", e.url, e.msg
    if x is None:
        assert not log and not hd
        return None
    new, timeout = x
    assert timeout == 5 and log == ["read", "close", "open"] and new.redirect_dict is r.redirect_dict and (d is None or r.redirect_dict is old)
    return "open", new.url, new.method, list(new.headers.items()), list(new.redirect_dict.items())


def realm_gen(rng):
    if rng.random() < .1:
        h = "".join(rng.choice([" ", "\t", "\xa0", "\x0c", ",", "a"]) for _ in range(rng.randrange(4)))
    else:
        h = rng.choice(["", ",", " ", "Basic"]) + ",".join(rng.choice(["", " ", "\t"]) + rng.choice(["Basic", "Digest", "a=b", "", "é"]) + rng.choice([" ", " ", "\t ", "", "\xa0"]) + rng.choice(["realm=", "realm=", "REALM=", "Realm=", "realm =", "nonce=1", "realm"]) +
                                                       rng.choice(['"r"', "'r'", '"r\'', '"r', "r", "", '""', "\"a,b\"", "a, Basic realm=x", '"a" x']) + rng.choice(["", "", " ", ', x="y"']) for _ in range(rng.randrange(4)))
    return [h.split(), h]


def realm_call(words, h):
    out, end = [], False
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try:
            for x in R.AbstractBasicAuthHandler(Passwords())._parse_realm(h):
                out.append(x)
        except IndexError:
            end = True
    assert all(x.category is UserWarning and str(x.message) == "Basic Auth Realm was unquoted" for x in w)
    return out, len(w), end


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
    "build_opener": (build_gen, build_call),
    "OpenerDirector.add_handler": (add_handler_gen, add_handler_call),
    "AbstractHTTPHandler._get_content_length": (lambda rng: [data_gen(rng), rng.choice(VERBS)],
                                                lambda d, m: R.AbstractHTTPHandler()._get_content_length(types.SimpleNamespace(data=data_of(d), get_method=lambda: m))),
    "AbstractHTTPHandler.do_request_": (do_request_gen, do_request_call),
    "AbstractHTTPHandler.do_open": (do_open_gen, do_open_call),
    "ProxyHandler.proxy_open": (proxy_open_gen, proxy_open_call),
    "HTTPRedirectHandler.redirect_request": (redirect_gen, redirect_call),
    "urllib.request_host": (host_gen, host_call),
    "Request.full_url": (full_gen, full_call),
    "DataHandler.data_open": (data_url_gen, data_url_call),
    "pathname2url": (path_gen, path_call),
    "url2pathname": (back_gen, back_call),
    "urlretrieve": (retrieve_gen, retrieve_call),
    "HTTPRedirectHandler.http_error_302": (e302_gen, e302_call),
    "AbstractBasicAuthHandler._parse_realm": (realm_gen, realm_call),
}
