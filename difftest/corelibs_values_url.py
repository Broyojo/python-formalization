"""Cases of urllib.request (proxies, authorities, passwords, handlers) for corelibs_values.py. Nothing asks a host: socket, the settings of macOS and the environment are replaced by the case."""

import ast
import os
import socket
import sys
import types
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


FNS = {
    "proxy_bypass_environment": (lambda rng: [proxies(rng), host(rng), None if rng.random() < .3 else proxies(rng)],
                                 lambda env, h, p: with_env([(k + "_proxy", v) for k, v in env if k.islower() and v], R.proxy_bypass_environment, h, *([] if p is None else [dict(p)]))),
    "_proxy_bypass_winreg_override": (winreg_gen, lambda h, o, t: R._proxy_bypass_winreg_override(h, o)),
    "proxy_bypass": (mac_gen, mac_call),
    "getproxies": (get_gen, get_call),
    "_is_local_authority": (local_gen, local_call),
    "_parse_proxy": (proxy_gen, R._parse_proxy),
}
