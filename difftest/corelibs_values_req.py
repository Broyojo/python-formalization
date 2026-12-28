"""Cases of urllib.request (parse_keqv_list, getproxies_environment) and concurrent.futures._base._create_and_install_waiters for corelibs_values.py."""

import os
import urllib.request
from concurrent.futures import _base


def keqv(rng):
    def text():
        return "".join(rng.choice('""ab= ,\\\xe9') for _ in range(rng.randrange(5)))

    def elt():
        k = rng.choice(["a", "b", "realm", "", "A", " a", text()])
        r = rng.random()
        if r < .02:
            return k.replace("=", "")
        if r < .04:
            return k + "="
        v = text() or "x"
        return k + "=" + (f'"{v}"' if rng.random() < .4 else rng.choice(['""', '"', '"a', 'a"', "=", "a=b"]) if rng.random() < .3 else v)

    return ([elt() for _ in range(rng.randrange(6))],)


def environ(rng):
    def name():
        if rng.random() < .1:
            return rng.choice(["REQUEST_METHOD", "PATH", "proxy", "PROXY", "_proxy", "_PROXY", "request_method", "http-proxy", "http_proxy_", "xproxy", "no_proxies"])
        p = rng.choice(["http", "http", "HTTP", "Http", "ftp", "FTP", "no", "NO", "all", "a_b", "", "\xc9", "\xe9", "\u212a"])
        return p + rng.choice(["_", "_", "_", "_", "-", ""]) + rng.choice(["proxy", "proxy", "PROXY", "PROXY", "Proxy", "proXY", "prox", "pr\xf6xy"])

    e = {name() or "x": rng.choice(["", "", "u", "v", "http://h:1", " "]) for _ in range(rng.randrange(9))}
    if rng.random() < .3:
        e["REQUEST_METHOD"] = rng.choice(["GET", ""])
    l = list(e.items())
    rng.shuffle(l)
    return (l,)


def call_environ(l):
    old = dict(os.environ)
    os.environ.clear()
    try:
        for k, v in l:
            os.environ[k] = v
        return list(urllib.request.getproxies_environment().items())
    finally:
        os.environ.clear()
        os.environ.update(old)


STATES = ["PENDING", "RUNNING", "CANCELLED", "CANCELLED_AND_NOTIFIED", "FINISHED"]


def install(rng):
    n = rng.randrange(6)
    how = rng.choice(["_AS_COMPLETED", "FIRST_COMPLETED", "FIRST_EXCEPTION", "ALL_COMPLETED"] * 3 + ["", "all_completed", "it's", "\xe9\n"])
    fs = [i for i in range(n) if rng.random() < .8]
    rng.shuffle(fs)
    if fs and rng.random() < .2:
        fs.append(rng.choice(fs))
    return [rng.choice(STATES) for _ in range(n)], repr(how), how, fs, [[rng.randrange(9) for _ in range(rng.choice([0, 0, 1, 2]))] for _ in range(n)]


def waiter(w):
    if type(w) is _base._AsCompletedWaiter:
        return "as_completed"
    if type(w) is _base._FirstCompletedWaiter:
        return "first"
    if type(w) is _base._AllCompletedWaiter:
        return "all", w.num_pending_calls, w.stop_on_exception
    return w


def call_install(states, _, how, fs, w0):
    futures = [_base.Future() for _ in states]
    for f, s, w in zip(futures, states, w0):
        f._state = s
        f._waiters = list(w)
    try:
        w = _base._create_and_install_waiters([futures[i] for i in fs], how)
    except ValueError:
        assert [f._waiters for f in futures] == w0
        raise
    assert all(x is w or type(x) is int for f in futures for x in f._waiters)
    return waiter(w), [[waiter(x) for x in f._waiters] for f in futures]


FNS = {
    "parse_keqv_list": (keqv, lambda l: sorted(urllib.request.parse_keqv_list(l).items())),
    "getproxies_environment": (environ, call_environ),
    "_create_and_install_waiters": (install, call_install),
}
