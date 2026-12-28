"""Cases of urllib.request (parse_keqv_list, getproxies_environment, CacheFTPHandler.check_cache) subprocess._use_posix_spawn, selectors.SelectSelector.select and concurrent.futures._base._create_and_install_waiters for corelibs_values.py."""

import os
import selectors
import subprocess
import types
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


def cache(rng):
    n = rng.randrange(6)
    t = rng.randrange(-3, 6)
    keys = rng.sample(range(9), n)
    return t, rng.choice([n, n, n - 1, 1, 0, 2, 16]), [(k, rng.randrange(9), t + rng.randrange(-3, 5)) for k in keys], t + rng.choice([-2, -1, 0, 0, 1, 2])


class Connection:
    def __init__(self, n, closed):
        self.n, self.closed = n, closed

    def close(self):
        self.closed.append(self.n)


def call_cache(t, mx, entries, soonest):
    """The state after an exception is compared too. The times are quarters, as floats."""
    closed = []
    h = urllib.request.CacheFTPHandler()
    h.setMaxConns(mx)
    h.cache = {("u", "p", k): Connection(c, closed) for k, c, _ in entries}
    h.timeout = {("u", "p", k): e / 4 for k, _, e in entries}
    h.soonest = soonest / 4
    real_time, urllib.request.time = urllib.request.time, types.SimpleNamespace(time=lambda: t / 4)
    try:
        out = h.check_cache()
    except Exception as e:
        out = (type(e).__name__, *e.args)
    finally:
        urllib.request.time = real_time
    return out, [(k[2], c.n) for k, c in h.cache.items()], [(k[2], int(e * 4)) for k, e in h.timeout.items()], int(h.soonest * 4), closed


def spawn(rng):
    def number():
        r = rng.random()
        return rng.choice(["2", "2", "2", "24", "23", "25", "3", "1", "0", "30", "4", "02", "024"]) if r < .85 else rng.choice(["", "x", "2x", " 2", "24 ", "2_4", "+3", "-1", "\u0662\u0664", "rc1", "9" * 4301, "0" * 4300, "\n24"])

    def version():
        return ".".join([rng.choice(["2", "2", "2", number()])] + [number() for _ in range(rng.choice([0, 1, 1, 1, 2]))])

    r = rng.random()
    if r < .08:
        conf = rng.choice(["AttributeError", "ValueError", "OSError", "RuntimeError", "KeyError", "TypeError"]), "m"
    elif r < .12:
        conf = None
    else:
        conf = rng.choice(["", "", "", " ", "\t"]) + rng.choice(["glibc", "glibc", "glibc", "glibc", "musl", "GLIBC", "glibc2", ""]) + rng.choice([" ", " ", " ", "  ", "\xa0", "\n", "", "-"]) + version() + rng.choice(["", "", "", " ", " 2"])
    env = rng.choice([None] * 12 + ["0", "1", "", "2", "01", " 1"])
    return rng.random() < .95, env, rng.choice(["linux"] * 9 + ["darwin", "sunos5", "gnu0", "freebsd15", "linux2"]), conf


def call_spawn(has, env, platform, conf):
    def confstr(name):
        assert name == "CS_GNU_LIBC_VERSION"
        if isinstance(conf, tuple):
            raise getattr(__import__("builtins"), conf[0])(conf[1])
        return conf

    old = subprocess.os, subprocess.sys
    subprocess.os = types.SimpleNamespace(environ={} if env is None else {"_PYTHON_SUBPROCESS_USE_POSIX_SPAWN": env}, confstr=confstr, **({"posix_spawn": None} if has else {}))
    subprocess.sys = types.SimpleNamespace(platform=platform)
    try:
        return subprocess._use_posix_spawn()
    finally:
        subprocess.os, subprocess.sys = old


def ready(rng):
    m = [(fd, *rng.choice([(True, False), (False, True), (True, True)])) for fd in rng.sample(range(8), rng.randrange(6))]

    def some():
        return [rng.randrange(9) for _ in range(rng.choice([0, 1, 2, 3, 6]))]

    return m, rng.choice(["InterruptedError", "OSError", "ValueError"]) if rng.random() < .1 else (some(), some()), rng.choice([None, 0, 1, 5, -1, -7])


def call_ready(m, answer, timeout):
    """The list is compared in the order of the numbers: the order of a frozenset is not described."""
    s = selectors.SelectSelector()
    for fd, r, w in m:
        s.register(fd, r * selectors.EVENT_READ | w * selectors.EVENT_WRITE)
    seen = []

    def lower(r, w, x, t):
        assert (r, w, x) == ({k[0] for k in m if k[1]}, {k[0] for k in m if k[2]}, [])
        seen.append(t)
        if isinstance(answer, str):
            raise getattr(__import__("builtins"), answer)
        return *answer, []

    s._select = lower
    out = s.select() if timeout is None else s.select(timeout)
    assert all(k is s._fd_to_key[k.fd] for k, _ in out)
    return sorted((k.fd, k.events, e) for k, e in out), seen


FNS = {
    "SelectSelector.select": (ready, call_ready),
    "_use_posix_spawn": (spawn, call_spawn),
    "CacheFTPHandler.check_cache": (cache, call_cache),
    "parse_keqv_list": (keqv, lambda l: sorted(urllib.request.parse_keqv_list(l).items())),
    "getproxies_environment": (environ, call_environ),
    "_create_and_install_waiters": (install, call_install),
}
