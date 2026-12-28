"""Differential test: more bodies of the text libraries run in the world of values, as difftest/textlibs_values_v.py.

Each case calls the function of CPython directly, on real objects, and the mirrored body on
the same values. An exception is compared with its class and its arguments.

Usage: python3 difftest/textlibs_values_x.py --cases 20000 --seed 1
"""

import email.message
import email.utils
import http.client
import io
import logging
import logging.handlers
import optparse
import os
import pathlib
import shutil
import smtplib
import socket
import ssl
import sys
import tarfile
import types
import urllib.parse

import common
import textlibs_values_v as V
from textlibs_values_v import K, Name, case, text, words


class Clo:
    """A made object: its name and its parts"""

    def __init__(self, name, *parts):
        self.name, self.parts = name, parts


_enc = V.enc


def enc(v, ids={}):
    if isinstance(v, Clo):
        return {"n": v.name, "a": [enc(x, ids) for x in v.parts]}
    if isinstance(v, tuple):
        return {"t": [enc(x, ids) for x in v]}
    if isinstance(v, list):
        return {"l": [enc(x, ids) for x in v]}
    if isinstance(v, dict) and id(v) not in ids:
        return {"d": [[enc(a, ids), enc(b, ids)] for a, b in v.items()]}
    if isinstance(v, BaseException):
        return {"e": type(v).__name__, "a": [enc(x, ids) for x in v.args]}
    return _enc(v, ids)


V.enc = enc


def outcome(go, ids={}, only_class=False, _old=V.outcome):
    try:
        return _old(go, ids, only_class)
    except KeyboardInterrupt as e:
        return ["raise", enc(e, ids)]


V.outcome = outcome


class patched:
    """Some attributes of modules have these values during the call."""

    def __init__(self, *what):
        self.what = what

    def __enter__(self):
        self.old = [(m, n, getattr(m, n)) for m, n, _ in self.what]
        for m, n, v in self.what:
            setattr(m, n, v)

    def __exit__(self, *_):
        for m, n, v in self.old:
            setattr(m, n, v)


# optparse


def formatter(rng):
    f, h = V.formatter(rng)
    f.short_first = rng.choice([1, 0, 1, 0, True, False, None, 2, "", "x"])
    return f, [(n, a, f.short_first if a == "short_first" else v) for n, a, v in h]


def an_option(rng, i):
    """An option as OptionParser makes it (-h has no dest), or with any attributes"""
    if rng.random() < 0.3:
        o = rng.choice([lambda: optparse.Option("-h", "--help", action="help", help="x"), lambda: optparse.Option("--version", action="version"), lambda: optparse.Option("-v", action="count", dest="v"),
                        lambda: optparse.Option("-f", "--file-name"), lambda: optparse.Option("-n", type="int", metavar="N", dest="n")])()
        return o, [(i, a, getattr(o, a)) for a in ("_short_opts", "_long_opts", "action", "type", "dest", "metavar")]
    return V.option(rng, i, True)


def titles(rng):
    f, h = formatter(rng)
    o, h2 = an_option(rng, 0)
    return case([K(9), K(0)], lambda: f.format_option_strings(o), h + h2)


def store(rng):
    f, h = formatter(rng)
    f.indent_increment, f.max_help_position, f.width = rng.choice([0, 1, 2, 2, 5]), rng.choice([24, 24, 10, 60, 0, 13]), rng.choice([80, 78, 40, 20, 5, 0])
    f.current_indent, f.level = rng.choice([0, 0, 2, 4]), rng.choice([0, 0, 1, 2])
    n = rng.randrange(6)
    os_ = [an_option(rng, 20 + i) for i in range(n)]
    for _, h2 in os_:
        h += h2
    opts = [o for o, _ in os_]
    cut = sorted(rng.randrange(n + 1) for _ in range(rng.randrange(3)))
    parts = [opts[a:b] for a, b in zip([0] + cut, cut + [n])]
    if n and rng.random() < 0.2:
        parts[-1] = parts[-1] + [rng.choice(opts)]
    ids = {id(o): 20 + i for i, o in enumerate(opts)}
    other = optparse.Option("-z")
    ids[id(other)] = 40
    before = {o: "old" for o in rng.sample(opts + [other], rng.randrange(n + 2))}
    f.option_strings = dict(before)
    p = types.SimpleNamespace(option_list=parts[0], option_groups=[types.SimpleNamespace(option_list=g) for g in parts[1:]])
    h += [(9, a, getattr(f, a)) for a in ("indent_increment", "max_help_position", "width", "current_indent", "level")] + [(9, "option_strings", K(3)), (3, "[]", before), (1, "option_list", parts[0]),
          (1, "option_groups", [K(50 + i) for i in range(len(parts) - 1)])] + [(50 + i, "option_list", g) for i, g in enumerate(parts[1:])]
    see = [(9, a, lambda a=a: getattr(f, a)) for a in ("help_position", "help_width", "current_indent", "level")] + [(3, "[]", lambda: dict(f.option_strings))]
    return case([K(9), K(1)], lambda: f.store_option_strings(p), h, see, ids)


# pathlib

PARTS = ["a", "b", "..", "c.d", " ", "\u00e9", "~", "~u", "~v", "...", "-"]


def a_path(rng):
    raw = [rng.choice(["", "", "/", "//", "///", "."]) + rng.choice(["/", "//", "/./"]).join(rng.choice(PARTS) for _ in range(rng.randrange(5))) + rng.choice(["", "", "/"]) for _ in range(rng.choice([1, 1, 1, 2, 0]))]
    if rng.random() < 0.3:
        raw = [rng.choice(["~", "~u", "~v", "~/", "~u/", "~w", "./~", "/~"])] + raw
    return pathlib.PosixPath(*raw)


def shown(p, me=None, k=0):
    """A path that is made: from which path, and its parts; `me` itself is its object."""
    return K(k) if p is me else Clo("path", K(k), p.drive, p.root, list(p._tail))


def heap_of(p, k=0):
    return [(k, "parser", Name("posixpath")), (k, "_raw_paths", list(p._raw_paths)), (k, "drive", p.drive), (k, "root", p.root), (k, "_tail", list(p._tail))]


def parents(rng):
    p = a_path(rng)
    s, n = p.parents, len(p._tail)
    num = lambda: rng.choice([None, None, 0, 1, 2, -1, -2, 3, 5, -5, n, -n, n - 1, -n - 1, 1000, 2**65, -(2**65)])
    if rng.random() < 0.5:
        i = rng.randrange(-n - 2, n + 3)
        a = i
    else:
        i = slice(num(), num(), rng.choice([None, None, 1, 2, -1, -2, 3, 0, -7]))
        a = Clo("slice", i.start, i.stop, i.step)
    show = lambda r: tuple(shown(q, None, 1) for q in r) if isinstance(r, tuple) else shown(r, None, 1)
    return case([K(0), a], lambda: show(s[i]), [(0, "_path", K(1)), (0, "_drv", s._drv), (0, "_root", s._root), (0, "_tail", list(s._tail))])


def absolute(rng):
    p = a_path(rng)
    w = rng.choice(["/", "//", "/", "//"]) + "/".join(rng.choice(PARTS) for _ in range(rng.randrange(4)))

    def go():
        with patched((os, "getcwd", lambda: w)):
            return shown(p.absolute(), p)
    return case([K(0)], go, heap_of(p), x=[w])


def expanduser(rng):
    p = a_path(rng)
    home = lambda: rng.choice([rng.choice(["", "/", "//", "///"]) + rng.choice(["/", "/", "//", "/./"]).join(rng.choice(PARTS) for _ in range(rng.randrange(4))) + rng.choice(["", "", "/", "//"]), "", "/", "//", "~x", ".", "./", "/h/u"])
    table = {u: home() for u in ["", "u", "v"] if rng.random() < 0.8}

    class Pw:
        def getpwnam(self, name):
            return types.SimpleNamespace(pw_dir=table[name])

        def getpwuid(self, uid):
            return types.SimpleNamespace(pw_dir=table[""])

    def go():
        old, env = sys.modules.get("pwd"), os.environ.pop("HOME", None)
        sys.modules["pwd"] = Pw()
        if "" in table and by_home:
            os.environ["HOME"] = table[""]
        try:
            return shown(p.expanduser(), p)
        finally:
            sys.modules["pwd"] = old
            os.environ.pop("HOME", None)
            if env is not None:
                os.environ["HOME"] = env
    by_home = rng.random() < 0.5
    return case([K(0)], go, heap_of(p), x=[(u, h) for u, h in table.items()])


# shutil


def tarball(rng):
    base = rng.choice(["", "/", "d/", "d/e/", "/d/", "../", "./", "d//", "//"]) + rng.choice(["b", "b.x", "", "b c"])
    top, root = rng.choice(["x", ".", "/x", "x/y", ""]), rng.choice([None, None, "r", "/r", "", "r/"])
    comp = rng.choice([None, "gzip", "bzip2", "xz", "zst", "gzip", "bzip2", "xz", "zst", "gz", "tar", "", "GZIP", "zip"])
    dry, owner, group = rng.choice([False, False, False, True, 0, 1, None]), rng.choice([None, "o"]), rng.choice([None, "g"])
    cwd = rng.choice(["/", "/w", "/w/v", "//w"])
    sup = [c for c in ("gzip", "bzip2", "xz", "zst") if rng.random() < 0.85]
    there = [d for d in ("d", "d/e", "/d", "..", ".", "/", "//") if rng.random() < 0.5]
    uid, gid = rng.choice([None, 0, 7]), rng.choice([None, 0, 8])
    log = []

    class Tar:
        def add(self, name, arcname, filter):
            log.append(("add", name, arcname) + tuple(c.cell_contents for c in filter.__closure__))

        def close(self):
            log.append(("close",))

    def open_(name, mode):
        log.append(("open", name, mode))
        return Tar()

    def go():
        flags = [(shutil, "_%s_SUPPORTED" % n, c in sup) for n, c in (("ZLIB", "gzip"), ("BZ2", "bzip2"), ("LZMA", "xz"), ("ZSTD", "zst"))]
        with patched(*flags, (tarfile, "open", open_), (os, "getcwd", lambda: cwd), (os, "makedirs", lambda d: log.append(("makedirs", d))), (os.path, "exists", lambda d: d in there),
                     (shutil, "_get_uid", lambda _: uid), (shutil, "_get_gid", lambda _: gid)):
            return shutil._make_tarball(base, top, comp, 0, dry, owner, group, None, root)
    return case([base, top, comp, dry, owner, group, root], go, [(7, "log", [])], [(7, "log", lambda: log)], x=[cwd, sup, there, uid, gid])


# logging.handlers

ERRORS = [OSError("e"), ValueError("v", 1), KeyboardInterrupt(), OSError(), FileNotFoundError("f")]
UNI = "aZ<%\n\u00e9\u07ff\u0800\u20ac\uffff\U00010000\U0001f600\0"


def failing(rng, names):
    return [(n, rng.choice(ERRORS)) for n in names if rng.random() < 0.12]


class Outside:
    """Writes down the calls; one that is in the table raises."""

    def __init__(self, bad):
        self.bad, self.log = dict(bad), []

    def call(self, name, *a, value=None):
        self.log.append((name,) + a)
        if name in self.bad:
            raise self.bad[name]
        return value


def message(rng):
    if rng.random() < 0.1:
        return rng.choice(ERRORS)
    return text(rng, 8, UNI + ("\ud800" if rng.random() < 0.1 else ""))


def formats(t):
    def f(record):
        if isinstance(t, BaseException):
            raise t
        return t
    return f


class Thing(Name):
    """A constant that has methods"""


def syslog(rng):
    H = logging.handlers.SysLogHandler
    t, bad = message(rng), failing(rng, ["createSocket", "send", "sendto", "sendall", "close", "connect"])
    out = Outside(bad)

    class Sock(Name):
        send = lambda self, m: out.call("send", self, m)
        sendto = lambda self, m, a: out.call("sendto", self, m, a)
        sendall = lambda self, m: out.call("sendall", self, m)
        close = lambda self: out.call("close", self)
    h = H.__new__(H)
    kinds = {"socket.SOCK_DGRAM": socket.SOCK_DGRAM, "socket.SOCK_STREAM": socket.SOCK_STREAM}
    kind, kind2 = rng.choice(list(kinds)), rng.choice(list(kinds))
    h.ident, h.append_nul = rng.choice(["", "prog: ", None, "\u00e9"]), rng.choice([True, True, False, 1, 0, None])
    h.facility, h.address = rng.choice([1, 0, 23, "user", "kern", "local7", "nope"]), ("host", rng.choice([514, 0]))
    h.socket, h.unixsocket, h.socktype = rng.choice([None, Sock("s"), Sock("s")]), rng.random() < 0.4, kinds[kind]
    made = (Sock("new"), rng.random() < 0.4, Name(kind2))
    h.format, h.handleError = formats(t), lambda r: out.call("handleError", K(1))

    def create():
        out.call("createSocket")
        h.socket, h.unixsocket, h.socktype = made[0], made[1], kinds[kind2]

    def connect(a):
        out.call("connect", a)
        h.socket = Sock("again")
    h.createSocket, h._connect_unixsocket = create, connect
    r = types.SimpleNamespace(levelname=rng.choice(["INFO", "DEBUG", "WARNING", "ERROR", "CRITICAL", "Level 5", "", "info"]))
    heap = [(7, "log", []), (0, "ident", h.ident), (0, "append_nul", h.append_nul), (0, "facility", h.facility), (0, "address", h.address), (0, "socket", h.socket), (0, "unixsocket", h.unixsocket), (0, "socktype", Name(kind)),
            (1, "levelname", r.levelname), (0, "priority_map", H.priority_map), (0, "facility_names", H.facility_names), (0, "priority_names", H.priority_names)]
    return case([K(0), K(1)], lambda: h.emit(r), heap, [(7, "log", lambda: out.log)], x=[t, made, Name("again"), bad])


def smtp(rng):
    H = logging.handlers.SMTPHandler
    t, bad = message(rng), failing(rng, ["SMTP", "context", "ehlo", "starttls", "login", "send_message", "quit"])
    out = Outside(bad)

    class Mail:
        def __init__(self):
            self.headers = []

        def __setitem__(self, k, v):
            self.headers.append((k, v))

        def set_content(self, c):
            self.content = c

    class Smtp:
        def __init__(self, host, port, timeout):
            out.call("SMTP", host, port, timeout)

        ehlo = lambda self: out.call("ehlo")
        starttls = lambda self, context: out.call("starttls", context)
        login = lambda self, u, p: out.call("login", u, p)
        send_message = lambda self, m: out.call("send_message", m.headers, m.content)
        quit = lambda self: out.call("quit")
    now = Name("now")
    h = H.__new__(H)
    h.mailhost, h.mailport, h.timeout = "mail", rng.choice([None, 0, 25, 587]), rng.choice([5, None])
    h.fromaddr, h.toaddrs, h.subject = "me@x", [rng.choice(["a@x", "b@y", ""]) for _ in range(rng.randrange(4))], text(rng)
    h.username, h.password = rng.choice([None, "", "u", "u"]), rng.choice(["p", ""])
    h.secure = rng.choice([None, (), ("key",), ("key", "cert"), (None, "cert")])
    h.format, h.handleError = formats(t), lambda r: out.call("handleError", K(1))

    def go():
        with patched((smtplib, "SMTP", Smtp), (email.message, "EmailMessage", Mail), (email.utils, "localtime", lambda: now), (ssl, "_create_stdlib_context", lambda certfile, keyfile: out.call("context", certfile, keyfile, value=Name("context")))):
            return h.emit(None)
    heap = [(7, "log", [])] + [(0, a, getattr(h, a)) for a in ("mailhost", "mailport", "timeout", "fromaddr", "toaddrs", "subject", "username", "password", "secure")]
    return case([K(0), K(1)], go, heap, [(7, "log", lambda: out.log)], x=[t, now, bad])


def http_(rng):
    H = logging.handlers.HTTPHandler
    bad = failing(rng, ["HTTPConnection", "HTTPSConnection", "putrequest", "putheader", "endheaders", "send", "getresponse"])
    out = Outside(bad)
    d = {rng.choice(["name", "msg", "a b", "\u00e9"]): rng.choice([1, None, "x y", "&=\u20ac", ""]) for _ in range(rng.randrange(4))}
    form = rng.choice(ERRORS) if rng.random() < 0.1 else urllib.parse.urlencode(d)

    class Connection:
        def __init__(self, host, *, context=None):
            out.call("HTTPConnection" if self.plain else "HTTPSConnection", *((host,) if self.plain else (host, context)))

        putrequest = lambda self, m, u: out.call("putrequest", m, u)
        putheader = lambda self, a, b: out.call("putheader", a, b)
        endheaders = lambda self: out.call("endheaders")
        send = lambda self, b: out.call("send", b)
        getresponse = lambda self: out.call("getresponse")
    h = H.__new__(H)
    h.host, h.url = rng.choice(["h", "h:80", "[::1]:8", ""]), rng.choice(["/a", "/a?", "/?b=1", "", "/a?b?c", "/%3f"])
    h.method, h.secure, h.context = rng.choice(["GET", "POST"]), rng.choice([True, False, None, 1]), rng.choice([None, Name("ctx")])
    h.credentials = rng.choice([None, (), (text(rng, 6, UNI), text(rng, 6, UNI)), ("user", "pass"), ("u", ""), ("a:b", "c")])
    h.handleError = lambda r: out.call("handleError", K(1))
    r = types.SimpleNamespace(**{"__dict__": d}) if False else type("R", (), {})()
    r.__dict__.update(d)

    def go():
        what = [(http.client, "HTTPConnection", type("C", (Connection,), {"plain": True})), (http.client, "HTTPSConnection", type("C", (Connection,), {"plain": False}))]
        if isinstance(form, BaseException):
            what.append((urllib.parse, "urlencode", lambda _: formats(form)(None)))
        with patched(*what):
            return h.emit(r)
    heap = [(7, "log", []), (1, "__dict__", Name("d"))] + [(0, a, getattr(h, a)) for a in ("host", "url", "method", "secure", "context", "credentials")]
    return case([K(0), K(1)], go, heap, [(7, "log", lambda: out.log)], x=[form, bad])


GEN = {"syslog": syslog, "smtp": smtp, "http": http_, "titles": titles, "store": store, "parents": parents, "absolute": absolute, "expanduser": expanduser, "tarball": tarball}
ONLY = [a[7:] for a in sys.argv if a.startswith("--only=")]
sys.argv = [a for a in sys.argv if not a.startswith("--only=")]


def gen_case(rng):
    fn = rng.choice(ONLY or list(GEN))
    return {"mod": "textlibs", "fn": "rtx." + fn, **GEN[fn](rng)}


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
