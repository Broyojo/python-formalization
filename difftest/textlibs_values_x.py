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
import logging.config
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
import time
import types
import urllib.parse
import xml.etree.ElementTree as ET

import common
import textlibs_values_v as V
from textlibs_values_v import K, Name, case, text, words


class Clo:
    """A made object: its name and its parts"""

    def __init__(self, name, *parts):
        self.name, self.parts = name, parts


_enc = V.enc


MISSING = object()


def enc(v, ids={}):
    if v is MISSING:
        return "missing"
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


# times in logging

PIECES = ["%Y", "%m", "%d", "%H", "%M", "%S", "-", ":", " ", "T", "x", "\u00e9", "%Y-%m-%d"]


def flo(x):
    return Clo("float", *x.as_integer_ratio())


def a_float(rng, top=4102444800):
    return rng.choice([rng.randrange(top) + 0.0, rng.randrange(top * 4) / 4, rng.uniform(0, top), 0.0, 0.5, 86400.0, 3599.999])


def stamp(t):
    return tuple(t[:7]) + (None, t[8])


def formattime(rng):
    f, r = logging.Formatter(), types.SimpleNamespace(created=a_float(rng), msecs=float(rng.choice([0, 1, 9, 10, 45, 99, 100, 999, rng.randrange(1000)])))
    y = rng.choice([1000, 1999, 2000, 2024, 9999])
    t = (y, rng.randrange(1, 13), rng.randrange(1, 29), rng.randrange(24), rng.randrange(60), rng.randrange(62), rng.randrange(7), rng.randrange(1, 366), rng.choice([0, 1]))
    f.converter = lambda s: time.struct_time(t)
    form = lambda: "".join(rng.choice(PIECES) for _ in range(rng.randrange(5)))
    if rng.random() < 0.5:
        f.default_time_format = form()
    f.default_msec_format = rng.choice(["%s,%03d", "%s,%03d", None, "", "%s.%03d", "%s%03d", "%s \u00e9%03d"])
    d = rng.choice([Name("absent"), None, "", form(), form(), form()])
    heap = [(1, "created", flo(r.created)), (1, "msecs", flo(r.msecs)), (0, "default_time_format", f.default_time_format), (0, "default_msec_format", f.default_msec_format)]
    return case([K(0), K(1), d], lambda: f.formatTime(r) if isinstance(d, Name) else f.formatTime(r, d), heap, x=[stamp(t)])


def roll(l, t):
    w, i, u, a, d = l
    return t + 3 * i + sum(map(ord, w)) + 1000 * u + (0 if a is None else 5000) + (0 if d is None else 10000 * (d + 1))


ABSENT = Name("absent")


def timedinit(rng):
    H = logging.handlers.TimedRotatingFileHandler
    when = rng.choice(["s", "S", "m", "M", "h", "H", "d", "D", "midnight", "MidNight", "w0", "W6", "w3", "W7", "w", "W", "W10", "w/", "x", "", "Wx", "day", ABSENT])
    num = lambda *a: rng.choice([ABSENT, *a])
    a = [when, num(1, 5, 0, -1, 1000), num(0, 3), num(None, "utf-8", "locale"), num(True, False), num(True, False), num(None, Name("at")), num(None, "strict")]
    mtime, now, bad = rng.choice([None, a_float(rng), a_float(rng)]), a_float(rng), failing(rng, ["init"])
    out = Outside(bad)
    h = H.__new__(H)
    old = rng.choice([None, 2])
    if old is not None:
        h.dayOfWeek = old

    def init(self, filename, mode, encoding=None, delay=False, errors=None):
        out.call("init", filename, mode, encoding, delay, errors)
        self.baseFilename = "/w/" + filename

    class Os:
        path = types.SimpleNamespace(exists=lambda f: mtime is not None)
        stat = staticmethod(lambda f: types.SimpleNamespace(st_mtime=mtime))
    names = ["filename", "when", "interval", "backupCount", "encoding", "delay", "utc", "atTime", "errors"]
    kw = {n: v for n, v in zip(names, ["f"] + a) if v is not ABSENT}

    def go():
        with patched((logging.handlers.BaseRotatingHandler, "__init__", init), (logging.handlers, "os", Os), (logging.handlers, "time", types.SimpleNamespace(time=lambda: now)),
                     (H, "computeRollover", lambda self, t: roll((self.when, self.interval, self.utc, self.atTime, getattr(self, "dayOfWeek", None)), t))):
            return h.__init__(**kw)
    look = ["when", "backupCount", "utc", "atTime", "interval", "suffix", "rolloverAt", "baseFilename"]
    see = [(7, "log", lambda: out.log)] + [(0, n, lambda n=n: getattr(h, n, MISSING)) for n in look + ["dayOfWeek"]] + [(0, "extMatch", lambda: Clo("pattern", h.extMatch.pattern) if hasattr(h, "extMatch") else MISSING)]
    heap = [(7, "log", [])] + ([(0, "dayOfWeek", old)] if old is not None else [])
    return case([K(0), "f"] + a, go, heap, see, x=[None if mtime is None else flo(mtime), flo(now), bad, bool(sys.flags.utf8_mode)])


def dorollover(rng):
    H = logging.handlers.TimedRotatingFileHandler
    h = H.__new__(H)
    now, z, bad = a_float(rng), rng.choice(["", ".z", ".gz"]), failing(rng, ["close", "rotate", "remove", "open"])
    out = Outside(bad)

    class Stream(Name):
        close = lambda self: out.call("close", self)
    h.baseFilename, h.suffix = rng.choice(["/w/f", "f.log", ""]), "".join(rng.choice(PIECES) for _ in range(rng.randrange(5)))
    h.utc, h.delay, h.interval = rng.random() < 0.3, rng.random() < 0.3, rng.choice([1, 60, 3600, 86400, 604800])
    h.rolloverAt, h.backupCount = max(h.interval + 3600, rng.choice([int(now), int(now) - 7, int(now) + 86400 * 90])), rng.choice([0, 1, 2, -1])
    h.stream, h.when, h.atTime = rng.choice([None, Stream("stream")]), rng.choice(["S", "H", "W0"]), rng.choice([None, Name("at")])
    if rng.random() < 0.3:
        h.dayOfWeek = 0
    t = h.rolloverAt - h.interval

    def zone(s):
        s = int(s)
        summer = dst[s]
        return time.struct_time(tuple(time.gmtime(s + 3600 * summer))[:8] + (int(summer),))
    dst = {s: rng.random() < 0.5 for s in (t, int(now), t + 3600, t - 3600)}
    old = ["o1", "o2", "o3"][:rng.randrange(4)]
    kw = dict(rolloverAt=h.rolloverAt)
    there = []
    new = [h.baseFilename + "." + time.strftime(h.suffix, f(t + a)) + z for f, a in ((zone, 0), (zone, 3600), (zone, -3600), (time.gmtime, 0))]
    if rng.random() < 0.25:
        there = rng.sample(new, 2)
    before = [(0, n, getattr(h, n)) for n in ["baseFilename", "suffix", "utc", "delay", "interval", "rolloverAt", "backupCount", "stream", "when", "atTime"] + ["dayOfWeek"] * hasattr(h, "dayOfWeek")]
    h.rotation_filename = lambda n: n + z
    h.computeRollover = lambda s: roll((h.when, h.interval, h.utc, h.atTime, getattr(h, "dayOfWeek", None)), s)
    h.rotate = lambda a, b: out.call("rotate", a, b)
    h.getFilesToDelete = lambda: old[:len(out.log)]
    h._open = lambda: out.call("open", value=Name("opened"))

    class Os:
        path = types.SimpleNamespace(exists=lambda f: f in there)
        remove = staticmethod(lambda f: out.call("remove", f))

    def go():
        with patched((logging.handlers, "os", Os), (logging.handlers, "time", types.SimpleNamespace(time=lambda: now, localtime=zone, gmtime=time.gmtime, strftime=time.strftime))):
            return h.doRollover()
    return case([K(0)], go, [(7, "log", [])] + before, [(7, "log", lambda: out.log), (0, "rolloverAt", lambda: h.rolloverAt), (0, "stream", lambda: h.stream)],
                x=[flo(now), [(s, stamp(zone(s))) for s in dst], [(t, stamp(time.gmtime(t)))], there, old, bad, z])


# logging.config

IMPORT_ERRORS = [ImportError("no"), ModuleNotFoundError("No module named 'x'"), ImportError(), ValueError("v"), KeyboardInterrupt()]


def importing(rng):
    """Names, and modules whose attributes appear after an import"""
    parts = [rng.choice(["a", "b", "c", "", "\u00e9"]) for _ in range(rng.randrange(1, 5))]
    raises, attrs, obj = [], [], parts[0]
    made = {}
    used = parts[0]
    if rng.random() < 0.1:
        raises.append((used, rng.choice(IMPORT_ERRORS)))
    for p in parts[1:]:
        used += "." + p
        new = Name("%s!%s" % (obj, p))
        kind = rng.random()
        if kind < 0.4:
            attrs.append((Name(obj), p, None, new))
        elif kind < 0.8:
            attrs.append((Name(obj), p, used, new))
        elif kind < 0.9:
            attrs.append((Name(obj), p, rng.choice([None, used]), rng.choice([ValueError("p"), AttributeError("q", 1)])))
        if rng.random() < 0.15:
            raises.append((used, rng.choice(IMPORT_ERRORS)))
        obj = str(new)
    log = []

    class Thing2(Name):
        def __getattribute__(self, n):
            if n.startswith("__"):
                return str.__getattribute__(self, n)
            for o, b, w, v in attrs:
                if str.__eq__(o, self) and b == n and (w is None or w in log):
                    if isinstance(v, BaseException):
                        raise v
                    return Thing2(v)
            raise AttributeError(n)

    def imp(u, *_):
        log.append(u)
        for a, e in raises:
            if a == u:
                raise e
        return Thing2(u)
    return ".".join(parts), raises, attrs, log, imp


def resolvename(rng):
    t, raises, attrs, log, imp = importing(rng)

    def go():
        with patched((logging.config, "__import__", imp)):
            return logging.config._resolve(t)
    logging.config.__dict__.setdefault("__import__", __import__)
    return case([t], go, [(7, "log", [])], [(7, "log", lambda: log)], x=[raises, attrs])


def resolve(rng):
    t, raises, attrs, log, imp = importing(rng)
    c = logging.config.BaseConfigurator({})
    c.importer = imp
    return case([K(0), t], lambda: c.resolve(t), [(7, "log", [])], [(7, "log", lambda: log)], x=[raises, attrs])


def convert(rng):
    C = logging.config
    c = C.BaseConfigurator({})
    c.value_converters = {"ext": "ext_convert", "cfg": "cfg_convert", "bad": "raise", "no": "", **({"http": "x"} if rng.random() < 0.3 else {})}
    c.ext_convert, c.cfg_convert, c.x = [lambda s, n=n: (n, s) for n in ("ext_convert", "cfg_convert", "x")]

    def raise_(s):
        raise ValueError(s)
    setattr(c, "raise", raise_)
    pre = rng.choice(["ext", "cfg", "bad", "no", "http", "Ext", "", " ext", "ext1", "e\u00e9", "ex"])
    s = pre + rng.choice(["://", "://", "://", ":/", ":///", "://ext://", ""]) + text(rng, 5, "ab.:/\n\r\u2028 ") + rng.choice(["", "", "\n", "\n\n"])
    v = rng.choice([s, s, s, s, {}, {"a": 1}, [], [1, "ext://x"], (), (1, 2), None, 3, True, b"ext://a", Clo("ConvertingDict"), Clo("ConvertingList"), Clo("ConvertingTuple"), Clo("namedtuple")])
    real = v
    if isinstance(v, Clo):
        real = {"ConvertingDict": C.ConvertingDict, "ConvertingList": C.ConvertingList, "ConvertingTuple": C.ConvertingTuple, "namedtuple": lambda: os.times()}[v.name]()
        real = real if v.name != "namedtuple" else __import__("collections").namedtuple("N", "a b")(1, 2)
    kinds = {C.ConvertingDict: dict, C.ConvertingList: list, C.ConvertingTuple: tuple}
    got = []

    def go():
        r = c.convert(real)
        if r is real:
            return v
        if type(r) in kinds:
            got.append(r)
            return K(8)
        return r
    see = [(8, "[]", lambda: kinds[type(got[0])](got[0])), (8, "kind", lambda: Name(type(got[0]).__name__)), (8, "configurator", lambda: K(0) if got[0].configurator is c else None)] if type(v) in (dict, list, tuple) else []
    return case([K(0), v], go, [(0, "CONVERT_PATTERN", Name("CONVERT_PATTERN")), (0, "value_converters", dict(c.value_converters))], see)


def record(rng):
    sec = rng.choice([0, 1, 1677903920, 1700000000, rng.randrange(2**33)])
    ct = sec * 10**9 + rng.choice([0, 1, 999999, 10**6, 999998503, 999999900, 999999999, 999000000, 999999000, rng.randrange(10**9)])
    start = rng.choice([0, ct, ct + 5, ct - 1234567, rng.randrange(2**62)])
    flags = tuple(rng.random() < 0.7 for _ in range(4))
    thing = lambda n: rng.choice([None, Name(n), "x", rng.choice([ValueError("p"), AttributeError(), OSError("o")])])
    pname, task, getpid = thing("proc"), thing("task"), rng.random() < 0.8
    path = rng.choice([None, 3, "", "/", "a.py", "/x.y/z", "/x/.rc", "/x/..", "/x/...a", "/x/a.b.c", "a.", "//b..py", "/x/..a.b", "/\u00e9.py", text(rng, 9, "a./.b")])
    args = rng.choice([None, (), (1,), ("a", {}), ({"a": 1},), ({"a": 1},), ({},), ({}, {}), ({"a": 1}, 2), (None,), ([],), ([1],), ("",)])
    a = ["n", rng.choice([10, 20, 7]), path, rng.choice([0, 5]), text(rng), args, rng.choice([None, (None, None, None)]), rng.choice([ABSENT, None, "f"]), rng.choice([ABSENT, None, "stack"])]

    def give(v):
        if isinstance(v, BaseException):
            raise v
        return types.SimpleNamespace(name=v, get_name=lambda: v)
    modules = {}
    if pname is not None:
        modules["multiprocessing"] = types.SimpleNamespace(current_process=lambda: give(pname))
    if task is not None:
        modules["asyncio"] = types.SimpleNamespace(current_task=lambda: give(task))
    r = logging.LogRecord.__new__(logging.LogRecord)

    def go():
        o = types.SimpleNamespace(path=os.path, **({"getpid": lambda: 77} if getpid else {}))
        names = zip(("logThreads", "logMultiprocessing", "logProcesses", "logAsyncioTasks"), flags)
        with patched((logging, "time", types.SimpleNamespace(time_ns=lambda: ct)), (logging, "threading", types.SimpleNamespace(get_ident=lambda: 5, current_thread=lambda: types.SimpleNamespace(name="main"))),
                     (logging, "sys", types.SimpleNamespace(modules=modules)), (logging, "os", o), (logging, "getLevelName", lambda l: ("lvl", l)), (logging, "_startTime", start), *((logging, n, v) for n, v in names)):
            return r.__init__(*a[:7], **{n: v for n, v in zip(("func", "sinfo"), a[7:]) if v is not ABSENT})
    see = [(0, n, lambda n=n: getattr(r, n)) for n in ("name", "msg", "args", "levelname", "levelno", "pathname", "filename", "module", "exc_info", "exc_text", "stack_info", "lineno", "funcName", "thread", "threadName", "processName", "process", "taskName")]
    see += [(0, n, lambda n=n: flo(getattr(r, n))) for n in ("created", "msecs", "relativeCreated")]
    return case([K(0), tuple(a)], go, [], see, x=[ct, start, flags, 5, "main", pname, getpid, 77, task])


def qname(rng):
    uris, pres = ["", "u1", "u2", "u}3"], ["", "x", "y", "n0", "n1"]
    frames = lambda n: [[(rng.choice(uris), rng.choice(pres)) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))] for _ in range(n)]
    c = ET.C14NWriterTarget(None)
    c._declared_ns_stack = frames(rng.randrange(1, 5))
    c._ns_stack = frames(rng.randrange(0, 5))
    c._rewrite_prefixes = rng.random() < 0.4
    c._prefix_map = {u: f"n{i}" for i, u in enumerate(rng.sample(uris, rng.randrange(0, 4)))}
    q = rng.choice(["{" + rng.choice(uris) + "}" + rng.choice(["t", "", "a:b"]), "{" + rng.choice(uris) + "}t", "t", "", "{t", "{", "{}", "{}}t", "x}t", text(rng, 5, "{}ut")])
    uri = rng.choice([ABSENT, ABSENT, None, "", "u1", "u2", "{u1}"])
    heap = [(0, "_declared_ns_stack", K(1)), (0, "_ns_stack", K(2)), (0, "_prefix_map", K(3)), (0, "_rewrite_prefixes", c._rewrite_prefixes), (1, "[]", [list(f) for f in c._declared_ns_stack]), (2, "[]", [list(f) for f in c._ns_stack]), (3, "[]", dict(c._prefix_map))]
    see = [(1, "[]", lambda: c._declared_ns_stack), (2, "[]", lambda: c._ns_stack), (3, "[]", lambda: c._prefix_map)]
    return case([K(0), q, uri], lambda: c._qname(q, *([] if uri is ABSENT else [uri])), heap, see)


def flush(rng):
    log = []
    c = ET.C14NWriterTarget(None)
    bad = [(n, ValueError(n)) for n in ("start", "write") if rng.random() < 0.15]

    def note(name, *args):
        log.append((name, *args))
        for n, e in bad:
            if n == name:
                raise e
    whole = rng.choice([text(rng, 8, "ab:_ \n\t\r<>&\u00e9\u0663\u00a0-"), rng.choice(["a:b", "a:b\n", "a:b\n\n", "a:", ":b", "\u00e9:\u0663", "a:b:c", " a:b ", "a b:c", "_:_", "a-b:c", ""])])
    cut = rng.randrange(len(whole) + 1)
    c._data = rng.choice([[whole], [whole[:cut], whole[cut:]], []])
    keep = [rng.random() < 0.5 for _ in range(rng.randrange(1, 4))]
    strip, seen = rng.random() < 0.5, rng.random() < 0.6
    pend = rng.choice([None, None, ("t", {}, []), ("t", {"a": "b"}, [("u", "p")])])
    c._strip_text, c._preserve_space, c._root_seen, c._pending_start = strip, keep, seen, pend

    def start(*a):
        note("start", a[:-1], a[-1])
        c._root_seen = True
    c._start, c._write = start, lambda t: note("write", t)
    heap = [(0, "_data", K(1)), (1, "[]", list(c._data)), (0, "_strip_text", strip), (0, "_preserve_space", list(keep)), (0, "_root_seen", seen), (0, "_pending_start", pend), (7, "log", [])]
    see = [(1, "[]", lambda: c._data), (0, "_pending_start", lambda: c._pending_start), (0, "_root_seen", lambda: c._root_seen), (7, "log", lambda: log)]
    word = "".join(sorted({x for x in whole if x.isalnum() or x == "_"}))
    return case([K(0)], lambda: c._flush(), heap, see, x=[word, [(n, e) for n, e in bad]])


def formatters(rng):
    import configparser
    C = logging.config
    names = ["a", "b", "c d", "\u00e9", "", "zz"]
    sect = {}
    if rng.random() < 0.95:
        ws = lambda: rng.choice(["", "", " ", "\t", "\u00a0", "\n "])
        keys = rng.choice(["", ",", "a", ",".join(ws() + rng.choice(names) + ws() for _ in range(rng.randrange(1, 5)))])
        sect["formatters"] = {} if rng.random() < 0.05 else {"keys": keys}
    evs = {"{'x': 1}": {"x": 1}, "None": None, "x y": SyntaxError("s"), "": SyntaxError("e"), "nope": NameError("n")}
    res = {"K.a": Name("K"), "bad": Name("bad"), "no.x": ImportError("i"), " ": ValueError("v")}
    for n in names:
        if rng.random() < 0.85:
            o = {}
            for k, l in (("format", ["%(message)s", "", "f"]), ("datefmt", ["%Y", ""]), ("style", ["{", "%", ""]), ("class", ["", "K.a", *res]), ("defaults", list(evs))):
                if rng.random() < (0.5 if k != "defaults" else 0.25):
                    o[k] = rng.choice(l)
            sect["formatter_" + n] = o
    if rng.random() < 0.15:
        for o in sect.values():
            o.setdefault("datefmt", "all")
    cp = configparser.ConfigParser(interpolation=None)
    if any(o.get("datefmt") == "all" for o in sect.values()):
        cp["DEFAULT"] = {"datefmt": "all"}
    for n, o in sect.items():
        cp.add_section(n)
        for k, v in o.items():
            cp[n][k] = v

    class Made:
        def __init__(self, c):
            self.c = c

        def __call__(self, *a, defaults=ABSENT):
            if self.c == Name("bad"):
                raise RuntimeError("no")
            return (self.c, a, Name("nodefaults") if defaults is ABSENT else defaults)

    def look(t, d):
        if isinstance(d[t], BaseException):
            raise d[t]
        return d[t]

    def go():
        with patched((C, "_resolve", lambda t: Made(look(t, res))), (C.logging, "Formatter", Made(Name("logging.Formatter")))):
            C.eval = lambda t, g: look(t, evs) if g is vars(logging) else None
            try:
                return C._create_formatters(cp)
            finally:
                del C.eval
    return case([], go, [], [], x=[[(n, [(k, v) for k, v in o.items()]) for n, o in sect.items()], [(k, v) for k, v in evs.items()], [(k, v) for k, v in res.items()]])


def decode2231(rng):
    from email.utils import decode_rfc2231
    t = rng.choice([text(rng, 9, "'''ab%\n\u00e9"), "us-ascii'en'it%27s", "''", "'", "", "a'b", "a''b", "'" * 3, "x'y'z'w'"])
    return case([t], lambda: decode_rfc2231(t))


def maxappend(rng):
    from email.quoprimime import _max_append
    lines = [text(rng, 6, "ab \t") for _ in range(rng.randrange(4))]
    s = rng.choice([text(rng, 7, " \t\n\x1c\u00a0\u2003ab"), rng.choice([32, 97, 10, 0, 0x10FFFF, 0xD800, 0xA0])])
    n = len(s) if isinstance(s, str) else 1
    most = rng.choice([rng.randrange(-1, 14), (len(lines[-1]) if lines else 0) + n + rng.randrange(-1, 2)])
    extra = rng.choice(["", "", "\r\n", "--", " "])
    before = list(lines)

    def go():
        return (_max_append(lines, s, most, extra), lines)
    return case([before, s, most, extra], go)


def mktimetz(rng):
    import email._parseaddr as P
    y, m = rng.choice([1, 2, 4, 100, 400, 1900, 1968, 1969, 1970, 1971, 1999, 2000, 2001, 2100, 9999, rng.randrange(1, 10000)]), rng.randrange(1, 13)
    data = (y, m, rng.choice([1, 28, 31, rng.randrange(-3, 40)]), rng.choice([0, 23, rng.randrange(-30, 60)]), rng.randrange(-5, 70), rng.randrange(-5, 70),
            rng.randrange(7), rng.randrange(367), rng.randrange(-1, 2), rng.choice([None, 0, 3600, -18000, 45296, -1, rng.randrange(-90000, 90000)]))
    got = rng.choice([0, 1234567890, -1, OverflowError("mktime argument out of range")])

    def mk(t):
        if isinstance(got, BaseException):
            raise got
        return got if t == data[:8] + (-1,) else "other tuple"
    fake = type(P.time)("time")
    fake.mktime = mk

    def go():
        with patched((P, "time", fake)):
            return P.mktime_tz(data)
    return case([data], go, x=[got])


FROM, TO = -62135596800, 253402300799


def seconds(rng, edge=0):
    lo, hi = FROM + edge, TO - edge
    return rng.choice([lo, hi, 0, -1, 1, 951782400, 951868799, 1005268127, rng.randrange(lo, hi + 1), rng.randrange(lo, hi + 1), rng.randrange(-10**9, 2 * 10**9), 86400 * rng.randrange(-30000, 60000) + rng.randrange(-1, 2)])


def formatdt(rng):
    import datetime as DT
    from email.utils import format_datetime
    t, off = seconds(rng), rng.choice([0, 1, -1, 60, -300, 330, -210, 1439, -1439, rng.randrange(-1439, 1440)])
    kind = rng.choice(["none", "utc", "fixed"])
    wall = DT.datetime(1970, 1, 1) + DT.timedelta(seconds=t)

    class Other(DT.tzinfo):
        def utcoffset(self, dt):
            return DT.timedelta(minutes=off)

        def dst(self, dt):
            return None
    tz = {"none": None, "utc": DT.timezone.utc, "fixed": Other() if off == 0 or rng.random() < 0.3 else DT.timezone(DT.timedelta(minutes=off))}[kind]
    gmt = rng.random() < 0.4
    return case([t, {"none": None, "utc": "utc", "fixed": off}[kind], gmt], lambda: format_datetime(wall.replace(tzinfo=tz), gmt))


def formatdate(rng):
    import datetime as DT
    import os
    import time
    import email.utils as U
    now, t = rng.randrange(0, 2 * 10**9), rng.choice([None, seconds(rng, 200000)])
    zone = rng.choice(["UTC0", "EST5EDT,M3.2.0,M11.1.0", "IST-5:30", "NST3:30", "XXX-14", "CET-1CEST,M3.5.0,M10.5.0/3"])
    os.environ["TZ"] = zone
    time.tzset()
    real = now if t is None else t
    off = time.localtime(real).tm_gmtoff
    assert off % 60 == 0
    loc, gmt = rng.random() < 0.5, rng.random() < 0.5
    fake = type(time)("time")
    fake.time = lambda: now

    def go():
        with patched((U, "time", fake)):
            return U.formatdate(t, loc, gmt)
    return case([t, loc, gmt], go, x=[now, off // 60])


def dicttolist(rng):
    import csv
    import io
    names = [rng.choice(["a", "b", "c", "", "it's", '"', "\u00e9\n"]) for _ in range(rng.randrange(5))]
    keys = rng.sample(["a", "b", "c", "", "it's", '"', "\u00e9\n", "z"], rng.randrange(5))
    if rng.random() < 0.6:
        keys = [k for k in keys if k in names]
    row = {k: rng.choice(["1", "", "x", "rest"]) for k in keys}
    raises, rest = rng.random() < 0.6, rng.choice(["", "rest"])
    w = csv.DictWriter(io.StringIO(), names, restval=rest, extrasaction="raise" if raises else "ignore")
    order = list(row.keys() - names)
    return case([names, list(row.items()), raises, rest], lambda: list(w._dict_to_list(row)), x=[order, [(k, repr(k)) for k in row]])


GEN = {"syslog": syslog, "smtp": smtp, "http": http_, "titles": titles, "store": store, "parents": parents, "absolute": absolute, "expanduser": expanduser, "tarball": tarball, "formattime": formattime, "timedinit": timedinit, "dorollover": dorollover, "resolvename": resolvename, "resolve": resolve, "convert": convert, "record": record, "qname": qname, "flush": flush, "formatters": formatters, "decode2231": decode2231, "maxappend": maxappend, "mktimetz": mktimetz, "formatdt": formatdt, "formatdate": formatdate, "dicttolist": dicttolist}
ONLY = [a[7:] for a in sys.argv if a.startswith("--only=")]
sys.argv = [a for a in sys.argv if not a.startswith("--only=")]


def gen_case(rng):
    fn = rng.choice(ONLY or list(GEN))
    return {"mod": "textlibs", "fn": "rtx." + fn, **GEN[fn](rng)}


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
