"""Differential test: the filters of Lib/tarfile.py and the small methods of `TarInfo` against lean/PyLean/TextLibs/Ta/Info.lean.

The real functions run in the copy of the module of textlibs_tar.py. Each function of `os.path`, `copy.copy`, `copy.deepcopy` and `warnings.warn` is a step: it is called with the real `posixpath` or `ntpath`, but `realpath` follows a table that is made for the case, and now and then a step gives something else or raises.
The object comes with any attributes; after each call all of them are compared, one that is not set as the text 'unset', and a result says whether it is the same object.

Usage: python3 difftest/textlibs_tarinfo.py --cases 20000 --seed 1
"""

import copy
import ntpath
import posixpath
import random
from types import SimpleNamespace as NS

import common
import textlibs_zipfile as G
from textlibs_gzip import oftm, tm, totm
from textlibs_tar import ANY, Z, outcome
from textlibs_zipfile import S, T, U, step

G.EXC["DeprecationWarning"] = DeprecationWarning
ATTRS = ["name", "mode", "uid", "gid", "size", "mtime", "chksum", "type", "linkname", "uname", "gname", "devmajor", "devminor", "offset", "offset_data", "pax_headers", "sparse", "_tarfile", "_link_target"]
TEXT = {"name", "linkname", "uname", "gname", "_link_target"}
ALLOW = object()


def enc(n, v):
    if n == "mtime":
        return oftm(v)
    if n == "type":
        return list(v)
    if n == "pax_headers":
        return [[T(a), T(b)] for a, b in v.items()]
    if n == "sparse":
        return v and [list(x) for x in v] if v is not None else None
    if n == "_tarfile":
        return [v]
    return T(v) if isinstance(v, str) else v


def dec(n, v):
    if n == "mtime":
        return totm(v)
    if n == "type":
        return bytes(v)
    if n == "pax_headers":
        return {U(a): U(b) for a, b in v}
    if n == "sparse":
        return None if v is None else [tuple(x) for x in v]
    if n == "_tarfile":
        return v[0]
    return U(v) if n in TEXT and v is not None else v


def show(t):
    assert not hasattr(t, "_sparse_structs")
    return [enc(n, getattr(t, n)) if hasattr(t, n) else "unset" for n in ATTRS]


def paths(real, P):
    def f(name, g):
        return lambda *a: U(step(name, list(a), make=lambda: T(g(*a)) if S.rng.random() < .99 else T("x"), raises=ANY))

    def realpath(p, strict):
        assert strict is ALLOW
        return U(step("realpath", [p], make=lambda: T(P.normpath(real.get(p, p))), raises=ANY))

    def commonpath(l):
        assert len(l) == 2
        return U(step("commonpath", l, make=lambda: T(P.commonpath(l)) if (l[0][:1] == l[1][:1]) else T("/"), raises=ANY))
    return NS(sep=P.sep, curdir=".", path=NS(ALLOW_MISSING=ALLOW, realpath=realpath, isabs=lambda p: step("isabs", [p], make=lambda: P.isabs(p), raises=ANY), normpath=f("normpath", P.normpath), join=f("join", P.join), dirname=f("dirname", P.dirname), commonpath=commonpath))


def cloner(deep):
    def f(t):
        step("copy", (), [int(deep)], raises=ANY)
        return copy.deepcopy(t) if deep else copy.copy(t)
    return f


def call(c):
    S.log = []
    t = Z.TarInfo.__new__(Z.TarInfo)
    for n, v in zip(ATTRS, c["info"]):
        if v is not None or n in ("mode", "uid", "gid", "mtime", "uname", "gname", "sparse"):
            setattr(t, n, dec(n, v))
    Z.copy = NS(copy=cloner(False), deepcopy=cloner(True))
    real = {U(a): U(b) for a, b in c["real"]}

    def flt(f):
        def g(sep, dest, *a):
            Z.os = paths(real, ntpath if sep == 92 else posixpath)
            r = f(t, U(dest), *a)
            return [r is t, show(r)]
        return g

    def attrs(sep, dest, data):
        Z.os = paths(real, ntpath if sep == 92 else posixpath)
        return [[n, enc(n, v)] for n, v in Z._get_filtered_attrs(t, U(dest), *([] if data and len(dest) % 2 else [data])).items()]

    def replace(a, deep):
        r = t.replace(**{n: dec(n, v) for n, v in a.items()}, **({} if deep is None else {"deep": deep}))
        assert r is not t
        return show(r)

    def init(n):
        for a in Z.TarInfo.__slots__:
            if hasattr(t, a):
                delattr(t, a)
        assert t.__init__(*([U(n)] if n else [])) is None

    def rep(cls, i):
        r = type(U(cls), (Z.TarInfo,), {})(t.name)
        Z.id = lambda o: i if o is r else -1
        return T(repr(r))
    calls = {"init": init, "attrs": attrs, "trusted": flt(Z.fully_trusted_filter), "tar": flt(Z.tar_filter), "data": flt(Z.data_filter), "replace": replace, "gettar": lambda: t.tarfile, "settar": lambda v: setattr(t, "tarfile", v), "path": lambda: T(t.path), "setpath": lambda n: setattr(t, "path", U(n)),
             "linkpath": lambda: T(t.linkpath), "setlinkpath": lambda n: setattr(t, "linkpath", U(n)), "repr": rep, "types": lambda: [t.isreg(), t.isfile(), t.isdir(), t.issym(), t.islnk(), t.ischr(), t.isblk(), t.isfifo(), t.issparse(), t.isdev()], "block": lambda n: t._block(n)}
    out = []
    for m, *x in c["args"]:
        v = outcome(lambda: calls[m](*x))
        out.append([v, show(t)])
    return [out, list(S.log)]


PARTS = ["a", "b", "..", ".", "", "dest", "c d", "\xe9", "C:", "x\\y", "..\\z", "x..", "..."]


def path(r):
    return r.choice(["", "", "", "/", "//", "\\", "C:\\", "../"]) + r.choice(["/", "/", "/", "\\"]).join(r.choice(PARTS) for _ in range(r.randrange(1, 5))) + r.choice(["", "", "/", "//"])


def info(r):
    num = lambda *a: r.choice([*a, 0, 1000, 2**33, -1])
    who = lambda: r.choice([None, "", "root", "\u0416"])
    q = lambda v: None if v is None else T(v)
    return [T(path(r)), r.choice([None, 0o644, 0o755, 0o777, 0o4755, 0o100, 0, -1, r.randrange(2**12), r.randrange(-2**14, 2**14)]), num(None), num(None), num(), r.choice([None, 0, 7, oftm(1.5)]), num(), list(r.choice([b"0", b"0", b"0", b"\0", b"1", b"1", b"2", b"2", b"2", b"3", b"4", b"5", b"5", b"6", b"7", b"S", b"L", b"x", b"", b"00"])),
            T(path(r)), q(who()), q(who()), num(), num(), num(), num(), r.choice([[], [[T("path"), T("q")], [T("uid"), T("7")]]]), r.choice([None, None, [], [[0, 5], [512, 7]]]), r.choice([None, [None], [3]]), r.choice([None, T("z")])]


def gen_case(r):
    dest, sep = r.choice(["/dest", "/dest", "/dest", "/", "/dest/", "dest"]), r.choice([47, 47, 47, 92])
    if sep == 92:
        dest = r.choice([dest, "C:\\dest"])
    i, P = info(r), ntpath if sep == 92 else posixpath
    if r.random() < .15:  # a member that data_filter leaves as it is
        i[0], i[1], i[7:9], i[2:4], i[9:11] = T(r.choice(["a", "a/b"])), r.choice([None, 0o644, 0o600]), [[48], T("")], [None, None], [None, None]
    real = []
    if r.random() < .3:
        real = [[T(dest), T(r.choice(["/other", "/dest/a"]))]]
    if r.random() < .3:
        real.append([T(P.join(U(real[0][1]) if real else dest, U(i[0]).lstrip("/"))), T(r.choice(["/dest/q", "/q", "/dest"]))])
    new = {"name": lambda: T(path(r)), "mtime": lambda: r.choice([None, 5, oftm(2.5)]), "mode": lambda: r.choice([None, 0o600]), "linkname": lambda: T(path(r)), "uid": lambda: r.choice([None, 5]), "gid": lambda: r.choice([None, 5]), "uname": lambda: r.choice([None, T("u")]), "gname": lambda: r.choice([None, T("g")])}
    table = [["attrs", lambda: sep, lambda: T(dest), lambda: r.random() < .5], ["data", lambda: sep, lambda: T(dest)], ["data", lambda: sep, lambda: T(dest)], ["tar", lambda: sep, lambda: T(dest)], ["trusted", lambda: sep, lambda: T(dest)], ["replace", lambda: {n: f() for n, f in new.items() if r.random() < .3}, lambda: r.choice([None, None, True, False])],
             ["gettar"], ["settar", lambda: r.choice([None, 4])], ["path"], ["setpath", lambda: T(path(r))], ["linkpath"], ["setlinkpath", lambda: T(path(r))], ["repr", lambda: T(r.choice(["TarInfo", "My"])), lambda: r.choice([0, 255, 0x7f00deadbeef, 16])], ["types"], ["block", lambda: r.choice([0, 1, 511, 512, 513, -1, 2**70, r.randrange(5000), -5])], ["init", lambda: r.choice([[], T("n")])]]
    c = {"mod": "textlibs", "fn": "tari.seq", "info": i, "real": real, "args": G.ops(r, table, 6)}
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, .03, .1]), None, []
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
