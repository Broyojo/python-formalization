"""Differential test of Lib/mimetypes.py against lean/PyLean/CoreLibs/MimeMod/.

Usage: python3 difftest/corelibs_mimetypes_diff.py [--cases N] [--seed S]

The module runs with small default tables. os, posixpath, urllib.parse, open and the warning are replaced by scripted ones: a call writes a line to a
log, may change the module (forget _db, add a known file, add a type) and takes its outcome, a value or an exception, from a tape. The four names of
the module are compared with the dicts of the object that they must be, by identity.
"""

import mimetypes as m
import posixpath
import sys
import types
import warnings

import common

STATE = {}
UNSET = object()
RealTypes = m.MimeTypes
MADE = []


class Recorded(RealTypes):
    def __init__(self, *a, **k):
        MADE.append(self)
        super().__init__(*a, **k)


m.MimeTypes = Recorded


def exc(k):
    return [TypeError("S"), KeyError("S"), OSError("S"), ValueError("S"), KeyboardInterrupt("S")][k]


def pop(kind, line, default):
    STATE["log"].append(line)
    if not STATE[kind]:
        return default
    k, v = STATE[kind].pop(0)
    if k == 1:
        m._db = None
    elif k == 2:
        m.knownfiles = m.knownfiles + ["/act"]
    elif k == 3 and m._db is not None:
        m._db.types_map[True][".act"] = "x/act"
    if type(v) is dict:
        raise exc(v["e"])
    return v


class File:
    def __init__(self, name):
        self.name = name

    def __enter__(self):
        return self

    def __exit__(self, *a):
        pop("flag", f"close {self.name}", True)

    def readline(self):
        return pop("line", f"readline {self.name}", "")


def fake_open(name, encoding, errors):
    assert (encoding, errors) == ("utf-8", "surrogateescape")
    pop("flag", f"open {name}", True)
    return File(name)


def split(name):
    def f(p):
        STATE["log"].append(f"{name} {p}")
        return posixpath.splitext(p)
    return f


def fake_deprecated(name, message, *, remove):
    pop("flag", "warn " + message.format(name=name, remove=f"{remove[0]}.{remove[1]}"), True)


FAKE_OS = types.SimpleNamespace(
    fspath=lambda v: pop("path", f"fspath {v}", v),
    fsdecode=lambda v: pop("path", f"fsdecode {v}", v),
    path=types.SimpleNamespace(
        splitdrive=lambda p: ("", pop("path", f"splitdrive {p}", p)),
        splitext=split("splitext"),
        isfile=lambda p: pop("flag", f"isfile {p}", True)))


def fake_urlparse(u):
    s, p = pop("url", f"urlparse {u}", ("", u))
    return types.SimpleNamespace(scheme=s, path=p)


PARSE = types.ModuleType("urllib.parse")
PARSE.urlparse = fake_urlparse
URLLIB = types.ModuleType("urllib")
URLLIB.parse = PARSE
POSIX = types.ModuleType("posixpath")
POSIX.splitext = split("psplitext")
FAKES = {"os": FAKE_OS, "posixpath": POSIX, "urllib": URLLIB, "urllib.parse": PARSE}

EXTS = [".a", ".b", ".gz", ".tgz", ".t", ".u", ".Z", ".A", "", "b", ".c", ".act", ".", ".tz"]
TYPES = ["a/b", "text/plain", "t/t", "u/u", "", "A/b", "x"]
NAMES = ["f", "d/f", "f.a", ".b", "d.x/f", "/", "", "F", "f.t", "f:"]
SCHEMES = ["", "c", "data", "http", "file", "da"]
DATA = ["", ",", "text/html,x", "text/html;base64,x", "a=b/c,x", ";a/b,x", "a/b", "x;,y,z", "a/b;c=d;e,f;g", "/,", "a,b;c/d", "a/b=c;d,"]
LINES = ["a/b a b\n", "# c\n", "\n", "t/t t # u\n", "u/u\n", "x/y #a b\n", "a/b  c\tgz", " text/plain b .c a#b\n", "#", "A/B Q\n", "\x1ct/t\x0bz\n"]


def dic(rng, keys, vals, n):
    return [[k, rng.choice(vals)] for k in rng.sample(keys, rng.randint(0, n))]


def items(rng, vals, n, bad=0.12):
    out = []
    for _ in range(rng.randint(0, n)):
        out.append([rng.choice([0, 0, 0, 0, 0, 1, 2, 3]), {"e": rng.randint(0, 4)} if rng.random() < bad else rng.choice(vals)])
    return out


FNS = ["add", "path", "file", "type", "all", "one", "readfp", "read", "new", "init", "mtype", "mfile", "mall", "mone", "madd", "rmt", "main"]


def suffixes(rng):
    # a chain, so that the loop ends
    chain = [".tgz", ".tz", ".a", ".gz", ".b"]
    return [[chain[i], rng.choice(["", ".t", "x", ".c"]) + rng.choice(chain[i + 1:] + [".t", "", ".GZ"][0:2 if i > 2 else 3])]
            for i in rng.sample(range(5), rng.randint(0, 3))]


def gen(rng):
    paths = [n + e + f for n in NAMES for e in EXTS for f in ["", ".gz", ".Z"]]
    c = {
        "mod": "corelibs", "fn": "mimetypes." + rng.choice(FNS),
        "adds": [[rng.choice([t for t in TYPES if t]), [rng.choice(EXTS), rng.random() < 0.6]] for _ in range(rng.randint(0, 6))],
        "enc": dic(rng, [".gz", ".Z", ".t", ""], ["gzip", "compress"], 3), "suf": suffixes(rng),
        "denc": dic(rng, [".gz", ".Z"], ["gzip", "compress"], 2), "dsuf": suffixes(rng),
        "dtypes": dic(rng, EXTS, TYPES, 4), "dcommon": dic(rng, EXTS, TYPES, 3),
        "inited": rng.random() < 0.7, "db": rng.random() < 0.6, "known": rng.sample(["/k1", "/k2"], rng.randint(0, 2)),
        "path": items(rng, paths, 2) if rng.random() < 0.5 else [],
        "url": items(rng, [[s, p] for s in SCHEMES for p in rng.sample(paths, 5) + (DATA if s == "data" else [])], 2),
        "line": items(rng, LINES, 6, 0.05), "flag": items(rng, [True, True, False], 5, 0.1),
        "ext": rng.random() < 0.5, "len": rng.random() < 0.5, "types": [rng.choice(TYPES + paths[:40]) for _ in range(rng.randint(1, 3))],
        "v": rng.choice(paths), "a": rng.choice(TYPES), "b": rng.choice(EXTS), "strict": rng.random() < 0.5, "posix": rng.random() < 0.5,
        "files": [rng.choice(["g", "h"]) for _ in range(rng.randint(0, 2))], "given": rng.random() < 0.6}
    if c["fn"] == "mimetypes.path":
        c["a"] = rng.choice(paths)
    return c


def dump(d):
    return [[list(p) for p in x.items()] for x in [d.encodings_map, d.suffix_map, d.types_map[True], d.types_map[False], d.types_map_inv[True], d.types_map_inv[False]]]


def call(c, own):
    fn, s = c["fn"].split(".")[1], c["strict"]
    if fn == "add":
        return own.add_type(c["a"], c["b"], s)
    if fn == "path":
        return list(own._guess_file_type(c["a"], s, POSIX.splitext if c["posix"] else FAKE_OS.path.splitext))
    if fn == "file":
        return list(own.guess_file_type(c["v"], strict=s))
    if fn == "type":
        return list(own.guess_type(c["v"], s))
    if fn == "all":
        r = own.guess_all_extensions(c["a"], s)
        assert all(r is not l for l in own.types_map_inv[True].values())
        return r
    if fn == "one":
        return own.guess_extension(c["a"], s)
    if fn == "readfp":
        return own.readfp(File("fp"), s)
    if fn == "read":
        return own.read(c["v"], s)
    if fn == "new":
        d = m.MimeTypes(c["files"], s)
        assert d.encodings_map is not m._encodings_map_default and d.suffix_map is not m._suffix_map_default
        return dump(d)
    if fn == "init":
        return m.init(c["files"] if c["given"] else None)
    if fn == "mtype":
        return list(m.guess_type(c["v"], s))
    if fn == "mfile":
        return list(m.guess_file_type(c["v"], strict=s))
    if fn == "mall":
        return m.guess_all_extensions(c["a"], s)
    if fn == "mone":
        return m.guess_extension(c["a"], s)
    if fn == "madd":
        return m.add_type(c["a"], c["b"], s)
    if fn == "rmt":
        r = m.read_mime_types(c["v"])
        return r if r is None else [list(p) for p in r.items()]
    return m._main((["-e"] if c["ext"] else []) + (["-l"] if c["len"] else []) + ["--"] + c["types"])


def run(c):
    for k in ("path", "url", "line", "flag"):
        STATE[k] = list(c[k])
    STATE["log"] = []
    own = RealTypes.__new__(RealTypes)
    MADE[:] = [own]
    own.encodings_map, own.suffix_map = dict(c["enc"]), dict(c["suf"])
    own.types_map, own.types_map_inv = ({}, {}), ({}, {})
    for t, (e, b) in c["adds"]:
        own.types_map[b][e] = t
        l = own.types_map_inv[b].setdefault(t, [])
        if e not in l:
            l.append(e)
    m._encodings_map_default, m._suffix_map_default = dict(c["denc"]), dict(c["dsuf"])
    m._types_map_default, m._common_types_default = dict(c["dtypes"]), dict(c["dcommon"])
    m.inited, m._db, m.knownfiles = c["inited"], own if c["db"] else None, list(c["known"])
    m.encodings_map = m.suffix_map = m.types_map = m.common_types = UNSET
    parse_args = None
    if c["fn"] == "mimetypes.main":
        # argparse needs the real os
        words = (["-e"] if c["ext"] else []) + (["-l"] if c["len"] else []) + ["--"] + c["types"]
        parsed = m._parse_args(words)
        parse_args, m._parse_args = m._parse_args, lambda a: parsed
    real = {k: sys.modules.get(k) for k in FAKES}
    real_dep = warnings._deprecated
    sys.modules.update(FAKES)
    warnings._deprecated = fake_deprecated
    m.open = fake_open
    try:
        a = call(c, own)
    except BaseException as e:
        a = {"exc": type(e).__name__, "msg": str(e)}
        if type(e) is AssertionError:
            raise
    finally:
        del m.open
        warnings._deprecated = real_dep
        for k, v in real.items():
            if v is None:
                del sys.modules[k]
            else:
                sys.modules[k] = v
        if parse_args:
            m._parse_args = parse_args
    maps = None
    if m.types_map is not UNSET:
        d, = [d for d in MADE if d.types_map[True] is m.types_map]
        assert d.encodings_map is m.encodings_map and d.suffix_map is m.suffix_map and d.types_map[False] is m.common_types
        maps = dump(d)
    db = None if m._db is None else dump(m._db)
    return {"ok": [a, STATE["log"], m.inited, db, maps, dump(own)]}


if __name__ == "__main__":
    common.main(gen, run)
