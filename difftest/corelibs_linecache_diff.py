"""Differential test of Lib/linecache.py against lean/PyLean/CoreLibs/LineMod/.

Usage: python3 difftest/corelibs_linecache_diff.py [--cases N] [--seed S]

os, sys, tokenize, importlib and warnings are replaced by scripted ones, and loaders, specs and code objects are scripted objects: a call writes a line
to a log, may change the cache, and takes its outcome, a value or an exception, from a tape. Both caches are compared after the call.
"""

import linecache as m
import posixpath
import sys
import types

import common

STATE = {}


def exc(k):
    return [OSError("S"), ImportError("S"), ValueError("S"), UnicodeDecodeError("a", b"x", 0, 1, "S"), SyntaxError("S"), MemoryError("S"), TypeError("S"),
            AttributeError("S"), KeyboardInterrupt("S"), LookupError("S")][k]


def pop(kind, line, default):
    STATE["log"].append(line)
    if not STATE[kind]:
        return default
    k, v = STATE[kind].pop(0)
    if k == 1:
        m.cache.clear()
    elif k == 2:
        m.cache["/act"] = (1, 1, ["act\n"], "/act")
    elif k == 3:
        m.cache.pop("/a", None)
    if type(v) is dict and "e" in v:
        raise exc(v["e"])
    return v


class S:
    def __init__(self, k):
        self.k = k

    def __getattr__(self, name):
        if name not in ("name", "loader", "get_source"):
            raise AttributeError(name)
        v = dec(pop("obj", f"S{self.k}.{name}", None))
        return func(v, Source) if name == "get_source" else v

    def __bool__(self):
        return pop("flag", f"bool S{self.k}", True)

    def __eq__(self, other):
        return pop("flag", "eq", True)

    def __ne__(self, other):
        return pop("flag", "ne", True)

    __hash__ = None


class Source(S):
    def __call__(self, name):
        return pop("text", f"S{self.k}({show(name)})", None)


class Data(S):
    def __call__(self, name):
        return dec(pop("obj", f"S{self.k}({show(name)})", None))


class Code:
    def __init__(self, f, q, l, consts):
        self.co_filename, self.co_qualname, self.co_firstlineno = f, q, l
        self.co_consts = tuple(dec(c) for c in consts)


def dec(v):
    if type(v) is not dict:
        return v
    return S(v["o"]) if "o" in v else Code(*v["c"])


def func(v, cls):
    return None if v is None else cls(v.k if isinstance(v, S) else 9)


def show(v):
    return "None" if v is None else v if type(v) is str else f"code {v.co_qualname}" if type(v) is Code else f"S{v.k}"


def lazy(get_source, name):
    def get_lines(name=name, *args, **kwargs):
        return get_source(name, *args, **kwargs)
    return (get_lines,)


def entry(e):
    if len(e) == 2:
        return lazy(func(dec(e[0]), Source), dec(e[1]))
    return (e[0], e[1], list(e[2]), dec(e[3]))


def dump(e):
    if len(e) == 1:
        f = e[0]
        return [show(f.__closure__[f.__code__.co_freevars.index("get_source")].cell_contents), show(f.__defaults__[0])]
    return [e[0], e[1], list(e[2]), show(e[3])]


class File:
    def __enter__(self):
        return self

    def __exit__(self, *a):
        pop("flag", "close", True)

    def readlines(self):
        return list(pop("lines", "readlines", []))


def fake_open(name):
    pop("flag", f"open {show(name)}", True)
    return File()


def fake_stat(name):
    a, b = pop("stat", f"stat {show(name)}", (1, 1))
    return types.SimpleNamespace(st_size=a, st_mtime=b)


def dirname(p):
    if type(p) is not str:
        raise TypeError("S")
    return posixpath.dirname(p)


class Importers:
    def get(self, path):
        return types.SimpleNamespace(get_data=func(dec(pop("obj", f"finder {show(path)}", None)), Data))


def decode(data):
    return pop("text", f"decode {show(data)}", None) or ""


def fake_warn(text, cls):
    assert cls is DeprecationWarning
    pop("flag", f"warn {text}", True)


OS = types.SimpleNamespace(stat=fake_stat, path=types.SimpleNamespace(
    dirname=dirname, isabs=posixpath.isabs, join=lambda d, f: dec(pop("obj", f"join {show(d)} {f}", "dir/" + f))))
SYS = types.SimpleNamespace()
UTIL = types.SimpleNamespace(decode_source=decode)
FAKES = {"os": OS, "sys": SYS, "tokenize": types.SimpleNamespace(open=fake_open), "importlib": types.SimpleNamespace(util=UTIL), "importlib.util": UTIL,
         "warnings": types.SimpleNamespace(warn=fake_warn)}

FILES = ["/a", "/a", "/a/b.py", "x.py", "", "<stdin>", "<frozen os>", "<frozen os", "<a", "a>", "/", "//z/y/w", "d/e", "/act"]
TEXTS = ["", "a", "a\n", "a\nb", "a\r\nb\n", "\n", "a\x0cb", "\n\nq", "x\ry\n"]
LINES = [[], ["a\n"], ["a\n", "b"], [""], ["\n"], ["a\n", "b\n"], ["a", ""]]
OBJS = [None, "m", "", {"o": 1}, {"o": 2}, {"o": 3}]
CODES = [["f", "q", 1], ["f", "r", 2], ["g", "q", 1], ["f", "q", 2], ["f", "r", 1]]


def items(rng, make, n, excs, bad=0.2):
    return [[rng.choice([0] * 9 + [1, 2, 3]), {"e": rng.choice(excs) if rng.random() < 0.85 else rng.randint(0, 9)} if rng.random() < bad else make()]
            for _ in range(rng.randint(0, n))]


def full(rng):
    return [rng.randint(0, 2), rng.choice([None, 1, 1, 2]), rng.choice([l for l in LINES]), rng.choice(["/a", "x.py", {"o": 4}])]


def code(rng, depth=3):
    kids = [code(rng, depth - 1) if rng.random() < 0.6 else rng.choice([None, "s", {"o": 1}]) for _ in range(rng.randint(0, 3))] if depth else []
    return {"c": [*rng.choice(CODES), kids]}


FNS = ["unavailable", "bless", "makelazy", "lazycache", "archive", "update", "update", "update", "getlines", "getlines", "getline", "check", "check", "clear",
       "codelines", "codeline", "register"]


def gen(rng):
    fn = rng.choice(FNS)
    g = []
    for k, vals, p in [("__name__", ["m", "__main__", None, "", {"o": 5}], 0.85), ("__spec__", [None, {"o": 6}, {"o": 6}, "s"], 0.7),
                       ("__loader__", [None, {"o": 7}, {"o": 7}, "l"], 0.7), ("__file__", [None, "/a", "/z/f.py", {"o": 8}], 0.7)]:
        if rng.random() < p:
            g.append([k, rng.choice(vals)])
    rng.shuffle(g)
    if fn != "bless" and rng.random() < 0.3:
        g = rng.choice([None, None, "int", "list"])
    f = rng.choice(FILES)
    names = rng.sample(sorted(set(FILES)), rng.randint(0, 3))
    if f not in names and rng.random() < 0.4:
        names.append(f)
    return {
        "mod": "corelibs", "fn": "linecache." + fn, "f": f, "g": g,
        "cache": [[n, [{"o": rng.randint(1, 3)}, rng.choice(["n", None, {"o": 5}])] if rng.random() < 0.35 else full(rng)] for n in names],
        "inter": [[k, full(rng)] for k in rng.sample(CODES, rng.randint(0, 3))],
        "stat": items(rng, lambda: [rng.randint(0, 2), rng.randint(1, 2)], 5, [0, 0, 0, 0, 2, 5], 0.6),
        "text": items(rng, lambda: rng.choice([None] + TEXTS), 3, [0, 1, 3, 4]), "lines": items(rng, lambda: rng.choice(LINES), 2, [0, 3]),
        "obj": items(rng, lambda: rng.choice(OBJS), 7, [0, 1, 6, 7]), "flag": items(rng, lambda: rng.random() < 0.5, 5, [0, 3, 4], 0.1),
        "dirs": [rng.choice(["d1", "d2", None, {"o": 9}]) for _ in range(rng.randint(0, 3))], "finders": rng.random() < 0.8,
        "v": rng.choice(["/a/b/c", "/x", "x/y", "z", "", {"o": 1}, None]), "c": code(rng), "lineno": rng.randint(-2, 4),
        "name": rng.choice([None, None, f]), "src": rng.choice(TEXTS)}


def call(c):
    fn, f = c["fn"].split(".")[1], c["f"]
    g = {"int": 5, "list": [1]}[c["g"]] if type(c["g"]) is str else c["g"] and {k: dec(v) for k, v in c["g"]}
    if c["g"] == []:
        g = {}
    if fn == "unavailable":
        return bool(m._source_unavailable(f))
    if fn == "bless":
        return show(m._bless_my_loader(g))
    if fn == "makelazy":
        r = m._make_lazycache_entry(f, g)
        return r if r is None else dump(r)
    if fn == "lazycache":
        return m.lazycache(f, g)
    if fn == "archive":
        return m._read_from_archive(dec(c["v"]))
    if fn == "update":
        return m.updatecache(f, g)
    if fn == "getlines":
        return m.getlines(f, g)
    if fn == "getline":
        return m.getline(f, c["lineno"], g)
    if fn == "check":
        return m.checkcache(c["name"])
    if fn == "clear":
        return m.clearcache()
    if fn == "codelines":
        return m._getlines_from_code(dec(c["c"]))
    if fn == "codeline":
        return m._getline_from_code(dec(c["c"]), c["lineno"])
    return m._register_code(dec(c["c"]), c["src"], dec(c["v"]))


def run(c):
    for k in ("stat", "text", "lines", "obj", "flag"):
        STATE[k] = list(c[k])
    STATE["log"] = []
    m.cache.clear()
    m.cache.update((k, entry(e)) for k, e in c["cache"])
    m._interactive_cache.clear()
    m._interactive_cache.update((tuple(k), entry(e)) for k, e in c["inter"])
    SYS.path = [dec(d) for d in c["dirs"]]
    SYS.path_importer_cache = Importers() if c["finders"] else None
    real = {k: sys.modules.get(k) for k in FAKES}
    sys.modules.update(FAKES)
    try:
        a = call(c)
        a = list(a) if type(a) is tuple else a
    except BaseException as e:
        a = {"exc": type(e).__name__, "msg": str(e)}
    finally:
        for k, v in real.items():
            if v is None:
                del sys.modules[k]
            else:
                sys.modules[k] = v
    r = {"ok": [a, STATE["log"], [[k, dump(e)] for k, e in m.cache.items()], [[list(k), dump(e)] for k, e in m._interactive_cache.items()]]}
    m.cache.clear()
    m._interactive_cache.clear()
    return r


if __name__ == "__main__":
    common.main(gen, run)
