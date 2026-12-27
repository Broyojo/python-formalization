"""Differential test: Lib/zipfile/_path/__init__.py against lean/PyLean/TextLibs/Zp.

The real functions run on a private copy of the module, with `ZipFile.__init__`, `open` and `writestr`, `pathlib`, `re`, the `Translator`, `io`, `sys`, `hash` and `posixpath.relpath` replaced by steps: a step writes its arguments to a log and gives something chosen when the case is made, or raises. The model gets these outcomes as a tape and must give the same outcome, the same attributes of the archive after each call, and the same log.

Usage: python3 difftest/textlibs_zippath.py --cases 20000 --seed 1
"""

import posixpath
import random
import types
import zipfile
import zipfile._path as real
from types import SimpleNamespace as NS

import common
import textlibs_zipfile as G
from textlibs_zipfile import S, T, U, step

rnd = lambda p: S.rng.random() < p
ERR = ("ValueError", "OSError", "RuntimeError", "TypeError")


class Tok:
    """An object from outside"""

    def __init__(self, t):
        self.t = t

    joinpath = lambda s, a: tok(step("pjoin", [s.t, a], make=newtok, raises=ERR))
    match = lambda s, p: step("pmatch", [s.t, p], make=lambda: rnd(.5), raises=ERR)


for n_ in ("name", "suffix", "suffixes", "stem", "parent"):
    setattr(Tok, n_, property(lambda s, n=n_: tok(step("pattr", [s.t, n], make=newtok, raises=ERR))))
newtok = lambda: T("o" + S.rng.choice("abcdef"))


def tok(j):
    """The value of a text of the model"""
    t = U(j)
    return None if t == "N" else t[1:] if t[0] == "s" else Tok(t)


def of(v):
    return "N" if v is None else "s" + v if isinstance(v, str) else v.t


flat = lambda k: [x for a, b in k.items() for x in (a, of(b))]


class ZI(zipfile.ZipInfo):
    __slots__ = ("num",)


def info(j):
    i = ZI("x")
    i.num, i.filename, i.external_attr = j[0], U(j[1]), j[2]
    return i


def ofinfo(i):
    if type(i) is zipfile.ZipInfo:
        assert vars_(i) == vars_(zipfile.ZipInfo(i.filename))
        return [None, T(i.filename), i.external_attr]
    return [i.num, T(i.filename), i.external_attr]


vars_ = lambda i: [getattr(i, s, None) for s in zipfile.ZipInfo.__slots__]


class ZipFile(zipfile.ZipFile):
    def __init__(self, *a, **k):
        v = step("zinit", [of(x) for x in a] + flat(k), make=lambda: rzip(S.rng)[1:], raises=ERR)
        fill(self, v)

    def open(self, name, mode, pwd=None):
        return Stream(step("zopen", [name, mode, of(pwd)], make=lambda: S.rng.randrange(1, 9), raises=ERR))

    def writestr(self, name, data):
        assert data == b""
        i = info(step("writestr", [name], make=lambda: [S.rng.randrange(50, 99), T(name), 0], raises=ERR))
        self.filelist.append(i)
        self.NameToInfo.pop(name, None)
        self.NameToInfo[name] = i

    def __del__(self):
        pass


def fill(z, v):
    z.filename, z.mode = None if v[0] is None else U(v[0]), U(v[1])
    z.filelist = [info(i) for i in v[2]]
    z.NameToInfo = {U(n): info(i) for n, i in v[3]}


class Stream:
    def __init__(self, n):
        self.n = n

    __enter__ = lambda s: Stream(step("enter", [chr(s.n)], make=lambda: S.rng.randrange(1, 9), raises=ERR))
    __exit__ = lambda s, *a: step("exit", [chr(s.n)], raises=ERR)
    read = lambda s: tok(step("read", [chr(s.n)], make=newtok, raises=ERR))


def wrap(s, e, *a, **k):
    return Stream(step("wrap", [chr(s.n), of(e), *map(of, a), *flat(k)], make=lambda: S.rng.randrange(1, 9), raises=ERR))


Z = types.ModuleType("path_copy")
Z.__dict__.update({"__file__": real.__file__, "__package__": "zipfile._path"})
src = open(real.__file__, encoding="utf-8").read()
assert src.count("\nimport zipfile\n") == 1
Z.zipfile = NS(ZipFile=ZipFile, ZipInfo=zipfile.ZipInfo)
exec(compile(src.replace("\nimport zipfile\n", "\n\n"), real.__file__, "exec"), Z.__dict__)
Z.io = NS(TextIOWrapper=wrap, text_encoding=lambda e, n: tok(step("textenc", [of(e)], [n], make=lambda: T(S.rng.choice(["sutf-8", "slocale", of(e)])), raises=ERR)))
Z.pathlib = NS(PurePosixPath=lambda a: tok(step("pure", [a], make=newtok, raises=ERR)), Path=lambda f: tok(step("plib", [] if f is None else [f], make=newtok, raises=ERR)))


def compiled(p):
    n = step("compile", [p], make=lambda: S.rng.randrange(1, 9), raises=ERR)
    return NS(fullmatch=lambda s: step("full", [chr(n), s], make=lambda: rnd(.5), raises=ERR))


Z.re = NS(escape=lambda a: U(step("escape", [a], make=lambda: T(a) + [33], raises=ERR)), compile=compiled)
Z.Translator = lambda seps: NS(translate=lambda p: U(step("trans", [seps, p], make=lambda: T(p) + [36], raises=ERR)))
Z.posixpath = NS(sep="/", split=posixpath.split, join=posixpath.join, dirname=posixpath.dirname, relpath=lambda a, b: U(step("relpath", [a, b], make=lambda: T("r"), raises=ERR)))
Z.hash = lambda t: step("hash", [chr(t[0].num), t[1]], make=lambda: S.rng.randrange(-9, 9), raises=ERR)


class Sub(Z.Path):
    pass


PATHS = [Z.Path, Sub]
CLS = {"zip": ZipFile, "complete": Z.CompleteDirs, "fast": Z.FastLookup}


def mkzip(j):
    z = CLS[j[0]].__new__(CLS[j[0]])
    fill(z, j[1:])
    return z


def st(a):
    return [[T(of(x)) for x in a[0]], [[T(k), T(of(v))] for k, v in a[1].items()]]


def ofzip(z):
    d = vars(z)
    s = d.get("_saved___init__")
    assert set(d) <= {"filename", "mode", "filelist", "NameToInfo", "_saved___init__", "_namelist", "_name_set_prop"}
    return [type(z).__name__, None if z.filename is None else T(z.filename), T(z.mode), [ofinfo(i) for i in z.filelist], [[T(n), ofinfo(i)] for n, i in z.NameToInfo.items()],
            None if s is None else st(s), None if "_namelist" not in d else [T(n) for n in d["_namelist"]], None if "_name_set_prop" not in d else ofset(d["_name_set_prop"])]


def ofset(s):
    assert type(s) is set
    return sorted(map(T, s))


def outcome(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return [type(e).__name__, e.args[0] if type(e) is KeyError else str(e)]


def call(c):
    S.log = []
    z = mkzip(c["zip"])
    ts = lambda l: [U(x) for x in l]
    vs = lambda l: [tok(x) for x in l]
    kw = lambda l: {U(k): tok(v) for k, v in l}

    def path(k, a, root=None):
        p = PATHS[k].__new__(PATHS[k])
        p.root, p.at = root or z, U(a)
        return p

    def ofpath(p, root=None):
        assert p.root is (root or z) and set(vars(p)) == {"root", "at"}
        return [PATHS.index(type(p)), T(p.at)]
    texts = lambda l: [T(x) for x in l]
    paths = lambda l: [ofpath(p) for p in l]

    def made(r):
        return [r is z, ofzip(r)]

    def init(s, a):
        p = Z.Path(z if s == "self" else tok(s), U(a))
        return [made(p.root), T(p.at)]

    def eq(c1, r1, a1, c2, r2, a2):
        roots = {}
        root = lambda n: roots.setdefault(n, mkzip(c["zip"]))
        v = path(c1, a1, root(r1)).__eq__(path(c2, a2, root(r2)))
        return None if v is NotImplemented else v

    def hashed(n, a):
        z.num = n
        try:
            return path(0, a).__hash__()
        finally:
            del z.num

    def relative(k, a, oz, k2, a2, extra):
        o = None if oz is None else mkzip(oz)
        r = path(k, a).relative_to(path(k2, a2, o), *ts(extra))
        return [T(r), None if o is None else ofzip(o)]

    def inject():
        assert Z.CompleteDirs.inject(z) is z

    def parent(k, a):
        r = path(k, a).parent
        return T(r.t) if isinstance(r, Tok) else ofpath(r)

    def num(f):
        assert isinstance(f, Stream)
        return f.n
    o = lambda v: T(of(v))
    prop = lambda n: lambda k, a: o(getattr(path(k, a), n))
    calls = {
        "ancestry": lambda a: texts(Z._ancestry(U(a))), "parents": lambda a: texts(Z._parents(U(a))), "difference": lambda a, b: texts(Z._difference(ts(a), ts(b))), "implied": lambda a: texts(Z.CompleteDirs._implied_dirs(ts(a))),
        "extract": lambda a, k: (lambda r: [o(r[0]), *st(r[1:])])(Z._extract_text_encoding(*vs(a), **kw(k))),
        "stateinit": lambda a, k: Z.InitializedState.__init__(z, *vs(a), **kw(k)), "getstate": lambda: st(z.__getstate__()), "setstate": lambda a, k: Z.InitializedState.__setstate__(z, (tuple(vs(a)), kw(k))),
        "names": lambda: texts(z.namelist()), "cnames": lambda: texts(Z.CompleteDirs.namelist(z)), "fnames": lambda: texts(z.namelist()), "fnamesprop": lambda: texts(z._namelist),
        "set": lambda: ofset(z._name_set()), "cset": lambda: ofset(Z.CompleteDirs._name_set(z)), "fset": lambda: ofset(z._name_set()), "fsetprop": lambda: ofset(z._name_set_prop),
        "resolve": lambda n: T(z.resolve_dir(U(n))), "getinfo": lambda n: ofinfo(z.getinfo(U(n))), "make": lambda k, s: made(CLS[k].make(z if s == "self" else tok(s))), "inject": inject, "init": init,
        "next": lambda k, a: ofpath(path(k, [])._next(U(a))), "str": lambda k, a: T(str(path(k, a))), "repr": lambda k, a: T(repr(path(k, a))), "eq": eq, "hash": hashed,
        "isdir": lambda k, a: path(k, a).is_dir(), "exists": lambda k, a: path(k, a).exists(), "isfile": lambda k, a: path(k, a).is_file(),
        "open": lambda k, a, m, l, p, d: num(path(k, a).open(U(m), *vs(l), pwd=tok(p), **kw(d))), "base": lambda k, a: o(path(k, a)._base()), **{n: prop(n) for n in ("filename", "name", "suffix", "suffixes", "stem")},
        "readtext": lambda k, a, l, d: o(path(k, a).read_text(*vs(l), **kw(d))), "readbytes": lambda k, a: o(path(k, a).read_bytes()), "ischild": lambda k, a, b: path(k, a)._is_child(path(0, b)),
        "iterdir": lambda k, a: paths(path(k, a).iterdir()), "match": lambda k, a, p: path(k, a).match(U(p)), "symlink": lambda k, a: path(k, a).is_symlink(), "glob": lambda k, a, p: paths(path(k, a).glob(U(p))), "rglob": lambda k, a, p: paths(path(k, a).rglob(U(p))),
        "relative": relative, "joinpath": lambda k, a, l: ofpath(path(k, a).joinpath(*ts(l)) if len(l) != 1 else path(k, a) / U(l[0])), "parent": parent}
    Z.sys = NS(implementation=NS(name=U(c["impl"])), pypy_version_info=(*c["pypy"], "final", 0))
    out = []
    for m, *x in c["args"]:
        v = outcome(lambda: calls[m](*x))
        out.append([v, ofzip(z)])
    return [out, list(S.log)]


def rname(r):
    return "".join(r.choice(["a", "a", "b", "c.t", "/", "/", "/", "é", "'"]) for _ in range(r.randrange(6))) if r.random() < .5 else "/".join(r.choice(["a", "b", "c"]) for _ in range(r.randrange(1, 4))) + r.choice(["", "", "/"])


def rzip(r, cls=None):
    names = [rname(r) for _ in range(r.choice([0, 1, 2, 3, 4]))]
    inf = [[i, T(n), r.choice([0, 0o120777 << 16, 0o100644 << 16, 0o40755 << 16 | 16, 0o160000 << 16, r.randrange(2**32)])] for i, n in enumerate(names)]
    tab = {n: i for n, i in zip(names, inf)}
    if r.random() < .1:
        tab.pop(r.choice(names), None) if names else tab.update({"q/": [40, T("w"), 0]})
    return [cls, r.choice([None, T("z.zip"), T("d/é'.zip"), T("d/"), []]), T(r.choice(["r", "r", "w", "a", "x"])), inf, [[T(n), i] for n, i in tab.items()]]


def gen_case(r):
    yn = lambda p=.5: r.random() < p
    cls = r.choice(["zip", "complete", "fast", "fast"])
    z = rzip(r, cls)
    pool = [U(i[1]) for i in z[3]]

    def name():
        if pool and yn(.75):
            n = r.choice(pool)
            k = r.random()
            return T(n if k < .4 else n.rstrip("/") + r.choice(["", "/"]) if k < .6 else posixpath.dirname(n.rstrip("/")) + r.choice(["", "/", "/"]))
        return T(rname(r)) if yn(.8) else []
    c_ = lambda: r.choice([0, 0, 1])
    obj = lambda: T(r.choice(["N", "sutf-8", "sx", "oq", "s"]))
    objs = lambda: [obj() for _ in range(r.choice([0, 0, 1, 1, 2, 3]))]
    kws = lambda *more: [[T(k), obj()] for k in r.sample(["encoding", "errors", "newline", *more], r.choice([0, 0, 1, 1, 2]))]
    names = lambda: [name() for _ in range(r.randrange(5))]
    mode = lambda: T(r.choice(["r", "r", "r", "rb", "rb", "w", "wb", "", "x", "br", "rt"]))
    src_ = lambda: r.choice(["self", "self", T("sf.zip"), T("oz")])
    pat = lambda: T(r.choice(["", "*", "**/*.t", "a", "é"]))
    part = lambda: T(r.choice(["a", "b", "c", "", "/", "/a", "b/", "c.t", "a/b"]))
    ops = [["ancestry", name], ["parents", name], ["difference", names, names], ["implied", names], ["extract", objs, kws], ["names"], ["make", lambda: r.choice(["complete", "fast"]), src_], ["init", src_, name],
           ["str", c_, name], ["repr", c_, name], ["eq", c_, lambda: r.randrange(2), lambda: T(r.choice("ab")), c_, lambda: r.randrange(2), lambda: T(r.choice("ab"))], ["hash", lambda: r.randrange(5), name], ["isdir", c_, name], ["ischild", c_, name, name], ["next", c_, name],
           ["set"], *[[n, c_, name] for n in ("base", "filename", "name", "suffix", "suffixes", "stem")], ["match", c_, name, pat], ["exists", c_, name], ["parent", c_, name]]
    rich = [["stateinit", objs, lambda: kws("mode")], ["getstate"], ["getstate"], ["setstate", objs, kws], ["cnames"], ["cset"], ["resolve", name], ["getinfo", name], ["getinfo", name], ["inject"], ["exists", c_, name], ["isfile", c_, name], ["open", c_, name, mode, objs, obj, lambda: kws()], ["open", c_, name, mode, lambda: [], obj, lambda: []], ["readtext", c_, name, objs, lambda: kws("mode", "pwd")],
            ["readbytes", c_, name], ["iterdir", c_, name], ["iterdir", c_, name], ["symlink", c_, name], ["glob", c_, name, pat], ["rglob", c_, name, pat], ["relative", c_, name, lambda: rzip(r, r.choice(["complete", "fast"])) if yn() else None, c_, name, lambda: [part() for _ in range(r.randrange(3))]],
            ["joinpath", c_, name, lambda: [part() for _ in range(r.randrange(4))]], ["joinpath", c_, lambda: [], lambda: [name()]], ["joinpath", c_, name, lambda: [part()]], ["parent", c_, name]]
    fast = [["fnames"], ["fnamesprop"], ["fset"], ["fsetprop"]]
    if cls == "zip":
        a = G.ops(r, ops, 2)
        if yn(.8):
            a += [["init", "self", name()]] + G.ops(r, ops + rich * 2, 6)
        else:
            a += [["iterdir", c_(), name()]]
    else:
        a = G.ops(r, ops + rich * 2 + (fast if cls == "fast" else []), 8)
    c = {"mod": "textlibs", "fn": "zp.seq", "zip": z, "args": a, "impl": T(r.choice(["cpython", "pypy"])), "pypy": r.choice([[7, 3, 18], [7, 3, 19], [7, 3, 20], [7, 2, 30], [7, 4, 0], [8, 0, 0], [6, 9, 9]])}
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, .03, .1]), None, []
    common.py_result(lambda: call(c))
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
