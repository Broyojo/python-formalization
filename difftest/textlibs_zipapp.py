"""Differential test: Lib/zipapp.py against lean/PyLean/TextLibs/Za.

The functions run in a copy of the module. Files, paths, zipfile, shutil, argparse and codecs are steps that write their arguments to a log and give something chosen when the case is made; the model gets
these outcomes as a tape and must give the same outcome and the same log. The source is not changed. A path is an object of a class of its own, a `str` that starts with `s`, or a file object.

Usage: python3 difftest/textlibs_zipapp.py --cases 20000 --seed 1
"""

import builtins
import os
import zipapp as REAL
from types import SimpleNamespace

import common

S = SimpleNamespace(rng=None, log=[], p=0, out=[], play=None, bad=[])
T = lambda s: [ord(c) for c in s]
U = lambda t: "".join(map(chr, t))
flag = lambda: S.rng.random() < .5


def step(name, args=(), ints=(), make=lambda: None, raises=("ValueError", "TypeError", "OSError")):
    S.log.append([name, [T(a) for a in args], list(ints)])
    if S.play is not None:
        o = S.play.pop(0)
    else:
        o = {"v": make()} if S.rng.random() >= S.p else {"raise": [S.rng.choice(raises), "x"]}
        S.out.append(o)
    if "raise" in o:
        raise getattr(builtins, o["raise"][0])(o["raise"][1])
    return o["v"]


unit = lambda f, *a: step(f, *a) and None


class Str(str):
    """A text that is encoded or tested for being an identifier by a step or a table"""

    def encode(self, enc):
        return U(step("encode", [self], make=lambda: T(self))).encode("latin1") if enc != "utf-8" else str(self)

    def partition(self, c):
        return tuple(map(Str, str.partition(self, c)))

    def split(self, c):
        return list(map(Str, str.split(self, c)))

    def isidentifier(self):
        return self not in S.bad


class Bytes(bytes):
    def strip(self):
        return Bytes(bytes.strip(self))

    def decode(self, enc):
        return U(step("decode", [bytes.decode(self, "latin1")], make=lambda: T(bytes.decode(self, "latin1"))))


class File:
    """A file, or an archive that is one: hasattr is a step"""

    def __init__(self, n):
        self.n = n

    def __getattr__(self, n):
        assert n in ("read", "readline", "write", "chmod", "stat")
        if n in ("chmod", "stat"):
            return {"chmod": lambda m: unit("chmod", [self.n], [m]), "stat": lambda: SimpleNamespace(st_mode=step("mode", [self.n], make=lambda: S.rng.choice([0, 0o644, 0o755])))}[n]
        return {"read": lambda k: Bytes(U(step("read", [self.n], [k], make=lambda: T(S.rng.choice(["#!", "#!", "PK", "", "#"])))), "latin1"),
                "readline": lambda: Bytes(U(step("readline", [self.n], make=lambda: T(S.rng.choice(["", "x", " /bin/py\n", "\t\n", "a b \r\n", "\x0bq\x1c\n", "\xa0z\x85\n"])))), "latin1"),
                "write": lambda b: unit("write", [self.n, b.decode("latin1") if not isinstance(b, Bytes) else bytes.decode(b, "latin1")])}[n]

    def __enter__(self):
        return self

    def __exit__(self, *a):
        unit("close", [self.n])


class Path(File, os.PathLike):
    """What pathlib.Path gives; its name starts with p"""
    __fspath__ = None
    is_file = lambda s: step("isfile", [s.n], make=lambda: S.rng.random() < .35)
    exists = lambda s: step("exists", [s.n], make=lambda: S.rng.random() < .9)
    __truediv__ = lambda s, x: Path(U(step("child", [s.n, x], make=lambda: T("pm"))))
    with_suffix = lambda s, x: Path(U(step("suffix", [s.n, x], make=path)))
    rglob = lambda s, x: [Path(U(p)) for p in reversed(step("tree", [s.n], make=lambda: sorted(path() for _ in range(S.rng.randrange(5)))))] if x == "*" else 1 / 0
    relative_to = lambda s, x: Path(U(step("rel", [s.n, x.n], make=path)))
    as_posix = lambda s: U(step("posix", [s.n], make=path))
    __str__ = lambda s: U(step("text", [s.n], make=path))
    __format__ = lambda s, f: str(s)
    __eq__ = lambda s, o: isinstance(o, File) and s.n == o.n
    __lt__ = lambda s, o: s.n < o.n
    __hash__ = lambda s: hash(s.n)


path = lambda: T("p" + S.rng.choice("abcdefgh"))
name = lambda x: "None" if x is None else x.n if isinstance(x, File) else x


def arch(t):
    """An archive from its name"""
    if t is None:
        return None
    t = U(t)
    return Path(t) if t[0] == "p" else File(t) if t[0] == "f" else Str(t)


class Zip:
    def __init__(self, f, mode, compression):
        assert mode == "w"
        self.n = U(step("zip", [name(f)], [compression], make=lambda: T("z")))

    def __enter__(self):
        return self

    def __exit__(self, *a):
        unit("zclose", [self.n])

    write = lambda s, p, n: unit("zwrite", [s.n, p.n, n])
    writestr = lambda s, n, t: unit("zstr", [s.n, n, t if isinstance(t, str) else t.decode("utf-8")])


class Parser:
    def __init__(self):
        self.d = []

    def add_argument(self, *names, help, action=None, default=Ellipsis):
        assert action in (None, "store_true") and default in (Ellipsis, None, False)
        self.d += ["|".join(names) + "|" + help, "".join("01"[x] for x in (action is not None, default is None, default is False))]

    def parse_args(self, args):
        assert args == ["x"]
        o = lambda p, l: None if S.rng.random() < p else T(S.rng.choice(l))
        s, out, py, m, c, i = step("parse", self.d, make=lambda: [T("s1"), o(.3, ["s2", "s1"]), o(.4, ["py", ""]), o(.4, MAINS), flag(), S.rng.random() < .3], raises=["SystemExit"])
        t = lambda x: None if x is None else Str(U(x))
        return SimpleNamespace(source=t(s), output=t(out), python=t(py), main=t(m), compress=c, info=i)


MAINS = ["a:b", "a.b:c.d", "", "a", "a:", "a:b:c", "a..b:c", "x:y", "a.x:b"]
M = type(REAL)("zipapp_under_test")


def has(o, n):
    return step("hasattr", [name(o), n], make=lambda: name(o)[0] == "f" and S.rng.random() < .8)


def imports(n, *a):
    return SimpleNamespace(ArgumentParser=Parser) if n == "argparse" else builtins.__import__(n, *a)


def opened(a, mode):
    return File(U(step("open", [name(a), mode], make=lambda: T("<" + name(a)))))


def quits(c):
    raise SystemExit(c)


M.__dict__["__builtins__"] = dict(vars(builtins), __import__=imports, open=opened, hasattr=has, print=lambda t: unit("print", [t]))
exec(compile(open(REAL.__file__).read(), REAL.__file__, "exec"), M.__dict__)
M.pathlib = SimpleNamespace(Path=lambda x: Path(U(step("path", [name(x)], make=path))))
M.shebang_encoding = "shebang"
M.shutil = SimpleNamespace(copyfileobj=lambda a, b: unit("copy", [name(a), name(b)]))
M.zipfile = SimpleNamespace(ZipFile=Zip, ZIP_DEFLATED=1, ZIP_STORED=0)
M.MAIN_TEMPLATE = Str(M.MAIN_TEMPLATE)
q = lambda n: lambda a: step(n, [a], make=flag)
M.os = SimpleNamespace(PathLike=os.PathLike, chmod=lambda a, m: unit("chmod", [name(a)], [m]), stat=lambda a: SimpleNamespace(st_mode=step("mode", [name(a)], make=lambda: S.rng.choice([0, 0o644, 0o755]))),
                       path=SimpleNamespace(isfile=q("isfileT"), exists=q("existsT"), samefile=lambda a, b: step("samefile", [a, b], make=lambda: S.rng.random() < .3)))
M.sys = SimpleNamespace(exit=quits)
s_ = lambda x: None if x is None else Str(U(x))


def maybe(a, mode):
    with M._maybe_open(arch(a), U(mode)) as f:
        return step("body", [name(f)], make=lambda: T("r"))


def get(a):
    r = M.get_interpreter(arch(a))
    return None if r is None else T(r)


FNS = {"maybe": maybe, "prefix": lambda f, i: M._write_file_prefix(File(U(f)), s_(i)), "copy": lambda a, b, i: M._copy_archive(arch(a), arch(b), s_(i)),
       "create": lambda a, t, i, m, f, c: M.create_archive(arch(a), arch(t), s_(i), s_(m), (lambda q: step("filter", [q.n], make=lambda: S.rng.random() < .7)) if f else None, c), "get": get, "main": lambda: M.main(["x"])}


def execute(c):
    S.log, S.bad = [], [U(x) for x in c["bad"]]
    try:
        r = {"ok": FNS[c["fn"][3:]](*c["args"])}
    except BaseException as e:
        r = [type(e).__name__, str(e)]
    return {"ok": [r, S.log]}


def run_python(c):
    S.play = [dict(o) for o in c["tape"]]
    r = execute(c)
    assert not S.play
    return r


def gen_case(rng):
    S.rng = rng
    f = rng.choice(["maybe", "prefix", "copy", "copy", "get", "main", "main", "create", "create", "create", "create", "create", "create"])
    a = lambda: T(rng.choice(["s1", "p1", "f1"]))
    i = lambda: rng.choice([None, T(""), T("py"), T("/usr/bin/env x")])
    args = {"maybe": lambda: [a(), T("rb")], "prefix": lambda: [T("f"), i()], "copy": lambda: [a(), a(), i()], "get": lambda: [a()], "main": list,
            "create": lambda: [T(rng.choice(["s1", "s1", "p1", "f1"])), rng.choice([None, a(), a()]), i(), rng.choice([None, T(rng.choice(MAINS))]), rng.random() < .4, rng.random() < .5]}
    c = dict(mod="textlibs", fn="za." + f, args=args[f](), bad=[T(""), T("x")])
    S.p, S.play, S.out = rng.choice([0, 0, 0, .05, .2]), None, []
    if f == "create" and c["args"][1] is None and c["args"][0] == T("f1"):
        c["args"][1] = T("s2")
    execute(c)
    c["tape"] = S.out
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
