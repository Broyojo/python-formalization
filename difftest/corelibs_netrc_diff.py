"""Differential test of Lib/netrc.py against lean/PyLean/CoreLibs/NetrcMod/.

Usage: python3 difftest/corelibs_netrc_diff.py [--cases N] [--seed S]

`init` runs the real `netrc.netrc` with `os`, `open`, `import pwd` and the file replaced: every call is recorded, and any of them may raise. The texts are
files of the grammar, some of them damaged afterwards. A str is a list of code points.
"""

import builtins
import io
import netrc

import common

EXCS = ["UnicodeDecodeError", "UnicodeDecodeError", "KeyError", "ImportError", "ValueError", "OSError", "LookupError"]
WORDS = ["a", "b.example", "machine", "default", "macdef", "login", "user", "account", "password", "#", "#c", "anonymous", "x#y", "p\\w", '"', '""', '"a b"', '"q\\"r"',
         'a"b', "\\", "\u00e9", "\u2028", "'", "\x0b", "\x00", "\U0001f600", '"#"', '"machine"', "\\ x"]
SPACE = [" ", " ", " ", "\t", "\n", "\n", "\r", "  ", " \n\n"]


def cps(s):
    return [ord(c) for c in s]


def value(rng):
    return rng.choice(["a", "b", "joe", "anonymous", "pw", "x y", "", "#h", 'q"r', "back\\s", "\u00e9", "machine", "t\nu"])


def quote(rng, v):
    if v and rng.random() < .7 and not any(c in ' \t\r\n\\"' for c in v):
        return v
    return '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"'


def text(rng):
    r = rng.random()
    if r < .25:
        return "".join(rng.choice(WORDS) + rng.choice(SPACE) for _ in range(rng.randint(0, 14)))
    out = []
    for _ in range(rng.randint(0, 4)):
        k = rng.random()
        if k < .15:
            out.append(rng.choice(["#\n", "# one two\n", "#one\n", "\n# x\n", "\n", "#"]))
        elif k < .35:
            out.append("macdef " + quote(rng, value(rng)) + "\n" + "".join(rng.choice(["put x\n", "\tls -l\n", " \n", "#\n"]) for _ in range(rng.randint(0, 3))) + "\n")
        else:
            out.append(rng.choice(["default", "machine " + quote(rng, rng.choice(["h1", "h2", "default", "", "h 3"]))]) + rng.choice([" ", "\n\t", "\n"]))
            for _ in range(rng.randint(0, 4)):
                if rng.random() < .2:
                    out.append(rng.choice(["# c d\n", "#c d\n", "#\n", "\n#e f\n"]))
                out.append(rng.choice(["login", "user", "account", "password"]) + " " + quote(rng, value(rng)) + rng.choice(["\n", " ", "\n\t"]))
    s = "".join(out)
    if s and rng.random() < .35:
        for _ in range(rng.randint(1, 2)):
            i = rng.randrange(len(s) + 1)
            s = rng.choice([s[:i], s[:i] + s[i + 1:], s[:i] + rng.choice(WORDS + SPACE) + s[i:]])
    return s


class World:
    def __init__(self, case):
        self.c, self.log, self.fails, self.texts, self.seen = case, [], dict(case["fails"]), list(case["texts"]), False

    def op(self, name):
        self.log.append(name)
        k = self.fails.get(len(self.log))
        if k == "UnicodeDecodeError":
            raise UnicodeDecodeError("utf-8", b"x", 0, 1, "x")
        if k:
            raise getattr(builtins, k)("x")

    # os
    @property
    def path(self):
        return self

    def expanduser(self, p):
        assert p == "~"
        self.op("home")
        return "/h"

    def join(self, a, b):
        assert b == ".netrc"
        self.op("join " + a)
        return a + "/" + b

    @property
    def name(self):
        self.seen = False  # hasattr comes next
        self.op("name")
        return "posix" if self.c["posix"] else "nt"

    @property
    def getuid(self):
        if not self.seen:
            self.seen = True
            self.op("hasattr")
            if not self.c["has"]:
                raise AttributeError("getuid")
        return self._getuid

    def _getuid(self):
        self.op("getuid")
        return self.c["me"]

    def fstat(self, fd):
        self.op(f"fstat {fd}")
        me = self

        class R:
            st_uid, st_mode = me.c["owner"], me.c["mode"]
        return R

    # pwd
    def getpwuid(self, uid):
        self.op(f"pw {uid}")
        return (f"n{uid}", "x")

    def import_(self, name, *a, **k):
        if name != "pwd":
            return REAL_IMPORT(name, *a, **k)
        self.op("import")
        return self

    def open(self, file, *, encoding):
        self.op(f"open {file} {encoding}")
        return File(self, "".join(map(chr, self.texts.pop(0) if self.texts else [])))


class File:
    def __init__(self, w, s):
        self.w, self.s = w, io.StringIO(s, newline="\n")

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.w.op("exit")

    def read(self, n):
        assert n == 1
        self.w.op("read")
        return self.s.read(1)

    def readline(self):
        self.w.op("line")
        return self.s.readline()

    def fileno(self):
        self.w.op("fileno")
        return 7


REAL_IMPORT, REAL_OS, OBJ = builtins.__import__, netrc.os, netrc.netrc


def val(v):
    return cps(v) if isinstance(v, str) else v


def init(c):
    w, n = World(c), OBJ.__new__(OBJ)
    netrc.os, netrc.open, builtins.__import__ = w, w.open, w.import_
    try:
        n.__init__(*([] if c["default"] else ["/f"]))
        r = None
    except netrc.NetrcParseError as e:
        r = ["NetrcParseError", val(e.msg), val(e.filename), val(e.lineno), [val(a) for a in e.args], cps(str(e))]
    except Exception as e:
        r = [type(e).__name__, "x" if isinstance(e, UnicodeDecodeError) else str(e)]
    finally:
        netrc.os, builtins.__import__ = REAL_OS, REAL_IMPORT
        del netrc.open
    hosts = [[cps(k), [cps(x) for x in v]] for k, v in getattr(n, "hosts", {}).items()]
    macros = [[val(k), [cps(x) for x in v]] for k, v in getattr(n, "macros", {}).items()]
    return {"ok": [r, hosts, macros, w.log]}


def lexer(c):
    f = io.StringIO("".join(map(chr, c["text"])), newline="\n")
    x = netrc._netrclex(f)
    assert x.instream is f and x.lineno == 1 and x.pushback == []
    out = []
    for o in c["ops"]:
        if o == "char":
            r = cps(x._read_char())
        elif o == "token":
            r = val(x.get_token())
        else:
            r = x.push_token(None if o is None else "".join(map(chr, o)))
        p = f.tell()
        out.append([r, x.lineno, [val(t) for t in x.pushback], cps(f.read())])
        f.seek(p)
    return {"ok": [cps(x.whitespace), out]}


def obj(c):
    n = OBJ.__new__(OBJ)
    s = lambda l: None if l is None else "".join(map(chr, l))
    n.hosts = {s(k): tuple(map(s, v)) or {} for k, v in c["hosts"]}
    n.macros = {s(k): list(map(s, v)) for k, v in c.get("macros", [])}
    return n


def run_python(c):
    fn = c["fn"].split(".")[1]
    if fn == "init":
        return init(c)
    if fn == "lexer":
        return lexer(c)
    if fn == "token":
        f = io.StringIO("".join(map(chr, c["text"])), newline="\n")
        return {"ok": [val(netrc._netrclex(f).get_token()), cps(f.read())]}
    if fn == "auth":
        r = obj(c).authenticators("".join(map(chr, c["host"])))
        return {"ok": r if r is None else [cps(x) for x in r]}
    return common.py_result(lambda: cps(repr(obj(c))))


def gen(rng):
    k = rng.random()
    if k < .55:
        t = text(rng)
        c = {"fn": "init", "default": rng.random() < .6, "texts": [cps(t), cps(text(rng))], "posix": rng.random() < .85, "has": rng.random() < .85,
             "owner": rng.choice([0, 5, 5]), "me": 5, "mode": rng.choice([0o100600, 0o100600, 0o100644, 0o100601, 0o100640, 0o700, 0]), "fails": []}
        if rng.random() < .4:
            n = len(init(c)["ok"][3])
            fails = [[rng.randint(1, n), rng.choice(EXCS)]]
            if rng.random() < .5:
                fails.append([fails[0][0] + rng.randint(1, 12), rng.choice(EXCS)])
            c["fails"] = fails
    elif k < .75:
        ops = [rng.choice(["token", "token", "token", "char", None, cps(rng.choice(WORDS))]) for _ in range(rng.randint(1, 8))]
        c = {"fn": "lexer", "text": cps(text(rng)), "ops": ops}
    elif k < .85:
        c = {"fn": "token", "text": cps(rng.choice(SPACE) * rng.randint(0, 2) + text(rng))}
    else:
        names = rng.sample(["a", "b", "default", "x y", "\u00e9", ""], rng.randint(0, 4))
        c = {"fn": "repr" if k < .95 else "auth", "hosts": [[cps(h), [] if rng.random() < .1 else [cps(value(rng)) for _ in range(3)]] for h in names]}
        if k < .95:
            c["macros"] = [[None if h == "None" else cps(h), [cps(rng.choice(["ls\n", "x y\n", "z"])) for _ in range(rng.randint(0, 3))]] for h in rng.sample(["m", "n", "o", "None"], rng.randint(0, 3))]
        else:
            c["host"] = cps(rng.choice(["a", "b", "default", "zz"]))
    return c | {"mod": "corelibs", "fn": "netrc." + c["fn"]}


if __name__ == "__main__":
    common.main(gen, run_python)
