"""Differential test of Lib/gettext.py against lean/PyLean/CoreLibs/GettextMod/.

Usage: python3 difftest/corelibs_gettext_diff.py [--cases N] [--seed S]

Plural expressions: random texts, and random C expressions with their values. `.mo` files: well-formed ones in both byte orders, and the same with
bytes changed or cut off. The methods and module functions run on scripted objects: every operation on one writes a line to a log and takes its
outcome, a value or an exception, from a tape. The locale module, os, open, copy, warnings, builtins and the cache are replaced in the same way.
"""

import copy
import gettext
import io
import locale
import struct
import sys
import warnings

import common

STATE = {"tape": [], "log": []}
METHODS = {"gettext", "ngettext", "pgettext", "npgettext", "add_fallback", "_parse", "plural", "install", "get"}


def exc(k):
    return [TypeError("S"), KeyError("S"), OSError("S"), ValueError("S"), KeyboardInterrupt("S")][min(k, 4)]


def dec(v):
    return S(v["o"]) if type(v) is dict else v


def op(line):
    STATE["log"].append(line)
    if not STATE["tape"]:
        return None
    v = STATE["tape"].pop(0)
    if type(v) is dict and "e" in v:
        raise exc(v["e"])
    return dec(v)


def show(v):
    if isinstance(v, S):
        return v.name
    if v is None:
        return "None"
    if type(v) is dict:
        return "'{}'"
    return "'" + v + "'" if type(v) is str else str(int(v))


def shows(l):
    return ", ".join(map(show, l))


def as_obj(v):
    return v if isinstance(v, S) else S(50)


def as_str(d, v):
    return v if type(v) is str else d


def key(k):
    return "(" + shows(k) + ")" if type(k) is tuple else show(k)


def binop(text):
    return lambda self, other: op(f"{self.name} {text} {show(other)}")


def rbinop(text):
    return lambda self, other: op(f"{show(other)} {text} {self.name}")


class S:
    def __init__(self, k, name=None):
        self.__dict__.update(k=k, name=name or f"S{k}")

    def __getattr__(self, n):
        if n in METHODS and not STATE.get("attrs"):
            if n == "get":
                return self.get
            return lambda *a: op(f"{self.name}.{n}({shows(a)})")
        if n.startswith("__"):
            raise AttributeError(n)
        v = op(f"{self.name}.{n}")
        if n in ("_catalog", "CONTEXT"):
            return as_obj(v)
        if n == "_fallback":
            return v if v is None or type(v) is int and v == 0 else as_obj(v)
        return v

    def __setattr__(self, n, v):
        op(f"{self.name}.{n} = {show(v)}")

    def get(self, k, missing):
        v = op(f"{self.name}.get({key(k)})")
        return missing if v is None else v

    def __getitem__(self, k):
        return op(f"{self.name}[{key(k)}]")

    def __call__(self, *a):
        return op(f"{self.name}({shows(a)})")

    def __str__(self):
        return self.name

    def __bool__(self):
        if STATE.get("pure"):
            return self.k % 2 == 1
        v = op("bool " + self.name)
        return v % 2 == 1 if type(v) is int else True

    def __mod__(self, other):
        return op(f"{self.name} % ({shows(other)})" if type(other) is tuple else f"{self.name} % {show(other)}")

    def __round__(self):
        op("round " + self.name)

    def __index__(self):
        return op("index " + self.name)

    def __int__(self):
        return op("int " + self.name)

    @property
    def __class__(self):
        if sys._getframe(1).f_code.co_name in ("_as_int", "_as_int2"):
            op("class " + self.name)
        return S

    __hash__ = object.__hash__
    __eq__, __ne__, __lt__, __gt__, __le__, __ge__ = map(binop, ("==", "!=", "<", ">", "<=", ">="))
    __add__, __sub__, __mul__, __floordiv__ = map(binop, "+-*/")
    __radd__, __rsub__, __rmul__, __rfloordiv__, __rmod__ = map(rbinop, "+-*/%")


class Env:
    @staticmethod
    def get(n):
        v = op("environ " + n)
        return v if type(v) is str else None


class Path:
    @staticmethod
    def join(a, lang, lc, mo):
        assert lc == "LC_MESSAGES" and mo.endswith(".mo")
        return as_str("/" + lang, op(f"join {show(a)} {lang} {mo[:-3]}"))

    @staticmethod
    def exists(p):
        v = op("exists " + p)
        return not (v is None or type(v) is int and v == 0)

    @staticmethod
    def abspath(p):
        return as_str("/abs" + p, op("abspath " + p))


class Os:
    environ, path = Env, Path


class File:
    def __init__(self, v):
        self.v = v

    def __enter__(self):
        return self.v

    def __exit__(self, *a):
        op("close " + show(self.v))


class Cache:
    def __init__(self, items):
        self.items = [((show(c), p), c, t) for c, p, t in items]

    def get(self, k):
        return next((t for i, c, t in self.items if i == (show(k[0]), k[1])), None)

    def setdefault(self, k, t):
        i = (show(k[0]), k[1])
        for j, c, u in self.items:
            if i == j:
                return u
        self.items.insert(0, (i, k[0], t))
        return t


class Dirs:
    def get(self, d, e):
        return op(f"dirs.get({shows((d, e))})")

    def __setitem__(self, d, v):
        op(f"dirs[{show(d)}] = {show(v)}")


class Builtins:
    class D:
        def __setitem__(self, n, v):
            op(f"builtins {n} = {show(v)}")
    __dict__ = property(lambda self: Builtins.D())


class Names:
    """`set(names)`; its order is fixed."""
    def __init__(self, l):
        self.l = l

    def __rand__(self, allowed):
        return [x for x in sorted(allowed) if x in self.l]


def fake_set(names):
    v = op(f"set({show(names)})")
    return Names([n for i, n in enumerate(["gettext", "ngettext", "npgettext", "pgettext", "other"]) if type(v) is int and v >> i & 1])


def show_out(v):
    if isinstance(v, S):
        return "GNU" if v.name == "'GNU'" else {"o": v.k}
    return int(v) if type(v) is bool else v


def outcome(f, sh=show_out):
    try:
        return sh(f())
    except BaseException as e:
        if type(e) in (AssertionError, RecursionError, SystemExit) or isinstance(e, NameError):
            raise
        m = str(e)
        if isinstance(e, OSError) and e.errno is not None:
            m = f"~[Errno {e.errno}] {e.strerror}"
        elif isinstance(e, UnicodeDecodeError) or "__int__" in m:
            m = "~"
        return {"exc": type(e).__name__, "msg": m}


def spy_exec(src, ns):
    exec(src, ns)
    ns["func"].text = src.split("return int(")[1].rstrip()[:-1]


gettext.exec = spy_exec

OPS = [["||"], ["&&"], ["==", "!="], ["<", ">", "<=", ">="], ["+", "-"], ["*", "/", "%"]]


def expr(rng, l, d):
    """A C expression of the level `l`: the tree and the tokens."""
    if l == 7 or d <= 0:
        k = rng.random()
        if d > 0 and k < .25:
            e, t = expr(rng, 0, d - 1)
            return ["p", e], ["(", *t, ")"]
        if d > 0 and k < .45:
            e, t = expr(rng, 7, d - 1)
            return ["!", e], ["!", *t]
        if k < .75:
            return "n", ["n"]
        n = rng.choice([0, 1, 2, 3, 5, 10, 11, 20, 100])
        return n, [rng.choice(["", "", "0"]) + str(n)]
    if rng.random() < .5:
        return expr(rng, l + 1, d)
    if l == 0:
        (c, t), (a, u), (b, v) = expr(rng, 1, d - 1), expr(rng, 0, d - 1), expr(rng, 0, d - 1)
        return ["?", c, a, b], [*t, "?", *u, ":", *v]
    (a, t), (b, u) = expr(rng, l, d - 1), expr(rng, l + 1, d - 1)
    o = rng.choice(OPS[l - 1])
    return [o, a, b], [*t, o, *u]


def c_text(rng, toks):
    out = ""
    for t in toks:
        out += (rng.choice([" ", "\t", "  "]) if out and (rng.random() < .3 or out[-1].isalnum() and t[0].isalnum()) else "") + t
    return out


def random_text(rng):
    k = rng.random()
    if k < .5:
        toks = expr(rng, 0, rng.randrange(5))[1]
        for _ in range(rng.choice([0, 1, 1, 2])):
            i = rng.randrange(len(toks) + 1)
            toks[i:i + rng.randrange(2)] = rng.choice([[], ["("], [")"], ["!"], [":"], ["?"], ["n"], ["$"], ["="], ["1a"], ["nn"], ["\n"], ["\xe9"], ["&"], ["<"]])
        return c_text(rng, toks)
    if k < .97:
        return "".join(rng.choice(list("nn(())!?:+-*/%<>=&|01 7\ta_\n$") + ["&&", "||", "\xe9", "\u0665"]) for _ in range(rng.randrange(12)))
    m = rng.choice([15, 20, 21, 25])
    return rng.choice(["(" * m + "n" + ")" * m, "n" + " " * rng.choice([998, 999, 1000, 1001]), "!" * m + "n", "n+(" * m + "n" + ")" * m])


VALS = [None, None, 0, 1, 1, 2, 5, 16, "a", "b", "", {"o": 5}, {"o": 6}, {"o": 7}]


def value(rng):
    return rng.choice(VALS)


def tape(rng, n=10, vals=VALS):
    p = rng.choice([0, .1, .3])
    return [{"e": rng.randrange(5)} if rng.random() < p else rng.choice(vals) for _ in range(rng.randrange(n + 1))]


def u32(big, n):
    return list(struct.pack(">I" if big else "<I", n % 2**32))


CHARSETS = ["latin-1", "ascii", "utf-8", "nope", ""]


def metadata(rng):
    lines = []
    for _ in range(rng.randrange(5)):
        lines.append(rng.choice([
            lambda: "Content-Type: text/plain; charset=" + rng.choice(CHARSETS) + rng.choice(["", "", " ", "charset=x"]),
            lambda: "content-type : " + rng.choice(["x", "charset=latin-1", "CHARSET=ascii"]),
            lambda: rng.choice(["Plural-Forms: ", " PLURAL-FORMS:"]) + rng.choice(["", "nplurals=2; ", "a;", ";"]) + rng.choice(["", "plural=", "plural=", "Plural="]) +
                random_text(rng).replace("\xe9", "$").replace("\u0665", "$") + rng.choice(["", ";", ";x"]),
            lambda: rng.choice(["#-#-#-#-# a: b #-#-#-#-#", "#-#-#-#-#", "#-#-#-#-# a: b", "", "  ", "\t", "more", " and more ", "A: b", "A: c:d", ": v", ":", "k:", "a \x1f: b"]),
        ])())
    return [b for b in "\n".join(lines).encode()] + ([10, 255] if rng.random() < .03 else [])


def entries(rng):
    out = []
    for _ in range(rng.randrange(4)):
        def text(n=4):
            return [rng.choice([65, 66, 97, 32, 4, 255 if rng.random() < .2 else 67]) for _ in range(rng.randrange(n))]
        k = rng.random()
        if k < .35:
            out.append([[], metadata(rng)])
        elif k < .6:
            out.append([[*text(), 0, *text()] + ([0, 65] if rng.random() < .1 else []), [b for i in range(rng.randrange(1, 4)) for b in ([0] if i else []) + text()]])
        else:
            out.append([text(), text()])
    return out


def build(big, ents, version=0):
    n = len(ents)
    o = 28 + 16 * n
    tables, texts = [], []
    for i in (0, 1):
        for e in ents:
            tables += u32(big, len(e[i])) + u32(big, o + len(texts))
            texts += e[i] + [0]
    return u32(big, 0x950412DE) + u32(big, version) + u32(big, n) + u32(big, 28) + u32(big, 28 + 8 * n) + u32(big, 0) + u32(big, o) + tables + texts


ARGS = {"asint2": 1, "asint": 1, "nullinit": 3, "nulladd": 2, "nullgettext": 2, "nullngettext": 4, "nullpgettext": 3, "nullnpgettext": 5, "nullinstall": 2,
        "gnugettext": 2, "gnungettext": 4, "gnupgettext": 3, "gnunpgettext": 5, "install": 3, "textdomain": 1, "bindtextdomain": 2, "dgettext": 2,
        "dngettext": 4, "dpgettext": 3, "dnpgettext": 5, "gettext": 1, "ngettext": 3, "pgettext": 2, "npgettext": 4}
N, G = gettext.NullTranslations, gettext.GNUTranslations
FNS = {"asint2": gettext._as_int2, "asint": gettext._as_int, "nullinit": lambda s, d, fp: N.__init__(s, fp), "nulladd": N.add_fallback, "nullgettext": N.gettext,
       "nullngettext": N.ngettext, "nullpgettext": N.pgettext, "nullnpgettext": N.npgettext, "nullinstall": N.install, "gnugettext": G.gettext, "gnungettext": G.ngettext,
       "gnupgettext": G.pgettext, "gnunpgettext": G.npgettext, "install": lambda d, l, n: gettext.install(d, l, names=n), "textdomain": gettext.textdomain,
       "bindtextdomain": gettext.bindtextdomain, "dgettext": gettext.dgettext, "dngettext": gettext.dngettext, "dpgettext": gettext.dpgettext,
       "dnpgettext": gettext.dnpgettext, "gettext": gettext.gettext, "ngettext": gettext.ngettext, "pgettext": gettext.pgettext, "npgettext": gettext.npgettext}


def gen(rng):
    k = rng.random()
    if k < .08:
        fn, c = "tokenize", {"s": random_text(rng)}
    elif k < .09:
        fn, c = "error", {"s": rng.choice(["", "a", ")", "\xe9 "])}
    elif k < .22:
        fn, c = "parse", {"s": random_text(rng), "p": rng.choice([-1, -1, 0, 2, 3, 4, 5, 6, 7])}
    elif k < .3:
        fn, c = "c2py", {"s": random_text(rng)}
    elif k < .38:
        e, t = expr(rng, 0, rng.randrange(6))
        s = c_text(rng, t)
        if len(s) > 1000:
            return None
        fn, c = "value", {"ex": e, "s": s, "n": rng.choice([-7, -1, 0, 1, 2, 3, 5, 11, 12, 21, 100, 111, 2**70])}
    elif k < .46:
        e, t = expr(rng, 0, rng.randrange(4))
        vals = [0, 1, 2, 3, {"o": 5}, {"o": 6}, {"o": 7}]
        p = rng.choice([0, 0, .1])
        fn, c = "func", {"ex": e, "s": c_text(rng, t), "n": rng.choice([0, 1, 3, None, "a", {"o": 1}, {"o": 1}, {"o": 2}]),
                         "tape": [{"e": rng.randrange(5)} if rng.random() < p else rng.choice(vals) for _ in range(120)]}
    elif k < .5:
        fn, c = "expand", {"s": "".join(rng.choice(["de", "DE", "_", "_", ".", ".", "@", "@", "x"]) for _ in range(rng.randrange(8)))}
    elif k < .51:
        fn, c = "versions", {"v": rng.choice([0, 1, 65535, 65536, 65537, 2**32 - 1, rng.randrange(2**32)])}
    elif k < .65:
        b = build(rng.random() < .5, entries(rng), rng.choice([0, 0, 0, 1, 65536, 65537, 131072]))
        if rng.random() < .3:
            for _ in range(rng.randrange(1, 4)):
                if rng.random() < .7:
                    b[rng.randrange(min(len(b), 60))] = rng.choice([0, 1, 2, 8, 28, 36, 44, 255])
                else:
                    b = b[:rng.choice([3, 4, 19, 20, len(b) - 1, rng.randrange(len(b))])] or [0]
        fn, c = "mo", {"b": b, "cs": rng.random() < .1, "ns": [0, 1, 2, rng.choice([-1, 3, None, "a", 2**70]), {"o": 5}], "tape": tape(rng, 3)}
        if rng.random() < .02:
            c["read"] = "no"
    elif k < .67:
        fn, c = "file", {"le": rng.random() < .5, "ents": entries(rng)}
    elif k < .74:
        p = rng.choice([0, .1])
        vals = [None, None, 0, 1, "", "C", "de:C", "de_DE.x@y", "en", "de", {"o": 5}]
        fn, c = "find", {"domain": {"o": 9}, "dir": rng.choice([None, "D", {"o": 8}]), "all": rng.choice([None, 0, 1, {"o": 4}]),
                         "langs": rng.choice([None, "".join(rng.choice("deCx") for _ in range(rng.randrange(4))), [rng.choice([None, "de", {"o": 3}]) for _ in range(rng.randrange(4))]]),
                         "tape": [{"e": rng.randrange(5)} if rng.random() < p else rng.choice(vals) for _ in range(rng.randrange(20))]}
    elif k < .8:
        fs = [rng.choice(["a", "b", "c"]) for _ in range(rng.randrange(4))]
        fn, c = "translation", {"files": fs, "domain": value(rng), "dir": value(rng), "langs": value(rng), "cls": rng.choice([None, None, {"o": 3}]), "fallback": rng.choice([None, 0, 1, {"o": 4}]), "tape": tape(rng, 14),
                                "cache": [[rng.choice(["GNU", {"o": 3}]), "/abs" + f, rng.choice([None, 1, {"o": 8}])] for f in "ab" if rng.random() < .3]}
    else:
        fn = rng.choice(list(ARGS))
        a = [rng.choice([None, 0, 1, 1, 2, "a", "b", {"o": 5}, {"o": 6}, {"o": 7}]) for _ in range(ARGS[fn])]
        if fn[:4] in ("null", "gnug", "gnun", "gnup"):
            a[0] = {"o": 0}
        if fn == "nullinit":
            a[1] = "{}"
        fr = [rng.random() < .5 for _ in range(rng.randrange(4))] if fn.startswith("asint") else []
        c = {"args": a, "tape": tape(rng), "domain": rng.choice(["messages", {"o": 8}, None]), "frames": [*fr, False, False]}
    return {"mod": "corelibs", "fn": "gettext." + fn, **c}


def rule(c, f, n):
    """What the rule `f` does for `n`: its text if c2py made it, else the outcome of a call and the log."""
    if hasattr(f, "text"):
        return [f.text, []]
    STATE.update(tape=list(c["tape"]), log=[], pure=False)

    def call():
        v = f(dec(n))
        assert type(v) is int
        return v
    r = outcome(call)
    if type(r) is dict and "int() argument must be" in r.get("msg", ""):
        r["msg"] = "~"
    return [r, STATE["log"]]


def framed(frames, f, a):
    """`f(*a)` called from functions of modules that are gettext or not, innermost first."""
    for b in frames:
        ns = {"__name__": "gettext" if b else "m", "f": f}
        exec("def g(*a): return f(*a)", ns)
        f = ns["g"]
    return f(*a)


def set_state(c):
    STATE.update(tape=list(c.get("tape", [])), log=[], attrs=c["fn"] == "gettext.nullinstall", pure=c["fn"] == "gettext.func")


def run_scripted(c, f):
    """`f()` with the calls of the module replaced."""
    log = STATE["log"]
    saved = {n: getattr(gettext, n) for n in ("translation", "_localedirs", "_default_localedir", "_current_domain", "find", "os", "_translations", "GNUTranslations", "NullTranslations")}
    real = warnings.warn, copy.copy, locale.normalize, sys.modules["builtins"]
    gettext._localedirs, gettext._default_localedir, gettext.os = Dirs(), "DEF", Os
    gettext._current_domain = dec(c.get("domain"))
    if c["fn"] != "gettext.translation":
        gettext.translation = lambda d, l=None, fallback=False: as_obj(op(f"translation({shows((d, l))}, {str(fallback).lower()})"))
    else:
        def find(domain, localedir=None, languages=None, all=False):
            op(f"find {show(domain)} {show(localedir)} {show(languages)} {str(all).lower()}")
            return c["files"]
        gettext.find = find
        gettext._translations = Cache([[S(0, "'GNU'") if a == "GNU" else dec(a), p, dec(t)] for a, p, t in c["cache"]])
        gettext.GNUTranslations = S(0, "'GNU'")
        gettext.NullTranslations = lambda: op("NullTranslations")
    gettext.open = lambda p, mode: File(op("open " + p))
    gettext.set = fake_set
    warnings.warn = lambda m, cls, l: op(f"warn {m} {l}")
    def fake_copy(t):
        v = op("copy " + show(t))
        return None if v is None else as_obj(v)
    copy.copy = fake_copy
    locale.normalize = lambda l: as_str("en_US.UTF-8@x", op("normalize " + show(l)))
    if c["fn"] == "gettext.nullinstall":
        sys.modules["builtins"] = Builtins()
    try:
        r = outcome(f)
        return r, log, show_out(gettext._current_domain), [[show_out(a), i[1], show_out(t)] for i, a, t in getattr(gettext._translations, "items", [])] \
            if c["fn"] == "gettext.translation" else []
    finally:
        warnings.warn, copy.copy, locale.normalize, sys.modules["builtins"] = real
        for n, v in saved.items():
            setattr(gettext, n, v)
        del gettext.open, gettext.set


def run(c):
    fn = c["fn"].split(".")[1]
    set_state(c)
    if fn == "tokenize":
        out, end = [], None
        try:
            for t in gettext._tokenize(c["s"]):
                out.append(t)
        except ValueError as e:
            end = {"exc": "ValueError", "msg": str(e)}
        r = [out, end]
    elif fn == "error":
        e = gettext._error(c["s"])
        r = {"exc": type(e).__name__, "msg": str(e)}
    elif fn == "parse":
        def f():
            it = gettext._tokenize(c["s"])
            s, t = gettext._parse(it, c["p"])
            n = 0
            try:
                for _ in it:
                    n += 1
            except ValueError:
                n += 1
            return [s, t, n]
        r = outcome(f)
    elif fn == "c2py":
        r = outcome(lambda: gettext.c2py(c["s"]).text)
    elif fn == "value":
        f = gettext.c2py(c["s"])
        r = [f.text, outcome(lambda: f(c["n"]))]
    elif fn == "func":
        f = gettext.c2py(c["s"])
        a, log, *_ = run_scripted(c, lambda: f(dec(c["n"])))
        if type(a) is dict and "int() argument must be" in a.get("msg", ""):
            a["msg"] = "~"
        r = [a, log]
    elif fn == "expand":
        real = locale.normalize
        locale.normalize = lambda x: x
        try:
            r = gettext._expand_lang(c["s"])
        finally:
            locale.normalize = real
    elif fn == "versions":
        r = list(G._get_versions(None, c["v"]))
    elif fn == "file":
        return {"ok": build(not c["le"], c["ents"])}
    elif fn == "mo":
        t = G.__new__(G)
        N.__init__(t)
        old = object()
        t._catalog, t._charset, t.plural = {"old": "OLD"}, "latin-1" if c["cs"] else None, old
        fp = io.BytesIO(bytes(c["b"]))
        if "read" in c:
            class Bad:
                def read(self):
                    raise OSError(c["read"])
            fp = Bad()
        a = outcome(lambda: t._parse(fp))
        r = [a, [[[*k, v] if type(k) is tuple else [k, v] for k, v in t._catalog.items()], [list(p) for p in t._info.items()], t._charset, None if t.plural is old else [rule(c, t.plural, n) for n in c["ns"]]]]
    elif fn == "find":
        real = gettext.find
        ls = c["langs"] if c["langs"] is None or type(c["langs"]) is str else [dec(l) for l in c["langs"]]
        a, log, *_ = run_scripted(c, lambda: real(dec(c["domain"]), dec(c["dir"]), ls, dec(c["all"])))
        r = [a, log, []]
    elif fn == "translation":
        a, log, _, cache = run_scripted(c, lambda: gettext.translation(dec(c["domain"]), dec(c["dir"]), dec(c["langs"]), dec(c["cls"]), dec(c["fallback"])))
        r = [a, log, cache]
    else:
        a = [dec(x) for x in c["args"]]
        a, log, d, _ = run_scripted(c, lambda: framed(c["frames"][:-2], FNS[fn], a))
        r = [a, log, d]
    return {"ok": r}


if __name__ == "__main__":
    common.main(gen, run)
