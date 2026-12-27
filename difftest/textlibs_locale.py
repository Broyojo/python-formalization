"""Differential test: Lib/locale.py against lean/PyLean/TextLibs/Lc.

The functions run in a copy of the module. What Body.lean calls a step (`_locale`, `%` with a value, int, float, the environment, print, warnings, sys.flags) is a fake that writes
its arguments to a log and gives something chosen when the case is made; the model gets these outcomes as a tape and must give the same outcome and the same log. In the copy, `a % b` with
a name on the left is the call `_mod(a, b)`; nothing else of the source is changed.

Usage: python3 difftest/textlibs_locale.py --cases 20000 --seed 1
"""

import ast
import builtins
import encodings
import locale as REAL
import os
import sys
from types import SimpleNamespace

import common


class ModCall(ast.NodeTransformer):
    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Name):
            return ast.copy_location(ast.Call(ast.Name("_mod", ast.Load()), [n.left, n.right], []), n)
        return n


SRC = open(REAL.__file__).read()
M = type(sys)("locale_under_test")
exec(compile(ast.fix_missing_locations(ModCall().visit(ast.parse(SRC))), REAL.__file__, "exec"), M.__dict__)
S = SimpleNamespace(rng=None, log=[], p=0, out=[], play=None)
Error = type("Error", (Exception,), {})
M.Error = Error
NAMES = {"Error": Error}
T = lambda s: [ord(c) for c in s]
U = lambda t: "".join(map(chr, t))


def step(name, args=(), ints=(), make=lambda: None, raises=("ValueError", "TypeError", "OSError")):
    """`make` gives the outcome when the case is made; when it runs again the outcome comes from the case."""
    S.log.append([name, [T(a) for a in args], list(ints)])
    if S.play is not None:
        o = S.play.pop(0)
    else:
        if S.rng.random() < S.p:
            o = {"raise": [S.rng.choice(raises), "x"]}
        else:
            o = make() or {}
        S.out.append(o)
    if "raise" in o:
        n, m = o["raise"]
        raise (NAMES.get(n) or getattr(builtins, n))(m)
    return o


def cv(v):
    return {"s": T(v)} if isinstance(v, str) else {"i": v} if isinstance(v, int) else {"l": v}


def uncv(j):
    return U(j["s"]) if "s" in j else j["i"] if "i" in j else list(j["l"])


def mkdict(rng):
    seps = [",", ".", " ", "", "\u202f", "'", "ab", "aa"]
    small = lambda: rng.choice([0, 1, 127])
    pos = lambda: rng.choice([0, 1, 2, 3, 4, 5, 127])
    grouping = lambda: rng.choice([[3, 3, 0], [3, 0], [3, 2, 0], [], [127], [3, 127], [2, 3], [1, 0], [0], [4, 127, 0], [5], [-1], [3, -2]])
    sign = lambda: rng.choice(["-", "", "+", "<", "CR", ">"])
    d = {"decimal_point": rng.choice([",", ".", "", "::", "."]), "thousands_sep": rng.choice(seps), "grouping": grouping(), "mon_decimal_point": rng.choice([",", ".", ""]), "mon_thousands_sep": rng.choice(seps),
         "mon_grouping": grouping(), "frac_digits": rng.choice([2, 0, 2, 3, 127]), "int_frac_digits": rng.choice([2, 0, 127]), "int_curr_symbol": rng.choice(["EUR ", "USD", "", "x  "]),
         "currency_symbol": rng.choice(["$", "", "kr ", "<e>"]), "p_cs_precedes": small(), "n_cs_precedes": small(), "p_sep_by_space": small(), "n_sep_by_space": small(), "p_sign_posn": pos(),
         "n_sign_posn": pos(), "negative_sign": sign(), "positive_sign": sign()}
    if rng.random() < .05:
        del d[rng.choice(list(d))]
    return d


def localeconv():
    return {U(k): uncv(v) for k, v in step("conv", make=lambda: {"d": [[T(k), cv(v)] for k, v in mkdict(S.rng).items()]}, raises=["OSError"])["d"]}


class V:
    """A value: `repr` tells which"""

    def __init__(self, r):
        self.r = r

    def __repr__(self):
        return self.r

    def __abs__(self):
        return Magnitude(self)

    def __lt__(self, o):
        if isinstance(o, V):
            return V(U(step("lt", [self.r, o.r], make=lambda: {"t": T(rtext())})["t"]))
        return step("neg", [self.r], make=lambda: {"b": S.rng.random() < .5})["b"]

    def __gt__(self, o):
        return V(U(step("gt", [self.r, o.r], make=lambda: {"t": T(rtext())})["t"]))

    def __sub__(self, o):
        return V(U(step("sub", [self.r, o.r], make=lambda: {"t": T(rtext())})["t"]))


class VMap(V, M._collections_abc.Mapping):
    __getitem__ = __iter__ = __len__ = None


class Magnitude:
    def __init__(self, v):
        self.v = v

    def __format__(self, spec):
        assert spec[0] == "." and spec[-1] == "f"
        return U(step("fixed", [self.v.r], [int(spec[1:-1])], make=lambda: {"t": T(number(S.rng, False))})["t"])


def rtext():
    return S.rng.choice(["a", "b", "1", "x y"])


def number(rng, pad=True):
    s = "".join(rng.choice("0123456789") for _ in range(rng.choice([1, 2, 3, 4, 6, 7, 10, 13])))
    if rng.random() < .5:
        s += "." + "".join(rng.choice("0123456789") for _ in range(rng.choice([0, 1, 2, 5])))
    if rng.random() < .1:
        s += "e+06"
    if rng.random() < .07:
        s = rng.choice(["inf", "nan", "", " ", ".", "1.2.3", ".5", "x1", "\u0661\u0662"])
    if pad:
        s = rng.choice(["", "", "-", "+", " "]) + s
        s = " " * rng.choice([0, 0, 1, 2, 3, 6]) + s + rng.choice(["", " ", "  ", "     ", "\t ", "", "", ""])
    return s


def mod(p, v):
    if sys._getframe(1).f_code.co_name == "format_string":
        return U(step("fill", [p, *v], make=lambda: {"t": T(rtext())})["t"])
    many = isinstance(v, tuple)
    v = v if many or isinstance(v, V) else V(repr(v))  # the numbers in _test
    return U(step("mod", [p, *(x.r for x in v)] if many else [p, v.r], [2 if many else 1], make=lambda: {"t": T(number(S.rng))})["t"])


def out(*a):
    step("print", ['"' + x if isinstance(x, str) else x.r for x in a])


def setl(cat, loc=None):
    make = lambda: {"t": T(rname(S.rng))}
    if loc is None or isinstance(loc, str):
        return U(step("setl", [] if loc is None else [loc], [cat], make, ["Error", "Error", "TypeError"])["t"])
    return U(step("setl()", [], [cat], make, ["TypeError"])["t"])


LANGS = ["c", "en", "de_de", "sr_rs", "C", "de_DE", "UTF-8", "utf-8", "xx", "zh_cn", "", "ru_RU", "c.en"]
ENCS = ["utf8", "UTF-8", "latin1", "ISO8859-1", "iso-8859_1", "ISO8859-15", "88591", "foo-B_r", "koi8-r", "", "eucJP"]
MODS = ["euro", "EURO", "latin", "cyrillic", "Latin", "x@y", ""]


def rname(rng):
    s = rng.choice(LANGS)
    if rng.random() < .6:
        s += rng.choice([".", ".", ":"]) + rng.choice(ENCS)
    if rng.random() < .5:
        s += "@" + rng.choice(MODS)
    if rng.random() < .05:
        s += rng.choice([";LC_CTYPE=C", ".x", ":y"])
    return s


def table(rng):
    r = {}
    for _ in range(rng.choice([0, 3, 12, 25])):
        k = rng.choice(LANGS)
        if rng.random() < .4:
            k += "." + rng.choice(ENCS).replace("-", "").replace("_", "")
        if rng.random() < .4:
            k += "@" + rng.choice(MODS)
        v = rng.choice(["de_DE", "C", "en_US", "UTF-8", "sr_RS", "zh_CN", ""])
        if rng.random() < .7:
            v += "." + rng.choice(["ISO8859-1", "UTF-8", "ISO8859-15", "eucCN"])
        if rng.random() < .3:
            v += "@" + rng.choice(["latin", "euro", "Latin", "x"])
        r[k.lower() if rng.random() < .9 else k] = v
    if rng.random() < .3:
        r |= dict(rng.sample(sorted(REAL.locale_alias.items()), 40))
    return r


def normenc(e):
    return U(step("normenc", [e], make=lambda: {"t": T(REAL.encodings.normalize_encoding(e) if S.rng.random() < .8 else S.rng.choice(ENCS))}, raises=["DeprecationWarning"])["t"])


class Flags:
    warn_default_encoding = property(lambda s: step("warnflag", make=lambda: {"b": S.rng.random() < .3})["b"])
    utf8_mode = property(lambda s: step("utf8", make=lambda: {"b": S.rng.random() < .2})["b"])


def sysdefault():
    o = step("sys", make=lambda: {"p": [None if S.rng.random() < .3 else T("de_DE"), None if S.rng.random() < .3 else T("cp1252")]} if S.rng.random() < .3 else {"raise": [S.rng.choice(["AttributeError", "ImportError"]), "no"]})
    return tuple(None if x is None else U(x) for x in o["p"])


def env(name, d):
    assert d is None
    o = step("env", [name], make=lambda: {} if S.rng.random() < .6 else {"t": T(S.rng.choice([rname(S.rng), rname(S.rng), "", "de:en", ":de"]))})
    return U(o["t"]) if "t" in o else None


num = lambda n: lambda s: V(U(step(n, [s], make=lambda: {"t": T(rtext())})["t"]))
M.__dict__.update(_mod=mod, _localeconv=localeconv, print=out, _setlocale=setl, int=num("int"), encodings=SimpleNamespace(normalize_encoding=normenc, aliases=SimpleNamespace(aliases={})),
                  sys=SimpleNamespace(flags=Flags()), getencoding=lambda: U(step("getencoding", make=lambda: {"t": T("ISO-8859-1")})["t"]))
FLOAT = num("float")
M.atof.__defaults__ = (FLOAT,)
FAKES = {"_locale": SimpleNamespace(_getdefaultlocale=sysdefault), "os": SimpleNamespace(environ=SimpleNamespace(get=env)), "warnings": SimpleNamespace(warn=lambda *a: step("warn", raises=["EncodingWarning"]) and None)}


def val(t):
    return V(U(t))


def item(x):
    return U(x) if isinstance(x, list) else x


def loc(x):
    return x if x is None or isinstance(x, int) else U(x["s"]) if "s" in x else tuple(map(item, x["l"]))


def text(s):
    return T(s)


def pair(p):
    assert len(p) == 2
    return [None if x is None else T(x) for x in p]


def intervals(g):
    r, it = [], M._grouping_intervals(g)
    for _ in range(12):
        try:
            r.append(next(it))
        except StopIteration:
            return r + ["end"]
        except ValueError as e:
            return r + [["ValueError", str(e)]]
    return r


def built(x):
    r = M._build_localename(loc(x))
    return T(type(r).__name__) if isinstance(r, int) else T(r)


FNS = {
    "strcoll": lambda a, b: text(M._strcoll(val(a), val(b)).r), "strxfrm": lambda a: text(M._strxfrm(val(a)).r), "conv": lambda: sorted([T(k), cv(v)] for k, v in M.localeconv().items()),
    "group": lambda s, m: (lambda r: [T(r[0]), r[1]])(M._group(U(s), monetary=m)), "strip": lambda s, a: text(M._strip_padding(U(s), a)), "format": lambda p, v, g, m, a: text(M._format(U(p), val(v), g, m, *map(val, a))),
    "localize_": lambda s, g, m: text(M._localize(U(s), g, m)), "localize": lambda s, g, m: text(M.localize(U(s), g, m)),
    "string": lambda f, v, g, m, k: text(M.format_string(U(f), VMap(U(v)) if k == 0 else tuple(map(val, v)) if k == 1 else val(v), g, m)), "currency": lambda v, *a: text(M.currency(val(v), *a)),
    "str": lambda v: text(M.str(val(v))), "delocalize": lambda s: text(M.delocalize(U(s))), "atof": lambda s: text(M.atof(U(s), FLOAT).r), "atoi": lambda s: text(M.atoi(U(s)).r), "test": lambda: M._test(),
    "repl": lambda c, e: text(M._replace_encoding(U(c), U(e))), "append": lambda c, m: text(M._append_modifier(U(c), U(m))), "normalize": lambda s: text(M.normalize(U(s))), "parse": lambda s: pair(M._parse_localename(U(s))),
    "build": built, "default": lambda e: pair(M.getdefaultlocale(tuple(map(U, e)))), "default_": lambda e: pair(M._getdefaultlocale(tuple(map(U, e)))), "getlocale": lambda c: pair(M.getlocale(c)),
    "setlocale": lambda c, x: text(M.setlocale(c, loc(x))), "preferred": lambda d: text(M.getpreferredencoding(d)), "print": lambda g: M._print_locale()}


def execute(c):
    f = c["fn"][3:]
    if f == "intervals":
        return {"ok": intervals(c["args"][0])}
    S.log = []
    M._override_localeconv = {U(k): uncv(v) for k, v in c["over"]}
    M.locale_alias, M.locale_encoding_alias, M.encodings.aliases.aliases = ({U(k): U(v) for k, v in c[n]} for n in ("alias", "loc", "enc"))
    M.LC_ALL, M.LC_CTYPE = 6, 0
    M.getlocale.__defaults__ = (0,)
    saved = {n: sys.modules.get(n) for n in FAKES}
    if f == "print":
        for n in [n for n in M.__dict__ if n[:3] == "LC_"]:
            del M.__dict__[n]
        M.__dict__.update({U(k): v for k, v in c["args"][0]})
    sys.modules.update(FAKES)
    try:
        r = {"ok": FNS[f](*c["args"])}
    except BaseException as e:
        r = [type(e).__name__, str(e)]
    finally:
        sys.modules.update({n: m for n, m in saved.items() if m is not None})
    return {"ok": [r, S.log]}


def run_python(c):
    S.play = [dict(o) for o in c["tape"]]
    r = execute(c)
    assert not S.play
    return r


def percent(rng):
    r = ""
    for _ in range(rng.choice([1, 1, 2, 3])):
        r += rng.choice(["", "", "a", "(", ")", "\n", "%", "%%", "% %", "x%(", "é"])
        r += "%" + rng.choice(["", "", "", "(k)", "(a)b)", "(a\nb)", "(k", "()", "(%d)", "(a(b))"]) + rng.choice(["", "", "", "-", "*", "*.*", "5.1", "0", "l", "+ #", "y", "10"]) + rng.choice("dfsgxdf%ydiuEaFr")
    return r + rng.choice(["", "", "!", " %"])


def gen_case(rng):
    f = rng.choice([*FNS, "intervals", "string", "string", "currency", "normalize", "normalize", "localize_", "group", "setlocale", "parse"])
    b = lambda: rng.random() < .5
    g = lambda: rng.random() < .8
    v = lambda: T(rng.choice(["v", "w", "1.5", "u"]))
    name = lambda: T(rname(rng))
    txt = lambda: T(number(rng) if rng.random() < .8 else rng.choice(["1,234.5", "1.234,5", "aab", "1 2 3", "aaa.a", "::1", "1'2"]))
    it = lambda: rng.choice([None, 5, name(), name(), T(rng.choice(ENCS)), T(rng.choice(ENCS))])
    lc = lambda: rng.choice([None, 5, {"s": name()}, {"s": []}, {"s": T("ab")}, {"s": T("@b")}, {"s": T("a@")}] + [{"l": [it() for _ in range(rng.choice([2, 2, 2, 2, 1, 3, 0]))]} for _ in range(8)])
    n = rng.choice([0, 1, 2, 3, 5])
    kind = rng.randrange(3)
    if f == "print":
        names = [("LC_CTYPE", 0), ("LC_ALL", 6), ("LC_TIME", 2), ("LC_NUMERIC", 1)][:rng.choice([1, 2, 3, 4, 4])]
        rng.shuffle(names)
        glob = [[T(k), x] for k, x in names]
    args = {"strcoll": lambda: [v(), v()], "strxfrm": lambda: [v()], "conv": list, "intervals": lambda: [[rng.choice([3, 2, 0, 127, -1, 1]) for _ in range(rng.randrange(5))]], "group": lambda: [txt(), b()],
            "strip": lambda: [T(rng.choice([number(rng), " " * rng.randrange(4)])), rng.choice([-1, 0, 1, 2, 3, 9])], "format": lambda: [T(rng.choice(["%d", "%*d", "%s", "%.2f", "", "%x"])), v(), g(), b(), [v() for _ in range(rng.randrange(3))]],
            "localize_": lambda: [txt(), g(), b()], "localize": lambda: [txt(), g(), b()], "string": lambda: [T(percent(rng)), [v() for _ in range(n)] if kind == 1 else v(), g(), b(), kind], "currency": lambda: [v(), b(), b(), b()],
            "str": lambda: [v()], "delocalize": lambda: [txt()], "atof": lambda: [txt()], "atoi": lambda: [txt()], "test": list, "repl": lambda: [name(), T(rng.choice(ENCS))], "append": lambda: [name(), T(rng.choice(MODS))],
            "normalize": lambda: [name()], "parse": lambda: [name()], "build": lambda: [lc()], "default": lambda: [rng.choice([[T(x) for x in ("LC_ALL", "LC_CTYPE", "LANG", "LANGUAGE")], [], [T("LANGUAGE")]])],
            "getlocale": lambda: [rng.choice([0, 6, 6, 2])], "setlocale": lambda: [rng.choice([0, 6]), lc()], "preferred": lambda: [b()], "print": lambda: [glob]}
    args["default_"] = args["default"]
    over = rng.sample(sorted(mkdict(rng).items()), 2) if rng.random() < .2 else []
    tab = lambda d: [[T(k), T(x)] for k, x in d.items()]
    enc = lambda: {rng.choice(ENCS).lower().replace("-", rng.choice(["", "_"])): rng.choice(["latin_1", "iso8859_15", "utf_8", "foo", "KOI8-R"]) for _ in range(6)}
    le = {k: x for k, x in REAL.locale_encoding_alias.items() if rng.random() < .8} if rng.random() < .3 else {rng.choice(["latin_1", "iso8859_15", "utf_8", "foobr", "iso88591", "koi8r", "utf8"]): rng.choice(["ISO8859-1", "UTF-8", "KOI8-R", "X"]) for _ in range(4)}
    names = f in ("normalize", "parse", "default", "default_", "getlocale", "setlocale", "preferred", "print", "repl", "append", "test")
    c = dict(mod="textlibs", fn="lc." + f, args=args[f](), over=[[T(k), cv(x)] for k, x in over], alias=tab(table(rng)) if names else [], enc=tab(enc()) if names else [], loc=tab(le) if names else [])
    S.rng, S.p, S.play, S.out = rng, rng.choice([0, 0, 0, .05, .2]), None, []
    execute(c)
    c["tape"] = S.out
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
