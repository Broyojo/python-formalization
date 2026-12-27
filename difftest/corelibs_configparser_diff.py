"""Differential test of Lib/configparser.py against lean/PyLean/CoreLibs/ConfigMod/.

Usage: python3 difftest/corelibs_configparser_diff.py [--cases N] [--seed S]

`program` makes a RawConfigParser or a ConfigParser with any options and runs methods on it; after each one the whole state is compared: the sections, the
defaults, the proxies with their getters, the converters, and the log of every call of something outside. optionxform, the files, the mappings, the
interpolation of the user and the methods of other objects are scripted, and any of these calls may raise. The files are of the grammar, some of them damaged.
"""

import builtins
import configparser
import functools
import itertools
import types

import common

CP = configparser
UNNAMED = CP.UNNAMED_SECTION
EXCS = ["KeyError", "ValueError", "OSError", "TypeError", "StopIteration", "AttributeError", "NoSectionError", "DuplicateSectionError", "UnicodeDecodeError",
        "RuntimeError"]


def cps(s):
    return [ord(c) for c in s]


def txt(l):
    return "".join(map(chr, l))


class World:
    """The log, and the exceptions of the calls by their number."""

    def __init__(self, case):
        self.log, self.fails, self.count = [], dict(case.get("fails", [])), itertools.count()
        self.written, self.opened, self.case = "", 0, case

    def op(self, name):
        self.log.append(name)
        k = self.fails.get(len(self.log))
        if k == "UnicodeDecodeError":
            raise UnicodeDecodeError("utf-8", b"x", 0, 1, "x")
        if k in ("NoSectionError", "DuplicateSectionError"):
            raise getattr(CP, k)("x")
        if k:
            raise getattr(builtins, k)("x")


W = None


class Other:
    kind = "o"

    def __init__(self, i):
        self.i = i

    def __repr__(self):
        W.op(f"repr {self.kind}{self.i}")
        return f"<R{self.i}>"

    def __str__(self):
        W.op(f"str {self.kind}{self.i}")
        return f"S{self.i}\r\nZ"

    def __format__(self, spec):
        if spec == "":
            return str(self)
        W.op(f"fmt {self.kind}{self.i}")
        return f"F{self.i}"

    def __bool__(self):
        W.op(f"bool {self.kind}{self.i}")
        return self.i % 2 == 1

    def __eq__(self, o):
        return type(o) is type(self) and o.i == self.i

    def __hash__(self):
        return hash((self.kind, self.i))


class Map(Other):
    kind = "map"

    def items(self):
        W.op(f"items {self.i}")
        return It([(dec(a), dec(b)) for a, b in W.case["maps"][self.i]], "pair")


class Path(Other):
    kind = "path"

    def __fspath__(self):
        W.op(f"fspath {self.i}")
        return f"path{self.i}"


class Conv(Other):
    kind = "conv"

    def __call__(self, v):
        W.op(f"call conv{self.i} {show(v)}")
        return Other(self.i)


class It:
    def __init__(self, l, name):
        self.l, self.name = iter(l), name

    def __iter__(self):
        return self

    def __next__(self):
        W.op(self.name)
        return next(self.l)


class Names(It):
    def __init__(self, l):
        super().__init__(l, "next")


class File:
    def __init__(self, i, lines):
        self.i, self.it = i, It([txt(l) for l in lines], "line")

    def __iter__(self):
        return self.it

    @property
    def name(self):
        W.op("name")
        if self.i % 2:
            raise AttributeError("name")
        return f"file{self.i}"

    def __enter__(self):
        return self

    def __exit__(self, *a):
        W.op("exit")

    def write(self, s):
        W.op("write")
        W.written += s


for _c, _n in ((Other, "Other"), (Map, "Map"), (Path, "Path"), (Conv, "Conv")):
    _c.__module__ = "__main__"


def dec(j):
    if isinstance(j, dict):
        if "s" in j:
            return txt(j["s"])
        if "l" in j:
            return [txt(x) for x in j["l"]]
        k, i = j["o"], j["i"]
        if k == "bytes":
            return b"b%d" % i
        if k == "names":
            return Names([dec(x) for x in W.case["lists"][i]])
        return {"o": Other, "map": Map, "path": Path, "conv": Conv}[k](i)
    return UNNAMED if j == "U" else j


METHS = {"getint": 0, "getfloat": 1, "getboolean": 2}


def enc(v):
    if v is None or isinstance(v, (bool, int)):
        return v
    if isinstance(v, str):
        return {"s": cps(v)}
    if v is UNNAMED:
        return "U"
    if isinstance(v, list):
        return {"l": [cps(x) for x in v]}
    if isinstance(v, functools.partial):
        return {"g": enc(v.converter)}
    if isinstance(v, CP.SectionProxy):
        return {"p": v.num}
    if isinstance(v, bytes):
        return {"o": "bytes", "i": int(v[1:])}
    if hasattr(v, "__func__"):
        return {"o": "meth", "i": METHS[v.__name__]}
    return {"o": v.kind, "i": v.i}


def lstr(l):
    return "[" + ", ".join(map(str, l)) + "]"


def show(v):
    if v is None or isinstance(v, (bool, int)):
        return str(v)
    if isinstance(v, str):
        return lstr(cps(v))
    if v is UNNAMED:
        return "U"
    if isinstance(v, list):
        return lstr([lstr(cps(x)) for x in v])
    if isinstance(v, CP.SectionProxy):
        return "proxy"
    if isinstance(v, bytes):
        return "bytes" + v[1:].decode()
    return f"{v.kind}{v.i}"


ERR_ATTRS = ("section", "option", "source", "lineno", "reference", "line")


def exc(e):
    if isinstance(e, CP.Error):
        attrs = [[k, enc(v)] for k, v in vars(e).items() if k in ERR_ATTRS]
        assert repr(e) == str(e) == e.message
        return [type(e).__name__, enc(e.message), [enc(a) for a in e.args], attrs, [[enc(a), enc(b)] for a, b in getattr(e, "errors", [])]]
    if isinstance(e, UnicodeDecodeError):
        return ["UnicodeDecodeError", cps("x")]
    if type(e) is KeyError:
        return ["KeyError", enc(e.args[0]) if e.args else ""]
    return [type(e).__name__, cps(str(e))]


def outcome(f, conv):
    try:
        return ["ok", conv(f())]
    except Exception as e:
        return ["exc", exc(e)]


class Proxy(CP.SectionProxy):
    def __init__(self, parser, name):
        super().__init__(parser, name)
        self.num = next(W.count)


Proxy.__name__ = Proxy.__qualname__ = "SectionProxy"
Proxy.__module__ = "configparser"
CP.SectionProxy = Proxy
XF = {"lower": str.lower, "same": lambda s: s, "cut": lambda s: s[:1], "noa": lambda s: s.replace("a", "")}


class Mixin:
    getoff = None

    def __dir__(self):
        return ["BOOLEAN_STATES", "get", "getboolean", "getfloat", "getint", "getoff", "items"]

    def optionxform(self, o):
        W.op("xform " + show(o))
        if not isinstance(o, str):
            return CP.RawConfigParser.optionxform(self, o)
        f = XF[W.case["xform"]]
        return CP.RawConfigParser.optionxform(self, o) if f is str.lower else f(o)


class Raw(Mixin, CP.RawConfigParser):
    pass


class Config(Mixin, CP.ConfigParser):
    pass


class User(CP.Interpolation):
    def before_get(self, parser, s, o, v, d):
        W.op(f"get {show(s)} {show(o)} {show(v)}")
        return "G"

    def before_set(self, parser, s, o, v):
        W.op(f"set {show(s)} {show(o)} {show(v)}")
        return v + "%" if isinstance(v, str) else v

    def before_read(self, parser, s, o, v):
        W.op(f"read {show(s)} {show(o)} {show(v)}")
        return v + "~" if isinstance(v, str) else v

    def before_write(self, parser, s, o, v):
        W.op(f"write {show(s)} {show(o)} {show(v)}")
        return "\n" + v if isinstance(v, str) else v


def open_(name, *, encoding):
    W.op(f"open {show(name)} {show(encoding)}")
    n = enc(name)
    for k, l in W.case["opens"]:
        if k == n:
            W.opened += 1
            return File(0, l)
    raise FileNotFoundError("x")


CP.open = open_
CP.io = types.SimpleNamespace(StringIO=CP.io.StringIO, text_encoding=lambda e: "locale" if e is None else e)
CP.int, CP.float = Conv(70), Conv(71)


def names(d):
    return [[cps(k), enc(v)] for k, v in d.items()]


def interp_name(i):
    return {CP.Interpolation: "plain", CP.BasicInterpolation: "basic", CP.ExtendedInterpolation: "extended", User: "user"}[type(i)]


def getters(d):
    return [[cps(k), enc(v)] for k, v in d.items() if k.startswith("get")]


def state(p):
    prox = [[enc(k), v.num, enc(v.name), [[cps(a), enc(g.keywords["_impl"])] for a, g in vars(v).items() if a.startswith("get")]] for k, v in p._proxies.items()]
    assert all(v.parser is p for v in p._proxies.values())
    return [[[enc(k), names(d)] for k, d in p._sections.items()], names(p.defaults()), prox, names(p.converters._data), getters(vars(p)), interp_name(p._interpolation),
            list(W.log), cps(W.written)]


def kwargs(a, i):
    return {} if a[i] is None else {"fallback": dec(a[i][0])}


def run_op(p, name, a):
    d = [dec(x) if not isinstance(x, list) else x for x in a]
    ident, oenc, l = (lambda x: x), enc, (lambda x: [enc(v) for v in x])
    sl = lambda x: [cps(v) for v in x]
    table = {
        "read_file": lambda: outcome(lambda: p.read_file(FILES[a[0]], d[1]), ident),
        "read_string": lambda: outcome(lambda: p.read_string(txt(a[0]), d[1]), ident),
        "read": lambda: outcome(lambda: p.read(d[0], d[1]), l),
        "read_dict": lambda: outcome(lambda: p.read_dict(d[0], d[1]), ident),
        "sections": lambda: outcome(p.sections, l),
        "add_section": lambda: outcome(lambda: p.add_section(d[0]), ident),
        "has_section": lambda: outcome(lambda: p.has_section(d[0]), ident),
        "options": lambda: outcome(lambda: p.options(d[0]), sl),
        "get": lambda: outcome(lambda: p.get(d[0], d[1], raw=a[2], vars=d[3], **kwargs(a, 4)), oenc),
        "getattr": lambda: outcome(lambda: getattr(p, txt(a[5]))(d[0], d[1], raw=a[2], vars=d[3], **kwargs(a, 4)), oenc),
        "items": lambda: outcome(lambda: p.items(*([] if a[0] is None else [dec(a[0][0])]), raw=a[1], vars=d[2]),
                                 lambda r: [[enc(k), v.num] for k, v in r] if type(r).__name__ == "ItemsView" else [[cps(k), enc(v)] for k, v in r]),
        "popitem": lambda: outcome(p.popitem, lambda r: [enc(r[0]), r[1].num]),
        "has_option": lambda: outcome(lambda: p.has_option(d[0], d[1]), ident),
        "set": lambda: outcome(lambda: p.set(d[0], d[1], d[2]), ident),
        "remove_option": lambda: outcome(lambda: p.remove_option(d[0], d[1]), ident),
        "remove_section": lambda: outcome(lambda: p.remove_section(d[0]), ident),
        "getitem": lambda: outcome(lambda: p[d[0]], lambda r: r.num),
        "setitem": lambda: outcome(lambda: p.__setitem__(d[0], d[1]), ident),
        "setself": lambda: outcome(lambda: p.__setitem__(d[0], p[d[1]]), ident),
        "delitem": lambda: outcome(lambda: p.__delitem__(d[0]), ident),
        "contains": lambda: outcome(lambda: d[0] in p, ident),
        "len": lambda: outcome(lambda: len(p), ident),
        "iter": lambda: outcome(lambda: list(p), l),
        "write": lambda: outcome(lambda: p.write(File(0, []), a[0]), ident),
        "convget": lambda: outcome(lambda: p.converters[d[0]], oenc),
        "convset": lambda: outcome(lambda: p.converters.__setitem__(d[0], d[1]), ident),
        "convdel": lambda: outcome(lambda: p.converters.__delitem__(d[0]), ident),
        "conviter": lambda: outcome(lambda: list(p.converters), sl),
        "convlen": lambda: outcome(lambda: len(p.converters), ident),
        "p_repr": lambda: outcome(lambda: repr(p[d[0]]), cps),
        "p_getitem": lambda: outcome(lambda: p[d[0]][d[1]], oenc),
        "p_setitem": lambda: outcome(lambda: p[d[0]].__setitem__(d[1], d[2]), ident),
        "p_delitem": lambda: outcome(lambda: p[d[0]].__delitem__(d[1]), ident),
        "p_contains": lambda: outcome(lambda: d[1] in p[d[0]], ident),
        "p_len": lambda: outcome(lambda: p[d[0]].__len__(), ident),
        "p_iter": lambda: outcome(lambda: list(p[d[0]].__iter__()), sl),
        "p_get": lambda: outcome(lambda: getattr(p[d[0]], "get" if a[5] is None else txt(a[5]))(d[1], d[4], raw=a[2], vars=d[3]), oenc),
    }
    return table[name]()


FILES = []


def program(c):
    global W, FILES
    W = World(c)
    FILES = [File(i, l) for i, l in enumerate(c["files"])]
    a = c["args"]
    kw = {k: a[k] for k in ("allow_no_value", "strict", "empty_lines_in_values", "allow_unnamed_section")}
    kw |= {k: tuple(map(txt, a[k])) for k in ("delimiters", "comment_prefixes", "inline_comment_prefixes")}
    kw["default_section"], kw["defaults"] = dec(a["default_section"]), dec(a["defaults"])
    i = a["interpolation"]
    if i != "unset":
        kw["interpolation"] = {"none": None, "plain": CP.Interpolation(), "basic": CP.BasicInterpolation(), "extended": CP.ExtendedInterpolation(), "user": User()}[i] if isinstance(i, str) else dec(i)
    if a["converters"] is not None:
        kw["converters"] = {dec(k): dec(v) for k, v in a["converters"]}
    cls = Config if c["config"] else Raw
    p = cls.__new__(cls)
    r = outcome(lambda: p.__init__(**kw), lambda r: None)
    if r[0] == "exc":
        if not isinstance(p._interpolation, CP.Interpolation):
            p._interpolation = CP.Interpolation()
        return {"ok": [[r, state(p)]]}
    out = [[r, state(p)]]
    for name, *args in c["ops"]:
        out.append([run_op(p, name, args), state(p)])
    return {"ok": out}


def errors(c):
    global W
    W = World(c)
    cls = getattr(CP, c["name"])
    args = [dec(a) for a in c["args"]]
    try:
        e = cls(*args)
    except Exception as x:
        return {"ok": [[["exc", exc(x)], W.log]]}

    def show_exc(e):
        attrs = [[k, enc(v)] for k, v in vars(e).items() if k in ERR_ATTRS]
        return [type(e).__name__, enc(e.message), [enc(a) for a in e.args], attrs, [[enc(a), enc(b)] for a, b in getattr(e, "errors", [])]]
    out = [[show_exc(e), list(W.log)]]
    for m in c["more"]:
        if len(m) == 2:
            r = outcome(lambda: e.append(dec(m[0]), dec(m[1])), lambda r: None)
        else:
            l = []
            for ps in m[0]:
                x = CP.ParsingError("s")
                x.message, x.args, x.source = "M", (), None
                del x.source
                x.errors = [(dec(a), dec(b)) for a, b in ps]
                l.append(x)
            if len(m) == 1:
                r = outcome(lambda: e.combine(l), lambda r: None if r is e else "?")
            else:
                r = outcome(lambda: CP.ParsingError._raise_all(l), lambda r: r)
        out.append([r, show_exc(e), list(W.log)])
    return {"ok": out}


def opt_re(delims, nv):
    p = CP.RawConfigParser(delimiters=tuple(map(txt, delims)), allow_no_value=nv)
    return p._optcre


def run_python(c):
    fn = c["fn"].split(".")[1]
    if fn == "program":
        return program(c)
    if fn == "errors":
        return errors(c)
    s = txt(c["s"])
    if fn == "sect":
        m = CP.RawConfigParser.SECTCRE.match(s)
        return {"ok": m and cps(m.group("header"))}
    if fn == "opt":
        global W
        W = World(c)
        m = opt_re(c["delims"], c["nv"]).match(s)
        return {"ok": m and [None if g is None else cps(g) for g in m.group("option", "vi", "value")]}
    k = (CP.ExtendedInterpolation if c.get("ext") else CP.BasicInterpolation)._KEYCRE
    if fn == "key":
        m = k.match(s)
        return {"ok": m and [cps(m.group(1)), cps(s[m.end():])]}
    if fn == "keysub":
        return {"ok": cps(k.sub("", s.replace("$$" if c["ext"] else "%%", "")))}
    if fn == "getter":
        m = CP.ConverterMapping.GETTERCRE.match(s)
        return {"ok": m and cps(m.group("name"))}
    spec = CP._CommentSpec([txt(p) for p in c["full"]], [txt(p) for p in c["inline"]])
    if fn == "strip":
        return {"ok": cps(spec.strip(s))}
    l = spec.wrap(s)
    return {"ok": [cps(str(l)), cps(l.clean), l.has_comments]}


# ------------------------------------------------------------------ generation

DELIMS = [["=", ":"]] * 5 + [[":"], ["="], ["=="], ["=", "=="], ["==", "="], ["->", "="], [" "], [" ", "="], ["\t"], ["|"], ["a"], [": "], ["#"], [""], []]
COMMENTS = [["#", ";"]] * 5 + [[], ["//"], ["#"], ["rem "], ["", "#"], [";", "#!"], ["["]]
INLINE = [[]] * 4 + [["#"], [";"], ["#", ";"], ["//"], [""], ["#", "##"], ["="]]
SECTS = ["a", "b", "DEFAULT", "A", "a b", "x]y", "]", "", "[a", "\u00e9", " a", "None", "a#b"]
OPTS = ["k", "K", "x", "y", "k k", "aB", "a", "", "\u00c9", "#c", "[z]", "k=v", "k:", " k", "\u0130"]
VALS = ["1", "v", "", "on", "No", "v w", "%(x)s", "%(k)s", "%(y)s!", "%%", "%", "a%", "%(x", "%()s", "%z", "${x}", "${k}", "${a:x}", "${b:k}", "${a:b:c}", "$$", "$", "${zz}", "${zz:k}",
        "${a:zz}", "$x", "${", "v # c", "v ;c", "v\nw", "v\r\nw", "\n v", " v ", "l1\n# l2", "l1\n\nl3", "[a]", "a = b", "%(aB)s%(x)s", "${x}${y}", "\u2028q", "x\x1cy", "%(zz)s"]
OTHERS = [{"o": "o", "i": 1}, {"o": "o", "i": 2}, {"o": "o", "i": 3}]


def S(s):
    return {"s": cps(s)}


def sect(rng, odd=.08):
    r = rng.random()
    if r < odd:
        return rng.choice([None, 5, 0, "U", "U", True] + OTHERS)
    return S(rng.choice(SECTS[:4] if r < .8 else SECTS))


def option(rng, odd=.05):
    r = rng.random()
    if r < odd:
        return rng.choice([None, 5, "U"] + OTHERS)
    return S(rng.choice(OPTS[:5] if r < .8 else OPTS))


def value(rng, odd=.12):
    r = rng.random()
    if r < odd:
        return rng.choice([None, None, 5, 0, True, "U", {"l": [cps("p"), cps("q ")]}, {"l": []}] + OTHERS)
    return S(rng.choice(VALS))


def line(rng, args):
    r = rng.random()
    d = txt(rng.choice(args["delimiters"])) if args["delimiters"] and rng.random() < .8 else rng.choice("=:")
    nl = rng.choice(["\n"] * 8 + ["", "\r\n", " \n", "\x0b\n"])
    ind = rng.choice([""] * 6 + [" ", "\t", "  ", "\u3000"])
    com = txt(rng.choice(args["comment_prefixes"] + args["inline_comment_prefixes"] + [cps("#")]))
    if r < .22:
        return ind + "[" + rng.choice(SECTS) + "]" + rng.choice(["", "", "", " x", " " + com + " c", "]"]) + nl
    if r < .66:
        v = rng.choice(VALS).replace("\n", " ")
        return ind + rng.choice(OPTS) + rng.choice(["", " "]) + d + rng.choice(["", " "]) + v + rng.choice(["", "", "", " " + com + "c"]) + nl
    if r < .78:
        return rng.choice([" ", "\t", "    "]) + rng.choice(VALS).replace("\n", " ") + rng.choice(["", " " + com + " z"]) + nl
    if r < .86:
        return ind + com + rng.choice([" c", "", " [a]", "k=v"]) + nl
    if r < .94:
        return rng.choice(["\n", "  \n", "", "\r\n", "\n\n"])
    return ind + rng.choice(OPTS + SECTS) + rng.choice(["", "\n", "\nk = v\n", "\n#x\n [a]\n"]) + nl


def file(rng, args):
    l = []
    if rng.random() < .8:
        l.append("[" + rng.choice(SECTS[:4]) + "]\n")
    l += [line(rng, args) for _ in range(rng.randint(0, 9))]
    if l and rng.random() < .3:
        for _ in range(rng.randint(1, 3)):
            i = rng.randrange(len(l))
            s = l[i]
            j = rng.randrange(len(s) + 1)
            l[i] = rng.choice([s[:j], s[:j] + s[j + 1:], s[:j] + rng.choice("[]=:#; \t\n%$k") + s[j:]])
    return [cps(x) for x in l]


def fallback(rng):
    return None if rng.random() < .6 else [value(rng)]


def gen_program(rng):
    args = {"delimiters": [cps(d) for d in rng.choice(DELIMS)], "comment_prefixes": [cps(d) for d in rng.choice(COMMENTS)], "inline_comment_prefixes": [cps(d) for d in rng.choice(INLINE)],
            "allow_no_value": rng.random() < .4, "strict": rng.random() < .6, "empty_lines_in_values": rng.random() < .65, "allow_unnamed_section": rng.random() < .35,
            "default_section": S("DEFAULT") if rng.random() < .85 else rng.choice([S("a"), S("common"), None, S(""), "U", "U"]),
            "interpolation": rng.choice(["unset"] * 5 + ["none", "plain", "basic", "basic", "extended", "extended", "extended", "user"]),
            "converters": None, "defaults": None}
    if rng.random() < .01:
        args["interpolation"] = rng.choice([5, OTHERS[0]])
    c = {"fn": "program", "config": rng.random() < .6, "xform": rng.choice(["lower"] * 6 + ["same", "same", "cut", "noa"]), "args": args, "fails": [], "maps": [], "lists": [], "opens": []}

    def mapping(gk, gv, n):
        c["maps"].append([[gk(), gv()] for _ in range(rng.randint(0, n))])
        return {"o": "map", "i": len(c["maps"]) - 1}

    def options():
        return mapping(lambda: option(rng), lambda: value(rng), 4)

    def dictionary():
        n = rng.randint(0, 3)
        c["maps"].append([])
        i = len(c["maps"]) - 1
        c["maps"][i] = [[sect(rng), options() if rng.random() < .93 else value(rng)] for _ in range(n)]
        return {"o": "map", "i": i}

    def vars_():
        if rng.random() < .65:
            return None
        return {"o": "map", "i": options()["i"]}
    if rng.random() < .3:
        # keys and values as given; the map is false if its number is even
        c["maps"].append([])
        args["defaults"] = options()
    conv_names = [S("list"), S("int"), S("x"), S(""), 5, None]
    convs = [{"o": "conv", "i": 1}, {"o": "conv", "i": 3}, None]
    if rng.random() < .2:
        args["converters"] = [[k, rng.choice(convs)] for k in rng.sample(conv_names[:3] if rng.random() < .9 else conv_names, rng.randint(0, 2))]
    c["files"] = [file(rng, args) for _ in range(3)]
    fnames = [S("f"), S("g"), {"o": "path", "i": 1}, {"o": "bytes", "i": 2}, S("h")]
    c["opens"] = [[n, file(rng, args)] for n in fnames[:4] if rng.random() < .7]
    getname = lambda: cps(rng.choice(["getint", "getfloat", "getboolean", "getboolean", "getlist", "getx"]))
    flag = lambda: rng.random() < .3

    def names():
        if rng.random() < .5:
            return rng.choice(fnames)
        if rng.random() < .1:
            return 5
        c["lists"].append([rng.choice(fnames) for _ in range(rng.randint(0, 4))])
        return {"o": "names", "i": len(c["lists"]) - 1}
    gens = [
        (6, lambda: ["read_file", rng.randrange(3), rng.choice([None, S("src"), 5, OTHERS[0]])]),
        (4, lambda: ["read_string", [x for l in file(rng, args) for x in l], rng.choice([None, S("<string>"), S("src")])]),
        (2, lambda: ["read", names(), rng.choice([None, S("utf-8")])]),
        (4, lambda: ["read_dict", dictionary() if rng.random() < .95 else value(rng), S("<dict>")]),
        (1, lambda: ["sections"]), (3, lambda: ["add_section", sect(rng)]), (1, lambda: ["has_section", sect(rng)]), (1, lambda: ["options", sect(rng)]),
        (8, lambda: ["get", sect(rng), option(rng), flag(), vars_(), fallback(rng)]),
        (3, lambda: ["getattr", sect(rng), option(rng), flag(), vars_(), fallback(rng), getname()]),
        (4, lambda: ["items", None if rng.random() < .1 else [sect(rng)], flag(), vars_()]),
        (1, lambda: ["popitem"]), (2, lambda: ["has_option", sect(rng), option(rng)]), (8, lambda: ["set", sect(rng), option(rng), value(rng)]),
        (2, lambda: ["remove_option", sect(rng), option(rng)]), (1, lambda: ["remove_section", sect(rng)]), (1, lambda: ["getitem", sect(rng)]),
        (2, lambda: ["setitem", sect(rng), options()]), (2, lambda: ["setself", sect(rng), sect(rng)]), (1, lambda: ["delitem", sect(rng)]), (1, lambda: ["contains", sect(rng)]),
        (1, lambda: ["len"]), (1, lambda: ["iter"]), (5, lambda: ["write", flag()]),
        (1, lambda: ["convget", rng.choice(conv_names)]), (2, lambda: ["convset", rng.choice(conv_names), rng.choice(convs)]), (2, lambda: ["convdel", rng.choice(conv_names)]),
        (1, lambda: ["conviter"]), (1, lambda: ["convlen"]), (1, lambda: ["p_repr", sect(rng)]), (2, lambda: ["p_getitem", sect(rng), option(rng)]),
        (2, lambda: ["p_setitem", sect(rng), option(rng), value(rng)]), (1, lambda: ["p_delitem", sect(rng), option(rng)]), (1, lambda: ["p_contains", sect(rng), option(rng)]),
        (1, lambda: ["p_len", sect(rng)]), (1, lambda: ["p_iter", sect(rng)]),
        (3, lambda: ["p_get", sect(rng), option(rng), flag(), vars_(), value(rng), None if rng.random() < .4 else getname()]),
    ]
    c["ops"] = [f() for f in rng.choices([g for _, g in gens], [w for w, _ in gens], k=rng.randint(1, 7))]
    if rng.random() < .35:
        n = len(program(c)["ok"][-1][1][6]) if isinstance(program(c)["ok"][-1][1], list) else 0
        if n:
            fails = [[rng.randint(1, n), rng.choice(EXCS)]]
            if rng.random() < .4:
                fails.append([fails[0][0] + rng.randint(1, 9), rng.choice(EXCS)])
            c["fails"] = fails
    return c


ERRS = {"Error": 1, "NoSectionError": 1, "DuplicateSectionError": 3, "DuplicateOptionError": 4, "NoOptionError": 2, "InterpolationError": 3, "InterpolationMissingOptionError": 4,
        "InterpolationDepthError": 3, "ParsingError": 3, "MissingSectionHeaderError": 3, "MultilineContinuationError": 3, "UnnamedSectionDisabledError": 0, "InvalidWriteError": 1}


def gen_errors(rng):
    name = rng.choice(list(ERRS) + ["ParsingError"] * 6)
    o = lambda: rng.choice([None, 5, 123, -1, True, "U", {"l": [cps("p"), cps("q'")]}, S("a"), S("it's"), S("x\n")] + OTHERS)
    n = lambda: rng.choice([1, 7, 12, 345, 5, o()])
    a = [o() for _ in range(ERRS[name])]
    if name in ("Error", "InvalidWriteError"):
        a = [S("msg")]
    if name == "InterpolationError":
        a[2] = S("m")
    if name.startswith("Duplicate"):
        a[-1] = rng.choice([None, n()])
    if name in ("MissingSectionHeaderError", "MultilineContinuationError"):
        a[1] = n()
    more = []
    if name == "ParsingError":
        a = [o(), n(), o()] if rng.random() < .5 else [o()]
        for _ in range(rng.randint(0, 3)):
            es = [[[n(), o()] for _ in range(rng.randint(0, 2))] for _ in range(rng.randint(0, 3))]
            more.append(rng.choice([[n(), o()], [es], [es, 0, 0]]))
    c = {"fn": "errors", "name": name, "args": a, "more": more, "files": [], "maps": [], "lists": [], "opens": [], "fails": []}
    if rng.random() < .4:
        c["fails"] = [[rng.randint(1, 4), rng.choice(["ValueError", "StopIteration", "KeyError"])]]
    return c


def word(rng, alphabet, n=12):
    return cps("".join(rng.choice(alphabet) for _ in range(rng.randint(0, n))))


def gen(rng):
    r = rng.random()
    if r < .6:
        c = gen_program(rng)
    elif r < .7:
        c = gen_errors(rng)
    elif r < .74:
        c = {"fn": "sect", "s": word(rng, "[[]]a \n#")}
    elif r < .85:
        c = {"fn": "opt", "delims": [cps(d) for d in rng.choice(DELIMS)], "nv": rng.random() < .5, "s": word(rng, "ab==::   \t\n-|>#")}
    elif r < .88:
        c = {"fn": "key", "ext": rng.random() < .5}
        c["s"] = cps("${" if c["ext"] else "%(") * rng.choice([1, 1, 0]) + word(rng, "a})s$%\n")
    elif r < .91:
        c = {"fn": "keysub", "ext": rng.random() < .5}
        c["s"] = [x for _ in range(rng.randint(0, 5)) for x in cps(rng.choice(["%", "%%", "%(a)s", "$", "$$", "${a}", "x", "\n", "%(", "${", ")s", "}"]))]
    elif r < .98:
        c = {"fn": rng.choice(["comment", "strip"]), "full": [cps(d) for d in rng.choice(COMMENTS)], "inline": [cps(d) for d in rng.choice(INLINE)], "s": word(rng, "ab ##;;//\n\t=\r[", 14)}
    else:
        c = {"fn": "getter", "s": cps(rng.choice(["get", "get", "ge", "xget"])) + word(rng, "ab\n", 3)}
    return c | {"mod": "corelibs", "fn": "configparser." + c["fn"]}


if __name__ == "__main__":
    common.main(gen, run_python)
