"""re.psr, re.ptpl, re.unit, re.width, re.sp cases of textlibs_diff.py: `Lib/re/_parser.py` with every
attribute of an exception, the FutureWarnings with their stacklevel, the text `dump` prints, and the
state a call leaves behind (TextLibs/ReParserTok, ReParserEsc, ReDump, ReParse).

Set TEXTLIBS_ONLY=re RE_PSR=1 to run only these. `warnings.warn` is replaced by a recorder that raises
under the "error" filter; `unicodedata.lookup` results travel with the case.
"""

import contextlib
import io
import sys
import unicodedata
import warnings
from re import _parser as P, _constants as C

UNITS = [C.ANY, C.LITERAL, C.NOT_LITERAL, C.IN, C.RANGE, C.CATEGORY]
OTHERS = [C.AT, C.ASSERT, C.ASSERT_NOT, C.FAILURE, C.NEGATE]
REPS = [C.MAX_REPEAT, C.MIN_REPEAT, C.POSSESSIVE_REPEAT]

ESCS = [r"\d", r"\D", r"\s", r"\S", r"\w", r"\W", r"\b", r"\B", r"\A", r"\Z", r"\z", r"\a", r"\f", r"\n", r"\r", r"\t",
        r"\v", "\\\\", r"\x41", r"\x4", r"\x", r"\xg", r"\u0041", r"\u004", r"\ud800", r"\U0001F600", r"\U00110000",
        r"\Uffffffff", r"\U0001", r"\0", r"\07", r"\012", r"\0123", r"\08", r"\1", r"\2", r"\3", r"\8", r"\9", r"\10",
        r"\12", r"\18", r"\81", r"\99", r"\101", r"\377", r"\400", r"\777", r"\128", r"\q", r"\E", r"\_", r"\.", r"\-",
        r"\ ", "\\\n", "\\é", "\\€", r"\N{EM DASH}", r"\N{em dash}", r"\N{nope}", r"\N{", r"\N{}", r"\N", r"\Nx", r"\N{x",
        "\\N{\ud800}", "\\N{é'}", r"\N{KEYCAP DIGIT ONE}", r"\N{LATIN SMALL LETTER R WITH TILDE}", r"\N{a\}b}", r"\N{DIGIT ONE}"]
CH = ["a", "b", "c", "x", "0", "1", "7", "8", " ", "\t", "\n", "#", "-", "]", "}", ")", "é", "€", "\U0001F600", "\ud800", "&", "~", ",", "'", '"', "<", ">", "="]
SETS = ["[a]", "[^a]", "[a-c]", "[^a-c]", "[]a]", "[^]]", "[a-]", "[-a]", r"[\d]", r"[^\s\w]", r"[\w-]", r"[\d-a]", r"[a-\d]",
        "[c-a]", "[", "[^", "[a", "[a-", "[a-\\", "[a\\", "[[a]", "[[", "[^[a]", "[a[b]", "[a--b]", "[a---b]", "[--a]", "[--]", "[a--]",
        "[a&&b]", "[&&]", "[a||b]", "[a~~b]", "[a|b]", "[a-a]", "[aa]", "[aab-cb-c]", r"[\d\d]", r"[\]-\]]", r"[\x41-\x5a]",
        r"[\x4]", r"[\8]", r"[\400]", r"[\b]", r"[\N{EM DASH}]", r"[\N{EM DASH}-\N{EN DASH}]", r"[a-\N{EM DASH}]", "[é-ÿ]", "[€]",
        r"[a\-&&]", r"[\&&&]", r"[\-\-a]", "[a-&&]", "[#]", "[ ]", "[^^]", "[a\n-z]", r"[\B]", r"[\A]"]
QUANT = ["*", "+", "?", "*?", "+?", "??", "*+", "++", "?+", "**", "{2}", "{2,}", "{,3}", "{1,3}", "{,}", "{}", "{", "{2", "{2,", "{2,3",
         "{a}", "{3,1}", "{0}", "{2}?", "{2}+", "{2}{3}", "{4294967294}", "{4294967295}", "{0,4294967295}", "{4294967295,1}",
         "{" + "9" * 700 + "}", "{1," + "9" * 700 + "}", "{" + "0" * 700 + "}", "{2 }", "{2é}", "{2\\", "{\\"]
OPENS = ["(", "(?:", "(?>", "(?=", "(?!", "(?<=", "(?<!", "(?P<n>", "(?P<m>", "(?P<é>", "(?P<_1>", "(?(1)", "(?(2)", "(?(n)", "(?(é)", "(?i:",
         "(?x:", "(?-x:", "(?x-i:", "(?a:", "(?u:", "(?s-m:", "(?-i:"]
HEADS = ["(?", "(?P", "(?P<", "(?P=", "(?P>a)", "(?P\\a", "(?P<>a)", "(?P<1a>a)", "(?P<a b>c)", "(?P<€>a)", "(?P<\ud800>a)", "(?P<'\">a)",
         "(?P<a", "(?P<a\\>b>c)", "(?P=n)", "(?P=m)", "(?P=é)", "(?P=zz)", "(?P=)", "(?P=1)", "(?P=n", "(?#c)", "(?#", "(?#c", "(?#\\)", "(?#\\))",
         "(?<", "(?<a)", "(?<é)", "(?<\\a", "(?Z)", "(?é)", "(?\\a)", "(?€", "(?(", "(?()", "(?(0)a)", "(?(00)a)", "(?(1", "(?(1)a|b|c)", "(?(01)a)",
         "(?(99)a)", "(?(1073741822)a)", "(?(1073741823)a)", "(?(" + "9" * 700 + ")a)", "(?(१)a)", "(?(1é)a)", "(?(zz)a)", "(?(-1)a)", "(?=", "(?!)", "(?<=", "(?)"]
FLAGS = ["(?i)", "(?m)", "(?s)", "(?x)", "(?a)", "(?L)", "(?u)", "(?ix)", "(?au)", "(?aa)", "(?iL)", "(?La)", "(?i", "(?ia", "(?i€)", "(?ié)", "(?iz)", "(?i\\)", "(?i²)",
         "(?i1)", "(?iªa)", "(?-", "(?-)", "(?-:a)", "(?-i", "(?-i)", "(?-i:a)", "(?-é:a)", "(?-€:a)", "(?-a:b)", "(?-u:b)", "(?-L:b)", "(?i-", "(?i-)",
         "(?i-:a)", "(?i-i:a)", "(?i-m:a)", "(?i-mz:a)", "(?i-m€:a)", "(?i-ma:a)", "(?a-i:a)", "(?ims-x:a)", "(?imsx)", "(?i:", "(?L:a)", "(?u:a)", "(?a:a)",
         "(?iLu:a)", "(?ii-m:a)", "(?i-mm:a)"]
NAMES = ["n", "m", "é", "_1", "a1", "1a", "", "a b", "€", "\ud800", "é'", "a'b\"", "a\\b", "\n", "中文", "ª", "²", "·a", "a·", "\U0001F600", "\xad"]


def pat(r, depth=0):
    out = []
    for _ in range(r.choice([0, 1, 1, 2, 2, 3, 5])):
        x = r.random()
        if x < 0.28:
            out.append(r.choice(CH))
        elif x < 0.42:
            out.append(r.choice(ESCS))
        elif x < 0.52:
            out.append(r.choice(SETS))
        elif x < 0.62:
            out.append(r.choice("abcé.)") + r.choice(QUANT))
        elif x < 0.67:
            out.append(r.choice(FLAGS))
        elif x < 0.72:
            out.append(r.choice(HEADS))
        elif x < 0.78:
            out.append(r.choice(["|", "a|b", "ab|ac", "a|[bc]", "a|[^b]", "|a", "a|a|a", r"\d|a", "a||", "(?:ab)|ac", ".|.", "^a|^b", "[ab]|[bc]", "aa|aa"]))
        elif x < 0.82:
            out.append(r.choice([".", "^", "$", ".*", "^*", "$+", "(", ")", "#", " ", "# c\n", "#c"]))
        elif depth < 4:
            o = r.choice(OPENS)
            body = pat(r, depth + 1)
            if o.startswith("(?(") and r.random() < 0.6:
                body += "|" + pat(r, depth + 1)
            out.append(o + body + (")" if r.random() < 0.93 else ""))
    return "".join(out)


def good(r, depth=0):
    """Patterns that mostly parse."""
    out = []
    for _ in range(r.choice([1, 1, 2, 3])):
        x = r.random()
        if x < 0.4 or depth > 4:
            a = r.choice(["a", "b", ".", "é", r"\d", "[ab]", "[^a]", r"[\w-]", r"\n", "^", "$", " ", "ab", r"\x41", "[a-f0-9]"])
        else:
            a = r.choice(["(", "(?:", "(?>", "(?=", "(?!", "(?<=", "(?<!", "(?i:", "(?x:", "(?-x:", "(?s-m:"]) + good(r, depth + 1) + ")"
        if a not in "^$" and r.random() < 0.35:
            a += r.choice(["*", "+", "?", "*?", "+?", "??", "*+", "{2}", "{1,3}", "{2,}?", "{,4}+"])
        out.append(a)
        if r.random() < 0.15:
            out.append("|")
    return "".join(out)


def pattern(r):
    x = r.random()
    if x < 0.05:
        n = r.choice([1, 13, 14, 15, 16, 20, 40, 60])
        o = r.choice(["(", "(?:", "(?=", "(?>", "(?i:", "(?<!", "(|", "(a|", "((?#x)"])
        return o * n + r.choice(["", "a", "a*", "|"]) + ")" * r.choice([0, n, n, n - 1, n + 1])
    if x < 0.30:
        p = good(r)
        for i in range(1, 4):
            if "(" in p and r.random() < 0.3:
                p += r.choice(["\\%d" % i, "(?(%d)a|b)" % i, "(?(%d)c)" % i])
        return p
    if x < 0.45:
        g = r.choice(["(?P<n>a)", "(?P<n>a)(?P<é>b*)", "(a)(b)", "(?P<n>)(?P<n>)", "((?P<m>a)|b)"])
        return g + pat(r, 2) + r.choice([r"\1", r"\2", "(?P=n)", "(?P=é)", "(?(n)a|b)", r"(?<=\1)", r"(?<=(a)\1)", r"(?<=(a)\3)", "(?<=(?P=n))",
                                         "(?<=(?P<z>a)(?P=z))", r"(a\1)", r"(a\3)", "(?P<q>(?P=q))", "(?<=(?(1)a|b))", "(?<=(?P<z>.)(?(z)a|b))", "(?P<z>(?(z)a|b))"]) + pat(r, 3)
    if x < 0.55:
        return r.choice(["(?x)", "(?x) ", "(?i)", "(?ax)", "(?s)(?x)"]) + pat(r)
    if x < 0.62:
        return pat(r) + "\n" + pat(r) + r.choice(["", "\n", "(", ")", "\\"])
    if x < 0.70:
        return r.choice(ESCS) + r.choice(CH + ["\\", ""]) + r.choice(["", "a", "\\"])
    if x < 0.76:
        return r.choice(SETS) + r.choice(CH + [""])
    return pat(r)


def cps(s):
    return [ord(c) for c in s] if isinstance(s, str) else list(s)


def txt(c):
    return "".join(map(chr, c))


def src(r, s, other=0.004):
    if r.random() < other:
        return {"k": "other", "s": cps(r.choice(["int", "NoneType", "list"]))}
    if r.random() < 0.72:
        return {"k": "str", "s": cps(s)}
    return {"k": r.choice(["bytes", "bytes", "bytearray"]), "s": [ord(c) & 0xff for c in s]}


def mk(j):
    s = j["s"]
    if j["k"] == "str":
        return txt(s)
    if j["k"] == "other":
        return {"int": 5, "NoneType": None, "list": []}[txt(s)]
    return {"bytes": bytes, "bytearray": bytearray}[j["k"]](s)


def names(s):
    t, out = txt(s), []
    for i in range(len(t)):
        if t.startswith("N{", i):
            for k in range(i + 2, len(t)):
                if t[k] == "}":
                    n = t[i + 2:k]
                    try:
                        v = cps(unicodedata.lookup(n))
                    except KeyError:
                        v = "key"
                    except ValueError:
                        v = "value"
                    out.append([cps(n), v])
    return out


def state(r):
    n = r.choice([1, 1, 2, 3, 4])
    gw = [None] + [r.choice([None, [1, 1], [0, 3], [2, 1 << 64]]) for _ in range(n - 1)]
    gd = [[cps(x), i] for i, x in enumerate(r.sample(["n", "m", "é", "z"], 4), 1) if i < n and r.random() < 0.7]
    return {"flags": r.choice([0, 0, 2, 64, 256]), "gd": gd, "gw": gw, "lb": r.choice([None, None, 1, 2, 3]),
            "grp": [[k, r.randrange(9)] for k in r.sample([1, 2, 5], r.choice([0, 0, 1, 2]))]}


def mk_state(j):
    s = P.State()
    s.flags = j["flags"]
    s.groupdict = {txt(k): v for k, v in j["gd"]}
    s.groupwidths = [None if w is None else tuple(w) for w in j["gw"]]
    s.lookbehindgroups = j["lb"]
    s.grouprefpos = {k: v for k, v in j["grp"]}
    return s


def enc_state(s):
    return {"flags": int(s.flags), "gd": [[cps(k), v] for k, v in s.groupdict.items()],
            "gw": [None if w is None else [int(x) for x in w] for w in s.groupwidths], "lb": s.lookbehindgroups,
            "grp": [[k, v] for k, v in s.grouprefpos.items()]}


def enc_exc(e, source=None):
    if isinstance(e, P.error):
        if e.pattern is not None:
            assert e.pattern is source
        return {"e": "PatternError", "msg": cps(e.msg), "pattern": e.pattern is not None, "pos": e.pos,
                "line": None if e.lineno is None else [e.lineno, e.colno], "tail": str(e)[len(e.msg):]}
    return {"e": type(e).__name__, "msg": cps(str(e.args[0]) if e.args else "")}


@contextlib.contextmanager
def env(c, log):
    def fake(msg, category=None, stacklevel=1):
        assert category is FutureWarning
        log.append([cps(msg), stacklevel])
        if c["werr"]:
            raise category(msg)
    old, oldd = warnings.warn, sys.get_int_max_str_digits()
    warnings.warn = fake
    sys.set_int_max_str_digits(c["maxd"])
    try:
        yield
    finally:
        warnings.warn = old
        sys.set_int_max_str_digits(oldd)


def sub_tree(r, d=0):
    items = []
    for _ in range(r.choice([0, 1, 1, 2, 3])):
        k = r.choice(["unit", "unit", "other", "gref", "succ", "rep", "br", "sub", "atom", "gex"] if d < 3 else ["unit", "unit", "other", "gref"])
        if k == "succ" and r.random() < 0.6:
            k = "unit"
        if k in ("atom", "sub"):
            items.append([k, sub_tree(r, d + 1)])
        elif k == "rep":
            items.append([k, 0, r.choice([0, 1, 2, 4294967294]), r.choice([0, 1, 3, 4294967294, 4294967295]), sub_tree(r, d + 1)])
        elif k == "br":
            items.append([k, [sub_tree(r, d + 1) for _ in range(r.choice([0, 1, 2, 3]))]])
        elif k == "gex":
            items.append([k, sub_tree(r, d + 1), r.choice([None, 1]) and sub_tree(r, d + 1)])
        elif k == "gref":
            items.append([k, r.choice([1, 1, 2, 2, 3, 0, 9]) if r.random() < 0.5 else 1])
        else:
            items.append([k, r.randrange(5)])
    return {"w": r.choice([None] * 9 + [[7, 9]]), "d": items}


def mk_sub(st, j):
    data = []
    for it in j["d"]:
        k = it[0]
        if k == "unit":
            data.append((UNITS[it[1]], None))
        elif k == "other":
            data.append((OTHERS[it[1]], None))
        elif k == "gref":
            data.append((C.GROUPREF, it[1]))
        elif k == "succ":
            data.append((C.SUCCESS, None))
        elif k == "atom":
            data.append((C.ATOMIC_GROUP, mk_sub(st, it[1])))
        elif k == "sub":
            data.append((C.SUBPATTERN, (1, 0, 0, mk_sub(st, it[1]))))
        elif k == "rep":
            data.append((REPS[it[2] % 3], (it[2], it[3], mk_sub(st, it[4]))))
        elif k == "br":
            data.append((C.BRANCH, (None, [mk_sub(st, x) for x in it[1]])))
        elif k == "gex":
            data.append((C.GROUPREF_EXISTS, (1, mk_sub(st, it[1]), None if it[2] is None else mk_sub(st, it[2]))))
    p = P.SubPattern(st, data)
    p.width = None if j["w"] is None else tuple(j["w"])
    return p


def gen(r, re_nodes):
    base = {"mod": "textlibs", "werr": r.random() < 0.1, "maxd": r.choice([4300, 4300, 640, 0])}
    x = r.random()
    if x < 0.62:
        s = src(r, pattern(r))
        flags = r.choice([0, 0, 0, 0, 64, 64, 128, 128, 2, 256, 32, 4, 260, 288, 36, 192])
        return base | {"fn": "re.psr", "src": s, "flags": flags, "state": state(r) if r.random() < 0.12 else None, "names": names(s["s"])}
    if x < 0.74:
        t = "".join(r.choice([r.choice(CH), r.choice(ESCS), r"\g<1>", r"\g<0>", r"\g<n>", r"\g<é>", r"\g<zz>", r"\g<", r"\g", r"\g<>", r"\g<1", r"\g<1a>", r"\g<01>",
                              r"\g<99>", r"\g<1073741823>", r"\g<1073741822>", "\\g<" + "9" * 700 + ">", "\\g<१>", "\\g<\ud800>", "\\g<a\\>b>", r"\1", r"\2", r"\00", r"\0", r"\377", "\\"])
                    for _ in range(r.choice([0, 1, 1, 2, 3, 4])))
        g = r.choice([0, 1, 2, 12, 99])
        return base | {"fn": "re.ptpl", "src": src(r, t), "groups": g, "gi": [[cps(n), i] for i, n in enumerate(["n", "é"], 1) if i <= g], "names": []}
    if x < 0.90:
        s = src(r, r.choice([pattern, lambda r: r.choice(ESCS) + r.choice(CH + ESCS + ["\\"]), lambda r: r.choice(FLAGS)[2:] + r.choice(CH + ["\\"])])(r))
        n = len(s["s"])
        ops = []
        for _ in range(r.choice([1, 2, 4, 7])):
            k = r.choice(["seek", "next", "get", "match", "while", "until", "error", "cgn", "cesc", "esc", "esc", "cesc", "flags", "flags", "open", "close", "check", "clb", "uniq", "fix"])
            ops.append([k] + {
                "seek": lambda: [r.choice([0, 0, 1, 2, n, n + 1, r.randrange(n + 1)])],
                "match": lambda: [r.choice(s["s"] or [97]) if r.random() < 0.7 else 97],
                "while": lambda: [r.choice([0, 1, 2, 4, 8]), r.choice(["hex", "oct", "dig", "x"])],
                "until": lambda: [r.choice(s["s"] or [97]), cps(r.choice(["group name", "character name"]))],
                "error": lambda: [cps(r.choice(["m", "é€\U0001F600\ud800\x7f\x80\xff", "bad \u0100"])), r.choice([0, 1, 2, -1])],
                "cgn": lambda: [cps(r.choice(NAMES)), r.choice([0, 1, 3])],
                "open": lambda: [None if r.random() < 0.4 else cps(r.choice(["n", "m", "é", "z", "é'", "\ud800"]))],
                "close": lambda: [r.choice([0, 1, 2, 3, 9]), None],
                "check": lambda: [r.randrange(6)], "clb": lambda: [r.randrange(6)],
                "uniq": lambda: [[r.randrange(5) for _ in range(r.randrange(9))]],
                "fix": lambda: [r.random() < 0.5, r.choice([0, 4, 32, 256, 36, 260, 288, 292, 2, 66])],
            }.get(k, lambda: [])())
            if k == "close":
                while True:
                    try:
                        with warnings.catch_warnings():
                            warnings.simplefilter("ignore")
                            ops[-1][2] = re_nodes(P.parse(good(r)))
                        break
                    except Exception:
                        pass
        # start inside the text as often as at its start
        if n and r.random() < 0.5:
            ops.insert(0, ["seek", r.randrange(n)])
        return base | {"fn": "re.unit", "src": s, "ops": ops, "state": state(r), "names": names(s["s"])}
    if x < 0.97:
        return base | {"fn": "re.width", "gw": state(r)["gw"], "sub": sub_tree(r)}
    ops, n = [], 0
    for _ in range(r.randrange(1, 9)):
        k = r.choice(["new", "new", "app", "slice", "int"]) if n else "new"
        if k == "new":
            ops.append(["new", r.randrange(3), r.choice([None, None, 0, 1])])
            n += 1
        elif k == "app":
            ops.append(["app", r.randrange(n), r.randrange(100, 200)])
        elif k == "slice":
            b = [None, None, 0, 1, -1, -2, 5, -9, 2]
            ops.append(["slice", r.randrange(n), r.choice(b), r.choice(b)])
            n += 1
        else:
            ops.append(["int", r.randrange(n), r.choice([0, 1, -1, 2, -2, 5, -9])])
    return base | {"fn": "re.sp", "lists": [[r.randrange(9) for _ in range(r.randrange(4))] for _ in range(2)], "ops": ops}


def run(c, re_nodes):
    fn = c["fn"]
    if fn == "re.psr":
        s, log = mk(c["src"]), []
        with env(c, log):
            out = io.StringIO()
            try:
                st = None if c["state"] is None else mk_state(c["state"])
                with contextlib.redirect_stdout(out):
                    p = P.parse(s, c["flags"], st)
                assert st is None or p.state is st
                try:
                    w = list(p.getwidth())
                except Exception as e:
                    w = enc_exc(e, s)
                res = {"p": re_nodes(p), "gs": enc_state(p.state), "printed": cps(out.getvalue()), "width": w}
            except Exception as e:
                res = enc_exc(e, s)
        return {"ok": {"res": res, "log": log}}
    if fn == "re.ptpl":
        s, log = mk(c["src"]), []

        class Pat:
            groups = c["groups"]
            groupindex = {txt(k): v for k, v in c["gi"]}
        with env(c, log):
            try:
                r = P.parse_template(s, Pat)
                assert all(isinstance(x, (int, str if isinstance(s, str) else bytes)) for x in r)
                res = [{"g": x} if isinstance(x, int) else cps(x) for x in r]
            except Exception as e:
                res = enc_exc(e, s)
        return {"ok": res}
    if fn == "re.width":
        st = P.State()
        st.groupwidths = [None if w is None else tuple(w) for w in c["gw"]]
        p = mk_sub(st, c["sub"])
        try:
            w = list(p.getwidth())
        except Exception as e:
            w = enc_exc(e)
        return {"ok": [w, None if p.width is None else list(p.width)]}
    if fn == "re.sp":
        lists, objs, out = [list(x) for x in c["lists"]], [], []
        for op in c["ops"]:
            if op[0] == "new":
                objs.append(P.SubPattern(op[1]) if op[2] is None else P.SubPattern(op[1], lists[op[2]]))
            elif op[0] == "app":
                objs[op[1]].append(op[2])
            elif op[0] == "slice":
                objs.append(objs[op[1]][op[2]:op[3]])
            else:
                try:
                    out.append(objs[op[1]][op[2]])
                except IndexError as e:
                    out.append(enc_exc(e))
        return {"ok": [out, [[o.state, o.data, o.width] for o in objs]]}
    s, log = mk(c["src"]), []

    def tk(t):
        return [t.index, None if t.next is None else cps(t.next), t.pos, t.tell()]
    with env(c, log):
        try:
            t = P.Tokenizer(s)
        except Exception as e:
            return {"ok": enc_exc(e, s)}
        st = mk_state(c["state"])
        out = [tk(t)]
        sets = {"hex": P.HEXDIGITS, "oct": P.OCTDIGITS, "dig": P.DIGITS, "x": frozenset("a\\")}

        def one(op):
            k = op[0]
            if k == "seek":
                t.seek(op[1])
                return True
            if k == "next":
                t._Tokenizer__next()
                return True
            if k == "get":
                v = t.get()
                return None if v is None else cps(v)
            if k == "match":
                return t.match(chr(op[1]))
            if k == "while":
                return cps(t.getwhile(op[1], sets[op[2]]))
            if k == "until":
                return cps(t.getuntil(chr(op[1]), txt(op[2])))
            if k == "error":
                raise t.error(txt(op[1]), op[2])
            if k == "cgn":
                t.checkgroupname(txt(op[1]), op[2])
                return True
            if k in ("cesc", "esc"):
                e = t.get()
                if e is None or e[0] != "\\":
                    return None
                code = P._class_escape(t, e) if k == "cesc" else P._escape(t, e, st)
                return re_nodes([code])[0]
            if k == "flags":
                e = t.get()
                if e is None or not (e in P.FLAGS or e == "-"):
                    return None
                f = P._parse_flags(t, st, e)
                return None if f is None else list(f)
            if k == "open":
                return st.opengroup(None if op[1] is None else txt(op[1]))
            if k == "close":
                st.closegroup(op[1], dec_nodes(st, op[2]))
                return True
            if k == "check":
                return st.checkgroup(op[1])
            if k == "clb":
                st.checklookbehindgroup(op[1], t)
                return True
            if k == "uniq":
                return P._uniq(op[1])
            if k == "fix":
                return int(P.fix_flags("" if op[1] else b"", op[2]))
        for op in c["ops"]:
            try:
                v = one(op)
            except Exception as e:
                v = enc_exc(e, s)
            out.append([v, tk(t), enc_state(st)])
    return {"ok": out}


def dec_nodes(st, nodes):
    """The tree of `re_nodes`, as far as `getwidth` reads it."""
    data = []
    for n in nodes:
        k = n[0]
        sp = lambda x: dec_nodes(st, x)
        if k in ("lit", "nlit", "any", "in"):
            data.append((C.LITERAL, 0))
        elif k in ("at", "as", "nas", "fail"):
            data.append((C.AT, 0))
        elif k == "gref":
            data.append((C.GROUPREF, n[1]))
        elif k == "gex":
            data.append((C.GROUPREF_EXISTS, (n[1], sp(n[2]), None if n[3] is None else sp(n[3]))))
        elif k == "br":
            data.append((C.BRANCH, (None, [sp(x) for x in n[1]])))
        elif k == "sub":
            data.append((C.SUBPATTERN, (n[1], n[2], n[3], sp(n[4]))))
        elif k == "rep":
            data.append((C.MAX_REPEAT, (n[2], n[3], sp(n[4]))))
        elif k == "atom":
            data.append((C.ATOMIC_GROUP, sp(n[1])))
    return P.SubPattern(st, data)
