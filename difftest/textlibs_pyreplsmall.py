"""Differential test of the small files of Lib/_pyrepl: keymap.py, input.py, trace.py, utils.py and content.py.

    python3 difftest/textlibs_pyreplsmall.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the event, the token, the match, the theme, the file of the trace, unicodedata and the classes that are called are stand-ins that write down what is asked of them and give or raise something made at random; so are the functions of these files where another one calls them, unless the model runs its own mirror of them. No terminal is used.
"""

import sys
import types

from _pyrepl import content, input as inp, keymap, trace as tr, utils

import common
import textlibs_interps as I
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"parse_keys": .05, "unicodedata.combining": .05}
BAD = [ValueError, KeyboardInterrupt, AttributeError]
U.ERR.extend([keymap.KeySpecError])
K = inp.KeymapTranslator


def a_list(l):
    """A list that the module makes and hands on is a list and no tuple"""
    w = C.LAST[0]
    if type(l) is list and getattr(w, "op", None) == "PK.push" and id(l) not in U.NEW and id(l) not in U.OLD and id(l) not in w.mine:
        U.NEW[id(l)] = len(w.log), 0, l     # a list in a tuple that goes to self.results
    return T.before(l) if id(l) in U.NEW or id(l) in U.OLD else {"d": {"d": [U.val(v) for v in l]}}


class Stack(list):
    """The list self.stack: a key that is put on it is written down"""
    append = lambda self, k: C.LAST[0].call("list.append", (self, k))


def made(f):
    """f, whose answer is a list or a tuple with a list in front that it made before any call"""
    def g(*a):
        r = f(*a)
        l = r[0] if type(r) is tuple else r
        U.NEW[id(l)] = 0, 0, l
        return r
    return g


T.VALUES[list] = T.VALUES[Stack] = a_list


class Line(str):
    """A text whose format() is asked"""
    format = lambda self, *a, **k: C.LAST[0].call("str.format", (str(self), *a), k, r_("text", "", "é\n", "{"), [KeyError, IndexError, ValueError])


class Ref(X):
    """The class StyleRef"""


Ref.__name__ = Ref.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    new = [(inp, "isinstance", lambda o, c: w.call("isinstance", (o, c), {}, boolish, [TypeError]) if isinstance(o, X) else isinstance(o, c)), (inp, "print", fn("print", None, [OSError])), (inp, "deque", fn("deque", X, [])),
           (inp, "unicodedata", NS(category=fn("unicodedata.category", r_("Cc", "Lu", "C", "Ll", X), [TypeError]))),
           (utils, "_colorize", NS(get_theme=fn("_colorize.get_theme", lambda w: X(w, {"syntax": some}), [TypeError])))]
    if w.op == "PK.init":
        new += [(keymap, "parse_keys", fn("parse_keys", lambda w: known(w.rng.choice([["a"], ["b"], ["a", "b"], [], ["\x1b", "é"]])), [keymap.KeySpecError, IndexError])), (keymap, "compile_keymap", fn("compile_keymap", X, [keymap.KeySpecError]))]
    if w.op == "PK.width":
        new += [(utils, "unicodedata", NS(combining=fn("unicodedata.combining", r_(0, 0, 0, 230, 1), [TypeError]), category=fn("unicodedata.category", r_("Lo", "Cf", "Cf", "Mn", "Cc"), [TypeError]), east_asian_width=fn("unicodedata.east_asian_width", r_("N", "Na", "W", "F", "H", "A", "W"), [TypeError])))]
    if w.op == "PK.len":
        new += [(utils, "str_width", fn("str_width", r_(0, 1, 1, 1, 2), [TypeError]))]
    if w.op.startswith("PK.c."):
        ref = fn("StyleRef", X, [TypeError])
        styled = lambda w: known([X(w, {"text": r_("a", "^A", "é"), "width": r_(0, 1, 2), "tag": r_(None, "keyword", "", "op", X)}) for _ in range(w.rng.randrange(5))])
        new += [(content, n, fn(n, g, e)) for n, g, e in [("wlen", r_(0, 1, 4, 12), BAD), ("ContentFragment", X, [TypeError, StopIteration]), ("PromptContent", X, [TypeError]), ("iter_display_chars", styled, BAD + [StopIteration])]]
        new += [(content, "THEME", fn("THEME", X, [ValueError])), (content, "StyleRef", Both(ref, fn("StyleRef.from_tag", X, [TypeError, StopIteration])))]
    return V.Both(P.out(w), Patch(*new))


class Both:
    def __init__(self, f, from_tag):
        self.f, self.from_tag = f, from_tag

    def __call__(self, *a, **k):
        return self.f(*a, **k)


def add(n, f, *fixed, **k):
    n = "PK." + n

    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


GOOD = ["\\C-", "\\c-", "\\M-", "\\m-", "\\<up>", "\\<Tab>", "\\<left>", "\\<RIGHT>", "\\<page down>", "\\<f1>", "\\x41", "\\X0g", "\\x1b", "\\101", "\\001", "\\0330", "\\e", "\\E", "\\n", "\\\\", "a", "é", "\\'", '\\"', "b", "-", ">", " ", "xy", "A"]
ODD = ["\\<nope>", "\\<x", "\\<>", "\\xzz", "\\x", "\\777", "\\8", "\\1", "\\\u00b2", "\\\u0663\u0661", "\\1_2", "\\x-1", "\\x+a", "\\x a", "\\q", "\\", "\\\u0130", "\\C", "\\Cx", "\\M", "\\M'", "\\d", "\\1-1", "\\<\u0130>", "\u0130", "\\\u212a"]
text = lambda w: "".join(w.rng.choice(ODD if w.rng.random() < .12 else GOOD) for _ in range(w.rng.randrange(5)))
add("keys", made(keymap.parse_keys), most(text, r_(None, 5, (), b"", 1.5, True, "")), weight=5)
add("single", made(keymap._parse_single_key_sequence), text, r_(0, 0, 0, 0, 0, 1, 2, -1, -3, 5, 40, -40, 2 ** 70), weight=5)

add("push0", inp.InputTranslator.push, some, some)
add("get0", inp.InputTranslator.get, some)
add("empty0", inp.InputTranslator.empty, some)
spec = lambda w: ("\\C-a", w.rng.choice(["left", "right", X(w)]))
add("init", K.__init__, X, most(lambda w: known([spec(w) for _ in range(w.rng.randrange(5))]), r_(None, (1,), ((1, 2, 3),), (), 5)), **opt(verbose=r_(False, True, 1, X), invalid_cls=some, character_cls=some), weight=3)
table = lambda w: X(w, {"get": meth(r_(None, None, "left", X, {}, {"a": 1}, {"b": "x"}, 5, ""), [TypeError])})
me = lambda w: X(w, {"verbose": r_(False, False, True, X), "k": table, "ck": table, "stack": r_(lambda w: Stack(), lambda w: Stack(), lambda w: Stack(["\x1b"]), X), "results": most(lambda w: X(w, {"append": meth(None), "popleft": meth(some, [IndexError])}), lambda w: None), "invalid_cls": some, "character_cls": some})
event = lambda w: X(w, {"data": most(r_("a", "a", "é", "\x01", "up", "ab", ""), r_(None, 5, X, (), b"a"))})
add("push", K.push, me, event, weight=5)
add("get", K.get, me)
add("empty", K.empty, me)


def traced(f, line, a, k):
    with Patch((tr, "trace_file", f)):
        return tr.trace(Line(line) if isinstance(line, str) else line, *a, **k)


words = r_({}, {}, {"s": 1}, {"a": None, "b": "x"})
add("trace", traced, most(lambda w: X(w, {"write": meth(r_(5, None), [OSError, ValueError]), "flush": meth(None, [OSError])}), lambda w: None), most(r_("x", "a {s}", ""), r_(lambda w: X(w, {"format": meth(r_("t", X), [KeyError])}), None, 5)), r_((), (), (1,), ("a", X)), words, weight=2)
long = r_("x" * 60, "x" * 61, "é'" * 40, "", "abc", "\n" * 70)
add("short", tr.trace_text, most(long, r_(None, 5, b"ab" * 40, (1, 2), lambda w: known([1, 2, 3]), 1.5)), **opt(limit=most(r_(60, 0, 2, 3, 5), r_(-1, -2, -100, None, True, "a", 2 ** 70, lambda w: flt(w, 1.5)))), weight=2)

klass = lambda w: X(w, {}, some)
add("theme", lambda k: utils.THEME(**k), words)
pair = r_((0, 1), (3, 7), (-1, -1), (5, 5))
add("fromre", utils.Span.from_re.__func__, klass, lambda w: X(w, {"span": meth(pair, [IndexError])}), r_(0, 1, "name", None))
place = lambda w: (w.rng.choice([1, 1, 2, 3, 3, 0, -1, 7]), w.rng.randrange(9))
token = lambda w: X(w, {"type": r_(60, 60, 63, 1, 54, 59, 61), "string": r_("a", "{", "x}", "}}", "", "{x", "é{"), "start": place, "end": place})
add("fromtoken", utils.Span.from_token.__func__, klass, token, r_(lambda w: known([0, 5, 12]), lambda w: known([0, 5, 12, 20]), lambda w: known([0]), lambda w: known([])), weight=2)
char = most(r_("a", "\x00", "\x1f", "\x1b", " ", "\x7f", "\x7e", "é", "\x80"), r_("", "ab", None, 5, (), 1.5, "中"))
add("control", utils._ascii_control_repr, char, weight=2)


def width(p):
    """str_width() with an answer in its cache, or with none"""
    c, kept = p
    M = utils.unicodedata
    utils.str_width.cache_clear()
    if kept is not None:
        with Patch((utils, "unicodedata", NS(combining=lambda c: kept == 0, category=lambda c: "Lo", east_asian_width=lambda c: "W" if kept == 2 else "N"))):
            assert utils.str_width(c) == kept
    try:
        return utils.str_width(c)
    finally:
        utils.str_width.cache_clear()


wide = lambda w: (w.rng.choice(["é", "中", "\xad", "\u200d", "\x80", "\u0301", "\uff21"]), w.rng.choice([None, None, None, None, 0, 1, 2])) if w.rng.random() < .8 else (w.rng.choice(["a", "\x7f", "\x00"]), w.rng.choice([None, 1])) if w.rng.random() < .8 else (w.rng.choice(["", "ab", None, 5]), None)
add("width", width, wide, weight=3)
PIECES = ["a", "é", "\x1a", "\x1b[0m", "\x1b[1;34m", "\x1b[", "\x1b", "[", "\x1b[ ?@A", "\x1b[~", "\x1b[é", "m", "\x1b[3\x1b[0m", ";", "0", "\x1b[\x7f"]
add("len", utils.wlen, lambda w: "".join(w.rng.choice(PIECES) for _ in range(w.rng.choice([0, 1, 1, 2, 3, 4]))), weight=3)
MARKS = ["\x01", "\x02", "\x01", "\x02", "a", "é", "\n", ">>> ", "\x01\x1b[0m\x02", "..."]
marked = lambda w: "".join(w.rng.choice(MARKS) for _ in range(w.rng.randrange(7)))
add("unbracket", utils.unbracket, marked, **opt(including_content=r_(True, True, False, X, None, 1)), weight=3)
add("fromtag", utils.StyleRef.from_tag.__func__, klass, some, **opt(sgr=r_("", "\x1b[0m", X)))
add("fromsgr", utils.StyleRef.from_sgr.__func__, klass, r_("", "\x1b[0m", None, X))
add("isplain", utils.StyleRef.is_plain.fget, lambda w: X(w, {"tag": r_(None, None, "", "op", X), "sgr": r_("", "", "x", X, None)}))

add("c.online", content.SourceLine.cursor_on_line.fget, lambda w: X(w, {"cursor_index": r_(None, 0, 5, False, X)}))
add("c.prompt", content.process_prompt, marked, weight=3)
add("c.body", content.build_body_fragments, r_("a", "", "ab"), r_(None, None, (), lambda w: known([]), X), r_(0, 5), weight=3)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
