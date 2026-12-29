"""Differential test of Lib/doctest.py.

    python3 difftest/textlibs_doctest.py --cases 20000 --seed 1

The real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute (the World of textlibs_pdbout.py). The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments, have the same outcome and leave the same attributes."""

import collections
import doctest as D
import pdb
import sys
import types
import unittest
import warnings

import common
import textlibs_pdbout as P
from textlibs_pdbout import LEFT, Left, Obj, Patch, given

SEEN = collections.Counter()
INT = [0, 1, 2, 3, 7, -1, 10 ** 4299, 10 ** 4300, -10 ** 4300]
base_val = P.val
MINE = (D._SpoofOut, D.TestResults, D.DocTest, D.DocTestRunner, D.DocTestCase, D._TestClass)


class Globals:
    """Stands for what globals() of doctest gives"""


class Tup(tuple):
    """A tuple that the model has to tell from a list"""
    mark = "tuple"

    def of(w, *members):
        t = Tup(members)
        t.w = w
        return t

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))


def module(name, lack=.04, rng=None, **attrs):
    """A real module object with these attributes, now and then without one of them"""
    m = types.ModuleType(name)
    vars(m).clear()
    m.__name__ = name
    for n, v in attrs.items():
        if rng is None or rng.random() >= lack:
            setattr(m, n, v)
    return m


def val(x):
    if type(x) is Tup:
        return [{"m": "tuple"}, *(val(v) for v in x)]
    if x is Globals:
        return {"m": "globals"}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if "mark" in vars(type(x)):
        return {"m": type(x).mark}
    if type(x) is Marked:
        return {"m": x.mark}
    if type(x) is D.DocTestParser:
        return {"m": "parser"}
    if isinstance(x, MINE):
        return {"m": "self"}
    if type(x) is D.Example:
        return [val(v) for v in (x.source, x.want, x.exc_msg, x.lineno, x.indent, x.options)]
    if isinstance(x, (list, tuple, type({}.keys()))):
        return [val(v) for v in x]
    if type(x) is int and abs(x) >= 10 ** 100:
        return {"i": "-+"[x > 0] + "%x" % abs(x)}
    return base_val(x)


P.val = val


class Ob(Obj):
    """An object whose attributes, methods and texts are calls"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w, self.gives = w, {}

    def __getattr__(self, n):
        if n in ("n", "w", "gives"):
            raise AttributeError(n)
        if n in METHODS:
            return lambda *a, **k: self.w.call(n, (self, *a), k, METHODS[n])
        return self.w.call("getattr", (self, n), {}, self.gives.get(n, Ob), [AttributeError])

    def __format__(self, spec):
        return self.w.call("format", (self,), {}, lambda w: P.word(w.rng))

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))

    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, Ob)

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, None if c is None else c.__name__))


METHODS = {"get_data": None, "read": P.anystr, "getvalue": P.anystr}


def thing(w):
    """A value of any kind"""
    return w.rng.choice([None, True, False, *INT, "", "x", "é'\n", Ob(w), Ob(w), Ob(w)])


def pieces(rng, words, n=6):
    return "".join(rng.choice(words) for _ in range(rng.randrange(n)))


def names_of(w, *more):
    return w.rng.choice(["", "x", "SKIP", "ELLIPSIS", "é", "a b", *more])


# Each function gives (args, holder, names, run, attributes): holder has the attributes that the model gets, names are those that are compared.
def op_register(w):
    r = w.rng
    flags = dict(D.OPTIONFLAGS_BY_NAME) if r.random() < .4 else {n: 1 << i for i, n in enumerate(r.sample(["a", "x", "SKIP", "", "é"], r.randrange(5)))}
    if r.random() < .2 and flags:  # a flag that was taken out: the next number is there twice
        del flags[r.choice(list(flags))]
    name = names_of(w, "FAIL_FAST", *flags)

    def run():
        now = dict(flags)
        with Patch((D, "OPTIONFLAGS_BY_NAME", now)):
            f = D.register_optionflag(name)
        return f, now
    return [name, dict(flags)], None, [], run


class Feature(Obj):
    def __init__(self, w, flag):
        super().__init__(w.obj().n)
        self.compiler_flag = flag


def op_future(w):
    r = w.rng
    real = D.__future__
    names = real.all_feature_names if r.random() < .7 else ["a", "b", "x"]
    features = {n: Feature(w, getattr(real, n).compiler_flag if hasattr(real, n) and r.random() < .8 else r.choice([0, 1, 3, 1 << 40])) for n in names}
    globs = {n: r.choice([f, f, None, features[r.choice(names)], w.obj()]) for n, f in features.items() if r.random() < .6}
    globs |= {k: r.choice([r.choice(list(features.values())), 1]) for k in ("y", "print_function_") if r.random() < .3}

    def run():
        with Patch((D, "__future__", types.SimpleNamespace(all_feature_names=list(names), **features))):
            return D._extract_future_flags(globs)
    return [[[n, f, f.compiler_flag] for n, f in features.items()], globs], None, [], run


LINE = ["a", "b c", " ", "\n", "\n", "\t", "\r", "\\1", "\x0b", "\u2028", "é", "  x\n", "\r\n"]


def op_indent(w):
    s = pieces(w.rng, LINE, 9)
    left, f = given(w, "indent", some=lambda w, n: w.rng.choice([0, 1, 4, 7, -1, True and 2]))
    return Left([s], *left), None, [], lambda: f(D._indent, s)


def op_comment(w):
    s = pieces(w.rng, LINE + ["#", "\xa0", "\x1c", "\u200b"], 7)
    return [s], None, [], lambda: D._comment_line(s)


def op_details(w):
    s = pieces(w.rng, ["a", "Err", ".", ".", ":", "\n", " ", ": ", "foo.bar", "é", "\r"], 9)
    return [s], None, [], lambda: D._strip_exception_details(s)


def op_ellipsis(w):
    r = w.rng
    want = pieces(r, ["...", "...", ".", "..", "a", "ab", "b", "\n", "aa"], 8)
    got = "".join(pieces(r, ["a", "b", ".", "ab", "...", "\n"], 4) if c == "\0" else c for c in want.replace("...", "\0")) if r.random() < .7 else pieces(r, ["a", "b", ".", "ab", "\n"], 8)
    if r.random() < .3 and got:
        i = r.randrange(len(got))
        got = got[:i] + got[i + 1:]
    return [want, got], None, [], lambda: D._ellipsis_match(want, got)


BASE = D.TestResults.__mro__[1]


def op_resultsNew(w):
    a = [w.rng.choice([D.TestResults, type("Sub", (D.TestResults,), {})]), thing(w), thing(w)]
    left, f = given(w, "skipped", some=lambda w, n: thing(w))

    with_new = staticmethod(w.fn("super().__new__", P.Reader))

    def run():
        with Patch((BASE, "__new__", with_new)):
            if left[0] is LEFT:
                return D.TestResults.__new__(*a)
            return D.TestResults.__new__(*a, skipped=left[0])
    return Left(a, *left), None, [], run


def op_resultsRepr(w):
    f, a, s = thing(w), thing(w), w.rng.choice([thing(w), Ob(w), 3])
    t = D.TestResults(f, a, skipped=s)
    attrs = [["self.failed", val(f)], ["self.attempted", val(a)], ["self.skipped", val(s)]]
    if w.rng.random() < .05:
        del t.skipped
        attrs.pop()

    def run():
        with Patch((BASE, "__repr__", lambda self: w.call("super().__repr__", (), {}, P.anystr))):
            return D.TestResults.__repr__(t)
    return [], None, [], run, attrs


def op_nItems(w):
    n = w.rng.choice([0, 1, 1, 2, 3, 11])
    x = w.rng.choice([[None] * n, {str(i): i for i in range(n)}])
    return [x], None, [], lambda: D._n_items(x)


class Modules:
    def __init__(self, w):
        self.w = w

    def __getitem__(self, k):
        return self.w.call("sys.modules[]", (k,), {}, None, [KeyError])


class Frame(Ob):
    @property
    def f_globals(self):
        return FrameGlobals(self)


class FrameGlobals:
    def __init__(self, f):
        self.f = f

    def __getitem__(self, k):
        return self.f.w.call("f_globals[%r]" % k, (self.f,), {}, None, [KeyError])


def op_normalize(w):
    r = w.rng
    w.bad = r.choice([.05, .3, .5])
    m = r.choice([None, None, None, "x", "a.b", "", 5, True, [], w.obj()])
    left, f = given(w, "depth", some=lambda w, n: r.choice([0, 1, 2, 3, -1, None]))
    system = types.SimpleNamespace(modules=Modules(w), _getframemodulename=w.fn("sys._getframemodulename", lambda w: r.choice(["m", None]), [AttributeError, ValueError]), _getframe=w.fn("sys._getframe", Frame, [ValueError]))
    ismodule = w.fn("inspect.ismodule", lambda w: r.random() < .1)
    importer = lambda name, g, l, fl: w.call("__import__", (name, Globals if g is D.__dict__ else None, dict(l), fl), {}, None, [ImportError])

    def run():
        with Patch((D, "sys", system), (D, "inspect", types.SimpleNamespace(ismodule=ismodule)), (D, "__import__", importer)):
            return f(D._normalize_module, m)
    return Left([m], *left), None, [], run


def op_load(w):
    r = w.rng
    w.bad = r.choice([0, .05, .15])
    a = [r.choice(["f.txt", ""]), r.choice([None, "p", Ob(w)]), r.choice([True, True, True, False, 0, "x", None]), r.choice([None, "utf-8"])]
    spec = lambda w: r.choice([None, Ob(w), Ob(w)])

    def package(w):
        p = Ob(w)
        p.gives = {"__spec__": Ob}
        return p
    maker = lambda n: w.fn(n, Ob)

    def run():
        with Patch((D, "_normalize_module", w.fn("_normalize_module", package)), (D, "_module_relative_path", w.fn("_module_relative_path", lambda w: "/d/f.txt")), (D, "getattr", w.fn("getattr", spec)),
                   (D, "hasattr", lambda o, n: w.call("hasattr", (o, n), {}, lambda w: isinstance(o, Ob) and r.random() < .7)), (D, "BytesIO", maker("BytesIO")), (D, "TextIOWrapper", maker("TextIOWrapper")), (D, "open", w.fn("open", Ob, [OSError]))):
            return D._load_testfile(*a)
    return a, None, [], run


def op_traceback(w):
    a = tuple(w.some() for _ in range(3))

    def run():
        with Patch((D, "StringIO", w.fn("StringIO", Ob)), (D, "traceback", types.SimpleNamespace(print_exception=w.fn("traceback.print_exception")))):
            return D._exception_traceback(a)
    return [a], None, [], run


def fake_stringio(w):
    return types.SimpleNamespace(getvalue=w.fn("StringIO.getvalue", lambda w: pieces(w.rng, ["a", "\n", "\n", "x y", "\r", "\u2028"], 5), [ValueError]), truncate=w.fn("StringIO.truncate", None, [ValueError]))


def op_spoofValue(w):
    o = D._SpoofOut()

    def run():
        with Patch((D, "StringIO", fake_stringio(w))):
            return o.getvalue()
    return [], None, [], run


class Seeks(D._SpoofOut):
    def seek(self, *a):
        return self.w.call("self.seek", a, {}, None, [ValueError])


def op_spoofTruncate(w):
    o = Seeks()
    o.w = w
    left, f = given(w, "size", some=lambda w, n: w.rng.choice([None, 0, 0, 1, 5, -1, True, w.obj()]))

    def run():
        with Patch((D, "StringIO", fake_stringio(w))):
            return f(o.truncate)
    return Left([], *left), None, [], run


MANGLED = ["_OutputRedirectingPdb__out", "_OutputRedirectingPdb__debugger_used"]


def redirecting(w):
    p = D._OutputRedirectingPdb.__new__(D._OutputRedirectingPdb)
    if w.rng.random() < .95:
        p.__dict__[MANGLED[0]] = w.obj()
    if w.rng.random() < .95:
        p.__dict__[MANGLED[1]] = w.rng.random() < .5
    w.sets = [(p, "self.", [lambda w: (MANGLED[0], w.obj()), lambda w: (MANGLED[1], w.rng.random() < .5), lambda w: ("use_rawinput", 0)])]
    return p


def op_redirectInit(w):
    p, out = redirecting(w), w.some()

    def run():
        with Patch((D.pdb.Pdb, "__init__", lambda self, **k: w.call("super().__init__", (), k))):
            return p.__init__(out)
    return [out], p, MANGLED + ["use_rawinput"], run


def op_redirectTrace(w):
    p = redirecting(w)
    names = [w.rng.choice([None, w.obj(), w.obj()]) if w.rng.random() < .6 else LEFT, w.rng.choice([None, ["p x"], []]) if w.rng.random() < .6 else LEFT]

    def frame():
        f = w.call("sys._getframe", (), {}, Ob)
        return f

    def run():
        a, k = [], {}
        if names[0] is not LEFT:
            if w.rng.random() < .5:
                a = [names[0]]
            else:
                k["frame"] = names[0]
        if names[1] is not LEFT:
            k["commands"] = names[1]
        with Patch((D, "sys", types.SimpleNamespace(_getframe=frame)), (D.pdb.Pdb, "set_trace", w.fn("pdb.Pdb.set_trace"))):
            return p.set_trace(*a, **k)
    return Left([], *names), p, MANGLED, run


def op_redirectContinue(w):
    p = redirecting(w)

    def run():
        with Patch((D.pdb.Pdb, "set_continue", w.fn("pdb.Pdb.set_continue"))):
            return p.set_continue()
    return [], p, MANGLED, run


def op_redirectDispatch(w):
    p = redirecting(w)
    system = types.ModuleType("sys")
    if w.rng.random() < .95:
        system.stdout = w.obj()
    w.sets += [(system, "sys.", [lambda w: ("stdout", w.obj())])]
    a = [w.some() for _ in range(w.rng.choice([3, 3, 0, 1]))]

    def run():
        with Patch((D, "sys", system), (D.pdb.Pdb, "trace_dispatch", w.fn("pdb.Pdb.trace_dispatch"))):
            return p.trace_dispatch(*a)
    return a, p, MANGLED, run, [["sys.stdout", val(system.stdout)]] if hasattr(system, "stdout") else [], [("sys.", system, "stdout")]


def had(prefix, o, *names):
    return [[prefix + n, val(vars(o)[n])] for n in names if n in vars(o)]


def op_relative(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    tup = lambda: Tup.of(w, *r.choice([(), ("q",), (Ob(w),), (None,), ("q", 1), (Ob(w), 2), (Tup.of(w), "a"), (10 ** 4300, 1), (1, 2, 3)]))
    m = Ob(w) if r.random() < .8 else tup() if r.random() < .3 else thing(w)
    has = r.choice([True, False, False])
    name = r.choice(["__main__", "__main__", "sys", "a'b", None, 10 ** 4300, "x", tup(), tup()])
    if isinstance(m, Ob):
        m.gives = {"__file__": lambda w: r.choice(["/d/m.py", None]), "__name__": lambda w: name if r.random() < .95 else thing(w), "__path__": lambda w: [w.some() for _ in range(r.randrange(4))]}
    path = pieces(r, ["a", "/", "/", "b.txt", "..", "\\", "é"], 6)
    system = module("sys", .12, r, argv=r.choice([[], [""], ["", "x"], ["/s/t.py"], ["t.py", ""], [w.obj()]]))
    join = w.fn("os.path.join", lambda w: "/j%d" % r.randrange(9))
    path_ = types.SimpleNamespace(join=join, split=w.fn("os.path.split", lambda w: ("/s", "t")), exists=w.fn("os.path.exists", lambda w: r.random() < .3))

    def run():
        with Patch((D, "inspect", types.SimpleNamespace(ismodule=w.fn("inspect.ismodule", lambda w: isinstance(m, Ob) and r.random() < .95))), (D, "sys", system),
                   (D, "hasattr", w.fn("hasattr", lambda w: r.choice([True, False]) if has else r.random() < .3)), (D, "os", types.SimpleNamespace(curdir=".", path=path_))):
            return D._module_relative_path(m, path)
    return [m, path], None, [], run, had("sys.", system, "argv")


class Side(Ob):
    """A value whose comparisons and text are calls"""

    def __init__(self, w):
        super().__init__(w)
        self.place = {}, ""

    @property
    def right(self):
        """It is asked for the object on the right side: the one on the left has another value there now"""
        return self.place[0].get(self.place[1]) is not self

    def __eq__(self, o):
        return self.w.call("==", (o, self) if self.right else (self, o), {}, truth)

    def __lt__(self, o):
        return self.w.call("<", (self, o), {}, truth)

    def __gt__(self, o):  # x < self, for an x that does not know how
        return self.w.call("<", (o, self), {}, truth)

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng))

    __hash__ = object.__hash__


def truth(w):
    return w.rng.choice([True, True, True, False, 1, "", None, 0, w.obj()])


PLAIN = [None, True, False, 0, 1, -1, 2, 10 ** 4300, "", "a", "ab", "b", "é"]


def both(w, texts=False):
    """Two values for one attribute, equal often"""
    r = w.rng
    a = r.choice(["", "a", "ab", "b"] if texts and r.random() < .8 else PLAIN) if r.random() < .8 else Side(w)
    k = r.random()
    b = a if k < .65 else r.choice(PLAIN) if k < .9 else Side(w)
    if b is a and isinstance(a, int) and r.random() < .3:
        b = {True: 1, 1: True, 0: False, False: 0}.get(a, a)
    return a, b


def pair_of(w, cls, fields):
    """Two objects of the class with these attributes, and the attributes for the model"""
    one, two = cls.__new__(cls), cls.__new__(cls)
    attrs = []
    for n in fields:
        for prefix, o, v in zip(("self.", "other."), (one, two), both(w, n in ("name", "filename"))):
            if w.rng.random() < .99:
                setattr(o, n, v)
                if isinstance(v, Side):
                    v.place = vars(one), n
                attrs.append([prefix + n, val(v)])
    w.sets = [(one, "self.", [lambda w: (fields[-1], w.rng.choice(PLAIN))]), (two, "other.", [lambda w: (fields[-1], w.rng.choice(PLAIN))])]
    return one, two, attrs


EXAMPLE = ["source", "want", "lineno", "indent", "options", "exc_msg"]
DOCTEST = ["examples", "docstring", "globs", "name", "filename", "lineno"]


def op_exampleInit(w):
    r = w.rng
    some = lambda: r.choice(["", "\n", "x", "x\n", "a\nb", "a\r", "\n\n", "é\u2028"])
    e = D.Example.__new__(D.Example)
    a = [some(), r.choice([None, some(), some(), some()])]
    left, f = given(w, "exc_msg", "lineno", "indent", "options", some=lambda w, n: r.choice([None, some(), some()]) if n == "exc_msg" else r.choice([None, 0, 3, {}, {"x": True}, w.obj()]))
    return Left(a, *left), e, EXAMPLE, lambda: f(e.__init__, *a)


def equal(w, cls, fields):
    one, two, attrs = pair_of(w, cls, fields)
    k, same = w.rng.random(), True
    if k < .05:  # a subclass on one side
        two.__class__ = type("Sub", (cls,), {})
        same = False
        if k < .02:
            one, two = two, one
    elif k < .1:
        two, same = w.rng.choice([5, None, "x"]), False
    elif k < .2:  # one subclass for both
        one.__class__ = two.__class__ = type("Sub\xe9" * 30, (cls,), {})
    return [type(one), same], None, [], lambda: cls.__eq__(one, two), attrs


def op_exampleEq(w):
    return equal(w, D.Example, EXAMPLE)


def op_docTestEq(w):
    return equal(w, D.DocTest, DOCTEST)


def hashed(w, cls, fields):
    one, _, attrs = pair_of(w, cls, fields)

    def run():
        with Patch((D, "hash", w.fn("hash", P.number, [TypeError]))):
            return cls.__hash__(one)
    if w.rng.random() < .1:
        one.__class__ = type('Sub', (cls,), {})
    return [type(one)], None, [], run, [a for a in attrs if a[0].startswith("self.")]


def op_exampleHash(w):
    return hashed(w, D.Example, EXAMPLE)


def op_docTestHash(w):
    return hashed(w, D.DocTest, DOCTEST)


class Copied(Ob):
    def copy(self):
        return self.w.call("copy", (self,))


def op_docTestInit(w):
    r = w.rng
    t = D.DocTest.__new__(D.DocTest)
    a = [r.choice([[], [1, None], "", "x", None, w.obj()]), Copied(w), *(w.some() for _ in range(4))]
    return a, t, DOCTEST, lambda: t.__init__(*a)


def op_docTestRepr(w):
    cls = w.rng.choice([D.DocTest, D.DocTest, type("Sub" * 40, (D.DocTest,), {})])
    one, _, attrs = pair_of(w, cls, DOCTEST[3:])
    one.examples = [None] * w.rng.choice([0, 1, 1, 2, 12])
    return [cls], None, [], lambda: D.DocTest.__repr__(one), attrs + [["self.examples", val(one.examples)]]


def op_docTestLt(w):
    one, two, attrs = pair_of(w, D.DocTest, DOCTEST[3:])
    test = w.rng.random() < .95
    one.__class__, two.__class__ = type("DocTest", (D.DocTest,), {"mark": "self"}), type("DocTest", (D.DocTest,), {"mark": "other"})
    ids = w.rng.choice([[1, 2], [2, 1], [3, 3]])
    for v in [*vars(one).values(), *vars(two).values()]:
        if isinstance(v, Side):  # the tuples are made of what the attributes are at the start, or a name of other behind the first call
            v.place = dict(vars(one)), v.place[1]

    def run():
        with Patch((D, "id", lambda o: w.call("id", (o,), {}, lambda w: ids[o is two]))):
            return D.DocTest.__lt__(one, two if test else w.rng.choice([5, None, "x"]))
    return [test], None, [], run, attrs


PARSER = D.DocTestParser()
WORDS = ["x", "é", "_", "#", " ", "'", '"', "1", ".", ">>>", "...", ",", "+", "\r", "\x0b", "\xa0", "\t", "\u0301"]
OPTION = ["SKIP", "ELLIPSIS", "BAD", "é", "", "a", "ELLIPSIS "]


def directive(w):
    r = w.rng
    t = r.choice(["#", "#", "# ", "#\t", "#\xa0", "##"]) + r.choice(["doctest:", "doctest:", "doctest:", "doctest", "Doctest:", "doctest::"]) + r.choice(["", " ", " ", "\t "])
    for _ in range(r.choice([0, 1, 1, 1, 2, 3])):
        t += r.choice("++++--*") + r.choice(OPTION[:2] * 3 + OPTION) + r.choice([",", ", ", " ", "", "\x1f"])
    return t + r.choice(["", "", "", "", "'", ' "', " # doctest: +SKIP", "\r"])


def code(w):
    r = w.rng
    return r.choice(["", "x", "f(1)", "#", "# c", "'s'", pieces(r, WORDS, 4)]) + (r.choice(["", "  "]) + directive(w) if r.random() < .3 else "")


def docstring(w):
    """The text of a docstring: indented as a whole now and then, with tabs, white lines, tracebacks, and mistakes"""
    r = w.rng
    lines, pad = [], r.choice(["", "", " ", "    ", "\t", "  "])
    for _ in range(r.choice([0, 1, 1, 2, 3])):
        for _ in range(r.randrange(3)):
            lines.append(r.choice(["", "", "text", "  more", " ", "a >>> b", "... x", "\x0b", "\xa0y"]))
        at = r.choice(["", "", "", "  ", " ", "\t"])
        lines.append(at + ">>>" + r.choice([" "] * 12 + ["", "x", "\t"]) + code(w))
        for _ in range(r.choice([0, 0, 1, 2])):
            lines.append((at if r.random() < .93 else r.choice(["", "    "])) + "..." + r.choice([" "] * 9 + ["", "", "y"]) + code(w))
        if r.random() < .3:
            lines += [at + l for l in traceback_lines(w)]
        for _ in range(r.choice([0, 1, 1, 2])):
            lines.append((at if r.random() < .94 else "") + r.choice(["1", "out ", "  in", "x\r", "<BLANKLINE>", "\x0b", "   ", "", ". . .", "\xa0"]))
    return "\n".join(pad + l if r.random() < .97 else l for l in lines) + r.choice(["", "\n", "\n", "\n" + pad, "\n\n"])


def traceback_lines(w):
    r = w.rng
    out = [r.choice(["Traceback (most recent call last):"] * 4 + ["Traceback (innermost last):", "Traceback (most recent call last)", "Traceback (most recent call last): x", " Traceback (innermost last):"]) + r.choice(["", "", "", " ", "\t", "\r"])]
    for _ in range(r.randrange(4)):
        out.append(r.choice(["  File x", "    ...", "", "  ", ":", "\xa0", "...", "\x0b"]))
    if r.random() < .85:
        out.append(r.choice(["ValueError: x", "_E", "é: y", "1", "\u0301x", "E: a\n  b", "E\n", "\u00b2"]))
    return out


class Pair(tuple):
    """A tuple, whose text is a call as for any other object"""

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng))


def a_name(w):
    pair = Pair(("a", 1))
    pair.w = w
    return w.rng.choice(["t", "é%s", "", None, 5, 10 ** 4300, True, Side(w), Side(w), pair])


def a_line(w):
    return w.rng.choice([0, 0, 1, 7, -1, -5, 10 ** 4300 - 2, 10 ** 4300, -10 ** 4300])


class With(Patch):
    """A table of options for the time of a call"""

    def __init__(self, w):
        r = w.rng
        self.flags = r.choice([{"SKIP": 16, "ELLIPSIS": 8}, {"SKIP": 16, "ELLIPSIS": 8, "é": 8, "": 1 << 70}, {"a": 1}])
        super().__init__((D, "OPTIONFLAGS_BY_NAME", self.flags))


def table(w, f):
    p = With(w)

    def run():
        with p:
            return f()
    return p.flags, run


def op_checkPromptBlank(w):
    r = w.rng
    n = r.choice([0, 0, 1, 2, 4])
    lines = [r.choice([" " * n, "", " " * 5, "é" * n]) + r.choice([">>>", "...", "ab", "x\ny", "'\"\\"]) + r.choice([" ", " ", " ", "", "x", "\t"]) + r.choice(["", "y"]) for _ in range(r.randrange(5))]
    a = [lines, n, a_name(w), a_line(w)]
    return a, None, [], lambda: PARSER._check_prompt_blank(*a)


def op_checkPrefix(w):
    r = w.rng
    p = r.choice(["", " ", "  .", "    ", "é"])
    lines = [r.choice([p, p, p, p, p[1:], ""]) + r.choice(["", "x", " y'", "\n", "\t"]) for _ in range(r.randrange(5))]
    a = [lines, p, a_name(w), a_line(w)]
    return a, None, [], lambda: PARSER._check_prefix(*a)


def op_minIndent(w):
    r = w.rng
    s = docstring(w) if r.random() < .5 else "\n".join(" " * r.choice([1, 2, 3, 9]) + r.choice(["", "x", "\t", "\xa0x", "\x0b", "é", "\rx"]) for _ in range(r.randrange(5)))
    return [s], None, [], lambda: PARSER._min_indent(s)


def op_findOptions(w):
    r = w.rng
    s = r.choice(["", "x ", "x\n", " ", "x"]) + "".join(r.choice([directive(w), directive(w), directive(w), "\n", "\n", "x", "'", " ", "#", "\n  "]) for _ in range(r.randrange(5)))
    a = [s, a_name(w), a_line(w)]
    flags, run = table(w, lambda: PARSER._find_options(*a))
    return [flags, *a], None, [], run


def op_parseExample(w):
    r = w.rng
    n, k = a_name(w), a_line(w)
    if r.random() < .7:
        m = next(PARSER._EXAMPLE_RE.finditer(docstring(w).expandtabs()), None)
        g = m and m.groupdict()
    else:
        g = None
    if g is None:
        at = r.choice(["", " ", "  "])
        g = {"indent": at, "source": "\n".join(at + r.choice([">>> ", "... ", "...", "\xa0"]) + code(w) for _ in range(r.choice([1, 1, 2]))), "want": "\n".join(at + l for l in r.choice([traceback_lines(w), ["a", " "], ["", ""], [" "], []]))}
    m = types.SimpleNamespace(group=g.__getitem__)
    flags, run = table(w, lambda: PARSER._parse_example(m, n, k))
    return [flags, g["indent"], g["source"], g["want"], n, k], None, [], run


def parsing(w, f):
    s = docstring(w)
    left, call = given(w, "name", some=lambda w, n: a_name(w))
    flags, run = table(w, lambda: call(f, s))
    return Left([flags, s], *left), None, [], run


def op_parse(w):
    return parsing(w, PARSER.parse)


def op_getExamples(w):
    return parsing(w, PARSER.get_examples)


def op_getDoctest(w):
    s, a = docstring(w), [Copied(w), a_name(w), w.some(), w.some()]
    made = D.DocTest.__new__(D.DocTest)
    flags, run = table(w, lambda: PARSER.get_doctest(s, *a))

    def with_it():
        with Patch((D.DocTest, "__new__", staticmethod(lambda cls, *a: made))):
            return run()
    return [flags, s, *a], made, DOCTEST, with_it


class Tests(list):
    mark = "tests"


class Seen(dict):
    mark = "seen"


KINDS = ["module", "class", "method", "property", "cached_property", "routine", "traceback", "frame", "code", "function", "methoddescriptor", "methodwrapper", "staticmethod", "other"]
READ = {"__doc__", "__dict__", "__module__", "__name__", "__code__", "__func__", "__objclass__", "__globals__", "__file__", "__test__", "fget", "func", "tb_frame", "f_code", "co_firstlineno"}


class Thing(Ob):
    """An object of a kind, whose attributes are calls, also those that each object has"""

    def __init__(self, w, kind=None):
        super().__init__(w)
        self.kind = kind or w.rng.choice(KINDS)

    def __getattribute__(self, n):
        if n in READ:
            try:
                return self.__getattr__(n)
            except AttributeError as e:  # Python asks __getattr__ then: the same exception again, and no second call
                object.__setattr__(self, "failed", e)
                raise
        return object.__getattribute__(self, n)

    def __getattr__(self, n):
        if n in ("n", "w", "gives", "kind", "mark"):
            raise AttributeError(n)
        if n in READ:
            try:
                e = object.__getattribute__(self, "failed")
            except AttributeError:
                pass
            else:
                object.__delattr__(self, "failed")
                raise e
        if n in METHODS:
            return super().__getattr__(n)
        return self.w.call("getattr", (self, n), {}, self.gives.get(n) or GIVES.get(n) or Thing, [AttributeError])


def left_side(w):
    s = Side(w)
    s.place = {"": s}, ""
    return s


def doc(w):
    return w.rng.choice([None, "", "d", "d", "d", ">>> x\n", 5, 0, 10 ** 4300, Side(w)])


GIVES = {
    "__doc__": doc,
    "__name__": lambda w: w.rng.choice(["m", "m", "C", "a.b", "", " x", "é", "+", "x y"]),
    "__file__": lambda w: w.rng.choice([None, "", "/a/m.py", "/a/m.pyc", ".pyc", "pyc", "m"]),
    "co_firstlineno": lambda w: w.rng.choice([0, 1, 1, 2, 3, 5, -1, -9, 10 ** 30, -10 ** 30]),
}
METHODS.update({"copy": None, "items": None, "get_doctest": None, "update": None})


def is_kind(w, name, o):
    """What inspect.is... says: the kind, with a mistake now and then for an object; the true answers are of any kind"""
    if not isinstance(o, Thing):
        return False
    r = w.rng
    yes = o.kind in name
    if name.endswith("routine") and o.kind in ("function", "method", "methoddescriptor", "methodwrapper"):
        yes = True
    if r.random() < .04:
        yes = not yes
    return r.choice([True, True, 1, "x"]) if yes else r.choice([False, False, None, 0, ""])


def looking(w, **more):
    """The names of doctest that DocTestFinder uses, as calls"""
    r = w.rng

    def ask(name):
        return lambda o: w.call("inspect." + name, (o,), {}, lambda w: is_kind(w, name, o))

    ins = types.SimpleNamespace(**{n: ask(n) for n in ("ismodule", "isclass", "ismethod", "isroutine", "istraceback", "isframe", "iscode", "isfunction", "ismethoddescriptor", "ismethodwrapper")},
                                unwrap=w.fn("inspect.unwrap", Thing, [ValueError]), getmodule=w.fn("inspect.getmodule", more.get("getmodule", lambda w: None)),
                                getsourcefile=w.fn("inspect.getsourcefile", lambda w: r.choice(["/a/m.py", "/a/m.py", None, ""]), [TypeError, OSError]),
                                getfile=w.fn("inspect.getfile", lambda w: r.choice(["<doctest x[0]>", "<]>", "", "<", "/a/m.so", "x]>", "<a>"]), [TypeError]))
    lines = types.SimpleNamespace(getlines=w.fn("linecache.getlines", lambda w: r.choice([[], ["x\n"], ["a\n", "b"]])))
    return Patch((D, "inspect", ins), (D, "linecache", lines), (D, "print", w.fn("print")), (D, "id", w.fn("id", lambda w: r.randrange(6))), (D, "type", w.fn("type", Ob)),
                 (D, "isinstance", lambda o, c: isinstance(o, str) if c is str else w.call("isinstance", (o, c), {}, lambda w: is_kind(w, " ".join(x.__name__ for x in (c if isinstance(c, tuple) else (c,))), o))),
                 (D, "hasattr", w.fn("hasattr", lambda w: r.choice([True, False, 1, ""]))),
                 (D, "getattr", lambda o, n, d: w.call("getattr", (o, n, d), {}, more.get(n) or GIVES.get(n) or Thing)))


FINDER = ["_parser", "_verbose", "_recurse", "_exclude_empty"]


def finder(w):
    f = D.DocTestFinder.__new__(D.DocTestFinder)
    r = w.rng
    for n, v in [("_parser", Ob(w)), ("_verbose", r.choice([False, False, True, 1])), ("_recurse", r.choice([True, True, 1, w.obj(), False, None])), ("_exclude_empty", r.choice([True, True, False, 0]))]:
        if r.random() < .99:
            setattr(f, n, v)
    w.sets = [(f, "self.", [lambda w: ("_recurse", w.rng.random() < .7), lambda w: ("_exclude_empty", w.rng.random() < .5)])]
    return f


def op_finderInit(w):
    f = D.DocTestFinder.__new__(D.DocTestFinder)
    left, call = given(w, "verbose", "parser", "recurse", "exclude_empty")
    return Left([], *left), f, FINDER, lambda: call(f.__init__)


def op_fromModule(w):
    r = w.rng
    m, o, d = Thing(w, "module"), Thing(w, r.choice(KINDS[8:] + KINDS[1:4])), [w.obj(), w.obj()]
    m.gives = {"__name__": lambda w: r.choice(["m", "m", "n", None, left_side(w)]), "__dict__": lambda w: d[0]}
    o.gives = {"__globals__": lambda w: r.choice([d[0], d[0], d[1]]), "__module__": lambda w: r.choice(["m", "m", "n", None, Side(w)])}

    def whole(w):
        c = Thing(w)
        c.gives = o.gives
        return c
    o.gives["__objclass__"] = whole
    a = [None if r.random() < .05 else m, o]

    def run():
        with looking(w, getmodule=lambda w: r.choice([None, None, None, m, Thing(w)])):
            return D.DocTestFinder._from_module(finder(w), *a)
    return a, None, [], run


def op_isRoutine(w):
    o = Thing(w)

    def run():
        with looking(w):
            return D.DocTestFinder._is_routine(finder(w), o)
    return [o], None, [], run


class Ranked(Obj):
    """A test in the list: they are put in order by a number, or one cannot be compared"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.rank, self.bad = w.rng.randrange(4), w.rng.random() < .04

    def __lt__(self, o):
        if self.bad or o.bad:
            raise Unordered("no order")
        return self.rank < o.rank


class Unordered(TypeError):
    known = True


class GlobsOb(Ob):
    def __contains__(self, n):
        return self.w.call("in", (n, self), {}, truth)

    def __setitem__(self, n, v):
        self.w.call("setitem", (self, n, v))


def op_find(w):
    r = w.rng
    f, o = finder(w), Thing(w) if r.random() < .9 else "text"
    extra = r.choice([LEFT, None, {}, {"a": 1}, {"__name__": "n", "b": 2}, w.obj()])
    plain = extra in (LEFT, None) or isinstance(extra, dict)
    METHODS_COPY = lambda w: r.choice([GlobsOb(w), {}, {"a": 0, "c": 3}, {"__name__": None}]) if plain else GlobsOb(w)

    class Space(Ob):
        def copy(self):
            return w.call("copy", (self,), {}, METHODS_COPY)
    m = Thing(w, "module")
    m.gives = {"__dict__": Space}
    none = plain and r.random() < .5
    given_ = {"name": r.choice([LEFT, None, "n", "n", 5, ""]), "module": r.choice([LEFT, None, False, m, m]), "globs": r.choice([LEFT, None]) if none else Space(w), "extraglobs": extra}
    f._find = lambda tests, *a: finding(tests, *a)
    held = []

    def finding(tests, *a):
        held[:] = [tests]
        try:
            return w.call("self._find", (Tests(), *a))
        finally:
            tests += [Ranked(w) for _ in range(r.randrange(5))]
            w.script[-1][2].append(["tests", val(tests)])

    def sort(ok, what):
        w.log.append(["sort", [{"m": "tests"}], []])
        w.script.append([ok, *what, []])

    def run():
        kw = {k: v for k, v in given_.items() if v is not LEFT}
        with looking(w, getmodule=lambda w: r.choice([None, m]), __name__=lambda w: r.choice([None, "n", "x.y"])):
            try:
                got = f.find(o, **kw)
            except Unordered as e:
                w.log.append(["sort", [{"m": "tests"}], []])
                w.script.append(["exc", [["TypeError", "Exception", "BaseException", "object"], str(e)], []])
                raise TypeError(str(e)) from None
        w.log.append(["sort", [{"m": "tests"}], []])
        w.script.append(["ok", None, [["tests", val(got)]]])
        return got
    return Left([o], *given_.values()), None, [], run


def op_finderStep(w):
    r = w.rng
    w.bad = r.choice([0, .02, .1])
    f, o = finder(w), Thing(w, r.choice(["module", "module", "class", "class", "other"])) if r.random() < .95 else "text"
    name = r.choice(["n", "n", "", 5, None, Side(w), 10 ** 4300])
    tests, seen, now = Tests([w.obj()] if r.random() < .3 else []), Seen({r.randrange(6): 1} if r.random() < .3 else {}), types.SimpleNamespace()
    word = lambda: r.choice(["a", "b", "__init__", "é", "", 5, None, Side(w)])

    class Table(Ob):
        def items(self):
            test = getattr(self, "test", False)
            value = lambda: r.choice([Thing(w, r.choice(["class", "function", "staticmethod", "property", "other", "module"])), Thing(w, "class"), "text"])
            return w.call("items", (self,), {}, lambda w: [(word() if r.random() < (.1 if test else .3) else "k", value()) for _ in range(r.randrange(4))])

    def table(test):
        def make(w):
            t = Table(w)
            t.gives["test"] = test
            vars(t)["test"] = test
            return t
        return make
    if isinstance(o, Thing):
        o.gives = {"__dict__": table(False)}
    f._is_routine = lambda v: w.call("self._is_routine", (v,), {}, lambda w: is_kind(w, "routine", v))
    f._from_module = w.fn("self._from_module", truth)
    f._get_test = w.fn("self._get_test", lambda w: r.choice([None, w.obj()]))

    def inner(*a):
        try:
            return w.call("self._find", a)
        finally:
            if r.random() < .3:
                tests.append(w.obj())
                seen[r.randrange(6, 20)] = 1
                w.script[-1][2] += [["tests", val(list(tests))], ["seen", val(list(seen))]]
    f._find = inner
    module, lines, globs = r.choice([None, w.obj()]), r.choice([None, ["x\n"]]), {"a": 1}

    def run():
        try:
            with looking(w, __test__=table(True)):
                return D.DocTestFinder._find(f, tests, o, name, module, lines, globs, seen)
        finally:
            now.tests, now.seen = list(tests), list(seen)
    attrs = [["self." + n, val(vars(f)[n])] for n in FINDER if n in vars(f)] + [["tests", val(list(tests))], ["seen", val(list(seen))]]
    return [o, name, module, lines, globs], None, [], run, attrs, [("", now, "tests"), ("", now, "seen")]


def op_getTest(w):
    r = w.rng
    f, o = finder(w), Thing(w) if r.random() < .8 else r.choice(["", "text"])
    f._find_lineno = w.fn("self._find_lineno")
    m = r.choice([None, Thing(w, "module"), Thing(w, "module"), Thing(w, "module")])
    a = [o, w.some(), m, w.some(), w.some()]

    def run():
        with looking(w):
            return D.DocTestFinder._get_test(f, *a)
    return a, f, FINDER, run


SOURCE = ["\n", "x = 1\n", "class C:\n", "class  C(object):\n", " class Cx:\n", "class m: 'd'\n", "classm\n", "class é:\n", "class a.b\n", "class + x\n", "class  x\n", "class\n", '"""d\n', "  r'''\n", "def f(): 'x'\n", "def f(a=':'): x\n", "a: b: u\"\"\n",
          "x 'y'\n", "\x0b\"\n", ":é_1'", "x\n: 'y", "  >>> 1\n", ">>> x\n", "end"]


def op_findLineno(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    lines = [r.choice(SOURCE) for _ in range(r.randrange(9))]
    if r.random() < .3:
        i = r.randrange(len(lines) + 1)
        o = "".join(r.choice([lines[i:], lines[i:] + ["  "], ["q\n"] + lines[i:], ["\n", " \n"] + lines[i:i + 3], [r.choice(SOURCE + ["\r", "a\u2028"]) for _ in range(4)]]))
        if r.random() < .4:
            lines += lines[i:]
    else:
        o = Thing(w)
    a = [o, None if r.random() < .15 else lines]

    def run():
        with looking(w):
            return D.DocTestFinder._find_lineno(finder(w), *a)
    return a, None, [], run


FLAGS = [0, 1, 2, 4, 8, 64, 128, 256]
OUTPUT = ["a", "b ", " ", "  ", "\n", "\n", "\n", "<BLANKLINE>", "\n<BLANKLINE>\n", "\n<BLANKLINE> \t\n", "\n  \n", "\t", "...", "\r", "\x0b", "\xa0", "\u2028", "é", "\u20ac", "\U0001f600", "\\xe9", "\x1c", "1", "\x7f", "\x80", "\xff", "\u0100", "\ud800", "\uffff"]


def flags_of(r):
    n = 0
    for _ in range(r.randrange(4)):
        n |= r.choice(FLAGS)
    return r.choice([n, n, n, n, n | 1 << 70, ~n, n - 512, 16, 1023, -1])


def alike(r, s):
    """Another output, near to s"""
    for _ in range(r.randrange(4)):
        a, b = r.choice([("\n<BLANKLINE>\n", "\n\n"), ("<BLANKLINE>", ""), (" ", "  "), ("...", "ab"), ("a", "..."), ("  ", "\t"), ("\n", " \n"), ("\n\n", "\n<BLANKLINE>\n"), ("é", "\\xe9"), ("\n\n", "\n \t\n"), ("b", "")])
        s = s.replace(a, b)
    return s


def checker(w):
    """An OutputChecker whose _toAscii and _do_a_fancy_diff are calls that mostly give what the real ones do"""
    c, r = D.OutputChecker(), w.rng
    true, fancy = c._toAscii, c._do_a_fancy_diff
    c._toAscii = lambda s: w.call("self._toAscii", (s,), {}, lambda w: true(s) if r.random() < .5 and isinstance(s, str) else s if isinstance(s, str) else P.word(r))
    c._do_a_fancy_diff = lambda a, b, o: w.call("self._do_a_fancy_diff", (a, b, o), {}, lambda w: fancy(a, b, o) if r.random() < .8 else r.choice([True, False, 1, ""]))
    return c


def odd(w):
    return w.rng.choice([None, True, 5, 10 ** 4300, w.obj()])


class Coded(Ob):
    """Something else than a text that has encode and count"""

    def encode(self, *a):
        return self.w.call("encode", (self, *a), {}, lambda w: b"ab")

    def count(self, *a):
        return self.w.call("count", (self, *a), {}, lambda w: w.rng.randrange(6))


def op_toAscii(w):
    s = pieces(w.rng, OUTPUT + [chr(w.rng.randrange(0x110000))], 9) if w.rng.random() < .8 else w.rng.choice([odd(w), Coded(w)])
    if type(s) is P.Obj:
        s = Coded(w)

    def run():
        with Patch((D, "str", w.fn("str", lambda w: "ab")) if isinstance(s, Coded) else (D, "str", str)):
            return D.OutputChecker()._toAscii(s)
    return [s], None, [], run


def op_checkOutput(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    want = pieces(r, OUTPUT, 8) if r.random() < .85 else r.choice(["1\n", "0\n", "1", "True\n", " 1\n"])
    got = alike(r, want) if r.random() < .7 else r.choice(["True\n", "False\n", "1\n", "True", pieces(r, OUTPUT, 8)])
    if r.random() < .2:
        want, got = got, want
    if r.random() < .03:
        got = odd(w)
    a = [want, got, flags_of(r)]
    real = D._ellipsis_match

    def run():
        with Patch((D, "_ellipsis_match", lambda x, y: w.call("_ellipsis_match", (x, y), {}, lambda w: real(x, y) if r.random() < .8 else r.choice([True, False, 1, ""])))):
            return checker(w).check_output(*a)
    return a, None, [], run


def op_fancyDiff(w):
    r = w.rng
    some = lambda: "x\n" * r.randrange(6) + pieces(r, OUTPUT, 3) if r.random() < .9 else r.choice([None, True, 5, Coded(w)])
    a = [some(), some(), flags_of(r)]
    return a, None, [], lambda: D.OutputChecker()._do_a_fancy_diff(*a)


def op_outputDifference(w):
    r = w.rng
    w.bad = r.choice([0, .05, .1])
    want = "".join(r.choice(["a\n", "b", "\n", " \n", "é\u2028"]) for _ in range(r.randrange(7)))
    got = alike(r, want) if r.random() < .6 else pieces(r, OUTPUT + [" \n"], 9)
    e = Ob(w)
    e.gives = {"want": lambda w: want}
    a = [e, got, flags_of(r)]
    lines = lambda w: [r.choice(["--- \n", "+++ \n", "+a\n", " b\n", "-c", ""]) for _ in range(r.randrange(6))]

    class Engine(Ob):
        def compare(self, *a):
            return iter(w.call("compare", (self, *a), {}, lines))
    lib = types.SimpleNamespace(unified_diff=lambda *a, **k: iter(w.call("difflib.unified_diff", a, k, lines)), context_diff=lambda *a, **k: iter(w.call("difflib.context_diff", a, k, lines)),
                                Differ=w.fn("difflib.Differ", Engine), IS_CHARACTER_JUNK=D.difflib.IS_CHARACTER_JUNK)
    real = D._indent

    def run():
        with Patch((D, "difflib", lib), (D, "_indent", lambda s: w.call("_indent", (s,), {}, lambda w: real(s) if r.random() < .7 else P.word(r)))):
            return checker(w).output_difference(*a)
    return a, None, [], run


RUNNER = ["_checker", "_verbose", "optionflags", "original_optionflags", "tries", "failures", "skips", "_stats", "_fakeout", "debugger", "test", "save_linecache_getlines"]


class Called(Ob):
    """An object that is called, and whose methods are calls"""

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, truth)

    def output_difference(self, *a):
        return self.w.call("output_difference", (self, *a), {}, lambda w: "Expected\n")

    def __getattr__(self, n):
        if n in ("getvalue", "truncate", "reset", "set_continue", "clear", "items", "write", "encode"):
            return lambda *a: self.w.call(n, (self, *a), {"sys.exception()": sys.exception()} if n == "set_continue" and sys.exception() else {}, self.gives.get(n, lambda w: "out\n"))
        return super().__getattr__(n)


def runner(w, **more):
    r = w.rng
    u = D.DocTestRunner.__new__(D.DocTestRunner)
    new = {"_checker": Called(w), "_verbose": r.choice([True, False, 1, None]), "optionflags": some_flags(r), "tries": r.randrange(9), "failures": r.choice([0, 3, 10 ** 4300]), "skips": r.randrange(3), "_stats": {}, "_fakeout": Called(w), "debugger": Called(w)} | more
    for n, v in new.items():
        if r.random() < .997:
            setattr(u, n, v)
    return u


def some_flags(r):
    n = 0
    for _ in range(r.randrange(4)):
        n |= r.choice([16, 32, 512, 512, 1024, 1, 8])
    return n


def op_runnerInit(w):
    u = D.DocTestRunner.__new__(D.DocTestRunner)
    left, call = given(w, "checker", "verbose", "optionflags")
    system = module("sys", .15, w.rng, argv=["x"] + w.rng.sample(["-v", "-vv", "a", "v"], w.rng.randrange(3)))

    def run():
        with Patch((D, "OutputChecker", w.fn("OutputChecker")), (D, "_SpoofOut", w.fn("_SpoofOut")), (D, "sys", system)):
            return call(u.__init__)
    return Left([], *left), u, RUNNER, run, had("sys.", system, "argv")


def with_indent(w, run):
    r = w.rng

    def go():
        with Patch((D, "_indent", w.fn("_indent", lambda w: P.word(r))), (D, "_exception_traceback", w.fn("_exception_traceback", lambda w: "Traceback\n"))):
            return run()
    return go


def an_example(w, **more):
    r = w.rng
    e = Called(w)
    e.gives = {"want": lambda w: r.choice(["", "w\n"]), "source": lambda w: "s\n", "exc_msg": lambda w: r.choice([None, "E: m\n", "E: m\n", ""]), "lineno": lambda w: r.choice([None, 0, 3, 3, 10 ** 4300])} | more
    return e


def a_test(w, **more):
    r = w.rng
    e = Called(w)
    e.gives = {"filename": lambda w: r.choice([None, "", "f.py", "f.py", Side(w)]), "lineno": lambda w: r.choice([None, 0, 3, 3]), "name": lambda w: r.choice(["n", "n", 5, None, Side(w), 10 ** 4300]), "globs": Called} | more
    return e


def lines_none(run):
    """The attributes lineno of the two are read again: None then has no sum in the model"""
    return run


def op_reportSkip(w):
    u, a = runner(w), [w.some() for _ in range(3)]
    return a, u, RUNNER, lambda: u.report_skip(*a)


def op_reportStart(w):
    u, a = runner(w), [Called(w), w.some(), an_example(w)]
    return a, u, RUNNER, with_indent(w, lambda: u.report_start(*a))


def op_reportSuccess(w):
    u, a = runner(w), [Called(w), w.some(), w.some(), w.some()]
    return a, u, RUNNER, lambda: u.report_success(*a)


def op_reportFailure(w):
    u, a = runner(w), [Called(w), w.some(), w.some(), w.some()]
    u._failure_header = w.fn("self._failure_header", lambda w: "head\n")
    w.sets = [(u, "self.", [lambda w: ("optionflags", some_flags(w.rng))])]
    return a, u, RUNNER, lambda: u.report_failure(*a)


def op_reportUnexpected(w):
    u, a = runner(w), [Called(w), w.some(), w.some(), w.some()]
    u._failure_header = w.fn("self._failure_header", lambda w: "head\n")
    return a, u, RUNNER, with_indent(w, lambda: u.report_unexpected_exception(*a))


def once(w, make):
    """The same answer each time"""
    v = []

    def give(w):
        if not v:
            v.append(make(w))
        return v[0]
    return give


def op_failureHeader(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    number = lambda w: r.choice([None, 0, 3, 3, 7, 10 ** 4300, -10 ** 4300])
    u, t, e = runner(w), a_test(w, lineno=once(w, number)), an_example(w, lineno=once(w, number))
    u.DIVIDER = r.choice(["***", "", 5, Ob(w), 10 ** 4300])

    def run():
        with Patch((D, "can_colorize", w.fn("can_colorize", truth))):
            return u._failure_header(t, e)
    return [t, e], u, RUNNER + ["DIVIDER"], with_indent(w, run)


class Named(type):
    """A class whose name and module are read by calls while the example is judged"""
    world = None

    def __getattribute__(c, n):
        w = type.__getattribute__(Named, "world")
        if w is not None and n in ("__qualname__", "__module__"):
            return w.call("getattr", (c, n), {}, lambda w: w.rng.choice(["E", "E", "m", 5, ""]))
        return type.__getattribute__(c, n)


class SyntaxError3(SyntaxError, metaclass=Named):
    pass


class IndentationError3(IndentationError, metaclass=Named):
    pass


NAMED = [{SyntaxError: SyntaxError3, IndentationError: IndentationError3}.get(c, c) for c in P.EXC]


class NextEntry:
    mark = "exc.__traceback__.tb_next"


def op_runInner(w):
    r = w.rng
    w.bad = r.choice([0, 0, .02, .06])
    u = runner(w)
    here = lambda w: r.choice([16, 32, 512, 1024, 8, 48, 0])
    examples = []
    for _ in range(r.randrange(5)):
        options = Called(w)
        options.gives = {"items": lambda w: [(here(w), r.choice([True, False, 1, 0, None])) for _ in range(r.randrange(3))]}
        options.gives["items"] = (lambda o: lambda w: o)([(here(w), r.choice([True, False, 1, None])) for _ in range(r.randrange(3))])
        examples.append(an_example(w, options=(lambda o: lambda w: o)(r.choice([{}, None, options]))))
    t = a_test(w, examples=lambda w: examples)
    a = [t, w.some(), w.some()]
    checker = Called(w)
    checker.gives = {"check_output": Called}
    if hasattr(u, "_checker"):
        u._checker = checker
    for n in ("report_skip", "report_start", "report_success", "report_failure"):
        setattr(u, n, w.fn("self." + n))

    def told(info):
        """exc_info with its traceback checked"""
        if info is None:
            return None
        c, e, tb = info
        assert e.__traceback__.tb_next is tb and type(e) is c
        return [c, e, NextEntry()]
    u.report_unexpected_exception = lambda o, t, e, i: w.call("self.report_unexpected_exception", (o, t, e, told(i)))
    u._DocTestRunner__record_outcome = w.fn("self._DocTestRunner__record_outcome")
    w.sets = [(u, "self.", [lambda w: ("optionflags", some_flags(w.rng)), lambda w: ("_fakeout", Called(w)), lambda w: ("debugger", Called(w))])]

    def execute(*a):
        c = r.choice(EXCEPTIONS)
        if r.random() < .5:
            return w.call("exec", a)
        w.log.append(["exec", [val(x) for x in a], []])
        e = P.make(c, "m")
        if isinstance(e, SyntaxError):
            e.msg = "m"
        w.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], []])
        raise e
    said = lambda w: [r.choice(["  File x\n", "E: m\n", "m.E: m\n", "SyntaxError: m\n", "m.m: x\n", "E:", "  ^\n", "5: \n"]) for _ in range(r.randrange(4))]
    trace = types.SimpleNamespace(format_exception_only=w.fn("traceback.format_exception_only", said))

    def run():
        with Patch((P, "EXC", NAMED), (D, "exec", execute), (D, "compile", w.fn("compile", None, [SyntaxError3])), (D, "traceback", trace), (D, "_exception_traceback", lambda i: w.call("_exception_traceback", (told(i),), {}, lambda w: "Traceback\n")),
                   (D, "_strip_exception_details", w.fn("_strip_exception_details", lambda w: "E")), (D, "TestResults", w.fn("TestResults"))):
            Named.world = w
            try:
                return u._DocTestRunner__run(*a)
            finally:
                Named.world = None
    return a, u, RUNNER, run


EXCEPTIONS = [ValueError, SyntaxError3, SyntaxError3, SyntaxError3, KeyboardInterrupt, P.KI2, SystemExit, GeneratorExit, BaseException, UnicodeDecodeError]


def a_table(r, small=False):
    return {n: tuple(sorted([r.choice([0, 0, 1, 2]), r.choice([0, 1, 1, 2, 5, 1234])]) + [r.choice([0, 0, 1, 2])]) if r.random() < (.6 if small else .985) else (3, 1, 0) if r.random() < .5 else (0, 10 ** 4300, 0)
            for n in r.sample(["b", "a", "ab", "", "é", "B", "a b"], r.randrange(6))}


def op_recordOutcome(w):
    r = w.rng
    u = runner(w, _stats=a_table(r))
    w.sets = [(u, "self.", [lambda w: ("_stats", a_table(w.rng) | {"other": (0, 0, 0)}), lambda w: ("failures", 1)])]
    t = a_test(w, name=lambda w: r.choice(["a", "a", "b", "new"]))
    a = [t, r.choice([0, 1, 10 ** 4300]), r.randrange(5), r.randrange(3)]
    return a, u, RUNNER, lambda: u._DocTestRunner__record_outcome(*a)


def op_merge(w):
    r = w.rng
    u, o = runner(w, _stats=a_table(r)), Called(w)
    o.gives = {"_stats": lambda w: a_table(r)}
    return [o], u, RUNNER, lambda: u.merge(o)


def op_patchedGetlines(w):
    r = w.rng
    names = lambda: r.choice(["n", "n", "n", "a[1]", "[", "x\n", "", "a]>", "é"])
    digits = lambda: r.choice(["0", "1", "01", "\u0663", "2", "9", "", "1" * 4300, "0" * 4300, "0" * 4301, "1x", "\xb2", str(2 ** 63), str(2 ** 63 - 1), "0" * 4299 + "1"])
    f = r.choice(["<doctest ", "<doctest ", "<doctest ", "<doctest", " <doctest "]) + names() + r.choice(["[", "[", "[", "[[", ""]) + digits() + r.choice(["]>", "]>", "]>\n", "]>\n\n", "]", "]>x"])
    name = f[9:f.rfind("[")] if r.random() < .6 else r.choice(["n", None, "a[1]", ""])
    t = a_test(w, name=lambda w: name, examples=lambda w: [an_example(w, source=lambda w: r.choice(["a\nb", "", "x\n", "a\r\n\x0b"])) for _ in range(r.randrange(4))])
    u = runner(w, test=t, save_linecache_getlines=Called(w))
    w.sets = [(u, "self.", [lambda w: ("debugger", Called(w))])]
    left, call = given(w, "module_globals")
    return Left([f], *left), u, RUNNER, lambda: call(u._DocTestRunner__patched_linecache_getlines, f)


def op_outWriter(w):
    r = w.rng
    s, o = Called(w), Called(w)
    a = [r.choice(["ascii", "latin-1"]), o, s]
    s.gives = {"encode": lambda w: b"ab"}

    def run():
        u = runner(w, _fakeout=None)
        u._fakeout = None
        writer = []
        o2 = types.SimpleNamespace(encoding=a[0], write=lambda x: o.write(x))
        u._DocTestRunner__run = lambda t, f, out: writer.append(out)
        with quiet_run(w, o2):
            u.run(types.SimpleNamespace(globs=None), 0, clear_globs=False)
        with Patch((D, "str", w.fn("str", lambda w: "t"))):
            return writer[0](s)
    return a, None, [], run


def quiet_run(w, stdout):
    return Patch((D, "sys", types.SimpleNamespace(stdout=stdout, gettrace=lambda: None, settrace=lambda t: None, displayhook=None, __displayhook__=None)), (D, "pdb", types.SimpleNamespace(set_trace=None)), (D, "linecache", types.SimpleNamespace(getlines=None)),
                 (D, "_colorize", types.SimpleNamespace(can_colorize=None)), (D, "_OutputRedirectingPdb", lambda o: types.SimpleNamespace(reset=lambda: None, set_trace=None)))


class Environ:
    def __init__(self, w):
        self.w = w

    def pop(self, *a):
        return self.w.call("os.environ.pop", a, {}, lambda w: w.rng.choice([None, "1", ""]))

    def __setitem__(self, k, v):
        self.w.call("os.environ[]=", (k, v))


def op_runTest(w):
    import builtins
    r = w.rng
    w.bad = r.choice([0, .03, .1])

    class Stdout(Ob):
        """write is read, and not called by run"""

    def a_stdout(w):
        o = Stdout(w)
        o.gives = {"encoding": lambda w: r.choice([None, "utf-8", "UTF-8", "Utf-8", "utf8", "ascii", "\u212atf-8", ""])}
        return o
    stdout = a_stdout(w)
    u = runner(w)
    del_write = lambda n: None
    t = a_test(w)
    left, call = given(w, "compileflags", "out", "clear_globs")
    ns = types.SimpleNamespace
    system = module("sys", .02, r, stdout=stdout, displayhook=w.obj(), __displayhook__=Marked("sys.__displayhook__"))
    system.gettrace, system.settrace = w.fn("sys.gettrace"), w.fn("sys.settrace")
    debugger, lines, color = module("pdb", .02, r, set_trace=w.obj()), module("linecache", .02, r, getlines=w.obj()), module("_colorize", .02, r, can_colorize=w.obj())
    held = ns()
    w.sets = [(u, "self.", [lambda w: ("save_linecache_getlines", w.obj()), lambda w: ("debugger", Called(w))]), (system, "sys.", [lambda w: ("stdout", a_stdout(w)), lambda w: ("displayhook", w.obj())])]

    def inner(t, f, out):
        if isinstance(out, types.FunctionType):
            cells = dict(zip(out.__code__.co_freevars, (c.cell_contents for c in out.__closure__)))
            out = [Marked("out"), cells["encoding"], cells["save_stdout"]]
        return w.call("self._DocTestRunner__run", (t, f, out))
    u._DocTestRunner__run = inner
    places = [("sys.", system, "stdout"), ("sys.", system, "displayhook"), ("sys.", system, "__displayhook__"), ("pdb.", debugger, "set_trace"), ("linecache.", lines, "getlines"), ("_colorize.", color, "can_colorize")]
    attrs = [["self." + n, val(v)] for n, v in vars(u).items() if n in RUNNER] + [a for p in places for a in had(*p)]
    before = getattr(builtins, "_", LEFT)

    def run():
        builtins._ = 7
        try:
            with Patch((D, "sys", system), (D, "pdb", debugger), (D, "linecache", lines), (D, "_colorize", color), (D, "os", ns(environ=Environ(w))), (D, "_OutputRedirectingPdb", w.fn("_OutputRedirectingPdb", Called)),
                       (D, "_extract_future_flags", w.fn("_extract_future_flags"))):
                return call(u.run, t)
        finally:
            setattr(held, "_", builtins._)
            for o, n in ((lines, "getlines"), (color, "can_colorize")):
                v = vars(o).get(n)
                if isinstance(v, types.MethodType) and v.__name__.endswith("__patched_linecache_getlines"):
                    setattr(o, n, Marked("__patched_linecache_getlines"))
                elif isinstance(v, types.FunctionType):
                    assert v() is False and v(1, a=2) is False
                    setattr(o, n, Marked("no color"))
            if before is LEFT:
                del builtins._
            else:
                builtins._ = before
    return Left([t], *left), u, [n for n in RUNNER if n in ("test", "debugger", "save_linecache_getlines")], run, attrs + [["builtins._", val(7)]], places + [("builtins.", held, "_")]


class Marked(Obj):
    """Something that is known by its name"""

    def __init__(self, name):
        self.mark = name


def op_summarize(w):
    r = w.rng
    w.bad = r.choice([0, 0, .02])
    u = runner(w, _stats=a_table(r))
    if r.random() < .4 and hasattr(u, "_stats"):
        u._stats = {n: v for n, v in u._stats.items() if v[0] == 0}
    u.DIVIDER = r.choice(["***", 5, Ob(w)])
    left, call = given(w, "verbose", some=lambda w, n: r.choice([None, True, True, False, 1, w.obj()]))
    colors = Ob(w)
    colors.gives = {n: (lambda n: lambda w: n)(r.choice(["", "<%s>" % n])) for n in ("BOLD_GREEN", "BOLD_RED", "GREEN", "RED", "RESET", "YELLOW")}

    def run():
        with Patch((D, "_colorize", types.SimpleNamespace(get_colors=w.fn("_colorize.get_colors", lambda w: colors))), (D, "print", w.fn("print")), (D, "_n_items", w.fn("_n_items", lambda w: "N items")), (D, "TestResults", w.fn("TestResults"))):
            return call(u.summarize)
    return Left([], *left), u, RUNNER + ["DIVIDER"], run


FAILED = ["test", "example", "got", "exc_info"]


def init_of(c):
    def op(w):
        u, a = c.__new__(c), [w.some() for _ in range(3)]
        return a, u, FAILED, lambda: u.__init__(*a)
    return op


def str_of(c):
    def op(w):
        u = c.__new__(c)
        for n in FAILED:
            if w.rng.random() < .9:
                setattr(u, n, w.rng.choice([Side(w), Side(w), "n", "", None, 5, 10 ** 4300]))
        return [], u, FAILED, u.__str__
    return op


op_failureInit, op_unexpectedInit = init_of(D.DocTestFailure), init_of(D.UnexpectedException)
op_failureStr, op_unexpectedStr = str_of(D.DocTestFailure), str_of(D.UnexpectedException)


def op_debugRun(w):
    u, t = D.DebugRunner.__new__(D.DebugRunner), a_test(w)
    left, call = given(w, "compileflags", "out", "clear_globs")

    def above(me, *a):
        return w.call("DocTestRunner.run", (Marked("self" if me is u else "another runner"), *a))

    def run():
        with Patch((D, "DocTestRunner", types.SimpleNamespace(run=above))):
            return call(u.run, t)
    return Left([t], *left), u, [], run


def raising(name, report):
    def op(w):
        u, a = D.DebugRunner.__new__(D.DebugRunner), [w.some() for _ in range(4)]

        def run():
            with Patch((D, name, w.fn(name, lambda w: P.make(w.rng.choice([RuntimeError, KeyboardInterrupt, OSError, P.EOF2]), w.rng.choice(["", "t"]))))):
                return getattr(u, report)(*a)
        return a, u, [], run
    return op


op_debugUnexpected, op_debugFailure = raising("UnexpectedException", "report_unexpected_exception"), raising("DocTestFailure", "report_failure")


METHODS.update({"run": None, "summarize": None, "merge": None, "find": lambda w: Sorting(w), "addSubTest": None, "addTest": None, "failureException": None, "split": lambda w: [P.word(w.rng) for _ in range(w.rng.randrange(4))]})


class Kept:
    """The globals of doctest with these names while f runs; what they are at the end is kept"""

    def __init__(self, w, **values):
        self.values = {n: v for n, v in values.items() if w.rng.random() < .97}
        self.names = list(values)
        self.attrs = [["doctest." + n, val(v)] for n, v in self.values.items()]
        self.places = [("doctest.", self.__dict__.setdefault("last", types.SimpleNamespace()), n) for n in values]

    def run(self, f, *patches):
        with Patch(*((D, n, None) for n in self.names), *patches):
            for n in self.names:
                if n in self.values:
                    setattr(D, n, self.values[n])
                else:
                    delattr(D, n)
            try:
                return f()
            finally:
                vars(self.last).update({n: vars(D)[n] for n in self.names if n in vars(D)})
                for n in self.names:
                    setattr(D, n, None)


def space(w, plain):
    """An object whose copy is a dict, or an object"""
    r = w.rng

    class Space(Ob):
        def copy(self):
            return w.call("copy", (self,), {}, lambda w: r.choice([GlobsOb(w), {}, {"a": 0, "c": 3}, {"__name__": None}, {"__file__": 1}]) if plain else GlobsOb(w))
    return Space(w)


def master(w):
    v = w.rng.choice([None, None, Ob(w)])
    w.sets = [(D, "doctest.", [lambda w: ("master", w.rng.choice([None, Ob(w)]))])]
    return Kept(w, master=v)


def runners(w):
    maker = lambda n: (D, n, w.fn(n, Ob))
    return maker("DocTestFinder"), maker("DebugRunner"), maker("DocTestRunner"), (D, "TestResults", w.fn("TestResults"))


def globs_of(w, given_):
    r = w.rng
    extra = r.choice([LEFT, LEFT, None, {}, {"a": 1}, {"__name__": "n", "b": 2}, w.obj()])
    plain = extra in (LEFT, None) or isinstance(extra, dict)
    given_["globs"] = r.choice([LEFT, None]) if plain and r.random() < .5 else space(w, plain)
    given_["extraglobs"] = extra


def named(values):
    return {n: v for n, v in values.items() if v is not LEFT}


def op_testmod(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    k = master(w)
    some = lambda *v: r.choice([LEFT, LEFT, *v])
    m = r.choice([LEFT, None, Ob(w), Ob(w), Ob(w), thing(w), Tup.of(w), Tup.of(w, 1)])
    names = ("m", "name", "globs", "verbose", "report", "optionflags", "extraglobs", "raise_on_error", "exclude_empty")
    a = dict.fromkeys(names, LEFT)
    a.update(m=m, name=some(None, "n", "", 5), verbose=some(None, True, w.obj()), report=some(True, False, 0, None, w.obj()), optionflags=some(0, 8, None), raise_on_error=some(True, False, 1, w.obj()), exclude_empty=some(True, None))
    globs_of(w, a)
    ismodule = lambda o: w.call("inspect.ismodule", (o,), {}, lambda w: not isinstance(o, Tup) and r.random() < (.95 if isinstance(o, Ob) else .1))
    get = w.fn("sys.modules.get", lambda w: r.choice([Ob(w), Ob(w), None]))
    return Left([], *a.values()), None, [], lambda: k.run(lambda: D.testmod(**named(a)), *runners(w), (D, "sys", types.SimpleNamespace(modules=types.SimpleNamespace(get=get))), (D, "inspect", types.SimpleNamespace(ismodule=ismodule))), k.attrs, k.places


def op_testfile(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    k = master(w)
    some = lambda *v: r.choice([LEFT, LEFT, *v])
    names = ("module_relative", "name", "package", "globs", "verbose", "report", "optionflags", "extraglobs", "raise_on_error", "parser", "encoding")
    a = dict.fromkeys(names, LEFT)
    a.update(module_relative=some(True, False, 0, w.obj()), name=some(None, "n", "", 5), package=some(None, "", "p", w.obj()), verbose=some(None, True, w.obj()), report=some(True, False, 0, None, w.obj()), optionflags=some(0, 8, None),
             raise_on_error=some(True, False, 1, w.obj()), parser=some(Ob(w)), encoding=some(None, "", "latin-1", w.obj()))
    globs_of(w, a)
    f = r.choice(["f.txt", "", w.obj(), None])
    load = w.fn("_load_testfile", lambda w: r.choice([("text", "/d/f"), ("", ""), [w.obj(), w.obj()], None]), [OSError, UnicodeDecodeError])
    path = types.SimpleNamespace(path=types.SimpleNamespace(basename=w.fn("os.path.basename", lambda w: r.choice(["f", ""]))))
    parse = lambda self, *x: w.call("get_doctest", (self, *x))
    return Left([f], *a.values()), None, [], lambda: k.run(lambda: D.testfile(f, **named(a)), *runners(w), (D, "_load_testfile", load), (D, "os", path), (D.DocTestParser, "get_doctest", parse)), k.attrs, k.places


def op_runExamples(w):
    w.bad = w.rng.choice([0, .05, .1])
    f, g = thing(w), w.some()
    left, call = given(w, "verbose", "name", "compileflags", "optionflags")

    def run():
        with Patch(*runners(w)):
            return call(D.run_docstring_examples, f, g)
    return Left([f, g], *left), None, [], run


class Bits(Ob):
    """An object that is no int, with & and !="""

    def __and__(self, o):
        return self.w.call("&", (self, o), {}, Bits)

    def __ne__(self, o):
        return self.w.call("!=", (self, o), {}, truth)


def op_setReportflags(w):
    r = w.rng
    k = Kept(w, _unittest_reportflags=r.choice([0, 64, 128, None, w.obj()]))
    f = r.choice([sum(1 << b for b in r.sample(range(6, 11), r.randrange(6))), 1 << r.randrange(13), 1984, 1985, 4032, r.randrange(4096), 0, True, False, -1, -64, 10 ** 4300, 2 ** 64 + 64, None, "x", "", Bits(w), Bits(w)])
    error = w.fn("ValueError", lambda w: P.make(r.choice([ValueError, ValueError, UnicodeDecodeError]), "t"))
    return [f], None, [], lambda: k.run(lambda: D.set_unittest_reportflags(f), (D, "ValueError", error)), k.attrs, k.places


# The unittest part
class Sorting(list):
    """The tests that find gives; the new order is what a call says"""

    def __init__(self, w):
        super().__init__(SuiteTest(w) for _ in range(w.rng.choice([0, 0, 1, 2, 3])))
        self.w = w

    def sort(self):
        self[:] = self.w.call("sort", (list(self),), {}, lambda w: w.rng.sample(self, len(self)), [TypeError])


class SuiteTest(Ob):
    def __init__(self, w):
        super().__init__(w)
        self.gives = {"examples": lambda w: [None] * w.rng.choice([0, 1, 1, 2]), "filename": lambda w: w.rng.choice([None, "", "f.py", 0, w.obj()])}

    def __setattr__(self, n, v):
        if n == "filename":
            return self.w.call("setattr", (self, n, v))
        object.__setattr__(self, n, v)


class NameOb(Side):
    def __radd__(self, o):
        return self.w.call("+", (o, self))


def dotted(w):
    return w.rng.choice(["n", "a.b", "a.b.c", "", ".x", "a.", "..", "é.b", "a.b", None, 5, True, NameOb(w), NameOb(w)])


class Act(Ob):
    """A method that was looked up; its call is a step of its own"""

    def __init__(self, w, give=truth):
        super().__init__(w)
        self.give = give

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, self.give)


class Looked(Ob):
    """An object whose methods are looked up by a call, which may raise, before their arguments are made"""

    def __getattr__(self, n):
        if n in ("n", "w", "gives") :
            return super().__getattr__(n)
        return self.w.call("getattr", (self, n), {}, lambda w: Act(w, self.gives.get(n, truth)), [AttributeError])


def case_test(w):
    r = w.rng
    if r.random() < .06:
        return r.choice([None, 5, "x"])
    e = Called(w)
    e.gives = {"name": dotted, "filename": lambda w: r.choice([None, "f.py", "é%s", Side(w), 10 ** 4300]), "globs": lambda w: r.choice([Looked(w)] * 15 + [None, 5]),
               "lineno": lambda w: r.choice([None, 0, 3, 3, -1, 10 ** 4300, Side(w), True, Tup.of(w), Tup.of(w, 3), Tup.of(w, Side(w)), Tup.of(w, None, 1), Tup.of(w, Side(w), 1, 2), Tup.of(w, 10 ** 4300, 1)])}
    return e


def case(w, cls=None, **more):
    """A case with the attributes of __init__, now and then without one"""
    r = w.rng
    cls = cls or D.DocTestCase
    c = cls.__new__(cls)
    values = {"_dt_test": case_test(w), "_dt_optionflags": r.choice([0, 8]), "_dt_checker": r.choice([None, w.obj()]), "_dt_setUp": r.choice([None, Called(w), Called(w)]), "_dt_tearDown": r.choice([None, Called(w), Called(w)]),
              "_dt_globs": w.obj(), "_test_result": r.choice([None, w.obj()])} | more
    for n, v in values.items():
        if r.random() < .99:
            setattr(c, n, v)
    w.sets = [(c, "self.", [lambda w: ("_dt_test", case_test(w)), lambda w: ("_dt_setUp", w.rng.choice([None, Called(w)])), lambda w: ("_dt_tearDown", w.rng.choice([None, Called(w)])), lambda w: ("_dt_checker", w.obj()), lambda w: ("_dt_globs", w.obj())])]
    w.bad = r.choice([0, .05, .1])
    return c


CASE = ["_dt_test", "_dt_optionflags", "_dt_checker", "_dt_setUp", "_dt_tearDown", "_dt_globs", "_test_result"]
MINE_RUNNER = ["_test_case", "_test_result", "_examplenum", "_checker", "optionflags"]


def case_runner(w):
    r = w.rng
    u = D._DocTestCaseRunner.__new__(D._DocTestCaseRunner)
    result = lambda w: w.rng.choice([Looked(w)] * 6 + [None, None, 5, "x"])

    def checker(w):
        c = Looked(w)
        c.gives = {"output_difference": lambda w: pieces(w.rng, ["Expected:\n", "\n", "\n", "x", " \n", "\r"], 5)}
        return w.rng.choice([c] * 15 + [None])
    number = lambda w: w.rng.choice([0, 0, 1, 2, 7, 10 ** 4299, 10 ** 4300, -3])
    for n, v in {"_test_case": r.choice([Looked(w)] * 15 + [None]), "_test_result": result(w), "_examplenum": number(w), "_checker": checker(w), "optionflags": some_flags(r)}.items():
        if r.random() < .985:
            setattr(u, n, v)
    w.sets = [(u, "self.", [lambda w: ("_test_case", Looked(w)), lambda w: ("_checker", checker(w)), lambda w: ("_test_result", result(w)), lambda w: ("_examplenum", number(w)), lambda w: ("optionflags", 5)])]
    w.bad = r.choice([0, .05, .1])
    return u


def op_caseRunnerInit(w):
    u = D._DocTestCaseRunner.__new__(D._DocTestCaseRunner)
    a, c, t = [w.some() for _ in range(w.rng.randrange(3))], w.some(), w.some()
    k = {n: w.some() for n in w.rng.sample(["checker", "verbose", "optionflags", "x"], w.rng.randrange(4))}

    def run():
        with Patch((D.DocTestRunner, "__init__", lambda self, *a, **k: w.call("DocTestRunner.__init__", (self, *a), k))):
            return u.__init__(*a, test_case=c, test_result=t, **k)
    return [a, c, t, k], u, MINE_RUNNER, run


def unittest_of(w):
    return D, "unittest", types.SimpleNamespace(SkipTest=unittest.SkipTest, case=types.SimpleNamespace(_SubTest=w.fn("unittest.case._SubTest"), _addSkip=w.fn("unittest.case._addSkip")))


def op_subTest(w):
    u = case_runner(w)

    def run():
        with Patch(unittest_of(w)):
            return u._subTest()
    return [], u, MINE_RUNNER, run


def told_by(report, n):
    def op(w):
        u, e, t = case_runner(w), an_example(w), a_test(w)
        a = [w.some(), t, e, w.some()][:n]
        if report == "report_unexpected_exception":
            a[3] = tuple(w.some() for _ in range(3))
        u._subTest, u._add_traceback = w.fn("self._subTest"), w.fn("self._add_traceback")

        def run():
            with Patch(unittest_of(w), (D, "type", w.fn("type"))):
                return getattr(u, report)(*a)
        return a, u, MINE_RUNNER, with_indent(w, run)
    return op


op_addSkip, op_addSuccess, op_addUnexpected, op_addFailure = told_by("report_skip", 3), told_by("report_success", 4), told_by("report_unexpected_exception", 4), told_by("report_failure", 4)


def op_addTraceback(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    number = lambda w: r.choice([None, 0, 3, 3, 7, 10 ** 4300, -10 ** 4300])
    a = [w.some(), a_test(w, lineno=once(w, number)), an_example(w, lineno=once(w, number))]

    def run():
        with Patch((D, "types", types.SimpleNamespace(SimpleNamespace=w.fn("types.SimpleNamespace")))):
            return D._DocTestCaseRunner._add_traceback(None, *a)
    return a, None, [], run


def above(w, *names):
    """Methods of unittest.TestCase as calls"""
    ask = lambda n: lambda self, *a, **k: w.call("unittest.TestCase." + n, (self, *a), k)
    return [(unittest.TestCase, n, ask(n)) for n in names]


def op_caseInit(w):
    c, t = D.DocTestCase.__new__(D.DocTestCase), w.some()
    left, call = given(w, "optionflags", "setUp", "tearDown", "checker")

    def run():
        with Patch(*above(w, "__init__")):
            return call(c.__init__, t)
    return Left([t], *left), c, CASE, run


def of_case(method, cls=None, text=False, **mine):
    def op(w):
        c = case(w, cls)
        a = [w.rng.choice(["E", "E\n", "", None, 5, 10 ** 4300, Side(w)])] if text else []
        for n, exc in mine.items():
            setattr(c, n, w.fn("self." + n, None, exc))
        return a, c, CASE, lambda: getattr(c, method)(*a)
    return op


op_caseSetUp, op_caseTearDown = of_case("setUp"), of_case("tearDown")
op_failureText, op_caseId, op_caseRepr, op_caseShort = of_case("format_failure", text=True), of_case("id"), of_case("__repr__"), of_case("shortDescription")
op_fileFailure, op_fileId, op_fileRepr = of_case("format_failure", D.DocFileCase, True), of_case("id", D.DocFileCase), of_case("__repr__", D.DocFileCase)


def op_caseRun(w):
    c = case(w)
    left, call = given(w, "result")

    def run():
        with Patch(*above(w, "run")):
            return call(c.run)
    return Left([], *left), c, CASE, run


class Ored(Ob):
    """An object that is no int, with & and |"""

    def __and__(self, o):
        return self.w.call("&", (self, o), {}, truth)

    def __or__(self, o):
        return self.w.call("|=", (self, o), {}, lambda w: w.rng.choice([Ored(w), 8, None]))

    def __ror__(self, o):
        return self.w.call("|=", (o, self), {}, lambda w: w.rng.choice([Ored(w), 8, None]))


def op_runCase(w):
    r = w.rng
    flags = lambda: r.choice([0, 8, 8, 64, 512, 1024, 2048, 72, True, False, True, -1, -2048, -1985, -4032, 10 ** 4300, r.randrange(4096), None, "x", Ored(w), Ored(w)])
    c = case(w, _dt_optionflags=flags())
    k = Kept(w, _unittest_reportflags=r.choice([0, 64, 128, 1536, True, False, None, flags(), flags()]))

    def results(w):
        o, v = Ob(w), Side(w)
        v.place = {"skipped": v}, "skipped"
        o.gives = {"skipped": lambda w: r.choice([0, 1, 2, 2, v]), "attempted": lambda w: r.choice([0, 1, 2, 2, True, Side(w)])}
        return o

    def runner(w):
        o = Ob(w)
        o.run = lambda *a, **k: w.call("run", (o, *a), k, results)
        return o
    ask = lambda *a: w.call("getattr", a, {}, truth)
    return [], c, CASE, lambda: k.run(c.runTest, (D, "getattr", ask), (D, "_DocTestCaseRunner", w.fn("_DocTestCaseRunner", runner))), k.attrs, k.places


def op_caseDebug(w):
    c = case(w)
    c.setUp, c.tearDown = w.fn("self.setUp"), w.fn("self.tearDown")

    def run():
        with Patch((D, "DebugRunner", w.fn("DebugRunner", Ob))):
            return c.debug()
    return [], c, CASE, run


CASE_EQ = ["_dt_test", "_dt_optionflags", "_dt_setUp", "_dt_tearDown", "_dt_checker"]


def op_caseEq(w):
    return equal(w, D.DocTestCase, CASE_EQ)


def op_caseHash(w):
    return hashed(w, D.DocTestCase, CASE_EQ)


def op_skipInit(w):
    c, m = D.SkipDocTestCase.__new__(D.SkipDocTestCase), w.some()

    def run():
        with Patch((D.DocTestCase, "__init__", lambda self, *a, **k: w.call("DocTestCase.__init__", (self, *a), k))):
            return c.__init__(m)
    return [m], c, ["module"], run


def a_skip(w):
    c = D.SkipDocTestCase.__new__(D.SkipDocTestCase)
    r = w.rng
    m = Ob(w)
    m.gives = {"__name__": lambda w: r.choice(["m", "a.b", "", None, 5, 10 ** 4300, Side(w), Tup.of(w), Tup.of(w, "m"), Tup.of(w, Side(w), 1), Tup.of(w, Side(w))])}
    if r.random() < .97:
        c.module = r.choice([m, m, m, m, None, 5, "x"])
    return c


def op_skipSetUp(w):
    c = a_skip(w)
    w.bad = .5
    c.skipTest = w.fn("self.skipTest", None, [unittest.SkipTest])
    return [], c, ["module"], c.setUp


def op_testSkip(w):
    c = a_skip(w)
    return [], c, ["module"], c.test_skip


def op_skipShort(w):
    c = a_skip(w)
    return [], c, ["module"], w.rng.choice([c.shortDescription, c.__str__])


def op_removeTest(w):
    i = w.some()
    return [i], None, [], lambda: D._DocTestSuite._removeTestAtIndex(D._DocTestSuite.__new__(D._DocTestSuite), i)


def some_options(w, *names):
    return {n: w.some() for n in w.rng.sample(names, w.rng.randrange(len(names) + 1))}


def a_module(w):
    m = Ob(w)
    m.gives = {"__file__": lambda w: w.rng.choice(["m.py", "m.pyc", "m.pyc", ".pyc", "pyc", "", None, 5, True])}
    return w.rng.choice([m] * 8 + [None, 5, "x"])


class Flags:
    def __init__(self, w):
        self.w = w

    @property
    def optimize(self):
        return self.w.call("sys.flags.optimize", (), {}, lambda w: w.rng.choice([0, 1, 2, 2, 3, -1]))


def op_docTestSuite(w):
    w.bad = w.rng.choice([0, 0, .03, .08])
    k = some_options(w, "setUp", "tearDown", "optionflags", "checker")
    left, call = given(w, "module", "globs", "extraglobs", "test_finder", some=lambda w, n: w.rng.choice([None, Ob(w), Ob(w)]) if n == "test_finder" else w.some())
    maker = lambda n: (D, n, w.fn(n, Ob))

    def run():
        with Patch(maker("DocTestFinder"), maker("_DocTestSuite"), maker("SkipDocTestCase"), maker("DocTestCase"), (D, "_normalize_module", w.fn("_normalize_module", a_module)), (D, "sys", types.SimpleNamespace(flags=Flags(w)))):
            return call(lambda *a, **q: D.DocTestSuite(*a, **q, **k))
    return Left([k], *left), None, [], run


def op_docFileTest(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    k = some_options(w, "setUp", "tearDown", "optionflags", "checker")
    some = lambda *v: r.choice([LEFT, LEFT, *v])
    a = {"module_relative": some(True, False, 0, w.obj()), "package": some(None, "", "p", w.obj()), "globs": some(None, space(w, True), space(w, False)), "parser": some(Ob(w)), "encoding": some(None, "", "latin-1", w.obj())}
    f = r.choice(["f.txt", "", w.obj(), None])
    load = w.fn("_load_testfile", lambda w: r.choice([("text", "/d/f"), ("", ""), [w.obj(), w.obj()], None]), [OSError, UnicodeDecodeError])
    path = types.SimpleNamespace(path=types.SimpleNamespace(basename=w.fn("os.path.basename", lambda w: r.choice(["f", ""]))))

    def run():
        with Patch((D, "_load_testfile", load), (D, "os", path), (D, "DocFileCase", w.fn("DocFileCase")), (D.DocTestParser, "get_doctest", lambda self, *x: w.call("get_doctest", (self, *x)))):
            return D.DocFileTest(f, **named(a), **k)
    return Left([f, k], *a.values()), None, [], run


def op_docFileSuite(w):
    w.bad = w.rng.choice([0, .03, .1])
    k = some_options(w, "module_relative", "package", "globs", "encoding", "optionflags")
    paths = [w.rng.choice(["a", "b.txt", "", None]) for _ in range(w.rng.randrange(4))]

    def run():
        with Patch((D, "_DocTestSuite", w.fn("_DocTestSuite", Ob)), (D, "_normalize_module", w.fn("_normalize_module")), (D, "DocFileTest", w.fn("DocFileTest"))):
            return D.DocFileSuite(*paths, **k)
    return [paths, k], None, [], run


# Scripts, the debug functions, _TestClass and _test
def op_script(w):
    r = w.rng
    s = docstring(w) if r.random() < .6 else "".join(r.choice(["#\n", ">>> #\n", ">>> 1\n", "2\n", "\n", " \n", "a \n", "x", "  b\t\n", ">>> f(\n... 1)\n", "# c\n", "\u2028\n"]) for _ in range(r.randrange(8)))
    s = r.choice([None, 5, True]) if r.random() < .05 else s
    flags, run = table(w, lambda: D.script_from_examples(s))
    return [flags, s], None, [], run


def op_testSource(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    name = r.choice(["n", "n", "n", None, 1, Side(w)])

    def one(w):
        o, v = Ob(w), Side(w)
        v.place = {"x": v}, "x"
        o.gives = {"name": lambda w: r.choice(["n", "n", "m", True, v])}
        return o

    def finder(w):
        o = Ob(w)
        o.find = lambda *a: w.call("find", (o, *a), {}, lambda w: [one(w) for _ in range(r.randrange(4))])
        return o
    error = w.fn("ValueError", lambda w: P.make(r.choice([ValueError, ValueError, UnicodeDecodeError]), "t"))
    m = w.some()

    def run():
        with Patch((D, "_normalize_module", w.fn("_normalize_module")), (D, "DocTestFinder", w.fn("DocTestFinder", finder)), (D, "ValueError", error), (D, "script_from_examples", w.fn("script_from_examples"))):
            return D.testsource(m, name)
    return [m, name], None, [], run


def op_debugSrc(w):
    t = w.some()
    left, call = given(w, "pm", "globs")

    def run():
        with Patch((D, "script_from_examples", w.fn("script_from_examples")), (D, "debug_script", w.fn("debug_script"))):
            return call(D.debug_src, t)
    return Left([t], *left), None, [], run


class Debugger(Ob):
    def run(self, *a):
        return self.w.call("run", (self, *a))

    def interaction(self, frame, tb):
        assert tb is sys.exception().__traceback__
        return self.w.call("interaction", (self, frame, [Marked("traceback"), sys.exception()]))

    def reset(self):
        return self.w.call("reset", (self,))


def op_debugScript(w):
    r = w.rng
    w.bad = r.choice([0, .1, .4])
    t = r.choice(["x = 1\n", "it's\n\t\\é\x00\u2028", "", None, 5, 10 ** 4300, Ob(w), Tup.of(w), Tup.of(w, "x"), Tup.of(w, "x", Ob(w))])
    left, call = given(w, "pm", "globs", some=lambda w, n: r.choice([True, True, False, None, 1, w.obj()]) if n == "pm" else r.choice([None, {}, 0, Ob(w), Ob(w)]))

    def run():
        with Patch((D, "exec", w.fn("exec")), (D, "print", w.fn("print")), (pdb, "Pdb", w.fn("pdb.Pdb", Debugger))):
            return call(D.debug_script, t)
    return Left([t], *left), None, [], run


def op_debugOne(w):
    m, n = w.some(), w.some()
    left, call = given(w, "pm")

    def run():
        with Patch((D, "_normalize_module", w.fn("_normalize_module", lambda w: w.rng.choice([Thing(w)] * 6 + [None, "x", 5]))), (D, "testsource", w.fn("testsource")), (D, "debug_script", w.fn("debug_script"))):
            return call(D.debug, m, n)
    return Left([m, n], *left), None, [], run


class Powered(Ob):
    def __pow__(self, o):
        return self.w.call("**", (self, o))


def of_class(method, *a):
    def op(w):
        t = object.__new__(D._TestClass)
        if w.rng.random() < .95:
            t.val = w.rng.choice([None, True, False, 0, 3, -7, 10 ** 4300, "", "x", Powered(w), Powered(w)])
        a_ = [thing(w) for _ in a]
        return a_, t, ["val"], lambda: getattr(t, method)(*a_)
    return op


op_tcInit, op_tcSquare, op_tcGet = of_class("__init__", "val"), of_class("square"), of_class("get")


class Path(Ob):
    def insert(self, *a):
        return self.w.call("sys.path.insert", a)

    def __delitem__(self, i):
        assert i == 0
        return self.w.call("del sys.path[0]")


METHODS.update({"add_argument": None, "parse_args": lambda w: w.arguments})


def op_testMain(w):
    r = w.rng
    w.bad = r.choice([0, 0, .02, .05])
    args = w.arguments = Ob(w)
    counts = lambda w: (r.choice([0, 0, 0, 1, 7]), r.randrange(9))

    def patched():
        old = sys.modules["argparse"]
        sys.modules["argparse"] = types.SimpleNamespace(ArgumentParser=w.fn("argparse.ArgumentParser", Ob))
        split = w.fn("os.path.split", lambda w: (r.choice(["", "/d", "d"]), r.choice(["m.py", "m.py", ".py", "é.py", "x"])))
        try:
            with Patch((D, "sys", types.SimpleNamespace(path=Path(w))), (D, "os", types.SimpleNamespace(path=types.SimpleNamespace(split=split))), (D, "__import__", w.fn("__import__")), (D, "testmod", w.fn("testmod", counts)), (D, "testfile", w.fn("testfile", counts))):
                return D._test()
        finally:
            sys.modules["argparse"] = old
    flags, run = table(w, patched)
    names = list(flags) + (["X", "it's"] if r.random() < .1 else [])
    args.gives = {"file": lambda w: [r.choice(["d/m.py", "m.py", ".py", "f.txt", "py", "", "m.pyc", "a.py.txt"]) for _ in range(r.choice([0, 1, 1, 2, 3]))], "verbose": lambda w: r.choice([True, False]), "option": lambda w: [r.choice(names) for _ in range(r.randrange(4) if names else 0)], "fail_fast": truth}
    return [flags], None, [], run


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"script": 6, "testSource": 3, "debugScript": 4, "testMain": 6, "runCase": 6, "docTestSuite": 5, "addFailure": 3, "docFileTest": 3, "failureText": 4, "testmod": 4, "testfile": 4, "runExamples": 2, "setReportflags": 2, "debugRun": 2, "runInner": 14, "summarize": 6, "runTest": 6, "patchedGetlines": 5, "failureHeader": 4, "merge": 3, "recordOutcome": 3, "runnerInit": 2, "checkOutput": 10, "outputDifference": 7, "toAscii": 2, "fancyDiff": 3, "finderStep": 9, "findLineno": 9, "find": 6, "fromModule": 4, "getTest": 4, "parse": 9, "getExamples": 3, "getDoctest": 3, "parseExample": 8, "findOptions": 6, "minIndent": 2, "checkPromptBlank": 2, "checkPrefix": 2, "exampleEq": 4, "docTestEq": 4, "docTestLt": 5, "docTestRepr": 2, "exampleInit": 2, "ellipsis": 4, "relative": 4, "load": 2, "normalize": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, holder, names, run, *more = OPS[name](w)
    attrs = [["self." + n, val(v)] for n, v in vars(holder).items() if n in names] if holder is not None else []
    attrs += more[0] if more else []
    args_ = [val(a) for a in args]
    left = [None if x is None else [val(x[0])] for x in getattr(args, "left", [])]
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except P.Shape:
        raise
    except BaseException as e:
        r = ["exc", type(e).__name__, val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    also = more[1] if more[1:] else []
    now = [([val(vars(holder)[n])] if n in vars(holder) else None) for n in names] + [[val(vars(o)[n])] if n in vars(o) else None for _, o, n in also]
    return {"mod": "textlibs", "fn": "dt.run", "op": name, "args": args_, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in names] + [p + n for p, _, n in also], "_py": [r, w.log, now]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    warnings.simplefilter("ignore")
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
