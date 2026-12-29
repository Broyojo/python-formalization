"""Differential test of Lib/doctest.py.

    python3 difftest/textlibs_doctest.py --cases 20000 --seed 1

The real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute (the World of textlibs_pdbout.py). The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments, have the same outcome and leave the same attributes."""

import collections
import doctest as D
import types
import warnings

import common
import textlibs_pdbout as P
from textlibs_pdbout import LEFT, Left, Obj, Patch, given

SEEN = collections.Counter()
INT = [0, 1, 2, 3, 7, -1, 10 ** 4299, 10 ** 4300, -10 ** 4300]
base_val = P.val


class Globals:
    """Stands for what globals() of doctest gives"""


def val(x):
    if x is Globals:
        return {"m": "globals"}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if "mark" in vars(type(x)):
        return {"m": type(x).mark}
    if type(x) is D.DocTestParser:
        return {"m": "parser"}
    if isinstance(x, (D._SpoofOut, D.TestResults, D.DocTest)):
        return {"m": "self"}
    if type(x) is D.Example:
        return [val(v) for v in (x.source, x.want, x.exc_msg, x.lineno, x.indent, x.options)]
    if isinstance(x, (list, tuple)):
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


def op_relative(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    m = Ob(w) if r.random() < .8 else thing(w)
    has = r.choice([True, False, False])
    name = r.choice(["__main__", "__main__", "sys", "a'b", None, 10 ** 4300, "x"])
    if isinstance(m, Ob):
        m.gives = {"__file__": lambda w: r.choice(["/d/m.py", None]), "__name__": lambda w: name if r.random() < .95 else thing(w), "__path__": lambda w: [w.some() for _ in range(r.randrange(4))]}
    path = pieces(r, ["a", "/", "/", "b.txt", "..", "\\", "é"], 6)
    argv = r.choice([[], [""], ["", "x"], ["/s/t.py"], ["t.py", ""], [w.obj()]])
    join = w.fn("os.path.join", lambda w: "/j%d" % r.randrange(9))
    path_ = types.SimpleNamespace(join=join, split=w.fn("os.path.split", lambda w: ("/s", "t")), exists=w.fn("os.path.exists", lambda w: r.random() < .3))

    def run():
        with Patch((D, "inspect", types.SimpleNamespace(ismodule=w.fn("inspect.ismodule", lambda w: isinstance(m, Ob) and r.random() < .95))), (D, "sys", types.SimpleNamespace(argv=argv)),
                   (D, "hasattr", w.fn("hasattr", lambda w: r.choice([True, False]) if has else r.random() < .3)), (D, "os", types.SimpleNamespace(curdir=".", path=path_))):
            return D._module_relative_path(m, path)
    return [m, path], None, [], run, [["sys.argv", val(argv)]]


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


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"checkOutput": 10, "outputDifference": 7, "toAscii": 2, "fancyDiff": 3, "finderStep": 9, "findLineno": 9, "find": 6, "fromModule": 4, "getTest": 4, "parse": 9, "getExamples": 3, "getDoctest": 3, "parseExample": 8, "findOptions": 6, "minIndent": 2, "checkPromptBlank": 2, "checkPrefix": 2, "exampleEq": 4, "docTestEq": 4, "docTestLt": 5, "docTestRepr": 2, "exampleInit": 2, "ellipsis": 4, "relative": 4, "load": 2, "normalize": 2}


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
