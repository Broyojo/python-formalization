"""Differential test of Lib/pydoc.py.

    python3 difftest/textlibs_pydoc.py --cases 20000 --seed 1

As in textlibs_doctest.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments and have the same outcome."""

import __future__
import collections
import inspect
import types
import warnings
from annotationlib import Format

import pydoc as D

import common
import textlibs_doctest as DT
import textlibs_pdbout as P
from textlibs_doctest import Ob, module, pieces, thing
from textlibs_pdbout import Left, Patch, given

SEEN = collections.Counter()
doc_val = DT.val


def val(x):
    if x is Format.STRING:
        return {"m": "Format.STRING"}
    if x is __future__:
        return {"m": "__future__"}
    return doc_val(x)


DT.val = P.val = val
NONTEXT = [None, True, False, 0, 7, -1]


def textish(w, t, odd=.06):
    """The text, or now and then a value that is none"""
    return w.rng.choice(NONTEXT) if w.rng.random() < odd else t


class Kept(Ob):
    """The module of the class must not hide the one that is asked for; it is asked once, also when it raises AttributeError"""
    @property
    def __module__(self):
        try:
            return self.w.call("getattr", (self, "__module__"), {}, self.gives["__module__"], [AttributeError])
        except AttributeError as e:
            self.__dict__["lost"] = e
            raise

    def __getattr__(self, n):
        if n == "__module__":
            raise self.__dict__.pop("lost")
        return super().__getattr__(n)


class Mod(Ob):
    """A name for a module: it is compared by a call, from both sides"""

    def __ne__(self, other):
        return self.w.call("!=", (other, self))


WORDS = ["\n", "\n", " ", "  ", "a", "x y", "\t", "\r", "\n\n", "é", "\u3000", "\x0c", "\x1f", "\xa0", "\u2028", "."]


def op_pathDirs(w):
    r = w.rng
    w.bad = r.choice([0, .02, .1])
    dirs = ["", "/a", "/A", "/a/", "é", None, False, 0]
    path = types.SimpleNamespace(abspath=w.fn("os.path.abspath", lambda w: r.choice(["/a", "/A", "/b", "/a b"])), normcase=w.fn("os.path.normcase", lambda w: r.choice(["/a", "/b", "/c"])), isdir=w.fn("os.path.isdir", lambda w: r.choice([True, True, True, False, 0, 1])))
    s = module("sys", rng=r, path=[r.choice([*dirs, Ob(w)]) for _ in range(r.randrange(6))])

    def run():
        with Patch((D, "sys", s), (D, "os", types.SimpleNamespace(path=path))):
            return D.pathdirs()
    return [], None, [], run, [["sys." + n, val(v)] for n, v in vars(s).items() if n == "path"]


def inspecting(w, give, *names):
    return Patch((D, "inspect", types.SimpleNamespace(**{n: w.fn("inspect." + n, give) for n in names})))


def doc_text(w):
    return w.rng.choice([pieces(w.rng, WORDS, 8), pieces(w.rng, WORDS, 8), pieces(w.rng, WORDS, 4), None, None, "", 0])


def op_docOf(w):
    o = thing(w)

    def run():
        with inspecting(w, None, "getdoc"):
            return D._getdoc(o)
    return [o], None, [], run


def op_getDoc(w):
    o = thing(w)

    def run():
        with inspecting(w, doc_text, "getdoc", "getcomments"):
            return D.getdoc(o)
    return [o], None, [], run


def op_splitDoc(w):
    t = textish(w, pieces(w.rng, WORDS, 10))
    return [t], None, [], lambda: D.splitdoc(t)


class Sig(Ob):
    def format(self, **k):
        return self.w.call("signature.format", (self,), k)


def op_argSpec(w):
    r = w.rng
    o = thing(w)
    w.bad = r.choice([.02, .3])
    P.EXC, old = [ValueError, UnicodeDecodeError, TypeError, *P.EXC], P.EXC
    spec = lambda w: r.choice([None, "", "(self)", "($self, /)", "($self, /, x)", r.choice(["(", "($", "", "(("]) + r.choice(["self", "é", "²", "a.b", "", "x_1", "$module"]) + pieces(r, [",", " ", "/", ")", "x", "\n", "*", "=", "$", ", ", "/, ", "\u3000"], 8)])
    asked = {"__name__": lambda w: r.choice(["", "f", "<lambda>", "<lambda> ", "é" * 90, "x" * 79, None, True, 3, Named(w)]), "__text_signature__": spec, "__self__": lambda w: r.choice([None, None, 0, False, "", "x", Ob(w), Ob(w)])}

    def run():
        try:
            with Patch((D, "getattr", lambda *a: w.call("getattr", a, {}, asked[a[1]], [AttributeError, TypeError])), (D, "inspect", types.SimpleNamespace(signature=w.fn("inspect.signature", lambda w: r.choice([None, 0, "", False]) if r.random() < .1 else Sig(w), [ValueError, TypeError])))):
                return D._getargspec(o)
        finally:
            P.EXC = old
    return [o], None, [], run


class Named(Ob):
    """A name that is no text"""

    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.choice([0, 1, 80, 200]), [TypeError])

    def __radd__(self, t):
        return self.w.call("+", (t, self))


def of_module(w, quals):
    """An object with a name and a module, and the name of a module"""
    r = w.rng
    o = Kept(w)
    w.bad = r.choice([0, .05])
    mods = ["m", "m", "a.b", "", "é", None, None, 1, True]
    o.gives = {"__name__": lambda w: r.choice(["f", "", "é", "f", "A.f", None, 3, Named(w)]), "__module__": lambda w: r.choice(mods), "__qualname__": lambda w: r.choice(quals)}
    if r.random() < .7:  # the same module each time that it is asked
        m = r.choice(mods)
        o.gives["__module__"] = lambda w: m
    if r.random() < .05:
        o = r.choice(NONTEXT + ["x"])
    return o, Mod(w) if r.random() < .15 else r.choice(mods)


def op_className(w):
    a = of_module(w, [])
    return a, None, [], lambda: D.classname(*a)


def op_parentName(w):
    a = of_module(w, ["f", "A.f", "A.B.f", "A.B.f", "A..f", ".", ".f", "f.", "g.<locals>.f", "", "é.f", None, 5] if w.rng.random() < .5 else ["A.f", "é.B.f"])
    return a, None, [], lambda: D.parentname(*a)


def op_replace(w):
    r = w.rng
    small = lambda n=3: pieces(r, ["a", "b", "aa", "ab", "&", "<", " "], n)
    a = [textish(w, pieces(r, ["a", "b", "aa", "ab", "&", "&amp;", " ", "\n", "\x1f"], 9), .03)]
    for _ in range(r.choice([0, 1, 2, 2, 3, 4, 5, 6])):
        a.append(textish(w, small() or r.choice(["a", "b", ""]), .05))
    return a, None, [], lambda: D.replace(*a)


def op_cram(w):
    r = w.rng
    a = [textish(w, "".join(r.choice("abcdé\n") for _ in range(r.randrange(14)))), r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, -1, -7, True, False, 10 ** 4300, -10 ** 4300, 2 ** 63, None, "5"])]
    return a, None, [], lambda: D.cram(*a)


def op_stripId(w):
    r = w.rng
    t = "<x" + r.choice([" at 0x", " at 0x", " at 0x", " AT 0X", " At 0x", " at 0x1 at 0x", " at  0x", "at 0x", " at 0y"]) + "".join(r.choice("0123456789abcdefABCDEF") for _ in range(r.choice([0, 1, 5, 6, 7, 12, 16, 17, 18]))) + r.choice([">", ">", ">>", ">>>", "", "g>", " >", "é>"]) + r.choice(["", "", "", "\n", "\n\n", " ", "x", "\r"])
    if r.random() < .15:
        t += " at 0x123456>"
    t = textish(w, t)
    return [t], None, [], lambda: D.stripid(t)


YES = [True, True, 1, "x", False, False, False, 0, None, ""]


def truth(w):
    return w.rng.choice([*YES, Ob(w)])


def asking(w, *names, give=truth, exc=None):
    """The functions of inspect, each with its own name"""
    return Patch((D, "inspect", types.SimpleNamespace(**{n: w.fn("inspect." + n, give, exc) for n in names})))


def op_isData(w):
    o = thing(w)
    w.bad = .03
    rare = lambda w: w.rng.random() < .2 and truth(w)

    def run():
        with asking(w, "ismodule", "isclass", "isroutine", "isframe", "istraceback", "iscode", give=rare):
            return D.isdata(o)
    return [o], None, [], run


def op_isBound(w):
    o = thing(w)

    def run():
        with asking(w, "ismethod", "isbuiltin", "ismodule"), Patch((D, "getattr", w.fn("getattr", thing))):
            return D._is_bound_method(o)
    return [o], None, [], run


KEYS = ["a", "b", "__init__", "é", "", "x" * 90, "c"]


def op_allMethods(w):
    r = w.rng
    o = thing(w) if r.random() < .1 else Ob(w)
    w.bad = r.choice([0, 0, .05])
    if isinstance(o, Ob):
        o.gives = {"__bases__": lambda w: tuple(Ob(w) for _ in range(r.randrange(4)))}
    some = lambda w: r.sample(KEYS, r.randrange(5))

    def run():
        # the function asks for itself by its global name
        real = D.allmethods
        with Patch((D, "inspect", types.SimpleNamespace(isroutine=inspect.isroutine, getmembers=w.fn("inspect.getmembers", lambda w: [(n, thing(w)) for n in sorted(some(w))]))), (D, "getattr", w.fn("getattr", thing, [AttributeError])), (D, "allmethods", w.fn("allmethods", lambda w: {n: thing(w) for n in some(w)}))):
            return real(o)
    return [o], None, [], run


def op_splitList(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    l, p = [thing(w) for _ in range(r.randrange(7))], w.obj()
    f = lambda x: w.call("call", (p, x), {}, truth)
    return [l, p], None, [], lambda: D._split_list(l, f)


HIDDEN = ["__author__", "__builtins__", "__credits__", "__date__", "__doc__", "__file__", "__spec__", "__loader__", "__module__", "__name__", "__package__", "__path__", "__qualname__", "__slots__", "__version__", "__static_attributes__", "__firstlineno__", "__annotate_func__", "__annotations_cache__"]
SHOWN = ["__init__", "__all__", "__annotations__", "__dict__", "__", "___", "_", "_x", "__x", "x__", "x", "", "é", "_fields", "_asdict", "__x_", "annotations_", "__doc", "__Doc__"]
FEATURES = ["nested_scopes", "generators", "division", "absolute_import", "with_statement", "print_function", "unicode_literals", "barry_as_FLUFL", "generator_stop", "annotations"]


class Holder(Ob):
    """An `__all__` that is asked for its members"""

    def __contains__(self, x):
        return bool(self.w.call("in", (x, self), {}, lambda w: w.rng.random() < .5))


def op_visible(w):
    r = w.rng
    name = textish(w, r.choice(r.choice([HIDDEN, SHOWN, SHOWN, FEATURES])))
    names = [n for n in [name] if r.random() < .5] + r.sample([*SHOWN, *FEATURES, None, 1], r.randrange(5))

    def some(w, n):
        if n == "obj":
            return r.choice([None, __future__, w.obj(), w.obj(), w.obj()])
        return r.choice([None, names, names, names, tuple(names), "xy annotations _x __x", 5, True, Holder(w)])
    left, call = given(w, "all", "obj", some=some)

    def run():
        with Patch((D, "hasattr", w.fn("hasattr", lambda w: r.random() < .5)), (D, "getattr", w.fn("getattr", thing)), (D, "isinstance", lambda a, b: w.call("isinstance", (a, b), {}, lambda w: r.random() < .5))):
            return call(D.visiblename, name)
    return Left([name], *left), None, [], run


KINDS = ["method", "method", "data", "data descriptor", "property", "class method", "static method", "readonly property", ""]


def op_classify(w):
    r = w.rng
    o = thing(w)
    w.bad = r.choice([0, 0, .05])

    def value(w):
        v = thing(w)
        if isinstance(v, Ob):
            v.gives = {"fset": lambda w: r.choice([None, None, thing(w)])}
        return v

    def run():
        with Patch((D, "inspect", types.SimpleNamespace(classify_class_attrs=w.fn("inspect.classify_class_attrs", lambda w: [(r.choice(KEYS), r.choice(KINDS), thing(w), value(w)) for _ in range(r.randrange(6))]), isdatadescriptor=w.fn("inspect.isdatadescriptor", truth))),
                   (D, "isinstance", lambda a, b: w.call("isinstance", (a, b), {}, truth)), (D, "_is_bound_method", w.fn("_is_bound_method", truth))):
            return D.classify_class_attrs(o)
    return [o], None, [], run


def op_sortAttrs(w):
    r = w.rng
    names = ["a", "b", "c", "B", "ab", "", "é", "_x", "a", "b"]
    attrs = [(r.choice(names), r.choice(KINDS), i, thing(w)) for i in range(r.randrange(8))]
    before = list(attrs)
    fields = lambda w: r.choice([None, 5, True, "", "cab", "aba", Ob(w), []] if r.random() < .3 else [[r.choice([*names, "z", None, 1, *([[], {}] if r.random() < .1 else [])]) for _ in range(r.randrange(7))]])

    def run():
        with Patch((D, "getattr", w.fn("getattr", fields))):
            return D.sort_attributes(attrs, o), attrs
    o = thing(w)
    return [before, o], None, [], run


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"visible": 6, "allMethods": 2, "classify": 3, "sortAttrs": 4, "argSpec": 5, "getDoc": 3, "splitDoc": 3, "parentName": 3, "replace": 3, "stripId": 3, "cram": 2, "className": 2}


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
    return {"mod": "textlibs", "fn": "pyd.run", "op": name, "args": args_, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in names] + [p + n for p, _, n in also], "_py": [r, w.log, now]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    warnings.simplefilter("ignore")
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
