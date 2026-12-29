"""Differential test of Lib/pydoc.py.

    python3 difftest/textlibs_pydoc.py --cases 20000 --seed 1

As in textlibs_doctest.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments and have the same outcome."""

import collections
import types
import warnings
from annotationlib import Format

import pydoc as D

import common
import textlibs_doctest as DT
import textlibs_pdbout as P
from textlibs_doctest import Ob, module, pieces, thing
from textlibs_pdbout import Patch

SEEN = collections.Counter()
doc_val = DT.val


def val(x):
    if x is Format.STRING:
        return {"m": "Format.STRING"}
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


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"argSpec": 5, "getDoc": 3, "splitDoc": 3, "parentName": 3, "replace": 3, "stripId": 3, "cram": 2, "className": 2}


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
