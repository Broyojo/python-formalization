"""Differential test of search_function() of Lib/encodings/__init__.py.

    python3 difftest/textlibs_encsearch.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. _cache, _aliases, normalize_encoding(), __import__(), codecs.CodecInfo, isinstance(), callable(), the module that is imported and what its functions give are stand-ins that write down what is asked of them and give or raise something made at random. No codec is registered, and the dicts of the real module are not changed.
"""

import encodings as E
import sys

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, P, Patch, T, U, V, X, Y, boolish, known, meth, most, r_, some
from textlibs_copyregmod import Table

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"__import__": .2, "len": .02, "[]": .05, "normalize_encoding": .02, "codecs.CodecInfo": .04}
U.ERR += [E.CodecRegistryError, IndexError, ImportError, ModuleNotFoundError]
BAD = [TypeError, ValueError, KeyboardInterrupt]


class Store(Table):
    """A dict of the module"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 499, 499, 500, 500, 501, 10 ** 6), [])


class Row(C.Each):
    """An entry that is no tuple and no list"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(3, 4, 5, 6, 6, 7, 7, 8), [TypeError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, member, [IndexError, TypeError])
    __iadd__ = lambda self, o: self.w.call("+=", (self, o), {}, r_(lambda w: Row(w, member), lambda w: (X(w), None), None), [TypeError])


for c in (Store, Row):
    c.__name__ = c.__qualname__ = "AnObject"
member = r_(X, X, X, X, X, X, X, X, None, None, 5, "a")
size = r_(4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 4, 5, 6, 7, 3, 8, 0, 1)


def members(w):
    l = [X(w) if w.rng.random() < .96 else member(w) for _ in range(size(w))]
    for i in range(2, len(l)):
        if w.rng.random() < .3:
            l[i] = None
    if len(l) == 7:
        l[6] = w.rng.choice(["utf-8", "x", None, None, "", X(w)])
    return l


entry = r_(lambda w: tuple(members(w)), lambda w: tuple(members(w)), lambda w: w.__dict__.setdefault("info", X(w)), lambda w: known(members(w)), lambda w: w.__dict__.setdefault("info", X(w)), lambda w: tuple(members(w)), lambda w: tuple(members(w)), lambda w: tuple(members(w)), lambda w: known(members(w)), lambda w: Row(w, member), None, 5, "abcd", "abcdefg")
title = most(r_("encodings.x", "encodings.utf_8", "encodings.a.b", "é.ü"), r_("encodings", "", ".", lambda w: X(w, {"split": meth(r_(lambda w: known(["a", "b"]), lambda w: known(["a"]), ("a", "b"), lambda w: Row(w, member)), BAD)}), None, 5))
alias = r_("a", "b", "é", None, 5)
aliases = most(r_(lambda w: known([alias(w) for _ in range(w.rng.randrange(4))]), lambda w: ("a", "b")), r_(lambda w: C.Each(w, alias), (), None, 5, "ab"))
module = lambda w: X(w, {"getregentry": lambda w: meth(entry, BAD + [AttributeError])(w) if w.rng.random() < .93 else w.rng.choice([None, 5]), "getaliases": lambda w: meth(aliases, BAD + [AttributeError])(w), "__name__": title, "__file__": r_("/x/y.py", "é", None, X)})


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    real, miss = isinstance, w.rng.random() < .9
    L.N_NAMES.clear()
    info = w.fn("codecs.CodecInfo", X, [TypeError])
    L.N_NAMES[id(info)] = "codecs.CodecInfo", info
    T.NAMES = ()
    cache = Store(w, "_cache", {"get": meth(lambda w: E._unknown if miss else r_(None, X)(w), [TypeError])})
    table = Store(w, "_aliases", {"get": meth(most(r_(None, None, "utf_8", "a"), r_("", "a.b")), [TypeError])})
    for t in (cache, table):
        t.__dict__.update(item=None, has=(False, False, True))
    isinstance_ = lambda o, c: w.call("isinstance", (o, c), {}, lambda w: o is w.__dict__.get("info"), []) if c is info else real(o, c)
    callable_ = lambda o: w.call("callable", (o,), {}, lambda w: w.rng.random() < .97, []) if real(o, X) else callable(o)
    norm = w.fn("normalize_encoding", r_("utf_8", "x", "a.b", "é", "", "utf_8", "x"), [TypeError, UnicodeDecodeError][:1])
    return V.Both(P.out(w), Patch((E, "_cache", cache), (E, "_aliases", table), (E, "_import_tail", known(["*"])), (E, "normalize_encoding", norm), (E, "isinstance", isinstance_), (E, "callable", callable_), (E, "codecs", C.NS(CodecInfo=info)), (E, "__import__", w.fn("__import__", module, [ImportError, ImportError, ModuleNotFoundError, ModuleNotFoundError, ValueError, KeyboardInterrupt]))))


def outside(w):
    w.op, w.pool = "ES.search", None
    return out(w)


F.op("ES.search", E.search_function, r_("utf_8", "x", "UTF-8", "", "a.b", "é", b"x", None, 5, X), **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free})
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
