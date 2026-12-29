"""Differential test of Lib/unittest/util.py.

    python3 difftest/textlibs_unittest_util.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py. Which side of an operator an object stands on, and which operator it is, is read from the place in the source that runs: Python may ask the right side with the mirrored method.
"""

import ast
import functools
import linecache
import sys
import types
import unittest.util as T
import warnings

import common
import textlibs_unittest as U
from textlibs_pdbout import Left, Patch, given
from textlibs_unittest import NEW, Ob, boolish, lis

old_val = U.val
NAMES = {ast.Lt: "<", ast.Gt: ">", ast.Eq: "==", ast.NotEq: "!=", ast.In: "in", ast.NotIn: "in"}


def val(x):
    if type(x) is object:
        n = NEW[id(x)]
        return {"d": [{"i": n[0]}, {"i": n[1]}, {"m": "object"}]}
    if type(x) is slice:
        return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)]
    return old_val(x)


U.val = U.P.val = val


def fresh(w, *l):
    """These were made by the function, and are first seen now."""
    for k, x in enumerate(l):
        assert id(x) not in NEW and id(x) not in w.mine
        NEW[id(x)] = len(w.log), k, x


@functools.cache
def place(code, last):
    line, end, a, b = list(code.co_positions())[last // 2]
    text = "".join(linecache.getlines(code.co_filename)[line - 1:end]).encode()
    if line == end:
        text = text[a:b]
    node = ast.parse(text.decode().strip(), mode="eval").body
    if isinstance(node, ast.Call):          # actual.remove(item)
        return "==", node.args[0].id
    return NAMES[type(node.ops[0])], node.comparators[0].id


def asked(self, other):
    f = sys._getframe(1)
    while f.f_code.co_filename != T.__file__:
        f = f.f_back
    op, right = place(f.f_code, f.f_lasti)
    pair = (other, self) if f.f_locals[right] is self else (self, other)
    return self.w.call(op, pair, {}, boolish, [TypeError, IndexError, ValueError])


def tired(w):
    """After many calls only exceptions, so that each loop has an end"""
    if len(w.log) > 60:
        w.bad = 1


class UOb(Ob):
    __hash__ = object.__hash__
    __eq__ = __ne__ = __lt__ = __gt__ = asked

    def __bool__(self):
        tired(self.w)
        return super().__bool__()

    def __getitem__(self, i):
        w = self.w
        tired(w)
        if type(i) is slice:
            return w.call("[]", (self, i), {}, lambda w: w.rng.choice([[small(w), 1, 1], (small(w),), lis(w, 2, 2, small(w)), "aab", [], None, 5, UOb(w)]), [TypeError, IndexError])
        return w.call("[]", (self, i), {}, small, [IndexError, IndexError, TypeError])


def small(w):
    """An item of few different values, so that many are equal"""
    r = w.rng
    if not hasattr(w, "pool"):
        w.pool = [UOb(w), UOb(w), UOb(w)]
        w.kinds = r.choice([[1, 1, 2, 3], [1, True, 0, False, 2], ["a", "b", "ab"], [1, "a", None], [1, 2, *w.pool], w.pool, [1, 10 ** 4300, 2, w.pool[0]], ["a", None, "", *w.pool]])
    return r.choice(w.kinds)


def items(w, n=6):
    l = [small(w) for _ in range(w.rng.randrange(n))]
    if w.rng.random() < .5:
        try:
            l = sorted(l) if all(type(x) in (int, bool, str) for x in l) else l
        except TypeError:
            pass
    return l


def many(w):
    """What can be iterated over, mostly"""
    r = w.rng
    l = items(w)
    if r.random() < .12:
        return r.choice([None, 5, True, "", "aabba", UOb(w), UOb(w), {"a": 1, "b": 2}, {}, {1: 2, 0: 0}])
    x = r.choice([tuple(l), lis(w, *l), l])
    if type(x) is list:
        NEW[id(x)] = -1, len(NEW), x
    w.put_there(x)
    return x


def calls(name, args, given_=(), patches=lambda w: [], some=None, own=False, bad=None, new=lambda w, r: ()):
    """A function of the module; new gives the lists of its answer that it made"""
    def op(w):
        if bad:
            w.bad = w.rng.choice(bad)
        a = args(w)
        left, f = given(w, *given_, some=some)

        def run():
            with Patch(*[(T, n, x) for n, x in patches(w)]):
                r = f(getattr(T, name), *a)
            fresh(w, *new(w, r))
            return r
        return Left([a] if own else a, *left), None, [], run
    return op


def op_shorten(w):
    r = w.rng
    n = lambda: r.choice([0, 1, 5, 5, r.randrange(-60, 60), r.randrange(40), 41, -1] + [10 ** 4300, -10 ** 4300] * (r.random() < .1))
    a = ["".join(r.choice("abé") for _ in range(r.choice([0, 1, 12, 13, 14, r.randrange(60)]))), n(), n()]
    return a, None, [], lambda: T._shorten(*a)


def cousins(r, prefixes, rests, n=(0, 1, 2, 2, 2, 3, 4)):
    p = "".join(r.choice("ab") for _ in range(r.choice(prefixes)))
    return [p + "".join(r.choice("abé") for _ in range(r.choice(rests))) for _ in range(r.choice(n))]


def op_commonPrefix(w):
    l = cousins(w.rng, [0, 1, 3], [0, 1, 2, 5])
    if w.rng.random() < .3:
        l += l[:1]
    a = w.rng.choice([l, tuple(l)])
    return [a], None, [], lambda: T._common_prefix(a)


def word(w):
    return w.rng.choice(["", "p", "x'", "é", "q" * 79, "q" * 80, "q" * 81, "r" * 200, "obj"])


def op_commonShorten(w):
    r = w.rng
    lone = [r.randrange(90), 0, 5, 17, 18, 40, 57, 58, 80]
    texts = cousins(r, lone, [0, 0, 1, 18, 19, 38, 39, 40, 41, 55, 56, 57, 58, 59, r.randrange(80)])
    a = [x if r.random() < .8 else r.choice([w.some(), UOb(w), 10 ** 4300, lis(w)]) for x in texts]
    if r.random() < .5:
        # objects with the texts as their repr: no quotation marks
        a = [Said(w, {"text": x}) if type(x) is str else x for x in a]
    w.bad = r.choice([0, .05])
    return calls("_common_shorten_repr", lambda w: a, patches=reprs)(w)


class Said(UOb):
    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: self.gives["text"], [StopIteration, ValueError, KeyboardInterrupt])


def reprs(w):
    return [("object", types.SimpleNamespace(__repr__=w.fn("object.__repr__", word, [StopIteration])))]


def some_object(w):
    r = w.rng
    return r.choice([w.some(), 10 ** 4300, "x" * r.choice([76, 77, 78, 79, 80, 200]), "é\n'\"" * 20, 10 ** r.choice([78, 79, 80, 81]), lis(w), *[Said(w, {"text": word(w)})] * 4])


op_safeRepr = calls("safe_repr", lambda w: [some_object(w)], ["short"], reprs, lambda w, n: w.rng.choice([True, True, False, None, 0, 5, "", lis(w), UOb(w), UOb(w)]), bad=[.05, .3])


def op_strclass(w):
    name = lambda w: w.rng.choice(["m", "C", "a.b", "", "C.<locals>.D", w.some()])
    w.bad = w.rng.choice([0, .1])
    c = w.rng.choice([None, 5, "x", *[UOb(w, {"__module__": name, "__qualname__": name})] * 7])
    return [c], None, [], lambda: T.strclass(c)


op_dedupe = calls("_dedupe_sorted", lambda w: [many(w)], bad=[0, .1], new=lambda w, r: [r])


def sorted_side(w):
    if w.rng.random() < .2:
        return w.rng.choice([None, 5, "", "aab", UOb(w), UOb(w), UOb(w), UOb(w)])
    x = many(w)
    return x if type(x) is not dict else UOb(w)


op_sorted = calls("sorted_list_difference", lambda w: [sorted_side(w), sorted_side(w)], bad=[0, .05, .15], new=lambda w, r: r)


class USized(UOb):
    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(3), [TypeError])


class Bag(UOb):
    """An object with pop and remove"""


def op_unorder(w):
    r = w.rng
    w.bad = r.choice([0, .05, .15])

    def side():
        if r.random() < .2:
            return r.choice([None, 5, 0, "", "ab", (), (1, 2), *[Bag(w, {"pop": lambda w: w.rng.choice([None, 5, *[UOb(w, ret=small)] * 8]), "remove": lambda w: w.rng.choice([None, *[UOb(w)] * 5])})] * 6])
        l = items(w)
        x = r.choice([l, lis(w, *l)])
        if type(x) is list:
            NEW[id(x)] = -1, len(NEW), x
        w.put_there(x)
        return x
    h = types.SimpleNamespace(l1=side())
    two = r.random() < .1
    if not two:
        h.l2 = side()
    a = [h.l1, h.l1 if two else h.l2]

    def run():
        x = T.unorderable_list_difference(*a)
        fresh(w, x[0])
        return x
    return ["self.l1", "self.l1" if two else "self.l2"], h, ["l1", "l2"], run


def compared(w):
    """Answers of > and < are no tuples and lists: `-` of these is not asked of an object."""
    return w.rng.choice([True, False, True, False, None, 0, 5, "", "x", Num(w), Num(w)])


class Num(UOb):
    __sub__ = lambda self, other: self.w.call("-", (self, other))
    __rsub__ = lambda self, other: self.w.call("-", (other, self))


class Way(UOb):
    def ask(self, other):
        f = sys._getframe(1)
        op, right = place(f.f_code, f.f_lasti)
        return self.w.call(op, (other, self) if f.f_locals[right] is self else (self, other), {}, compared, [TypeError])
    __lt__ = __gt__ = ask


def op_threeWay(w):
    r = w.rng
    a = [r.choice([1, 2, True, False, 0, "a", "b", "", None, 10 ** 4300, Way(w), Way(w), Way(w)]) for _ in range(2)]
    if r.random() < .15:
        a[1] = a[0]
    return a, None, [], lambda: T.three_way_cmp(*a)


def null(w):
    def make():
        x = object()
        NEW[id(x)] = len(w.log), 0, x
        return x
    return make


def op_countAll(w):
    f = calls("_count_diff_all_purpose", lambda w: [many(w), many(w)], patches=lambda w: [("object", null(w))], bad=[0, .03, .1])
    a, h, names, run = f(w)

    def go():
        r = run()
        NEW[id(r)] = len(w.log), 1, r
        return r
    return a, h, names, go


def op_countHash(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    n = lambda w: r.choice([0, 1, 1, 2, 2, 3, small(w)])
    pairs = lambda w: r.choice([None, 5, UOb(w, ret=None)] + [[(small(w), n(w)) for _ in range(r.randrange(5))] for _ in range(12)])
    counter = lambda w: r.choice([5, *[UOb(w, {"items": lambda w: r.choice([None, *[UOb(w, ret=pairs)] * 15]), "get": lambda w: r.choice([None, *[UOb(w, ret=n)] * 15])})] * 15])
    return calls("_count_diff_hashable", lambda w: [w.some(), w.some()], patches=lambda w: [("Counter", w.fn("Counter", counter, [TypeError]))], new=lambda w, r: [r])(w)


def by_pairs(self):
    """An iteration; over pairs for `for elem, cnt in x.items()`"""
    pairs = sys._getframe(1).f_code.co_name == "_count_diff_hashable"
    return iter(self.w.call("iter", (self,), {}, lambda w: [(small(w), 1) if pairs else small(w) for _ in range(w.rng.randrange(5))], [TypeError]))


UOb.__iter__ = by_pairs
U.OPS.clear()
U.OPS.update({"u." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")})
U.WEIGHTS.clear()
U.WEIGHTS.update({"u.sorted": 8, "u.countAll": 6, "u.unorder": 5, "u.countHash": 4, "u.commonShorten": 5, "u.safeRepr": 3, "u.dedupe": 2, "u.shorten": 2, "u.threeWay": 2})

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    warnings.simplefilter("ignore")
    common.main(U.gen_case, U.run_python)
