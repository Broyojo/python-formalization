"""Differential test of Lib/multiprocessing/sharedctypes.py.

    python3 difftest/textlibs_mpsharedctypes.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. ctypes, the heap, the context, the pickler, the two caches, the classes and self are objects that write down what is asked of them: no arena, no semaphore and no ctypes object is made.
The types of typecode_to_type are stand-ins that are named after the types in the real table, and the source of the properties is compiled by the real exec().
"""

import multiprocessing.sharedctypes as M

import common
import textlibs_mpserver as S
from textlibs_mpserver import C, F, Lock, NS, Named, Patch, T, Text, U, X, known, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
BASE, ARRAY, TABLE, make_property = M.SynchronizedBase, M.SynchronizedArray, dict(M.typecode_to_type), M.make_property
FUNCTIONS = {M.rebuild_ctype: "rebuild_ctype", M.reduce_ctype: "reduce_ctype", M.synchronized: "synchronized"}
KEYWORDS = ["from", "class", "None", "async"]
before = U.val


def val(x):
    if type(x) is property:
        n = x.fget.__name__[3:]
        return [{"m": "property"}, n] if x.fset.__name__ == "set" + n and x.fdel is None else {"m": "another property"}
    if type(x) is type(val) and x in FUNCTIONS:
        return {"m": FUNCTIONS[x]}
    return before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = S.val = val
ASKED = ("__init__", "__enter__", "__exit__")


def turns(w):
    i = C.It(w)
    i.__dict__["members"] = [some] * w.rng.randrange(5)
    return i


class Made(X):
    """An object whose special methods are looked up by name in the body"""

    def __getattribute__(self, n):
        if n in ASKED and object.__getattribute__(self, "__dict__").get("ready"):
            return self.w.call("getattr", (self, n), {}, self.gives.get(n), [AttributeError])
        return super().__getattribute__(n)

    def __init__(self, w, gives={}, ret=None):
        super().__init__(w, gives, ret)
        self.__dict__["ready"] = True

    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError, IndexError, ValueError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, some, [IndexError, TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(5), [TypeError])


class Me(Made, Lock):
    """self, which is a context manager; its __exit__() answers something true now and then"""

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None, None, None, False, True, 1, 0, "", X(w)]), [RuntimeError])


class Type(Named):
    """A ctypes type"""
    __mul__ = lambda self, n: self.w.call("*", (self, n), {}, lambda w: ctype(w), [ValueError, OverflowError, AttributeError])


class Free(X):
    """A ctypes type without a name in the module, and other objects that are multiplied"""
    __mul__ = Type.__mul__
    __rmul__ = lambda self, n: self.w.call("*", (n, self), {}, lambda w: ctype(w), [TypeError])


class Sized(Free):
    """An initializer, or an int of a class of its own"""
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(5), [TypeError])
    __iter__ = lambda self: self.w.call("iter", (self,), {}, turns, [TypeError])


class Cache(S.Store, Named):
    """A dict of the module"""

    def __init__(self, w, name, item):
        super().__init__(w, item, .5)
        self.__dict__["called"] = name


for c in (Made, Me, Type, Free, Sized, Cache):
    c.__name__ = c.__qualname__ = "AnObject"
made = lambda w: Made(w, {"__init__": meth(None, [TypeError, ValueError, OverflowError, IndexError])})
TYPE = {"from_buffer": meth(made, [ValueError, TypeError])}
ctype = lambda w: Free(w, TYPE)
code = r_(*list(TABLE) * 8, *[ctype] * 48, "x", "", "ii", None, 5, True, (1,), (), b"i", Text("i"), real, lambda w: known(["i"]), lambda w: known({}), lambda w: (known([]),), lambda w: known({"i": 1}))
size = r_(*[0, 1, 3, 3, 10, 5] * 3, True, False, -1, 10 ** 30, *[lambda w: tuple(some(w) for _ in range(w.rng.randrange(4)))] * 3, *[lambda w: known([some(w) for _ in range(w.rng.randrange(5))])] * 5, "abc", b"ab", "", Text("ab"), None, real, *[Sized] * 3)
field = r_(*[lambda w: (w.rng.choice(["x", "y", "value", "raw", "a_1", "_b", "x", "y", "x9", "self", "acquire", "property"]), some(w))] * 30, lambda w: ("w", some(w), 3), lambda w: (w.rng.choice(KEYWORDS), some(w)))
fields = r_(*[lambda w: known([field(w) for _ in range(w.rng.randrange(5))])] * 5, *[lambda w: tuple(field(w) for _ in range(w.rng.randrange(4)))] * 2, *[lambda w: C.Each(w, field)] * 2, None, 5)
lock_ = lambda w: Made(w, {"acquire": some, "release": some, "__enter__": meth(boolish_, [RuntimeError, OSError]), "__exit__": meth(r_(None, None, some), [RuntimeError])})
boolish_ = r_(True, True, False, X)
context = lambda w: X(w, {"RLock": meth(r_(*[lock_] * 12, None, 5), [OSError])})
lock = r_(*[True, None, False] * 9, 1, *[lock_] * 36, 0, "x", (1,), (), (1, 2), lambda w: known([]), lambda w: known({}), real, lambda w: real(w, 1.0), X)
ctx = r_(None, None, *[context] * 5, 0, "")
data = r_(*[lambda w: Made(w, {n: some for n in ("value", "raw", "x", "_type_", "_wrapper", "_length_")})] * 12, None, 5, "abc", True)
items = r_(*[lambda w: Made(w)] * 10, None, 5)
me = lambda w, gives={}, obj=data: Me(w, {"_obj": obj, "_lock": lock_, "acquire": meth(some, [OSError, RuntimeError, KeyboardInterrupt]), "release": meth(None, [RuntimeError, ValueError])})
thing = r_(*[lambda w: X(w, {"_type_": r_(lambda w: w.table["c"], lambda w: w.table["c"], lambda w: w.table["i"], some), "_wrapper": some, "_length_": r_(3, 0, some)})] * 10, None, 5, "ab")


def out(w, **more):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    w.table = {k: Type(w, repr(v), TYPE) for k, v in TABLE.items()}

    def fn(n, give=some, exc=(OSError,)):
        f = w.fn(n, give, list(exc))
        f.__name__ = n
        return f

    def sizeof(t):
        return w.call("ctypes.sizeof", (t,), {}, r_(1, 4, 8, 24, X), [TypeError, ValueError]) if isinstance(t, U.P.Obj) else S.fails(w, "ctypes.sizeof", (t,), TypeError("this type has no size"))
    asked = lambda n, *make: lambda v, *a: w.call(n, (v, *a), {}, *make) if isinstance(v, U.P.Obj) else plain(n, v, *a)
    kind = lambda w: X(w, {"_fields_": fields, "__name__": r_("P", "P", "Point", "é", some), **TYPE}, lambda w: X(w))
    return Patch((M, "ctypes", NS(sizeof=sizeof, addressof=fn("ctypes.addressof", r_(4096, X), [TypeError]), memset=fn("ctypes.memset"), pointer=fn("ctypes.pointer", made, [TypeError]), Array=Named(w, "ctypes.Array"), _SimpleCData=Named(w, "ctypes._SimpleCData"), c_char=w.table["c"])),
                 (M, "typecode_to_type", dict(w.table)), (M, "heap", NS(BufferWrapper=fn("heap.BufferWrapper", lambda w: X(w, {"create_memoryview": meth(some, [ValueError])}), [ValueError, OverflowError, OSError]))), (M, "get_context", fn("get_context", context, [ValueError])),
                 (M, "_ForkingPickler", NS(register=fn("_ForkingPickler.register", None))), (M, "assert_spawning", fn("assert_spawning", None, [RuntimeError])), (M, "isinstance", asked("isinstance", r_(True, False, False, False, X))),
                 (M, "type", lambda v, *a: w.call("type", (v, *a), {}, kind, [TypeError]) if a else asked("type", kind)(v) if isinstance(v, U.P.Obj) else Type(w, repr(type(v)), {**TYPE, "_fields_": fields})), (M, "prop_cache", Cache(w, "prop_cache", some)), (M, "class_cache", Cache(w, "class_cache", kind)),
                 (M, "SynchronizedBase", Named(w, "SynchronizedBase")), *[(M, n, fn(n, lambda w: X(w), [TypeError, AttributeError])) for n in ("Synchronized", "SynchronizedArray", "SynchronizedString")], *more.get("own", ()))


def plain(n, v, *a):
    """A value of the interpreter is an instance of no class of ctypes."""
    return isinstance(v, a[0]) if a[0] is int else False


def caused(f):
    """`raise a from b` is written down, with both exceptions."""
    def g(*a, **k):
        try:
            return f(*a, **k)
        except BaseException as e:
            if e.__cause__ is not None:
                C.LAST[0].log.append(["raise from", [val(e), val(e.__cause__)], []])
                C.LAST[0].script.append(["ok", None, []])
            raise
    return g


def fun(name, f, *fixed, **k):
    F.op(name, caused(f), *fixed, **{"self_": lambda w, gives={}: code(w), "outside": out, "bad": (0, 0, 0, .03, .1), "weight": 2, **k})


named = lambda l, k: {**dict(zip(("lock", "ctx"), l)), **k}        # they can be given by name only
more_ = {"bad": (0, 0, 0, 0, 0, .01, .03, .1), "left": ("lock", "ctx"), "some": {"lock": lock, "ctx": ctx}}
is_type, is_thing = {"self_": lambda w, gives={}: ctype(w)}, {"self_": lambda w, gives={}: thing(w)}
fun("newValue", M._new_value, self_=lambda w, gives={}: r_(*[ctype] * 9, None, 5, "x", (1,))(w))
fun("rawValue", lambda t, a: M.RawValue(t, *a), lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), weight=3)
fun("rawArray", M.RawArray, size, weight=5)
fun("valueF", lambda t, a, *l, **k: M.Value(t, *a, **named(l, k)), lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), weight=6, **more_)
fun("arrayF", lambda t, z, *l, **k: M.Array(t, z, **named(l, k)), size, weight=6, **more_)
fun("copyF", M.copy, **is_thing)
fun("synchronizedF", M.synchronized, weight=12, **is_thing, left=("lock", "ctx"), some={"lock": lock, "ctx": ctx})
fun("reduceCtype", M.reduce_ctype, **is_thing)
fun("rebuildCtype", M.rebuild_ctype, lambda w: X(w, {"create_memoryview": meth(some, [ValueError])}), r_(None, None, 0, 3, 7, True, X), **is_type)
name = r_("value", "raw", "x", "a_1", "self", "acquire", "property", "x9", "_b", *KEYWORDS)
fun("makeProperty", M.make_property, self_=lambda w, gives={}: name(w))
own = lambda w, n: (setattr(M, "prop_cache", {}), make_property(n))[1]
word = r_("value", "raw", "x")
fun("propGet", lambda o, n: own(o.w, n).fget(o), word, self_=me)
fun("propSet", lambda o, n, v: own(o.w, n).fset(o, v), word, some, self_=me)
fun("baseInit", BASE.__init__, some, self_=me, weight=3, left=("lock", "ctx"), some={"lock": r_(None, *[lock_] * 4, 0, 5, "x", True, X), "ctx": ctx})
fun("baseEnter", BASE.__enter__, self_=me, weight=1)
fun("baseExit", lambda o, a: BASE.__exit__(o, *a), lambda w: w.rng.choice([(None,) * 3, (None,) * 3, (X(w), X(w), X(w)), ()]), self_=me, weight=1)
fun("baseReduce", BASE.__reduce__, self_=me, weight=1)
fun("getObj", BASE.get_obj, self_=me, weight=1)
fun("getLock", BASE.get_lock, self_=me, weight=1)
fun("baseRepr", BASE.__repr__, self_=me, weight=2)
array = lambda w, gives={}: me(w, obj=items)
index = r_(0, 1, -1, 5, None, "x", X, lambda w: slice(0, 2), lambda w: slice(None, None, 2))
fun("arrayLen", ARRAY.__len__, self_=me, weight=1)
fun("arrayGet", ARRAY.__getitem__, index, self_=array)
fun("arraySet", ARRAY.__setitem__, index, some, self_=array)
fun("sliceGet", ARRAY.__getslice__, index, index, self_=array)
fun("sliceSet", ARRAY.__setslice__, index, index, some, self_=array)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
