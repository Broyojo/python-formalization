"""Differential test: Lean model of list, array.array, collections.deque,
defaultdict, _count_elements and _tuplegetter vs. the running CPython.

Usage: python3 difftest/sequences_diff.py [--cases N] [--seed S]

A case builds one object and applies a random sequence of operations; after
every operation it records the result (value or exception and message) and the
object's state. The state of a deque includes the number of 64-slot blocks in use
and that of an array the `allocated` count, both read from `__sizeof__()`, and
whether `ob_item` is NULL (from `buffer_info()`), so the block arithmetic and the
over-allocation are checked, not only the contents. Exceptions compare exactly
(class and message), except where the model's message starts with `~`.

Deque elements include objects whose `__eq__` raises (`B`) or mutates the deque
under test (`M<k>`), which reach the exception and mutation checks of the search
loops. Array items are compared through `tobytes()`, floats and the parts of complex
numbers as bit patterns.

One state is not deterministic: `ins1` on an `e` array can raise after growing the array
(bugs/sequences-array-e-ins1-overflow-keeps-slot.yaml), which leaves the new last item
uninitialised. The harness stores 0.0 there, the model's value for such a slot, right after
the failing call and only for that slot; the length, `allocated`, the exception and the
slots that were shifted are still compared.

Items whose conversion runs code that changes the array (`M` objects, `{"m": k, "v": inner}`:
the first `__index__`/`__float__`/`__complex__` call clears the array, appends one or twenty zero
items, opens a memoryview, or appends to the list `fromlist` reads) reach the stale size of `ins1`
(bugs/sequences-array-ins1-stale-size.yaml) and the restore of `fromlist`. Items those paths
expose without writing are uninitialised memory (or stale bytes) in CPython and 0 in the model;
the harness computes exactly which positions they are from what the `M` object observed and
stores 0 there before comparing (`scrub_m`, `scrub_fromlist`).

Results that would need gigabytes of memory are never requested: repeat counts are
steered to small values unless the C code's explicit overflow check rejects them
(MemoryError) or a small `maxlen` bounds the result.
"""

import array as array_mod
import builtins
import collections
import ctypes
import copy
import io
import operator
import struct
import sys
import warnings
import weakref
from array import array
from collections import defaultdict, deque

import common

warnings.simplefilter("ignore", DeprecationWarning)
sys.unraisablehook = lambda unraisable: None   # __release_buffer__ that raises (RelBuf)

M = sys.maxsize
BIG = 10 ** 5           # largest result the generator lets CPython allocate
TYPECODES = array_mod.typecodes
INT_RANGE = {"b": (-128, 127), "B": (0, 255), "h": (-2 ** 15, 2 ** 15 - 1), "H": (0, 2 ** 16 - 1),
             "i": (-2 ** 31, 2 ** 31 - 1), "I": (0, 2 ** 32 - 1), "l": (-2 ** 63, 2 ** 63 - 1),
             "L": (0, 2 ** 64 - 1), "q": (-2 ** 63, 2 ** 63 - 1), "Q": (0, 2 ** 64 - 1)}
ITEMSIZE = {tc: array(tc).itemsize for tc in TYPECODES}
BLOCK = 64 * 8 + 16
# Type names around the 200-byte cut of `%.200s` in "not iterable" / "can only concatenate"
# messages: ASCII past the cut, a two-byte character straddling it, and exactly 200 bytes.
LONG_NAMES = ["L" * 201, "N" * 300, "\u00e9" * 101, "x" * 199 + "\u00e9", "y" * 200, "z" * 198 + "\u20ac"]


def bad_obj(args, default):
    """An instance of a fresh class named `args[0]`, or `default` when the case names none."""
    return type(args[0], (), {})() if args else default


DEQUE_BASE = {}
OPS = {"lt": operator.lt, "le": operator.le, "eq": operator.eq, "ne": operator.ne,
       "gt": operator.gt, "ge": operator.ge}

sq_get = ctypes.pythonapi.PySequence_GetItem
sq_get.argtypes, sq_get.restype = [ctypes.py_object, ctypes.c_ssize_t], ctypes.py_object
sq_set = ctypes.pythonapi.PySequence_SetItem
sq_set.argtypes, sq_set.restype = [ctypes.py_object, ctypes.c_ssize_t, ctypes.py_object], ctypes.c_int
sq_del = ctypes.pythonapi.PySequence_DelItem
sq_del.argtypes, sq_del.restype = [ctypes.py_object, ctypes.c_ssize_t], ctypes.c_int


class D(deque):
    pass


class A(array):
    pass


class AI(array):
    """Overrides `__init__`, so `array_new` lets keyword arguments through (:3010-3013)."""
    def __init__(self, *args, **kwds):
        pass


class AD(array):
    """Instances get the attribute `x = 1` (a non-empty `__dict__`)."""


class AP(array):
    @property
    def __dict__(self):
        raise KeyError("nod")


class AN(array):
    @property
    def __dict__(self):
        raise AttributeError("nod")


ARR_CLS = {"array": array, "A": A, "AI": AI, "AD": AD, "AP": AP, "AN": AN}

AUDIT = [False]     # an audit hook that refuses `array.__new__` while set


def _audit(event, args):
    if AUDIT[0] and event == "array.__new__":
        raise RuntimeError("audit")


sys.addaudithook(_audit)


def buf_cls(base, view):
    """A subclass of bytes/bytearray; with `view`, its `__buffer__` gives `view["v"]` (cast to
    item size 2 when `view["h"]`) or raises `KeyError(view["r"])`."""
    ns = {}
    if view is not None:
        if "r" in view:
            def getbuf(self, flags):
                raise KeyError(view["r"])
        else:
            def getbuf(self, flags):
                m = memoryview(bytes(view["v"]))
                return m.cast("H") if view.get("h") else m
        ns["__buffer__"] = getbuf
    return type("BS", (base,), ns)


def seq_cls(base, vals, raise_at):
    """A list/tuple subclass whose `__getitem__(i)` gives `vals[i]` or raises `KeyError(i)`."""
    def getitem(self, i):
        if i == raise_at:
            raise KeyError(i)
        return vals[i]
    return type("LS", (base,), {"__getitem__": getitem})


class DD(defaultdict):
    pass


def blocks(d):
    t = type(d)
    if t not in DEQUE_BASE:
        DEQUE_BASE[t] = t().__sizeof__() - BLOCK
    return (d.__sizeof__() - DEQUE_BASE[t]) // BLOCK


# ---------------------------------------------------------------- deque elements

TARGET = [None]


class Bomb:
    __hash__ = None

    def __eq__(self, other):
        raise ValueError("boom")

    def __repr__(self):
        return "B"


class Mut:
    def __init__(self, k):
        self.k = k

    def __eq__(self, other):
        d = TARGET[0]
        if self.k == 0:
            d.append(0)
        elif self.k == 1:
            d.clear()
        elif self.k == 2:
            if d:
                d[0] = 7
        elif self.k == 3:
            d.rotate(1)
        else:
            d.append(0)
            return True
        return False

    __hash__ = None

    def __repr__(self):
        return "M%d" % self.k


class EqScript:
    """A value whose __eq__ runs a script against the array under test: call k does sc[k][0]
    (1 clear, 2 append a zero item, 3 del a[-1], 4 del a[0]) then returns False (0), True (1)
    or raises ValueError('eq') (2); past the script it returns False."""
    __hash__ = None

    def __init__(self, a, sc):
        self.a, self.sc, self.k = a, sc, 0

    def __eq__(self, other):
        k = self.k
        self.k += 1
        if k >= len(self.sc):
            return False
        act, res = self.sc[k]
        a = self.a
        if act == 1:
            a.clear()
        elif act == 2:
            a.frombytes(bytes(a.itemsize))
        elif act == 3:
            if len(a):
                del a[-1]
        elif act == 4:
            if len(a):
                del a[0]
        if res == 2:
            raise ValueError("eq")
        return res == 1


BOMB = Bomb()
MUTS = [Mut(k) for k in range(5)]


def re_act(d, st):
    """What a re-entrant iterator step does to the deque under test (see ReAct in Diff.lean)."""
    k = st[0]
    if k == "a":
        d.append(0)
    elif k == "c":
        d.clear()
    elif k == "i":
        d.__init__(maxlen=st[1])
    elif k == "p":
        d.pop()
    elif k == "r":
        raise ValueError("it")
    elif k == "s":
        raise StopIteration


class ReIt:
    """An iterator over a script: __iter__ runs `pre` on the deque, each __next__ runs its
    step's action on the deque and then yields the step's last entry."""

    def __init__(self, d, pre, steps):
        self.d, self.pre, self.steps, self.k = d, pre, steps, 0

    def __iter__(self):
        re_act(self.d, self.pre)
        return self

    def __next__(self):
        if self.k >= len(self.steps):
            raise StopIteration
        st = self.steps[self.k]
        self.k += 1
        re_act(self.d, st)
        return to_el(st[-1])


class FakeDeque:
    """Passes PyObject_IsInstance(x, deque) through its __class__."""

    def __init__(self, xs, raise_):
        self.xs, self.raise_ = xs, raise_

    @property
    def __class__(self):
        return deque

    def __iter__(self):
        xs = [to_el(e) for e in self.xs]
        return RaisingIter(xs, ValueError("it")) if self.raise_ else iter(xs)


class F2:
    @property
    def __class__(self):
        return deque


class ClsRaise:
    @property
    def __class__(self):
        raise ValueError("cls")


class H:
    @property
    def __class__(self):
        raise AttributeError("a")


def to_el(j):
    if isinstance(j, str):
        return BOMB if j == "B" else MUTS[int(j[1:])]
    return j


def from_el(x):
    return repr(x) if isinstance(x, (Bomb, Mut)) else x


# ---------------------------------------------------------------- array values

class IdxRaise:
    """A key whose `__index__` raises `KeyError('ir')`."""

    def __index__(self):
        raise KeyError("ir")


class Idx:
    __module__ = "builtins"     # so that %T and tp_name print the same name

    def __init__(self, n):
        self.n = n

    def __index__(self):
        return self.n


IntSub = type("IntSub", (int,), {})


def huge_key(name, k, kind):
    """A key of a fresh class named `name` with index value `k`: an int subclass ("sub") or an
    `__index__` class returning `k` as an int ("ix") or as an `IntSub` ("ixsub"; the "cannot fit"
    message still names the key's class)."""
    if kind == "sub":
        return type(name, (int,), {})(k)
    v = IntSub(k) if kind == "ixsub" else k     # its DeprecationWarning is ignored (line 54)
    return type(name, (), {"__index__": lambda self: v})()


class ABomb:
    def __eq__(self, other):
        raise ValueError("boom")

    __hash__ = None


def to_float(bits):
    return struct.unpack("<d", bits.to_bytes(8, "little"))[0]


def float_bits(x):
    return int.from_bytes(struct.pack("<d", x), "little")


_CLS = {}


def user_cls(name, base, ns):
    """A class whose `%T` and `tp_name` both print `name`."""
    key = (name, base, tuple(sorted(ns)))
    ns = dict(ns, __module__="builtins")
    return type(name, (base,), ns)


def ret_obj(r):
    """What a user `__float__`/`__index__`/`__complex__` returns, or raises."""
    if "f" in r:
        return to_float(r["f"])
    if "fs" in r:
        return user_cls(r["fs"][0], float, {})(to_float(r["fs"][1]))
    if "i" in r:
        return r["i"]
    if "is" in r:
        return user_cls(r["is"][0], int, {})(r["is"][1])
    if "c" in r:
        return complex(to_float(r["c"][0]), to_float(r["c"][1]))
    if "cs" in r:
        return user_cls(r["cs"][0], complex, {})(complex(to_float(r["cs"][1]), to_float(r["cs"][2])))
    if "o" in r:
        return user_cls(r["o"], object, {})()
    raise ValueError(r["r"])


def user_val(j):
    ns = {}
    for key, meth in (("fl", "__float__"), ("ix", "__index__"), ("cx", "__complex__")):
        r = j.get(key)
        if r is not None:
            ns[meth] = (lambda r: lambda self: ret_obj(r))(r)
    b = j.get("b")
    if b is None:
        return user_cls(j["u"], object, ns)()
    if "f" in b:
        return user_cls(j["u"], float, ns)(to_float(b["f"]))
    if "c" in b:
        return user_cls(j["u"], complex, ns)(complex(to_float(b["c"][0]), to_float(b["c"][1])))
    return user_cls(j["u"], int, ns)(b["i"])


EXTRA = [None]      # the `extra` of the case being run (its open memoryviews)
CURLIST = [None]    # the list `fromlist_m` is reading


def mut_val(j):
    """An `M` object: its conversion methods run mutation `j["m"]` on the array under test the
    first time any of them is called, then give what `j["v"]` says. `_st` records the array's
    length before (`n0`) and after (`m`) the mutation and the number of calls."""
    inner, k = j["v"], j["m"]
    st = {"calls": 0}

    def wrap(r):
        def meth(self):
            st["calls"] += 1
            if st["calls"] == 1:
                a = TARGET[0]
                st["n0"] = len(a)
                if k == 1:
                    a.clear()
                elif k == 2:
                    a.frombytes(bytes(a.itemsize))
                elif k == 3:
                    a.frombytes(bytes(20 * a.itemsize))
                elif k == 4:
                    EXTRA[0]["views"].append(memoryview(a))
                elif k == 5:
                    CURLIST[0].append(0)
                st["m"] = len(a)
            return ret_obj(r)
        return meth
    ns = {}
    for key, meth in (("fl", "__float__"), ("ix", "__index__"), ("cx", "__complex__")):
        r = inner.get(key)
        if r is not None:
            ns[meth] = wrap(r)
    o = user_cls(inner["u"], object, ns)()
    o._st = st
    return o


def werr_in(x):
    """Whether a value (or nested list) asks for DeprecationWarning to be an error."""
    if isinstance(x, dict):
        return x.get("werr", False) or any(werr_in(v) for v in x.values())
    if isinstance(x, list):
        return any(werr_in(v) for v in x)
    return False


def to_val(j):
    if isinstance(j, dict):
        if "m" in j:
            return mut_val(j)
        if "u" in j:
            return user_val(j)
        if "f" in j:
            return to_float(j["f"])
        if "c" in j:
            return complex(to_float(j["c"][0]), to_float(j["c"][1]))
        if "s" in j:
            return "".join(map(chr, j["s"]))
        o = j["o"]
        if o == "Idx":
            return Idx(j["i"])
        if o == "Bomb":
            return ABomb()
        return {"NoneType": None, "list": [], "tuple": (), "True": True, "False": False}[o]
    return j


def from_val(x):
    if isinstance(x, float):
        return {"f": float_bits(x)}
    if isinstance(x, complex):
        return {"c": [float_bits(x.real), float_bits(x.imag)]}
    if isinstance(x, str):
        return {"s": [ord(c) for c in x]}
    return x


# ---------------------------------------------------------------- generators

def edge_index(rng, n):
    """Indices around 0, +-n and every Py_ssize_t / size_t boundary."""
    return rng.choice([0, 1, -1, 2, -2, n, -n, n - 1, -n - 1, n + 1, -n + 1,
                       rng.randint(-n - 3, n + 3), rng.randint(-n - 3, n + 3),
                       M, -M, -M - 1, M + 1, -M - 2, 2 ** 64, -2 ** 64, 2 ** 64 - 1,
                       2 ** 62, -2 ** 62, 10 ** 30, -10 ** 30, 64, -64, 65, 128])


def de_elem(rng):
    r = rng.random()
    if r < 0.9:
        return rng.randint(0, 5)
    if r < 0.95:
        return "B"
    return "M%d" % rng.randrange(5)


def de_items(rng, k):
    p = rng.choice([0, 0, 1])
    return [de_elem(rng) if p else rng.randint(0, 5) for _ in range(k)]


def rand_len(rng, kind):
    if kind == "deque" and rng.random() < 0.4:
        return rng.choice([31, 32, 33, 62, 63, 64, 65, 66, 95, 96, 127, 128, 129, 130, 200])
    if kind == "array" and rng.random() < 0.15:
        return rng.choice([15, 16, 17, 31, 32, 64, 65])
    return rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 16, 17, 18, 24, rng.randrange(40)])


def rand_slice(rng, n):
    part = lambda: rng.choice([None, None, edge_index(rng, n), rng.randint(-n - 2, n + 2)])
    step = rng.choice([None, None, 1, -1, 2, -2, 3, -3, 5, edge_index(rng, n) or 1, edge_index(rng, n) or -1,
                       n or 1, -n or -1, n + 1, -n - 1, rng.randint(-n - 2, n + 2) or 7])
    if rng.random() < 0.02:
        step = 0
    return [part(), part(), step]


def slice_len(n, s):
    try:
        return len(range(*slice(*s).indices(n)))
    except ValueError:
        return 0


def repeat_factor(rng, size, maxlen, itemsize=None, inplace=True, is_list=False):
    """A factor that is either small, or large enough that CPython's explicit
    overflow check fires, or bounded by a small maxlen. Returns None to skip."""
    s = max(size, 1)
    n = rng.choice([-2, -1, 0, 1, 2, 3, 2, 3, -M - 1, -2 ** 64, M, M + 1, 2 ** 62, 2 ** 61,
                    2 ** 64, M // s, M // s + 1, 10 ** 30, -10 ** 30, 2 ** 60, 2 ** 60 - 1,
                    (M // 8) // s, (M // 8) // s + 1, (M // 8 - 3) // s, (M // 8 - 3) // s + 1])
    if not (-M - 1 <= n <= M):
        return n            # OverflowError in the conversion
    if n <= 1 or size == 0:
        return n
    if is_list:
        # list_new_prealloc (l * n) and py_list_resize (l *= n, rounded up to a multiple of 4)
        # refuse more than PY_SSIZE_T_MAX / 8 slots before allocating anything.
        if size * n > M // 8 or (inplace and size * n > M // 8 - 3):
            return n
        return n if size * n <= BIG else None
    if itemsize is not None:
        nbytes = size * itemsize
        if (inplace and nbytes * n > M) or (not inplace and (n > M // size or size * n > M // itemsize)):
            return n
        return n if size * n <= BIG else None
    if size > 1 and size * n > M:
        return n
    if maxlen is not None and maxlen <= BIG:
        return n
    return n if size * n <= BIG else None


def gen_re(rng):
    ml = lambda: rng.choice([None, 0, 1, 2, 5])
    pre = rng.choice([["n"]] * 6 + [["a"], ["c"], ["i", ml()], ["i", ml()], ["p"], ["r"]])
    steps = []
    for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 70])):
        x = rng.randint(0, 5)
        k = rng.choice("yyyyyyaacip")
        steps.append(["i", ml(), x] if k == "i" else [k, x])
    end = rng.random()
    if end < 0.15:
        steps.append(["r"])
    elif end < 0.3:
        steps.append(["s"])
    return [pre, steps]


def gen_deque_op(rng, d):
    n = len(d)
    maxlen = d.maxlen
    x = de_elem(rng)
    if rng.random() < 0.2:
        op = rng.choice(["extend_re", "extendleft_re", "iadd_re", "init_re", "init_noarg", "add_odd"])
        if op == "init_noarg":
            return [op] + rng.choice([[], [None], [0], [1], [3]])
        if op == "add_odd":
            k = rng.choice(["fake", "fake", "fake_noiter", "cls_raise", "cls_attr"])
            if k == "fake":
                return [op, k, de_items(rng, rng.choice([0, 1, 2, 5, 70]))] + (["r"] if rng.random() < 0.3 else [])
            return [op, k]
        r = [op] + gen_re(rng)
        if op == "init_re":
            r += rng.choice([[], [None], [0], [1], [3]])
        return r
    op = rng.choice(["append", "appendleft", "pop", "popleft", "extend", "extendleft", "extend_self",
                     "extendleft_self", "iadd", "iadd_self", "rotate", "rotate", "rotate", "reverse",
                     "copy", "add", "add_self", "add_bad", "clear", "init", "init_self", "index", "index",
                     "insert", "count", "remove", "contains", "getitem", "setitem", "delitem", "imul", "mul",
                     "extend_raise", "extendleft_raise", "extend_stop", "extend_bad", "extendleft_bad",
                     "iadd_bad", "len", "maxlen", "repr", "repr_nested", "reduce", "cmp", "cmp_self",
                     "it_new", "it_new", "it_make", "it_next", "it_next", "it_next", "it_len", "it_reduce",
                     "cmp", "cmp_rev", "cmp_rev", "reduce_raise", "it_kw", "cmp_bad"])
    if op in ("append", "appendleft", "count", "remove", "contains"):
        return [op, x]
    if op in ("add_bad", "extend_bad", "extendleft_bad", "iadd_bad") and rng.random() < 0.3:
        return [op, rng.choice(LONG_NAMES)]
    if op in ("pop", "popleft", "extend_self", "extendleft_self", "iadd_self", "reverse", "copy",
              "add_self", "add_bad", "clear", "extend_bad", "extendleft_bad", "iadd_bad", "len", "maxlen",
              "repr", "reduce"):
        return [op]
    if op == "repr_nested":
        return [op] if type(d) is deque else None
    if op == "insert":
        return [op, edge_index(rng, n), x]
    if op == "index":
        k = rng.choice([1, 2, 2, 3, 3])
        return [op, x] + [edge_index(rng, n) for _ in range(k - 1)]
    if op in ("getitem", "delitem"):
        return [op, edge_index(rng, n)]
    if op == "setitem":
        return [op, edge_index(rng, n), x]
    if op in ("extend", "extendleft", "iadd", "init", "extend_raise", "extendleft_raise", "extend_stop"):
        xs = de_items(rng, rng.choice([0, 1, 2, 3, 5, 64, 70]))
        if op == "init":
            ml = rng.choice([None, None, 0, 1, 3, 10, -1, M + 1, "x"])
            return [op, xs] + ([] if ml is None else [ml])
        return [op, xs]
    if op == "init_self":
        ml = rng.choice([None, 2])
        return [op] + ([] if ml is None else [ml])
    if op == "rotate":
        if rng.random() < 0.1:
            return [op]
        return [op, rng.choice([edge_index(rng, n), rng.randint(-3 * n - 3, 3 * n + 3), rng.randint(-70, 70), 0])]
    if op in ("imul", "mul"):
        f = repeat_factor(rng, n, maxlen)
        return None if f is None else [op, f]
    if op == "add":
        k = rng.choice([0, 1, 2, 3, 70])
        return [op, de_items(rng, k), rng.choice([None, None, k, k + 2])]
    if op == "cmp_bad":
        return [op, rng.choice(list(OPS)), rng.choice(["list", "tuple", "int", "none"])]
    if op in ("cmp", "cmp_rev", "cmp_self"):
        o = rng.choice(list(OPS))
        if op == "cmp_self":
            return [op, o]
        k = rng.choice([n, n, n, 0, 1, n + 1, max(n - 1, 0)])
        xs = [from_el(e) for e in list(d)[:k]] + [rng.randint(0, 5) for _ in range(k - n)]
        if xs and rng.random() < 0.5:
            xs[rng.randrange(len(xs))] = rng.randint(0, 5)
        if xs and rng.random() < 0.3:
            # an element whose __eq__ raises or acts on the deque under test
            xs[rng.randrange(len(xs))] = rng.choice(["B", "M0", "M1", "M2", "M3", "M4"])
        return [op, o, xs]
    if op == "reduce_raise":
        return [op] if type(d) is not deque else None
    if op == "it_kw":
        return [op, rng.random() < 0.5, rng.choice([None, 0, 1, edge_index(rng, n)])]
    if op == "it_new":
        return [op, rng.random() < 0.5]
    if op == "it_make":
        return [op, rng.random() < 0.5, edge_index(rng, n)]
    if op in ("it_next", "it_len", "it_reduce"):
        return [op, rng.randrange(4)]
    raise AssertionError(op)


def gen_list_op(rng, l):
    n = len(l)
    x = rng.randint(0, 5)
    op = rng.choice(["append", "insert", "pop", "index", "index", "count", "remove", "getitem", "setitem",
                     "delitem", "imul", "mul", "setslice", "setslice", "setslice_self", "delslice", "delslice",
                     "extend", "init", "init_self"])
    if op in ("append", "count", "remove"):
        return [op, x]
    if op == "pop":
        return [op] if rng.random() < 0.3 else [op, edge_index(rng, n)]
    if op == "insert":
        return [op, edge_index(rng, n), x]
    if op == "index":
        return [op, x] + [edge_index(rng, n) for _ in range(rng.choice([0, 1, 1, 2, 2]))]
    if op in ("getitem", "delitem"):
        return [op, edge_index(rng, n)]
    if op == "setitem":
        return [op, edge_index(rng, n), x]
    if op in ("extend", "init"):
        return [op, [rng.randint(0, 5) for _ in range(rng.choice([0, 1, 2, 3, 5, 64]))]]
    if op == "init_self":
        return [op]
    if op in ("imul", "mul"):
        f = repeat_factor(rng, n, None, inplace=op == "imul", is_list=True)
        return None if f is None else [op, f]
    s = rand_slice(rng, n)
    if op == "setslice":
        L = slice_len(n, s)
        return [op, s, [rng.randint(0, 5) for _ in range(rng.choice([L, L, L, 0, L + 1, max(L - 1, 0), 2]))]]
    return [op, s]


def fbits(rng):
    return rng.choice([0, 1 << 63, 0x3ff0000000000000, 0xbff8000000000000, 0x7ff0000000000000,
                       0xfff0000000000000, 0x7ff8000000000000, 0x7ff8000000000001, 1, (1 << 52) - 1,
                       1 << 52, 0x47efffffe0000000, 0x47efffffffffffff, 0x47f0000000000000,
                       0x36a0000000000000, 0x3690000000000000, 0x3810000000000000, 0x380fffffffffffff,
                       0x36b0000000000001, rng.getrandbits(64), rng.getrandbits(64)
                       & 0x800fffffffffffff | (rng.randrange(860, 1160) << 52)])


def half_bits(rng):
    """The binary64 pattern of a value `PyFloat_Pack2` takes."""
    h = rng.choice([0, 0x8000, 1, 0x8001, 0x3ff, 0x400, 0x401, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00,
                    0x7c01, 0x7e01, 0xfe00, rng.getrandbits(16), rng.getrandbits(16)])
    return float_bits(struct.unpack("<e", h.to_bytes(2, "little"))[0])


def half_edge(rng):
    """Doubles around every branch of `PyFloat_Pack2`."""
    return float_bits(rng.choice([65504.0, 65505.0, 65519.0, 65519.999, 65520.0, 65536.0, 1e5, 1e6, 1e38,
                                  -65504.0, -65520.0, -1e5, 2.0 ** -14, 2.0 ** -15, 2.0 ** -24, 2.0 ** -25,
                                  2.0 ** -26, 1.5 * 2.0 ** -25, 3.0 * 2.0 ** -25, 3.0 * 2.0 ** -26,
                                  (2.0 ** 10 - 0.5) * 2.0 ** -24, 1.0 + 2.0 ** -11, 1.0 + 3 * 2.0 ** -11,
                                  1.0 + 2.0 ** -10 + 2.0 ** -11, 2.0 - 2.0 ** -11, 2.0 ** -14 - 2.0 ** -25,
                                  1e-300, 5e-324, -5e-324, rng.uniform(-70000.0, 70000.0),
                                  rng.uniform(-1.0, 1.0), rng.uniform(-1e-4, 1e-4)]))


def half_round_edge(rng):
    """Doubles near ties of binary16 and binary32, so that the float step of e_setitem
    rounds differently from a direct rounding, and near the boundaries of each format."""
    k = rng.randint(-24, 15)
    m = rng.randint(1024, 2047)
    base = m * 2.0 ** (k - 10)
    half_ulp16 = 2.0 ** (k - 11)
    x = base + half_ulp16 + rng.choice([0.0, 2.0 ** (k - 40), -2.0 ** (k - 40), 2.0 ** (k - 35), 2.0 ** (k - 36),
                                        -2.0 ** (k - 36), 2.0 ** (k - 24), 2.0 ** (k - 25), 2.0 ** (k - 26)])
    return float_bits(rng.choice([x, -x, 65519.998046875, 65519.99804687499, 65519.99609375, 65520.0,
                                  3.4028235677973366e38, 3.4028235677973362e38, 3.402823669209385e38,
                                  float.fromhex("0x1.ffffffp+127"), float.fromhex("0x1.fffffefffffffp+127"),
                                  float.fromhex("0x1.ffffff0000001p+127"), 1e300, -1e300]))


def good_val(rng, tc):
    """A value that fits typecode tc."""
    if tc == "e":
        return {"f": half_bits(rng)}
    if tc in ("Zf", "Zd"):
        return rng.choice([{"c": [fbits(rng), fbits(rng)]}, {"c": [fbits(rng), fbits(rng)]},
                           {"c": [fbits(rng), 0]}, {"f": fbits(rng)}, 1, rng.randint(-5, 5)])
    if tc in INT_RANGE:
        lo, hi = INT_RANGE[tc]
        return rng.choice([lo, hi, lo + 1, hi - 1, 0, 1, 2, 3, max(lo, 0) + 5, rng.randint(lo, hi)])
    if tc in "uw":
        return {"s": [rng.choice([97, 98, 99, 0, 0xe9, 0x20ac, 0xfeff, 0xd800, 0xdfff, 0x10000, 0x10ffff])]}
    return {"f": fbits(rng)}


def any_val(rng, tc):
    r = rng.random()
    if r < 0.6:
        return good_val(rng, tc)
    if r < 0.8:
        return rng.choice([128, -129, 256, -1, 2 ** 15, 2 ** 16, -2 ** 15 - 1, 2 ** 31, -2 ** 31 - 1, 2 ** 32,
                           2 ** 63, -2 ** 63 - 1, 2 ** 64, -2 ** 64, 2 ** 70, 2 ** 53 + 1, 3 ** 40, 2 ** 1024,
                           2 ** 1024 - 2 ** 970, 2 ** 1024 - 2 ** 971])
    if tc == "e" and r < 0.9:
        return {"f": half_edge(rng)}
    return rng.choice([{"f": fbits(rng)}, {"s": []}, {"s": [97]}, {"s": [97, 98]}, {"o": "NoneType"},
                       {"o": "Idx", "i": 5}, {"o": "Idx", "i": 2 ** 70}, {"o": "list"},
                       {"c": [fbits(rng), fbits(rng)]}])


def gen_ret(rng, kind, werr):
    """A result of a user method; `kind` is the method's natural result type."""
    r = rng.random()
    if r < 0.35:
        return {"f": fbits(rng)} if kind == "f" else ({"i": rng.choice([0, 1, -1, 5, 2 ** 64, 2 ** 1024, -2 ** 63])}
                                                       if kind == "i" else {"c": [fbits(rng), fbits(rng)]})
    if r < 0.5:
        if kind == "f":
            return {"fs": ["FS", fbits(rng), werr]}
        if kind == "i":
            return {"is": ["IS", rng.choice([3, 2 ** 70]), werr]}
        return {"cs": ["CS", fbits(rng), fbits(rng), werr]}
    if r < 0.7:
        return {"r": "meth"}
    return rng.choice([{"o": "O"}, {"f": fbits(rng)}, {"i": 7}, {"c": [fbits(rng), 0]}, {"fs": ["FS", fbits(rng), werr]},
                       {"is": ["IS", 4, werr]}, {"cs": ["CS", fbits(rng), 0, werr]}])


def user_obj(rng, werr):
    """An instance of a user class: its base, and which of __float__, __index__ and
    __complex__ it defines, with what they give."""
    j = {"u": rng.choice(["U", "V"]), "werr": werr}
    b = rng.random()
    if b < 0.15:
        j["b"] = {"f": fbits(rng)}
    elif b < 0.3:
        j["b"] = {"c": [fbits(rng), fbits(rng)]}
    elif b < 0.4:
        j["b"] = {"i": rng.choice([0, 3, 2 ** 64, 2 ** 1100])}
    for key, kind in (("fl", "f"), ("ix", "i"), ("cx", "c")):
        if rng.random() < 0.5:
            j[key] = gen_ret(rng, kind, werr)
    return j


def m_val(rng, tc, kinds):
    """An `M` object (see `mut_val`) whose conversion for typecode tc calls a method: __index__
    for the integer typecodes, __float__ or __index__ for f and d, also __complex__ for Zf and Zd."""
    if tc in INT_RANGE:
        key = "ix"
    elif tc in ("f", "d"):
        key = rng.choice(["fl", "ix"])
    else:
        key = rng.choice(["cx", "fl", "ix"])
    kind = {"fl": "f", "ix": "i", "cx": "c"}[key]
    if rng.random() < 0.6:
        if kind == "i":
            g = good_val(rng, tc) if tc in INT_RANGE else rng.randint(-5, 5)
            r = {"i": g}
        elif kind == "f":
            r = {"f": fbits(rng)}
        else:
            r = {"c": [fbits(rng), fbits(rng)]}
    else:
        r = gen_ret(rng, kind, False)
    return {"m": rng.choice(kinds), "v": {"u": "M", key: r}}


def store_val(rng, tc):
    """A value to store, with more of what 3.15 changed: values `PyFloat_Pack2` refuses after
    `ins1` has grown the array, and `__index__` objects for `II_setitem`, `LL_setitem` and
    `QQ_setitem`, which now hold a reference to the object across the call."""
    if tc == "e" and rng.random() < 0.3:
        return {"f": half_edge(rng)}
    if tc in ("I", "L", "Q") and rng.random() < 0.2:
        lo, hi = INT_RANGE[tc]
        return {"o": "Idx", "i": rng.choice([lo, hi, lo - 1, hi + 1, 2 ** 64, -2 ** 64, 5])}
    if rng.random() < (0.35 if tc in ("e", "f", "d", "Zf", "Zd") else 0.08):
        return user_obj(rng, rng.random() < 0.3)
    if tc == "e" and rng.random() < 0.3:
        return {"f": half_round_edge(rng)}
    return any_val(rng, tc)


def gen_array_op(rng, a):
    tc = a.typecode
    n = len(a)
    op = rng.choice(["append", "insert", "pop", "index", "index", "count", "contains", "remove", "getitem",
                     "sqitem", "setitem", "delitem", "sqsetitem", "sqdelitem", "getslice", "setslice", "setslice",
                     "setslice_other", "setslice_self", "setslice_bad", "delslice", "delslice", "imul", "mul",
                     "add", "add_other", "add_bad", "iadd", "iadd_bad", "iadd_self", "extend", "extend_raise",
                     "extend_bad", "extend_arr", "extend_arr_other", "extend_self", "fromlist", "fromlist_bad",
                     "tolist", "frombytes", "frombytes_wide", "tobytes", "fromfile", "fromfile_notbytes",
                     "fromfile_raise", "tofile", "fromunicode", "tounicode", "byteswap", "reverse", "clear",
                     "copy", "buffer_info", "typecode", "itemsize", "len", "reduce_ex", "repr", "mv_open",
                     "mv_close", "cmp", "cmp_other", "cmp_bad", "it_new", "it_new", "it_next", "it_next", "it_reduce", "it_roundtrip",
                     "it_setstate", "append_m", "append_m", "insert_m", "setitem_m", "extend_m",
                     "fromlist_m", "fromlist_m", "getitem_bad", "count_eq", "index_eq", "contains_eq",
                     "remove_eq", "setitem_bad", "delitem_bad", "getitem_k", "setitem_k", "delitem_k"])
    def good(k):
        return [good_val(rng, tc) for _ in range(k)]
    if op.endswith("_m"):
        if tc in ("u", "w", "e"):
            return None         # u/w run no Python code; e's failed store leaves its own stale slot
        if op == "append_m":
            return [op, m_val(rng, tc, [1, 2, 3, 4])]
        if op == "insert_m":
            return [op, edge_index(rng, n), m_val(rng, tc, [1, 2, 3, 4])]
        if op == "setitem_m":
            return [op, rng.choice([edge_index(rng, n), rng.randint(-n, max(n - 1, 0))]), m_val(rng, tc, [1, 2, 3, 4])]
        vs = good(rng.choice([0, 1, 2, 3, 5]))
        vs.insert(rng.randint(0, len(vs)), m_val(rng, tc, [1, 2, 3, 4] + ([5] if op == "fromlist_m" else [])))
        return [op, vs]
    if op == "append":
        return [op, store_val(rng, tc)]
    if op in ("count_eq", "index_eq", "contains_eq", "remove_eq"):
        # a value whose __eq__ changes the array (EqScript): call k runs action sc[k][0] and
        # returns False, True or raises (sc[k][1])
        return [op, [[rng.choice([0, 0, 0, 1, 2, 2, 3, 4]), rng.choice([0, 0, 0, 1, 2])]
                     for _ in range(rng.randint(0, n + 3))]]
    if op in ("count", "contains", "remove", "index"):
        v = rng.choice([good_val(rng, tc), any_val(rng, tc), {"o": "Bomb"}])
        if n and rng.random() < 0.5:
            try:
                v = from_val(a[rng.randrange(n)])
            except ValueError:
                pass
        if op == "index":
            return [op, v] + [edge_index(rng, n) for _ in range(rng.choice([0, 1, 2]))]
        return [op, v]
    if op == "insert":
        return [op, edge_index(rng, n), store_val(rng, tc)]
    if op == "pop":
        return [op] if rng.random() < 0.3 else [op, edge_index(rng, n)]
    if op == "getitem" or op == "delitem":
        return [op, edge_index(rng, n)]
    if op in ("sqitem", "sqdelitem", "sqsetitem") and type(a) is not array:
        return None             # a subclass reaches __getitem__ through slot_sq_item
    if op in ("sqitem", "sqdelitem"):
        return [op, rng.randint(-n - 2, n + 2)]
    if op == "setitem":
        return [op, edge_index(rng, n), store_val(rng, tc)]
    if op == "sqsetitem":
        return [op, rng.randint(-n - 2, n + 2), store_val(rng, tc)]
    if op == "getslice" or op == "delslice" or op == "setslice_self" or op == "setslice_bad":
        return [op, rand_slice(rng, n)]
    if op in ("setslice", "setslice_other"):
        s = rand_slice(rng, n)
        L = slice_len(n, s)
        k = rng.choice([L, L, L, 0, L + 1, max(L - 1, 0), 2])
        if op == "setslice":
            return ["setslice", s, tc, good(k)]
        tc2 = rng.choice([t for t in "bBhHiIlLqQ" if t != tc])
        return ["setslice", s, tc2, [good_val(rng, tc2) for _ in range(k)]]
    if op in ("imul", "mul"):
        f = repeat_factor(rng, n, None, ITEMSIZE[tc], op == "imul")
        return None if f is None else [op, f]
    if op in ("add", "iadd", "extend_arr"):
        return [op, tc, good(rng.choice([0, 1, 2, 5]))]
    if op in ("add_other", "extend_arr_other"):
        tc2 = rng.choice([t for t in "bBhHiIlLqQ" if t != tc])
        return [op[:-6], tc2, [good_val(rng, tc2) for _ in range(rng.choice([0, 1, 2]))]]
    if op == "getitem_bad":
        return [op, rng.choice(["k", None, 1.5, "IR"])]
    if op in ("getitem_k", "setitem_k", "delitem_k"):
        # PyNumber_AsSsize_t names the key's own type in "cannot fit" (Objects/abstract.c:1507-1509):
        # an __index__ class ("ix", sometimes returning an int subclass "ixsub") or an int subclass ("sub")
        kind = rng.choice(["ix", "ix", "ixsub", "sub", "sub"])
        name = rng.choice(["I", "J", "Key"] + LONG_NAMES)
        k = rng.choice([edge_index(rng, n), edge_index(rng, n), 2 ** 100, -2 ** 100, 2 ** 63, -2 ** 63 - 1])
        if op != "setitem_k":
            return [op, name, k, kind]
        v = store_val(rng, tc)
        # a werr value turns the ixsub key's own DeprecationWarning into an error: keep them apart
        return [op, name, k, "ix" if kind == "ixsub" and werr_in(v) else kind, v]
    if op == "delitem_bad":
        return [op, rng.choice(["k", None, 1.5, "IR"])]
    if op == "setitem_bad":
        # array_ass_subscr's key test comes before the value is looked at (:2803-2836)
        return [op, rng.choice(["k", None, 1.5, "IR"]), rng.choice(["val", "arr", "list"]), store_val(rng, tc)]
    if op in ("add_bad", "iadd_bad", "extend_bad") and rng.random() < 0.3:
        return [op, rng.choice(LONG_NAMES)]
    if op in ("add_bad", "iadd_bad", "iadd_self", "extend_bad", "extend_self", "fromlist_bad", "tolist",
              "tobytes", "tounicode", "byteswap", "reverse", "clear", "copy", "buffer_info",
              "typecode", "itemsize", "len", "repr", "mv_open", "mv_close", "it_new"):
        return [op]
    if op in ("extend", "extend_raise", "fromlist"):
        return [op, [rng.choice([good_val(rng, tc), good_val(rng, tc), any_val(rng, tc)])
                     for _ in range(rng.choice([0, 1, 2, 3, 5, 20]))]]
    if op == "frombytes" and rng.random() < 0.3:
        k = rng.choice([0, 1, 2, 4, 8]) * ITEMSIZE[tc] + rng.choice([0, 0, 1])
        return ["frombytes_rel", [rng.randrange(256) for _ in range(k)], rng.choice([7, 8, 9])]
    if op in ("frombytes", "frombytes_wide"):
        k = rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 16, 24]) * rng.choice([1, ITEMSIZE[tc]])
        return [op, [rng.choice([0, 1, 255, 0x80, rng.randrange(256)]) for _ in range(k)]]
    if op == "fromfile":
        k = rng.choice([0, 1, 2, 3, 8, 16])
        nbytes = k * rng.choice([1, ITEMSIZE[tc]]) + rng.choice([0, 0, 0, 1, ITEMSIZE[tc] - 1])
        cnt = rng.choice([0, 1, 2, 3, 8, -1, M, M + 1, M // ITEMSIZE[tc], M // ITEMSIZE[tc] + 1, k, k + 1,
                          {"o": "Idx", "i": rng.choice([1, 2, -1, 2 ** 64])}, {"o": "NoneType"}, {"f": fbits(rng)},
                          user_obj(rng, False)])
        if rng.random() < 0.4:
            return ["fromfile_mut", [rng.randrange(256) for _ in range(nbytes)], cnt, rng.randrange(10)]
        return [op, [rng.randrange(256) for _ in range(nbytes)], cnt]
    if op in ("fromfile_notbytes", "fromfile_raise"):
        return [op, rng.choice([0, 1, 2, -1, {"o": "NoneType"}])]
    if op == "tofile":
        return [op, rng.randrange(3), rng.randrange(2)]
    if op == "cmp_bad":
        return [op, rng.choice(list(OPS))]
    if op == "fromunicode":
        cs = [rng.choice([97, 98, 0xe9, 0xfeff, 0xd800, 0x10ffff, 0]) for _ in range(rng.choice([0, 1, 2, 3]))]
        if tc == "w" and not cs and a.buffer_info()[0] == 0:
            return None         # bugs/sequences-array-w-fromunicode-empty-systemerror.yaml: the
                                # exception escapes at a later, unrelated call
        return [op, cs]
    if op == "reduce_ex":
        return [op, rng.choice([0, 1, 2, 3, 4, 5, -1, 2 ** 63, {"s": [97]}])]
    if op in ("cmp", "cmp_other"):
        o = rng.choice(list(OPS))
        k = rng.choice([n, n, n, 0, 1, n + 1, max(n - 1, 0)])
        if op == "cmp_other":
            tc2 = rng.choice(TYPECODES)
            return ["cmp", o, tc2, [good_val(rng, tc2) for _ in range(k)]]
        try:
            vs = [from_val(v) for v in list(a)[:k]] + good(max(k - n, 0))
        except ValueError:
            vs = good(k)
        if vs and rng.random() < 0.5:
            vs[rng.randrange(len(vs))] = good_val(rng, tc)
        return ["cmp", o, tc, vs]
    if op == "it_next":
        return [op, rng.randrange(3)]
    if op == "it_reduce":
        return [op, rng.randrange(3)]
    if op == "it_setstate":
        return [op, rng.randrange(3), rng.choice([0, 1, -1, n, n + 1, 2 ** 63, -2 ** 64, rng.randint(-2, n + 2),
                                                  rng.randint(-2, n + 2), {"f": fbits(rng)},
                                                  {"o": "Idx", "i": 1}, {"o": "NoneType"}])]
    if op == "it_roundtrip":
        return [op, rng.randrange(3)]
    raise AssertionError(op)


def make(c):
    kind = c["fn"]
    if kind == "list":
        return list(c["init"])
    if kind == "array":
        return (A if c["tname"] == "A" else array)(c["tc"], [to_val(v) for v in c["init"]])
    cls = D if c["tname"] == "D" else deque
    if c.get("noinit"):
        return cls(maxlen=c["maxlen"])
    return cls([to_el(e) for e in c["init"]], c["maxlen"])


def gen_view(rng, good):
    if rng.random() < 0.2:
        return {"r": "buf"}
    v = [rng.randrange(256) for _ in range(rng.choice([0, 1, 2]) * rng.choice([1, ITEMSIZE[good]]))]
    if rng.random() < 0.2:
        return {"v": v + [0] * (len(v) % 2), "h": True}
    return {"v": v}


def gen_array_new(rng):
    tc = rng.choice(list(TYPECODES) * 3 + ["u"] * 3 + ["x", "", "ab", 5, None, "Z", "ZZ", "Zdd", "dZ", "Zf ", "a\0",
                                                       "\0", "Zf\0", "\udc80", "\udc80\0", "\u00e9", "\U00010000"])
    good = tc if tc in TYPECODES else "i"
    typecode = {"s": [ord(c) for c in tc]} if isinstance(tc, str) else ({"o": "NoneType"} if tc is None else tc)
    k = rng.choice(["none", "list", "list", "tuple", "bytes", "bytearray", "str", "iter", "iter_raise", "bad", "array",
                    "bytes_sub", "bytearray_sub", "list_sub", "tuple_sub", "str_sub"])
    n = rng.choice([0, 1, 2, 3, 8])
    init = {"kind": k}
    if k in ("list", "tuple", "iter", "iter_raise", "list_sub", "tuple_sub"):
        init["v"] = [rng.choice([good_val(rng, good), good_val(rng, good), any_val(rng, good)]) for _ in range(n)]
        if k.endswith("_sub"):
            init["raise_at"] = rng.choice([-1, -1, 0, 1, 2])
    elif k in ("bytes", "bytearray", "bytes_sub", "bytearray_sub"):
        init["v"] = [rng.randrange(256) for _ in range(n * rng.choice([1, ITEMSIZE[good]]))]
        if k.endswith("_sub") and rng.random() < 0.8:
            init["view"] = gen_view(rng, good)
    elif k in ("str", "str_sub"):
        init["v"] = [rng.choice([97, 0xe9, 0xfeff, 0xd800, 0x10ffff]) for _ in range(n)]
    elif k == "array":
        tc2 = rng.choice([good, good, rng.choice(TYPECODES)])
        init["tc"] = tc2
        init["v"] = [good_val(rng, tc2) for _ in range(n)]
    nargs = rng.choice([2] * 12 + [1] * 3 + [0, 3, 4])
    return {"mod": "sequences", "fn": "array_new", "typecode": typecode, "init": init,
            "tname": rng.choice(["array", "array", "A", "AI"]), "nargs": nargs,
            "kw": rng.random() < 0.1, "werr": rng.random() < 0.3, "audit": rng.random() < 0.05}


def gen_reconstruct(rng):
    mformat = rng.choice(list(range(28)) * 2 + [-1, 22, 28, 100])
    tc = rng.choice(list(TYPECODES) * 2 + ["x", "", "Z", "Zdd", "a\0", "\udc80", 5, None])
    size = {0: 1, 1: 1, 2: 2, 3: 2, 4: 2, 5: 2, 6: 4, 7: 4, 8: 4, 9: 4, 10: 8, 11: 8, 12: 8, 13: 8, 14: 4,
            15: 4, 16: 8, 17: 8, 18: 2, 19: 2, 20: 4, 21: 4, 22: 8, 23: 8, 24: 16, 25: 16, 26: 2, 27: 2}.get(mformat, 1)
    n = rng.choice([0, 1, 2, 3, 4, 5, 8])
    items = [rng.randrange(256) for _ in range(n * size + rng.choice([0, 0, 0, 1]))]
    if mformat in (14, 15, 16, 17, 22, 23, 24, 25, 26, 27) and rng.random() < 0.7:
        # NaNs, infinities and subnormals, in the byte order of the format, into an array
        # that can hold what the format decodes to
        if rng.random() < 0.8:
            tc = rng.choice(["e", "f", "d", "Zf", "Zd"])
        big = mformat % 2 == 1
        part = {14: 4, 15: 4, 16: 8, 17: 8, 22: 4, 23: 4, 24: 8, 25: 8, 26: 2, 27: 2}[mformat]
        out = []
        for _ in range(len(items) // part):
            pat = rng.choice({2: [0x7c00, 0xfc00, 0x7c01, 0x7dff, 0x7e00, 0x7fff, 0xfc01, 1, 0x3ff, 0x400],
                              4: [0x7f800000, 0xff800000, 0x7f800001, 0x7fbfffff, 0x7fc00000, 0x7fffffff,
                                  0xff800001, 1, 0x7fffff, 0x800000],
                              8: [0x7ff0000000000000, 0xfff0000000000000, 0x7ff0000000000001, 0x7ff7ffffffffffff,
                                  0x7ff8000000000000, 0xfff0000000000001, 1, 2 ** 52 - 1]}[part]
                             + [rng.getrandbits(8 * part)])
            out += pat.to_bytes(part, "big" if big else "little")
        items = out + items[len(out):]
    if mformat in (18, 19, 20, 21) and rng.random() < 0.8:
        s = "".join(rng.choice("abé€\U00010000\U0010ffff") for _ in range(n))
        enc = {18: "utf-16-le", 19: "utf-16-be", 20: "utf-32-le", 21: "utf-32-be"}[mformat]
        items = list(s.encode(enc))
        if rng.random() < 0.4:
            # after the valid units, a lone low or high surrogate (UTF-16), a unit above 0x10FFFF or a
            # surrogate (UTF-32), then more units
            big = mformat % 2 == 1
            if mformat in (18, 19):
                bad = [rng.choice([0xdc00, 0xdfff, 0xd800, 0xdbff]), rng.choice([0x61, 0xdc00, 0xd800])]
                width = 2
            else:
                bad = [rng.choice([0x110000, 0xd800, 0xdfff, 0xffffffff]), 0x61]
                width = 4
            for u in bad[:rng.choice([1, 2])]:
                items += list(u.to_bytes(width, "big" if big else "little"))
        tc = rng.choice("uw" * 3 + "b")
    typecode = {"s": [ord(c) for c in tc]} if isinstance(tc, str) else ({"o": "NoneType"} if tc is None else tc)
    c = {"mod": "sequences", "fn": "reconstruct", "typecode": typecode, "mformat": mformat, "items": items,
         "tname": rng.choice(["array", "A"] * 6 + ["int", "obj5", "objstr"]), "werr": rng.random() < 0.3,
         "audit": rng.random() < 0.05, "ikind": rng.choice(["bytes"] * 8 + ["bytes_sub", "bytes_sub", "bytearray",
                                                                          "str", "none"])}
    if c["ikind"] == "bytes_sub" and rng.random() < 0.8:
        c["view"] = gen_view(rng, tc if tc in TYPECODES else "b")
    if rng.random() < 0.05:
        c["mformat"] = rng.choice([2 ** 31, -2 ** 31 - 1, 2 ** 40, {"o": "NoneType"}, {"s": [97]}, {"o": "Idx", "i": 8},
                                   {"o": "Idx", "i": 2 ** 40}, {"u": "I", "b": {"i": 8}, "ix": {"i": 1}}])
    return c


def gen_reduce(rng):
    tc = rng.choice(TYPECODES)
    n = rng.choice([0, 1, 2, 3])
    c = {"mod": "sequences", "fn": "reduce", "tc": tc, "init": [good_val(rng, tc) for _ in range(n)],
         "tname": rng.choice(["array", "A", "AD", "AP", "AN"]),
         "p": rng.choice([0, 1, 2, 3, 4, 5, -1, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 10 ** 30,
                          {"o": "True"}, {"o": "False"}, {"u": "I", "b": {"i": rng.choice([0, 1, 2, 3, 4, 2 ** 63])}},
                          {"u": "J", "b": {"i": rng.choice([1, 3])}, "ix": {"i": rng.choice([1, 3])}},
                          {"f": float_bits(3.0)}, {"s": [51]}, {"o": "Idx", "i": 3}, {"o": "NoneType"},
                          {"u": "K", "ix": {"i": 3}}])}
    if tc in "uw" and rng.random() < 0.3:
        c["raw"] = rng.choice([[0, 0, 17, 0], [255, 255, 255, 255], [0, 216, 0, 0]])
    return c


def gen_dealloc(rng):
    refs = [rng.choice(["basic", "cb", "cb", "cbr"]) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
    return {"mod": "sequences", "fn": "dealloc", "tc": rng.choice(TYPECODES), "n": rng.choice([0, 1, 3]),
            "tname": rng.choice(["array", "A"]), "refs": refs}


def gen_deque_dealloc(rng):
    refs = [rng.choice(["basic", "cb", "cb", "cbr"]) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
    return {"mod": "sequences", "fn": "deque_dealloc", "n": rng.choice([0, 1, 2, 3, 63, 64, 65, 70, 130]),
            "refs": refs}


def gen_defdict(rng):
    def items():
        return [[rng.randint(0, 5), rng.randint(0, 9)] for _ in range(rng.choice([0, 1, 2, 3]))]
    ops = []
    for _ in range(rng.randint(1, 6)):
        op = rng.choice(["getitem", "getitem", "missing", "copy", "reduce", "repr", "repr_nested", "or_dict",
                         "ror_dict", "or_dd", "or_bad", "init", "init_toomany", "set", "or_frozen",
                         "ror_frozen", "reduce_raise", "reduce_bad", "repr_base_raise"])
        if op in ("getitem", "missing"):
            ops.append([op, rng.choice([1, rng.randint(0, 7)])])
        elif op in ("copy", "reduce", "repr", "or_bad", "repr_nested", "reduce_raise", "reduce_bad",
                    "repr_base_raise"):
            ops.append([op])
        elif op in ("or_dict", "ror_dict", "or_frozen", "ror_frozen"):
            ops.append([op, items()])
        elif op == "or_dd":
            ops.append([op, items(), rng.choice(["null", "none", "F0"])])
        elif op == "init":
            f = rng.choice(["absent", "none", "F0", "F1", "FR", "bad"])
            ops.append([op, f, [] if f == "absent" else items()])
        elif op == "init_toomany":
            ops.append([op, rng.choice(["none", "F0"])])
        else:
            ops.append([op, rng.randint(0, 5), rng.randint(0, 9)])
    return {"mod": "sequences", "fn": "defdict", "init": items(),
            "factory": rng.choice(["null", "none", "F0", "F1", "F2", "F3", "FR"]),
            "tname": rng.choice(["defaultdict", "DD"]), "ops": ops}


def gen_count(rng):
    key = lambda: rng.choice([0, 1, 2, 3, "U", "X"] if rng.random() < 0.3 else [0, 1, 2, 3])
    val = lambda: rng.choice([0, 1, 2, -1, "S", "C"] if rng.random() < 0.3 else [0, 1, 2, -1])
    init = [[k, val()] for k in {rng.randint(0, 3) for _ in range(rng.randint(0, 3))}]
    return {"mod": "sequences", "fn": "count", "mapping": rng.choice(["dict", "slow"]), "init": init,
            "keys": [key() for _ in range(rng.choice([0, 1, 2, 3, 5, 8]))],
            "raises": rng.random() < 0.2, "bad": rng.random() < 0.05}


def gen_tuplegetter(rng):
    n = rng.randint(0, 4)
    return {"mod": "sequences", "fn": "tuplegetter", "index": edge_index(rng, n),
            "doc": rng.choice([0, 1, 2, 3, 4, 5, "R"]),
            "tuple": [rng.randint(0, 5) for _ in range(n)]}


def gen_tofile(rng):
    tc = rng.choice(TYPECODES)
    blocks = rng.choice([1, 2, 3])
    nbytes = rng.choice([65536 * blocks, 65536 * blocks - ITEMSIZE[tc], 65536 * (blocks - 1) + ITEMSIZE[tc],
                         65536 * blocks + 7 * ITEMSIZE[tc]])
    return {"mod": "sequences", "fn": "array_tofile", "tc": tc, "n": max(nbytes // ITEMSIZE[tc], 1),
            "mode": rng.randrange(3), "k": rng.randrange(3)}


def run_tofile(c):
    a = array(c["tc"])
    n = c["n"] * a.itemsize
    a.frombytes(bytes((k * 7 + 3) % 256 for k in range(n)))
    f = BlockFile(a, c["mode"], c["k"])
    try:
        a.tofile(f)
        r = {"ok": None}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": [r, f.chunks, len(a)]}


def gen_case(rng):
    kind = rng.choice(["list", "array", "array", "array", "deque", "deque", "deque", "array_new", "reconstruct",
                       "defdict", "count", "tuplegetter", "reduce", "dealloc", "array_new", "reconstruct"]
                      + (["array_tofile"] if rng.random() < 0.03 else []))
    if kind == "array_tofile":
        return gen_tofile(rng)
    if kind == "reduce":
        return gen_reduce(rng)
    if kind == "dealloc":
        return gen_deque_dealloc(rng) if rng.random() < 0.5 else gen_dealloc(rng)
    if kind == "array_new":
        return gen_array_new(rng)
    if kind == "reconstruct":
        return gen_reconstruct(rng)
    if kind == "defdict":
        return gen_defdict(rng)
    if kind == "count":
        return gen_count(rng)
    if kind == "tuplegetter":
        return gen_tuplegetter(rng)
    n = rand_len(rng, kind)
    c = {"mod": "sequences", "fn": kind}
    if kind == "array":
        tc = rng.choice(TYPECODES)
        c["tc"] = tc
        c["tname"] = rng.choice(["array", "array", "A"])
        init = [good_val(rng, tc) for _ in range(n)]
        if rng.random() < 0.03:
            init.append(any_val(rng, tc))
    elif kind == "deque":
        c["tname"] = rng.choice(["deque", "deque", "deque", "D"])
        c["maxlen"] = rng.choice([None, None, None, 0, 1, 2, 3, 5, 64, 65, n, n + 1, n + 3, 2 ** 31,
                                  2 ** 31 + 5, 2 ** 32, 2 ** 32 + 2, 2 ** 33, 2 ** 40])
        init = de_items(rng, n)
        if rng.random() < 0.1:
            c["noinit"] = True
            init = []
    else:
        init = [rng.randint(0, 5) for _ in range(n)]
    c["init"] = init
    try:
        obj = make(c)
    except Exception:
        c["ops"] = []
        return c
    TARGET[0] = obj
    extra = {"its": [], "views": []}
    ops = []
    gen = {"list": gen_list_op, "array": gen_array_op, "deque": gen_deque_op}[kind]
    for _ in range(rng.randint(1, 10)):
        op = gen(rng, obj)
        if op is None:
            continue
        if op[0] == "mv_close" and not extra["views"]:
            continue
        if op[0].startswith("it_") and op[0] not in ("it_new", "it_make", "it_kw") and op[1] >= len(extra["its"]):
            continue
        ops.append(op)
        if werr_in(op):
            with warnings.catch_warnings():
                warnings.simplefilter("error", DeprecationWarning)
                py_res(lambda: run_op(obj, op, kind, c, extra))
        else:
            py_res(lambda: run_op(obj, op, kind, c, extra))
        if len(obj) > 3000:
            break
    for v in extra["views"]:
        v.release()
    c["ops"] = ops
    return c


def py_res(thunk):
    try:
        v = thunk()
        return {"ok": v}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def deque_j(d):
    return [[from_el(e) for e in d], d.maxlen, blocks(d)]


def arr_j(a):
    base = type(a)(a.typecode).__sizeof__()
    return [list(a.tobytes()), (a.__sizeof__() - base) // a.itemsize, a.buffer_info()[0] != 0]


def arr_repr(a):
    r = repr(a)
    name, tc = type(a).__name__, a.typecode
    if len(a) == 0:
        return r
    if tc in "uw":
        s = a.tounicode()
        assert r == f"{name}('{tc}', {s!r})"
        return f"{name}('{tc}', <str {[ord(c) for c in s]}>)"
    if tc in ("e", "f", "d"):
        xs = list(a)
        assert r == f"{name}('{tc}', {xs!r})"
        body = ", ".join("<float %d>" % from_val(x)["f"] for x in xs)
        return f"{name}('{tc}', [{body}])"
    if tc in ("Zf", "Zd"):
        xs = list(a)
        assert r == f"{name}('{tc}', {xs!r})"
        body = ", ".join("<complex <float %d> <float %d>>" % tuple(from_val(x)["c"]) for x in xs)
        return f"{name}('{tc}', [{body}])"
    return r


class RaisingIter:
    """An iterator yielding xs, then raising exc (StopIteration or another)."""

    def __init__(self, xs, exc):
        self.it = iter(xs)
        self.exc = exc

    def __iter__(self):
        return self

    def __next__(self):
        for x in self.it:
            return x
        raise self.exc


class NotBytesFile:
    def read(self, n):
        return "x"


class RaisingFile:
    def read(self, n):
        raise ValueError("read")


class ChunkFile:
    """A scripted `write`: mode 1 raises at call k, mode 2 appends a zero item each call."""

    def __init__(self, a, mode, k):
        self.a, self.mode, self.k = a, mode, k
        self.chunks = []

    def write(self, b):
        self.chunks.append(list(b))
        if self.mode == 1 and len(self.chunks) - 1 == self.k:
            raise ValueError("write")
        if self.mode == 2:
            self.a.frombytes(bytes(self.a.itemsize))


class BlockFile(ChunkFile):
    def write(self, b):
        n = len(self.chunks)
        self.chunks.append([len(b), sum(x * (i + 1) for i, x in enumerate(b)) % 1000000007])
        if self.mode == 1 and n == self.k:
            raise ValueError("write")
        if self.mode == 2:
            self.a.frombytes(bytes(self.a.itemsize))


class MutFile:
    """A scripted `read`: before returning data[:n], k = 1 appends a zero item, k = 2 clears
    the array, k = 3 opens a memoryview of it that stays open; k = 4, 5, 6 return data[:n] as
    a bytes subclass whose buffer differs from its contents (see BUF_CLS)."""

    def __init__(self, a, data, k, extra):
        self.a, self.f, self.k, self.extra = a, io.BytesIO(data), k, extra

    def read(self, n):
        if self.k == 1:
            self.a.frombytes(bytes(self.a.itemsize))
        elif self.k == 2:
            self.a.clear()
        elif self.k == 3:
            self.extra["views"].append(memoryview(self.a))
        elif self.k >= 7:
            return rel_buf(self.a, self.k, self.f.read(n))
        elif self.k >= 4:
            return BUF_CLS[self.k](self.f.read(n))
        return self.f.read(n)


class EmptyBuf(bytes):
    """A bytes subclass whose buffer is empty."""
    def __buffer__(self, flags):
        return memoryview(b"")


class WideBuf(bytes):
    """A bytes subclass whose buffer has item size 4."""
    def __buffer__(self, flags):
        return memoryview(bytes(4)).cast("I")


class BadBuf(bytes):
    """A bytes subclass whose __buffer__ raises."""
    def __buffer__(self, flags):
        raise ValueError("buf")


BUF_CLS = {4: EmptyBuf, 5: WideBuf, 6: BadBuf}


class RelBuf(bytes):
    """A bytes subclass whose __release_buffer__ changes the array: k = 7 clears it, 8 appends a
    zero item, 9 raises (reported as unraisable)."""
    def __release_buffer__(self, view):
        if self.k == 7:
            del self.arr[:]
        elif self.k == 8:
            self.arr.frombytes(bytes(self.arr.itemsize))
        else:
            raise ValueError("release")


def rel_buf(arr, k, data):
    b = RelBuf(data)
    b.arr, b.k = arr, k
    return b


def run_deque_op(d, op, extra):
    name, args = op[0], op[1:]
    its = extra["its"]
    if name in ("append", "appendleft"):
        return getattr(d, name)(to_el(args[0]))
    if name in ("pop", "popleft"):
        return from_el(getattr(d, name)())
    if name in ("extend", "extendleft"):
        return getattr(d, name)([to_el(e) for e in args[0]])
    if name == "iadd":
        r = d.__iadd__([to_el(e) for e in args[0]])
        return "SELF" if r is d else r
    if name in ("extend_raise", "extendleft_raise"):
        return getattr(d, name[:-6])(RaisingIter([to_el(e) for e in args[0]], ValueError("iter")))
    if name == "extend_stop":
        return d.extend(RaisingIter([to_el(e) for e in args[0]], StopIteration()))
    if name in ("extend_bad", "extendleft_bad"):
        return getattr(d, name[:-4])(bad_obj(args, 5))
    if name == "iadd_bad":
        r = d.__iadd__(bad_obj(args, 5))
        return "SELF" if r is d else r
    if name in ("extend_re", "extendleft_re"):
        return getattr(d, name[:-3])(ReIt(d, args[0], args[1]))
    if name == "iadd_re":
        r = d.__iadd__(ReIt(d, args[0], args[1]))
        return "SELF" if r is d else r
    if name == "init_re":
        d.__init__(ReIt(d, args[0], args[1]), *args[2:])
        return None
    if name == "init_noarg":
        if args:
            d.__init__(maxlen=args[0])
        else:
            d.__init__()
        return None
    if name == "add_odd":
        k = args[0]
        other = {"fake": lambda: FakeDeque(args[1], len(args) > 2), "fake_noiter": F2,
                 "cls_raise": ClsRaise, "cls_attr": H}[k]()
        return deque_j(d + other)
    if name in ("extend_self", "extendleft_self"):
        return getattr(d, name[:-5])(d)
    if name == "iadd_self":
        d.__iadd__(d)
        return None
    if name == "rotate":
        return d.rotate(*args)
    if name == "index":
        return d.index(to_el(args[0]), *args[1:])
    if name == "insert":
        return d.insert(args[0], to_el(args[1]))
    if name in ("remove", "count"):
        return getattr(d, name)(to_el(args[0]))
    if name == "contains":
        return to_el(args[0]) in d
    if name == "reverse":
        return d.reverse()
    if name == "getitem":
        return from_el(d[args[0]])
    if name == "setitem":
        d[args[0]] = to_el(args[1])
        return None
    if name == "delitem":
        del d[args[0]]
        return None
    if name == "copy":
        return deque_j(d.copy())
    if name == "imul":
        d.__imul__(args[0])
        return None
    if name == "mul":
        return deque_j(d * args[0])
    if name == "add":
        return deque_j(d + deque([to_el(e) for e in args[0]], args[1]))
    if name == "add_self":
        return deque_j(d + d)
    if name == "add_bad":
        return deque_j(d + bad_obj(args, [1]))
    if name == "clear":
        return d.clear()
    if name == "init":
        d.__init__([to_el(e) for e in args[0]], *args[1:])
        return None
    if name == "init_self":
        d.__init__(d, *args)
        return None
    if name == "len":
        return len(d)
    if name == "maxlen":
        return d.maxlen
    if name == "repr":
        return repr(d)
    if name == "repr_nested":
        c = d.copy()
        c.append(c)
        return repr(c)
    if name == "reduce":
        r = d.__reduce__()
        return [r[1][1] if r[1] else None, [from_el(e) for e in r[3]]]
    if name == "cmp":
        return OPS[args[0]](d, deque([to_el(e) for e in args[1]]))
    if name == "cmp_rev":
        # deque's own slot with the other deque on the left (a subclass on the right would
        # otherwise get the reflected operation first)
        return getattr(deque, "__%s__" % args[0])(deque([to_el(e) for e in args[1]]), d)
    if name == "reduce_raise":
        def gs():
            raise ValueError("gs")
        d.__getstate__ = gs
        try:
            return d.__reduce__() and None
        finally:
            del d.__getstate__
    if name == "cmp_self":
        return OPS[args[0]](d, d)
    if name == "cmp_bad":
        x = {"list": list(d), "tuple": tuple(d), "int": 0, "none": None}[args[1]]
        r = getattr(deque, "__%s__" % args[0])(d, x)
        return "NotImplemented" if r is NotImplemented else r
    if name == "it_new":
        its.append(reversed(d) if args[0] else iter(d))
        return None
    if name == "it_kw":
        t = type(reversed(deque())) if args[0] else type(iter(deque()))
        its.append(t(d, index=7) if args[1] is None else t(d, args[1], index=7))
        return None
    if name == "it_make":
        its.append((type(reversed(deque())) if args[0] else type(iter(deque())))(d, args[1]))
        return None
    if name == "it_next":
        x = next(its[args[0]], its)
        return "STOP" if x is its else from_el(x)
    if name == "it_len":
        return its[args[0]].__length_hint__()
    if name == "it_reduce":
        return its[args[0]].__reduce__()[1][1]
    raise AssertionError(name)


E_PACK_ERROR = "float too large to pack with e format"


def scrub_slot(a, exc, last):
    """After `ins1` failed in `e_setitem`, the new last slot is uninitialised memory when
    `last` says it was the insertion point: store the model's value there."""
    if a.typecode == "e" and last and str(exc) == E_PACK_ERROR:
        a[len(a) - 1] = 0.0


def ins_at_end(a, i):
    """Whether `ins1(a, i, v)` writes the slot past the old end."""
    n = len(a)
    return i >= n or (n == 0 and i < 0)


def zero_of(tc):
    return 0j if tc in ("Zf", "Zd") else (0.0 if tc in ("e", "f", "d") else 0)


def ins1pos(n, w):
    if w < 0:
        w += n
        if w < 0:
            w = 0
    return n if w > n else w


def scrub_m(a, v, where):
    """After `ins1(a, where, v)` for an `M` object `v`: if the store ran (second call), the
    resize to the stale `n0 + 1` exposed the items `[m, n0 + 1)` past what the mutation left,
    and the memmove from the clipped `w` moved them up by one; store 0 at every position that
    still holds such an item."""
    st = v._st
    if st["calls"] < 2 or "m" not in st:
        return
    n0, m = st["n0"], st["m"]
    w = ins1pos(n0, where if where is not None else n0)
    for j in range(len(a)):
        if j > n0:
            break
        exposed = (m <= j < w) or (w < j and j - 1 >= m)
        if exposed:
            a[j] = zero_of(a.typecode)


def scrub_fromlist(a, item, p, old, nl, raised):
    """After `a.fromlist(l)` with the `M` object `item` at position `p` of `l` (length `nl`,
    the array `old` items long before): the positions the model holds 0 at and CPython never
    wrote. Clear (1): the restore to `old` exposes `[0, old)`. Growth by `g` (2, 3): items after
    `p` are stored `g` places further on, so `[old+p+1, old+p+1+g)` below `old+nl` is never
    written. Export (4): a failure leaves `[old+p, old+nl)` unwritten, the restore refused."""
    st = item._st
    if st["calls"] == 0 or "m" not in st:
        return
    k = item._k
    if k == 1:
        rng_ = range(0, old)
    elif k in (2, 3):
        g = 1 if k == 2 else 20
        rng_ = range(old + p + 1, min(old + p + 1 + g, old + nl))
    elif k == 4 and raised and len(a) == old + nl:
        rng_ = range(old + p, old + nl)
    else:
        return
    for j in rng_:
        if j < len(a):
            a[j] = zero_of(a.typecode)


def run_array_op(a, op, c, extra):
    name, args = op[0], op[1:]
    its = extra["its"]
    if name == "append":
        try:
            return a.append(to_val(args[0]))
        except OverflowError as e:
            scrub_slot(a, e, True)
            raise
    if name == "insert":
        end = ins_at_end(a, args[0])
        try:
            return a.insert(args[0], to_val(args[1]))
        except OverflowError as e:
            scrub_slot(a, e, end)
            raise
    if name == "pop":
        return from_val(a.pop(*args))
    if name == "index":
        return a.index(to_val(args[0]), *args[1:])
    if name == "count":
        return a.count(to_val(args[0]))
    if name == "count_eq":
        return a.count(EqScript(a, args[0]))
    if name == "index_eq":
        return a.index(EqScript(a, args[0]))
    if name == "contains_eq":
        return EqScript(a, args[0]) in a
    if name == "remove_eq":
        return a.remove(EqScript(a, args[0]))
    if name == "contains":
        return to_val(args[0]) in a
    if name == "remove":
        return a.remove(to_val(args[0]))
    if name == "getitem":
        return from_val(a[args[0]])
    if name == "getitem_bad":
        return from_val(a[IdxRaise() if args[0] == "IR" else args[0]])
    if name in ("getitem_k", "setitem_k", "delitem_k"):
        key = huge_key(args[0], args[1], args[2])
        if name == "getitem_k":
            return from_val(a[key])
        if name == "delitem_k":
            del a[key]
        else:
            a[key] = to_val(args[3])
        return None
    if name in ("setitem_bad", "delitem_bad"):
        key = IdxRaise() if args[0] == "IR" else args[0]
        if name == "delitem_bad":
            del a[key]
        else:
            if args[1] == "arr":
                # array('u') warns; an error filter set for the unused store value must not stop the
                # harness from building it
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", DeprecationWarning)
                    value = array(a.typecode)
            else:
                value = [1] if args[1] == "list" else to_val(args[2])
            a[key] = value
        return None
    if name == "sqitem":
        return from_val(sq_get(a, args[0]))
    if name == "setitem":
        a[args[0]] = to_val(args[1])
        return None
    if name == "delitem":
        del a[args[0]]
        return None
    if name == "sqsetitem":
        sq_set(a, args[0], to_val(args[1]))
        return None
    if name == "sqdelitem":
        sq_del(a, args[0])
        return None
    if name == "getslice":
        return arr_j(a[slice(*args[0])])
    if name == "setslice":
        a[slice(*args[0])] = array(args[1], [to_val(v) for v in args[2]])
        return None
    if name == "setslice_self":
        a[slice(*args[0])] = a
        return None
    if name == "setslice_bad":
        a[slice(*args[0])] = [1]
        return None
    if name == "delslice":
        del a[slice(*args[0])]
        return None
    if name == "imul":
        a.__imul__(args[0])
        return None
    if name == "mul":
        return arr_j(a * args[0])
    if name == "add":
        return arr_j(a + array(args[0], [to_val(v) for v in args[1]]))
    if name == "add_bad":
        return arr_j(a + bad_obj(args, [1]))
    if name == "iadd":
        a.__iadd__(array(args[0], [to_val(v) for v in args[1]]))
        return None
    if name == "iadd_bad":
        a.__iadd__(bad_obj(args, [1]))
        return None
    if name == "iadd_self":
        a.__iadd__(a)
        return None
    if name == "extend":
        try:
            return a.extend([to_val(v) for v in args[0]])
        except OverflowError as e:
            scrub_slot(a, e, True)
            raise
    if name == "extend_raise":
        try:
            return a.extend(RaisingIter([to_val(v) for v in args[0]], ValueError("iter")))
        except OverflowError as e:
            scrub_slot(a, e, True)
            raise
    if name == "extend_bad":
        return a.extend(bad_obj(args, 5))
    if name == "extend_arr":
        return a.extend(array(args[0], [to_val(v) for v in args[1]]))
    if name == "extend_self":
        return a.extend(a)
    if name == "fromlist":
        return a.fromlist([to_val(v) for v in args[0]])
    if name in ("append_m", "insert_m", "setitem_m", "extend_m", "fromlist_m"):
        EXTRA[0] = extra
    if name == "append_m":
        v = to_val(args[0])
        try:
            return a.append(v)
        finally:
            scrub_m(a, v, None)
    if name == "insert_m":
        v = to_val(args[1])
        try:
            return a.insert(args[0], v)
        finally:
            if -M - 1 <= args[0] <= M:
                scrub_m(a, v, args[0])
    if name == "setitem_m":
        a[args[0]] = to_val(args[1])
        return None
    if name == "extend_m":
        vs = [to_val(x) for x in args[0]]
        try:
            return a.extend(vs)
        finally:
            for v in vs:
                if hasattr(v, "_st"):
                    scrub_m(a, v, None)
    if name == "fromlist_m":
        vs = [to_val(x) for x in args[0]]
        p = next(i for i, x in enumerate(args[0]) if isinstance(x, dict) and "m" in x)
        vs[p]._k = args[0][p]["m"]
        CURLIST[0] = vs
        old, nl = len(a), len(vs)
        try:
            a.fromlist(vs)
        except Exception:
            scrub_fromlist(a, vs[p], p, old, nl, True)
            raise
        scrub_fromlist(a, vs[p], p, old, nl, False)
        return None
    if name == "fromlist_bad":
        return a.fromlist(())
    if name == "tolist":
        return [from_val(v) for v in a.tolist()]
    if name == "frombytes":
        return a.frombytes(bytes(args[0]))
    if name == "frombytes_rel":
        return a.frombytes(rel_buf(a, args[1], bytes(args[0])))
    if name == "frombytes_wide":
        return a.frombytes(memoryview(array("h", [0])).cast("B").cast("h") if False else _wide(args[0]))
    if name == "tobytes":
        return list(a.tobytes())
    if name == "fromfile":
        return a.fromfile(io.BytesIO(bytes(args[0])), to_val(args[1]))
    if name == "fromfile_mut":
        return a.fromfile(MutFile(a, bytes(args[0]), args[2], extra), to_val(args[1]))
    if name == "fromfile_notbytes":
        return a.fromfile(NotBytesFile(), to_val(args[0]))
    if name == "fromfile_raise":
        return a.fromfile(RaisingFile(), to_val(args[0]))
    if name == "tofile":
        f = ChunkFile(a, args[0], args[1])
        try:
            a.tofile(f)
            return [{"ok": None}, f.chunks]
        except Exception as e:
            return [{"exc": type(e).__name__, "msg": str(e)}, f.chunks]
    if name == "cmp_bad":
        r = getattr(a, "__%s__" % args[0])([1])
        return "NotImplemented" if r is NotImplemented else r
    if name == "fromunicode":
        return a.fromunicode("".join(map(chr, args[0])))
    if name == "tounicode":
        return [ord(c) for c in a.tounicode()]
    if name == "byteswap":
        return a.byteswap()
    if name == "reverse":
        return a.reverse()
    if name == "clear":
        return a.clear()
    if name == "copy":
        return arr_j(a.__copy__())
    if name == "buffer_info":
        addr, k = a.buffer_info()
        return [addr != 0, k]
    if name == "typecode":
        return a.typecode
    if name == "itemsize":
        return a.itemsize
    if name == "len":
        return len(a)
    if name == "reduce_ex":
        r = a.__reduce_ex__(to_val(args[0]))
        if r[0] is type(a):
            return [r[0].__name__, r[1][0], [from_val(v) for v in r[1][1]]]
        return [r[1][0].__name__, r[1][1], r[1][2], list(r[1][3])]
    if name == "repr":
        return repr(a)
    if name == "mv_open":
        m = memoryview(a)
        extra["views"].append(m)
        return [m.format, m.itemsize, m.shape[0], m.nbytes]
    if name == "mv_close":
        extra["views"].pop().release()
        return None
    if name == "cmp":
        return OPS[args[0]](a, array(args[1], [to_val(v) for v in args[2]]))
    if name == "it_new":
        its.append(iter(a))
        return None
    if name == "it_next":
        x = next(its[args[0]], its)
        return "STOP" if x is its else from_val(x)
    if name == "it_reduce":
        r = its[args[0]].__reduce__()
        if len(r) == 3:
            return ["live", r[0] is builtins.iter, len(r[1]) == 1 and r[1][0] is a, r[2]]
        return ["exhausted", r[0] is builtins.iter, r[1] == ((),)]
    if name == "it_roundtrip":
        r = its[args[0]].__reduce__()
        it2 = r[0](*r[1])
        if len(r) == 3:
            it2.__setstate__(r[2])
        out = []
        while True:
            try:
                x = next(it2)
            except StopIteration:
                break
            except Exception as e:
                out.append({"exc": type(e).__name__, "msg": str(e)})
                continue
            out.append({"ok": from_val(x)})
        return out
    if name == "it_setstate":
        return its[args[0]].__setstate__(to_val(args[1]))
    raise AssertionError(name)


def _wide(bs):
    """A buffer with itemsize 2, holding len(bs) // 2 items."""
    k = len(bs) // 2 * 2
    return memoryview(bytes(bs[:k])).cast("H")


def run_list_op(l, op):
    name, args = op[0], op[1:]
    if name == "append":
        return l.append(args[0])
    if name in ("insert", "index", "count", "remove"):
        return getattr(l, name)(*args)
    if name == "pop":
        return l.pop(*args)
    if name == "getitem":
        return l[args[0]]
    if name == "setitem":
        l[args[0]] = args[1]
        return None
    if name == "delitem":
        del l[args[0]]
        return None
    if name == "setslice":
        l[slice(*args[0])] = args[1]
        return None
    if name == "setslice_self":
        l[slice(*args[0])] = l
        return None
    if name == "delslice":
        del l[slice(*args[0])]
        return None
    if name == "imul":
        l.__imul__(args[0])
        return None
    if name == "mul":
        return l * args[0]
    if name == "init":
        return l.__init__(*args)
    if name == "init_self":
        return l.__init__(l)
    if name == "extend":
        return l.extend(args[0])
    raise AssertionError(name)


def run_op(obj, op, kind, c, extra):
    if kind == "list":
        return run_list_op(obj, op)
    if kind == "deque":
        return run_deque_op(obj, op, extra)
    return run_array_op(obj, op, c, extra)


class Fac:
    def __init__(self, name):
        self.name = name

    def __repr__(self):
        if self.name == "FR":
            raise ValueError("frepr")
        return self.name

    def __call__(self):
        d = FACT_TARGET[0]
        if self.name == "F1":
            raise ValueError("fac")
        if self.name == "F2":
            d[100] = 7
            return 1
        if self.name == "F3":
            d[1] = 5
            return 1
        return 0


FACT_TARGET = [None]


class NestRepr:
    def __repr__(self):
        return repr(FACT_TARGET[0])

    def __call__(self):
        return 0


def fac_of(name):
    return {"null": None, "none": None}.get(name, Fac(name)) if name in ("null", "none") else Fac(name)


class BadRepr:
    def __repr__(self):
        raise ValueError("vrepr")


class DDI(defaultdict):
    def items(self):
        raise ValueError("items")


class DDJ(defaultdict):
    def items(self):
        return 5


def safe_repr(a):
    try:
        return repr(a)
    except Exception:
        return "<repr raises>"


def reduce_j(r):
    return [r[0].__name__, [safe_repr(a) for a in r[1]], r[2], r[3], [list(kv) for kv in r[4]]]


def dd_j(x):
    return [type(x).__name__, [list(kv) for kv in x.items()], repr(x)]


def run_defdict(c):
    cls = DD if c["tname"] == "DD" else defaultdict
    if c["factory"] == "null":
        dd = cls()
    else:
        dd = cls(fac_of(c["factory"]))
    dd.update(dict(c["init"]))
    FACT_TARGET[0] = dd
    out = []
    for op in c["ops"]:
        r = py_res(lambda: run_dd_op(dd, op))
        out.append([r, [[list(kv) for kv in dd.items()]]])
    return {"ok": out}


def run_dd_op(dd, op):
    name, args = op[0], op[1:]
    if name == "getitem":
        return dd[args[0]]
    if name == "missing":
        return dd.__missing__(args[0])
    if name == "copy":
        return dd_j(dd.copy())
    if name == "reduce":
        return reduce_j(dd.__reduce__())
    if name == "reduce_raise":
        return reduce_j(DDI(dd.default_factory, dd).__reduce__())
    if name == "reduce_bad":
        return reduce_j(DDJ(dd.default_factory, dd).__reduce__())
    if name == "repr_base_raise":
        x = type(dd)(dd.default_factory, dd)
        x[99] = BadRepr()
        return repr(x)
    if name == "repr":
        return repr(dd)
    if name == "repr_nested":
        f = dd.default_factory
        dd.default_factory = NestRepr()
        try:
            return repr(dd)
        finally:
            dd.default_factory = f
    if name == "or_dict":
        return dd_j(dd | dict(args[0]))
    if name == "ror_dict":
        return dd_j(dict(args[0]) | dd)
    if name == "or_dd":
        o = defaultdict() if args[1] == "null" else defaultdict(fac_of(args[1]))
        o.update(dict(args[0]))
        return dd_j(dd | o)
    if name == "or_frozen":
        return dd_j(dd | frozendict(args[0]))
    if name == "ror_frozen":
        # `frozendict | dd` is frozendict_or's: this slot is reached only by name
        return dd_j(dd.__ror__(frozendict(args[0])))
    if name == "or_bad":
        return "NI" if dd.__or__(5) is NotImplemented else None
    if name == "init":
        if args[0] == "absent":
            return dd.__init__()
        if args[0] == "bad":
            return dd.__init__(5, dict(args[1]))
        return dd.__init__(fac_of(args[0]), dict(args[1]))
    if name == "init_toomany":
        return dd.__init__(fac_of(args[0]), {}, {})
    if name == "set":
        dd[args[0]] = args[1]
        return None
    raise AssertionError(name)


class SlowDict(dict):
    def __setitem__(self, k, v):
        dict.__setitem__(self, k, v)


COUNT_TARGET = [None]


class ClrV:
    """A count whose `+ 1` clears the mapping being counted into and gives 99."""

    def __add__(self, other):
        COUNT_TARGET[0].clear()
        return 99


def run_count(c):
    k_ = lambda k: [] if k == "U" else k
    v_ = lambda v: "x" if v == "S" else (ClrV() if v == "C" else v)
    m = (dict if c["mapping"] == "dict" else SlowDict)((k, v_(v)) for k, v in c["init"])
    COUNT_TARGET[0] = m

    def keys():
        for k in c["keys"]:
            if k == "X":
                m.clear()
                yield 0
            else:
                yield k_(k)
        if c["raises"]:
            raise ValueError("iter")
    src = 5 if c["bad"] else keys()
    r = py_res(lambda: collections._count_elements(m, src))
    items = [[k, "S" if v == "x" else ("C" if isinstance(v, ClrV) else v)] for k, v in m.items()]
    return {"ok": [r, items]}


def run_tuplegetter(c):
    doc = BadRepr() if c["doc"] == "R" else c["doc"]
    try:
        g = collections._tuplegetter(c["index"], doc)
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    t = tuple(c["tuple"])

    def get(obj, cls):
        r = g.__get__(obj, cls)
        return "SELF" if r is g else r

    def set_():
        g.__set__(t, 1)

    def del_():
        g.__delete__(t)
    return {"ok": [py_res(lambda: get(t, tuple)), py_res(lambda: get(None, tuple)), py_res(lambda: get(None, tuple)),
                   py_res(lambda: get(5, int)), py_res(set_), py_res(del_),
                   [g.__reduce__()[1][0], "R" if isinstance(g.__reduce__()[1][1], BadRepr) else g.__reduce__()[1][1]],
                   py_res(lambda: repr(g))]}


def guarded(c, thunk):
    """Run `thunk` with the case's `'u'` warning filter and audit refusal."""
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c.get("werr") else "ignore", DeprecationWarning)
        AUDIT[0] = bool(c.get("audit"))
        try:
            return py_res(thunk)
        finally:
            AUDIT[0] = False


def run_array_new(c):
    cls = ARR_CLS[c["tname"]]
    i = c["init"]
    k = i["kind"]
    tc = to_val(c["typecode"])
    if k == "array":
        initial = array(i["tc"], [to_val(v) for v in i["v"]])
    elif k == "bad":
        initial = 5
    elif k == "none":
        initial = None
    elif k in ("bytes_sub", "bytearray_sub"):
        initial = buf_cls(bytes if k == "bytes_sub" else bytearray, i.get("view"))(i["v"])
    elif k in ("list_sub", "tuple_sub"):
        vals = [to_val(x) for x in i["v"]]
        initial = seq_cls(list if k == "list_sub" else tuple, vals, i["raise_at"])([0] * len(vals))
    elif k == "str_sub":
        initial = type("SS", (str,), {})("".join(map(chr, i["v"])))
    else:
        v = [to_val(x) for x in i["v"]] if k in ("list", "tuple", "iter", "iter_raise") else i["v"]
        initial = {"list": lambda: v, "tuple": lambda: tuple(v), "bytes": lambda: bytes(v),
                   "bytearray": lambda: bytearray(v), "str": lambda: "".join(map(chr, v)),
                   "iter": lambda: iter(v), "iter_raise": lambda: RaisingIter(v, ValueError("iter"))}[k]()
    nargs = c.get("nargs", 1 if k == "none" else 2)
    args = {0: (), 1: (tc,), 2: (tc, initial), 3: (tc, initial, 1), 4: (tc, initial, 1, 2)}[nargs]
    kw = {"foo": 1} if c.get("kw") else {}
    return guarded(c, lambda: arr_j(cls(*args, **kw)))


def run_reconstruct(c):
    t = c["tname"]
    atype = {"int": int, "obj5": 5, "objstr": "x"}.get(t) or ARR_CLS[t]
    ik = c.get("ikind", "bytes")
    raw = bytes(c["items"])
    items = {"bytes": lambda: raw, "bytearray": lambda: bytearray(raw), "str": lambda: "abc",
             "none": lambda: None, "bytes_sub": lambda: buf_cls(bytes, c.get("view"))(raw)}[ik]()

    def go():
        a = array_mod._array_reconstructor(atype, to_val(c["typecode"]), to_val(c["mformat"]), items)
        return [a.typecode, list(a.tobytes())]
    return guarded(c, go)


def run_reduce(c):
    cls = ARR_CLS[c["tname"]]
    a = cls(c["tc"], [to_val(v) for v in c["init"]])
    if "raw" in c:
        a.frombytes(bytes(c["raw"]))
    if c["tname"] == "AD":
        a.x = 1

    def go():
        r = a.__reduce_ex__(to_val(c["p"]))
        d = r[2]
        dj = None if d is None else sorted([k, v] for k, v in d.items())
        if r[0] is type(a):
            return [r[0].__name__, r[1][0], [from_val(v) for v in r[1][1]], dj]
        return [r[1][0].__name__, r[1][1], r[1][2], list(r[1][3]), dj]
    return py_res(go)


def run_dealloc(c):
    """Weak references in creation order: `basic` (no callback), `cb` (logs its index and whether
    the reference is already dead), `cbr` (logs, then raises `ValueError(index)`). Result: the log
    and the exceptions reported to `sys.unraisablehook`, in order, when the array is freed."""
    a = ARR_CLS[c["tname"]](c["tc"])
    a.frombytes(bytes(a.itemsize * c["n"]))
    log, errs = [], []
    keep = []
    for k, r in enumerate(c["refs"]):
        if r == "basic":
            keep.append(weakref.ref(a))
        else:
            def cb(w, k=k, r=r):
                log.append([k, w() is None])
                if r == "cbr":
                    raise ValueError(str(k))
            keep.append(weakref.ref(a, cb))
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: errs.append([type(u.exc_value).__name__, str(u.exc_value)])
    try:
        del a
    finally:
        sys.unraisablehook = old
    return {"ok": [log, errs]}


class DelLog:
    """A deque item whose `__del__` logs `["del", i]`."""

    def __init__(self, log, i):
        self.log, self.i = log, i

    def __del__(self):
        self.log.append(["del", self.i])


def run_deque_dealloc(c):
    """An exact deque of `n` items whose `__del__` logs, with weak references as for
    `run_dealloc`: the log of callbacks and item finalizers, and the exceptions reported to
    `sys.unraisablehook`, in order, when the deque is freed."""
    log, errs = [], []
    d = deque(DelLog(log, i) for i in range(c["n"]))
    keep = []
    for k, r in enumerate(c["refs"]):
        if r == "basic":
            keep.append(weakref.ref(d))
        else:
            def cb(w, k=k, r=r):
                log.append([k, w() is None])
                if r == "cbr":
                    raise ValueError(str(k))
            keep.append(weakref.ref(d, cb))
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: errs.append([type(u.exc_value).__name__, str(u.exc_value)])
    try:
        del d
    finally:
        sys.unraisablehook = old
    return {"ok": [log, errs]}


def run_python(c):
    kind = c["fn"]
    if kind == "deque_dealloc":
        return run_deque_dealloc(c)
    if kind == "defdict":
        return run_defdict(c)
    if kind == "count":
        return run_count(c)
    if kind == "tuplegetter":
        return run_tuplegetter(c)
    if kind == "array_new":
        return run_array_new(c)
    if kind == "reconstruct":
        return run_reconstruct(c)
    if kind == "reduce":
        return run_reduce(c)
    if kind == "dealloc":
        return run_dealloc(c)
    if kind == "array_tofile":
        return run_tofile(c)
    try:
        obj = make(c)
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    TARGET[0] = obj
    extra = {"its": [], "views": []}
    out = []
    for op in c["ops"]:
        if werr_in(op):
            with warnings.catch_warnings():
                warnings.simplefilter("error", DeprecationWarning)
                r = py_res(lambda: run_op(obj, op, kind, c, extra))
        else:
            r = py_res(lambda: run_op(obj, op, kind, c, extra))
        if kind == "deque":
            st = [[from_el(e) for e in obj], blocks(obj)]
        elif kind == "array":
            st = arr_j(obj)
        else:
            st = list(obj)
        out.append([r, st])
    for v in extra["views"]:
        v.release()
    return {"ok": out}


def agree(py, lean):
    """Equality, except that an exception whose model message starts with `~`
    compares by class only, at any depth."""
    if isinstance(py, dict) and isinstance(lean, dict):
        if "exc" in py and "exc" in lean:
            return py["exc"] == lean["exc"] and (lean["msg"].startswith("~") or py["msg"] == lean["msg"])
        return py.keys() == lean.keys() and all(agree(py[k], lean[k]) for k in py)
    if isinstance(py, (list, tuple)) and isinstance(lean, (list, tuple)):
        return len(py) == len(lean) and all(agree(a, b) for a, b in zip(py, lean))
    return py == lean


if __name__ == "__main__":
    common.agree = agree
    common.main(gen_case, run_python)
