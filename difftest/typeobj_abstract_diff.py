"""Differential test of the Objects/abstract.c protocols in the TypeObj model.

Usage: python3 difftest/typeobj_abstract_diff.py [--cases N] [--seed S]

The scenarios are those of typeobj_diff.py (same tree format, same Lean handler), generated to
reach every branch of PyObject_GetItem, the binary and in-place number dispatch, iteration,
_PySequence_IterSearch (through `in`, operator.countOf and operator.indexOf), isinstance and
issubclass (unions, tuples, __instancecheck__, __class__, __bases__), with hooks that log,
return odd values, raise, and re-enter; int(), float(), PyNumber_Long, PyNumber_Float and
PyNumber_Check of bytes, bytearray, memoryview, classes with __buffer__/__release_buffer__, and
complex (fam_bufconv). A second kind of case compares PyBuffer_IsContiguous on
_testbuffer.ndarray views of random shape, strides and suboffsets. The bufc_* cases call the
Py_buffer C API (PyBuffer_FillInfo, PyObject_GetBuffer, PyObject_AsWriteBuffer, PyBuffer_Release,
_PyBuffer_ReleaseInInterpreter*, PyBuffer_GetPointer, PyBuffer_FromContiguous,
PyBuffer_SizeFromFormat) and PySequence_GetSlice/SetSlice/DelSlice through ctypes
(ABSTRACT_FAM=bufc runs only those).
"""

import os
import struct
import sys

import common
import typeobj_diff as td
from typeobj_diff import G, NONE, NOTIMPL, attr, call, cls, lit, name

EXC = ["AttributeError", "TypeError", "ValueError", "IndexError", "StopIteration", "KeyError"]


def ret_or_raise(g, q, vals, p_raise=0.25, excs=EXC):
    """A method body: log `q`, then return one of `vals` or raise."""
    r = g.rng
    if r.random() < p_raise:
        return [["log", q], ["raise", call(name(r.choice(excs)), lit("boom"))]]
    return [["log", q], ["ret", r.choice(vals)]]


def meth(g, n, q, params, body):
    return g.method(n, q, params, body)


def fam_getitem(g):
    """PyObject_GetItem: mp_subscript, sq_item, type[...], __class_getitem__, both errors."""
    r = g.rng
    mbody = []
    if r.random() < 0.4:
        mbody.append(meth(g, "__getitem__", "M.__getitem__", ["c", "k"],
                          ret_or_raise(g, "M.__getitem__", [lit(1), name("k"), NONE])))
    if r.random() < 0.3:
        # A __class_getitem__ found on the metaclass, as a property that renames the class:
        # the "not subscriptable" message reads tp_name after the lookup.
        mbody.append(meth(g, "_cg", "M._cg", ["c"],
                          [["log", "M._cg"], ["setattr", name("c"), "__name__", lit("Renamed")],
                           ["ret", r.choice([NONE, name("_f")])]]))
        mbody.append(["assign", "__class_getitem__", call(name("property"), name("_cg"))])
    cls(g, "M", ["type"], mbody or None)
    g.main.append(["def", "_f", "_f", {"pos": ["k"], "posonly": 0, "kwonly": [], "varargs": None,
                                       "varkw": None, "defaults": [], "kwdefaults": []},
                   g.code([["log", "_f"], ["ret", name("k")]])])
    kbody = []
    k = r.randrange(5)
    if k == 0:
        kbody.append(meth(g, "__class_getitem__", "K.__class_getitem__", ["c", "item"],
                          ret_or_raise(g, "K.__class_getitem__", [name("item"), lit(7)])))
    elif k == 1:
        kbody.append(["assign", "__class_getitem__", NONE])
    elif k == 2:
        kbody.append(["assign", "__class_getitem__", lit(3)])
    if r.random() < 0.5:
        kbody.append(meth(g, "__getitem__", "K.__getitem__", ["s", "i"],
                          ret_or_raise(g, "K.__getitem__", [name("i"), lit(0)])))
    meta = [("metaclass", name("M"))] if r.random() < 0.5 else []
    cls(g, "K", [], kbody or None, kw=meta)
    cls(g, "L", ["K"], None)
    g.main.append(["probes", g.next_tag(), [["assign", "k", call(name("K"))]]])
    keys = [lit(0), lit(-1), lit(5), lit("a"), NONE, lit(True), lit(["bigint", str(2**64)]),
            lit(["bigint", str(-2**63 - 1)]), name("int"), ["tuple", [lit(1)]]]
    for o in [name("K"), name("L"), name("k"), name("M"), name("int"), name("object"),
              name("type"), lit(1), NONE, ["list", [lit(1), lit(2)]], ["tuple", [lit(1)]],
              lit("ab"), ["dict", [[lit(0), lit("z")]]]]:
        g.probe(["sub", o, r.choice(keys)])
    g.probe(["is", ["sub", name("type"), name("int")], ["sub", name("type"), name("int")]])
    g.probe(attr(name("K"), "__name__"))


def num_class(g, cname, ops, vals, base=()):
    """A class whose dunders for `ops` log and return or raise."""
    body = []
    for n in ops:
        q = f"{cname}.{n}"
        params = ["s", "o", "m"] if n in ("__pow__", "__rpow__") and g.rng.random() < 0.3 \
            else ["s", "o"]
        body.append(meth(g, n, q, params, ret_or_raise(g, q, vals, p_raise=0.15)))
    if g.rng.random() < 0.3:
        body.append(meth(g, "__index__", f"{cname}.__index__", ["s"],
                         ret_or_raise(g, f"{cname}.__index__",
                                      [lit(2), lit(0), lit(-1), lit("x"), lit(True),
                                       lit(["bigint", str(2**63)])], p_raise=0.1)))
    cls(g, cname, base, body or None)


def fam_binops(g):
    """binary_op1's slot order and subclass rule, PyNumber_Add/Multiply fallbacks, binary_iop,
    PyNumber_InPlaceAdd and ternary_iop, with NotImplemented, raising and odd results."""
    r = g.rng
    vals = [NOTIMPL, NOTIMPL, lit(1), lit("r"), NONE, name("s"), name("o")]
    pick = lambda names: r.sample(names, r.randrange(len(names) + 1))
    num_class(g, "A", pick(["__add__", "__radd__", "__iadd__", "__mul__", "__rmul__", "__imul__",
                            "__pow__", "__rpow__", "__ipow__", "__sub__", "__isub__"]), vals)
    num_class(g, "B", pick(["__add__", "__radd__", "__mul__", "__rmul__", "__pow__", "__rpow__",
                            "__iadd__", "__ipow__"]), vals,
              base=r.choice([(), ("A",)]))
    num_class(g, "C", pick(["__radd__", "__rmul__", "__rpow__", "__add__"]), vals)
    for v in ["a", "b", "c"]:
        g.main.append(["probes", g.next_tag(), [["assign", v, call(name(v.upper()))]]])
    ops = [name("a"), name("b"), name("c"), lit(2), lit("ab"), ["list", [lit(1)]],
           ["tuple", [lit(1)]], NONE, lit(True)]
    for _ in range(r.randrange(8, 16)):
        x, y = r.choice(ops), r.choice(ops)
        g.probe(["bin", r.choice(["+", "*", "-", "**"]), x, y])
    # In-place forms, on fresh bindings so each starts from a known value.
    for _ in range(r.randrange(4, 9)):
        tgt = r.choice(["a", "b", "c", "lst", "tup", "n", "st"])
        init = {"a": call(name("A")), "b": call(name("B")), "c": call(name("C")),
                "lst": ["list", [lit(1)]], "tup": ["tuple", [lit(1)]], "n": lit(3),
                "st": lit("ab")}[tgt]
        g.main.append(["probes", g.next_tag(), [["assign", "t", init]]])
        op = r.choice(["+", "*", "-", "**"])
        g.probes(["aug", "t", op, r.choice(ops)])
        g.probe(name("t"))


def fam_iter(g):
    """PyObject_GetIter, PyIter_Next, _PySequence_IterSearch (in, countOf, indexOf)."""
    r = g.rng
    cls(g, "Stop", ["StopIteration"], None)
    body = []
    k = r.randrange(6)
    if k == 0:
        body.append(meth(g, "__iter__", "I.__iter__", ["s"],
                         ret_or_raise(g, "I.__iter__", [name("s"), lit(1), NONE, call(
                             name("iter"), ["list", [lit(1), lit(2)]])], p_raise=0.15)))
    elif k == 1:
        body.append(["assign", "__iter__", NONE])
    elif k == 2:
        body.append(meth(g, "__iter__", "I.__iter__", ["s"], [["log", "I.__iter__"],
                                                              ["ret", name("s")]]))
    if r.random() < 0.7:
        # __next__ counts up through `s.n`, then stops in one of several ways.
        stop = r.choice([["raise", name("StopIteration")], ["raise", call(name("Stop"))],
                         ["raise", call(name(r.choice(["ValueError", "IndexError"])), lit("nx"))]])
        limit = r.choice([0, 1, 2, 3])
        body.append(meth(g, "__next__", "I.__next__", ["s"], [
            ["log", "I.__next__"],
            ["if", ["cmp", ">=", attr(name("s"), "n"), lit(limit)], [stop],
             [["setattr", name("s"), "n", ["bin", "+", attr(name("s"), "n"), lit(1)]],
              ["ret", attr(name("s"), "n")]]]]))
    if r.random() < 0.5:
        limit = r.choice([0, 1, 2])
        body.append(meth(g, "__getitem__", "I.__getitem__", ["s", "i"], [
            ["log", "I.__getitem__"],
            ["if", ["cmp", ">=", name("i"), lit(limit)],
             [["raise", name(r.choice(["IndexError", "StopIteration", "KeyError"]))]],
             [["ret", ["bin", "+", name("i"), lit(1)]]]]]))
    if r.random() < 0.2:
        body.append(meth(g, "__contains__", "I.__contains__", ["s", "x"],
                         ret_or_raise(g, "I.__contains__", [lit(0), lit(1), NONE, lit("")])))
    body.append(["assign", "n", lit(0)])
    cls(g, "I", [], body)
    # Items whose __eq__ answers oddly or raises.
    cls(g, "E", [], [meth(g, "__eq__", "E.__eq__", ["s", "o"],
                          ret_or_raise(g, "E.__eq__", [lit(True), lit(False), NOTIMPL, lit(0),
                                                       lit("y")], p_raise=0.3))])
    targets = [lit(1), lit(2), lit(3), lit(9), call(name("E")), NONE]
    for _ in range(r.randrange(5, 10)):
        g.main.append(["probes", g.next_tag(), [["assign", "it", call(name("I"))]]])
        k = r.randrange(9)
        if k == 0:
            g.probe(call(name("list"), name("it")))
        elif k == 1:
            g.probe(call(name("iter"), name("it")))
        elif k == 2:
            g.probe(call(name("next"), call(name("iter"), name("it"))))
        elif k == 3:
            g.probe(["in", r.choice(targets), name("it")])
        elif k == 4:
            g.probe(call(name("countOf"), name("it"), r.choice(targets)))
        elif k == 5:
            g.probe(call(name("indexOf"), name("it"), r.choice(targets)))
        elif k == 6:
            seq = r.choice([["list", [lit(1), call(name("E")), lit(2), lit(1)]],
                            ["tuple", [call(name("E")), lit(3)]], lit("abca"), lit(5), NONE,
                            ["list", []]])
            g.probe(call(name(r.choice(["countOf", "indexOf"])), seq,
                         r.choice(targets + [lit("a")])))
        elif k == 7:
            g.probe(["in", r.choice(targets), r.choice([lit(5), NONE, ["list", [lit(1)]]])])
        else:
            g.probe(call(name("next"), name("it")))


def fam_isinstance(g):
    """object_recursive_isinstance, object_isinstance, recursive_issubclass,
    abstract_issubclass and abstract_get_bases, through every hook."""
    r = g.rng
    mbody = []
    if r.random() < 0.5:
        mbody.append(meth(g, "__instancecheck__", "M.__instancecheck__", ["c", "x"],
                          ret_or_raise(g, "M.__instancecheck__",
                                       [lit(True), lit(False), lit(0), lit("s"), NONE])))
    if r.random() < 0.5:
        mbody.append(meth(g, "__subclasscheck__", "M.__subclasscheck__", ["c", "x"],
                          ret_or_raise(g, "M.__subclasscheck__",
                                       [lit(True), lit(False), lit(1), lit(""), NONE])))
    cls(g, "M", ["type"], mbody or None)
    cls(g, "P", [], None, kw=[("metaclass", name("M"))] if r.random() < 0.5 else [])
    cls(g, "Q", ["P"], None)
    cls(g, "R", [], None)
    # An instance whose __class__ is a property: another class, a non-class, or a raise.
    cbody = [meth(g, "_c", "X._c", ["s"],
                  ret_or_raise(g, "X._c", [name("Q"), name("R"), lit(1), name("X"), name("ab")],
                               p_raise=0.3, excs=["AttributeError", "ValueError"])),
             ["assign", "__class__", call(name("property"), name("_c"))]]
    cls(g, "X", [], cbody if r.random() < 0.7 else None)
    # "Abstract classes": objects with a __bases__ property, used where classes go.
    # ab's bases may name ac, ac's never name either, so no walk cycles (a cycle through
    # one base loops forever in CPython, abstract.c:2546-2564, with no recursion check).
    for nm in ["ac", "ab"]:
        extra = [["tuple", [name("ac")]], ["tuple", [name("R"), name("ac")]]] if nm == "ab" else []
        bb = [meth(g, "_b", f"{nm}._b", ["s"],
                   ret_or_raise(g, f"{nm}._b",
                                [["tuple", []], ["tuple", [name("P")]],
                                 ["tuple", [name("R"), name("P")]], lit(1),
                                 ["list", [name("P")]]] + extra,
                                p_raise=0.25, excs=["AttributeError", "ValueError"])),
              ["assign", "__bases__", call(name("property"), name("_b"))]]
        cls(g, nm.upper(), [], bb)
        g.main.append(["probes", g.next_tag(), [["assign", nm, call(name(nm.upper()))]]])
    for v in ["P", "Q", "R", "X"]:
        g.main.append(["probes", g.next_tag(), [["assign", v.lower(), call(name(v))]]])
    unions = [["bin", "|", name("int"), name("str")], ["bin", "|", name("P"), NONE],
              ["bin", "|", ["bin", "|", name("R"), name("Q")], name("R")],
              ["bin", "|", name("Q"), name("Q")], ["bin", "|", NONE, NONE],
              ["bin", "|", name("int"), lit(1)]]
    clss = [name("P"), name("Q"), name("R"), name("X"), name("M"), name("int"), name("object"),
            name("ab"), name("ac"), lit(1), ["tuple", []], ["tuple", [name("R"), name("P")]],
            ["tuple", [["tuple", [name("Q")]], name("ab")]], r.choice(unions), r.choice(unions)]
    insts = [name("p"), name("q"), name("r"), name("x"), lit(1), lit(True), NONE, name("ab"),
             name("P"), name("int")]
    for _ in range(r.randrange(8, 16)):
        if r.random() < 0.55:
            g.probe(call(name("isinstance"), r.choice(insts), r.choice(clss)))
        else:
            g.probe(call(name("issubclass"), r.choice(insts[4:] + [name("Q"), name("R")]),
                         r.choice(clss)))
    # type.__instancecheck__ and __subclasscheck__ reach object_isinstance and
    # recursive_issubclass directly.
    g.probe(call(attr(name("type"), "__instancecheck__"), r.choice(clss[:7]), r.choice(insts)))
    g.probe(call(attr(name("type"), "__subclasscheck__"), r.choice(clss[:7]),
                 r.choice(insts[4:] + [name("ab"), name("Q")])))


def fbits(x):
    """A float literal of the scenario format."""
    return lit(["float", str(int.from_bytes(struct.pack("<d", x), "little"))])


def fam_numconv(g):
    """_PyNumber_Index, PyNumber_Index, PyNumber_Long, PyNumber_Float, PyNumber_ToBase,
    PyIndex_Check and PyNumber_Check: __index__/__int__/__float__ returning exact values, strict
    subclasses (the DeprecationWarning, an error under "warn": "error"), wrong types, raising;
    int and float subclasses overriding the dunders; str subclasses with odd __repr__."""
    r = g.rng
    cls(g, "IS", ["int"], None)
    cls(g, "FS", ["float"], None)
    rbody = []
    if r.random() < 0.7:
        rbody.append(meth(g, "__repr__", "SS.__repr__", ["s"],
                          ret_or_raise(g, "SS.__repr__", [lit("R"), lit("r" * 230), lit("")],
                                       p_raise=0.2)))
    cls(g, "SS", ["str"], rbody or None)
    rets = [lit(5), lit(-3), lit(0), call(name("IS"), lit(3)), lit(True), lit(False),
            fbits(1.5), call(name("FS"), fbits(-2.0)), lit("x"), NONE, NOTIMPL,
            lit(["bigint", str(2**1100)]), lit(["bigint", str(-2**64)]),
            call(name("IS"), lit(["bigint", str(-2**70)]))]
    for cname, base in [("N", []), ("M", []), ("J", ["int"]), ("G", ["float"])]:
        body = []
        for d in ["__index__", "__int__", "__float__"]:
            if r.random() < 0.5:
                body.append(meth(g, d, f"{cname}.{d}", ["s"],
                                 ret_or_raise(g, f"{cname}.{d}", rets, p_raise=0.15)))
        cls(g, cname, base, body or None)
    objs = [call(name("N")), call(name("M")), call(name("J"), lit(7)), call(name("G"), fbits(0.5)),
            call(name("IS"), lit(9)), call(name("FS"), fbits(3.25)), lit(4), lit(True),
            lit(["bigint", str(2**64)]), fbits(2.5), NONE, lit("12"), lit(" -3 "), lit("+7"),
            lit("x"), lit(""), lit("\t5\n"), lit("1 2"), lit("0x10"), lit("1.5"), lit("inf"),
            call(name("SS"), lit("12")), call(name("SS"), lit("zz")), ["list", [lit(1)]],
            ["tuple", []]]
    for _ in range(r.randrange(8, 16)):
        o = r.choice(objs)
        k = r.randrange(9)
        if k == 0:
            g.probe(call(name("int"), o))
        elif k == 1:
            g.probe(call(name("float"), o))
        elif k == 2:
            g.probe(call(name(r.choice(["PyNumber_Index", "_PyNumber_Index"])), o))
        elif k == 3:
            g.probe(call(name("PyNumber_Long"), o))
        elif k == 4:
            g.probe(call(name("PyNumber_Float"), o))
        elif k == 5:
            g.probe(call(name("PyNumber_ToBase"), o, lit(r.choice([2, 8, 10, 16, 16, 3, 0, -2]))))
        elif k == 6:
            g.probe(call(name(r.choice(["PyIndex_Check", "PyNumber_Check"])), o))
        else:
            g.probe(call(name(r.choice(["PyNumber_Index", "PyNumber_Long", "PyNumber_Float"])),
                         o))


BUF_TEXTS = [b"12", b" -7 ", b"+0", b"1_000", b"1__0", b"_1", b"x", b"", b" ", b"1.5", b"-2.5e3",
             b" inf ", b"nan", b"1_0.2_5", b"1e", b"0x10", b"1\x002", b"\xff", b"\t3\n",
             b"9" * 30, b"7" * 4301, b"'q\"", b"1e400", b"-0.0", b"\xc3\xa9"]


def buf_bytes(r, ctor=None):
    """A `_bytes`/`_bytearray` call of one of BUF_TEXTS (or a random short text)."""
    t = r.choice(BUF_TEXTS) if r.random() < 0.85 else bytes(
        r.choice(b"0123456789 _.-+eEx\x00\xff") for _ in range(r.randrange(5)))
    return call(name(ctor or r.choice(["_bytes", "_bytes", "_bytearray"])), *[lit(c) for c in t])


def fam_bufconv(g):
    """The buffer branches of PyNumber_Long (Objects/abstract.c:1569-1598) and of
    PyFloat_FromString through PyNumber_Float, and PyNumber_Check of complex: bytes, bytearray and
    memoryview arguments; classes whose __buffer__ logs, returns a memoryview or something else,
    raises, or renames the class first; __release_buffer__ that logs, raises, or sits only on a
    subclass; __repr__ (read by float's ValueError) that logs or raises; complex and a complex
    subclass with and without __index__/__float__. The same objects go to PyObject_CheckBuffer,
    PyObject_CheckReadBuffer and PyObject_AsReadBuffer (as_read_buffer)."""
    r = g.rng
    rets = [call(name("_memoryview"), buf_bytes(r)) for _ in range(3)] + [
        buf_bytes(r, "_bytes"), lit(1), NONE, name("s")]
    body = []
    if r.random() < 0.9:
        b = [["log", "BB.__buffer__"]]
        if r.random() < 0.2:
            b.append(["setattr", name("BB"), "__name__", lit("BB2")])
        if r.random() < 0.2:
            b.append(["raise", call(name(r.choice(EXC)), lit("boom"))])
        else:
            b.append(["ret", r.choice(rets) if r.random() < 0.3 else rets[0]])
        body.append(meth(g, "__buffer__", "BB.__buffer__", ["s", "f"], b))
    if r.random() < 0.5:
        body.append(meth(g, "__release_buffer__", "BB.__release_buffer__", ["s", "mv"],
                         ret_or_raise(g, "BB.__release_buffer__", [NONE, lit(3)], p_raise=0.3)))
    if r.random() < 0.6:
        body.append(meth(g, "__repr__", "BB.__repr__", ["s"],
                         ret_or_raise(g, "BB.__repr__", [lit("R"), lit("r" * 210)], p_raise=0.2)))
    cls(g, "BB", [], body or None)
    sub = []
    if r.random() < 0.5:
        sub.append(meth(g, "__release_buffer__", "BC.__release_buffer__", ["s", "mv"],
                        ret_or_raise(g, "BC.__release_buffer__", [NONE], p_raise=0.3)))
    cls(g, "BC", ["BB"], sub or None)
    cbody = []
    for d in ["__index__", "__float__"]:
        if r.random() < 0.25:
            cbody.append(meth(g, d, f"CS.{d}", ["s"],
                              ret_or_raise(g, f"CS.{d}", [lit(4), fbits(0.5)], p_raise=0.2)))
    cls(g, "CS", ["complex"], cbody or None)
    objs = [call(name("BB")), call(name("BC")), call(name("_memoryview"), buf_bytes(r)),
            buf_bytes(r), buf_bytes(r), call(name("_complex"), name("complex")),
            call(name("_complex"), name("CS")), name("complex"), name("CS"), lit(3), fbits(0.5),
            lit("x"), NONE]
    for _ in range(r.randrange(6, 12)):
        o = r.choice(objs)
        k = r.randrange(10)
        if k == 7:
            g.probe(call(name(r.choice(["PyObject_CheckBuffer", "PyObject_CheckReadBuffer"])), o))
        elif k == 8:
            # PyObject_AsReadBuffer (as_read_buffer): NULL object or NULL out-pointers too.
            g.probe(call(name("PyObject_AsReadBuffer"), ELL if r.random() < 0.1 else o,
                         lit(r.random() < 0.85)))
        elif k == 0:
            g.probe(call(name("int"), o))
        elif k == 1:
            g.probe(call(name("float"), o))
        elif k == 2:
            g.probe(call(name("PyNumber_Long"), o))
        elif k == 3:
            g.probe(call(name("PyNumber_Float"), o))
        elif k == 4:
            g.probe(call(name("PyNumber_Check"), o))
        else:
            g.probe(call(name(r.choice(["int", "float"])), r.choice(objs[:5])))


def fam_pow(g):
    """ternary_op through pow(a, b), pow(a, b, c) and PyNumber_Power: the slots of all three
    operands, the subclass-first rule, a shared slot run once, NotImplemented, raising, and the
    two- and three-name TypeErrors with names read after the calls."""
    r = g.rng
    vals = [NOTIMPL, NOTIMPL, lit(1), lit("r"), NONE, name("s"), name("o")]
    pick = lambda names: r.sample(names, r.randrange(len(names) + 1))
    num_class(g, "A", pick(["__pow__", "__rpow__"]), vals)
    num_class(g, "B", pick(["__pow__", "__rpow__"]), vals, base=r.choice([(), ("A",)]))
    body = []
    if r.random() < 0.5:
        # A __rpow__ that renames both classes before declining.
        body.append(meth(g, "__rpow__", "C.__rpow__", ["s", "o"],
                         [["log", "C.__rpow__"], ["setattr", name("A"), "__name__", lit("A2")],
                          ["ret", NOTIMPL]]))
    if r.random() < 0.5:
        body.append(meth(g, "__pow__", "C.__pow__", ["s", "o", "m"],
                         ret_or_raise(g, "C.__pow__", vals)))
    cls(g, "C", [], body or None)
    for v in ["a", "b", "c"]:
        g.main.append(["probes", g.next_tag(), [["assign", v, call(name(v.upper()))]]])
    ops = [name("a"), name("b"), name("c"), lit(2), lit(3), lit(-1), lit(0), lit(True), NONE,
           lit("ab"), fbits(2.0)]
    for _ in range(r.randrange(8, 16)):
        x, y = r.choice(ops), r.choice(ops)
        k = r.randrange(4)
        if k == 0:
            g.probe(call(name("pow"), x, y))
        elif k in (1, 2):
            # No negative int exponent with a modulus: the modular inverse is longobject.c's.
            y = r.choice([o for o in ops if o != lit(-1)])
            g.probe(call(name("pow" if k == 1 else "PyNumber_Power"), x, y, r.choice(ops)))
        else:
            g.probe(["bin", "**", x, y])


def fam_seqops(g):
    """PySequence_Check, PySequence_Size, PySequence_Concat, PySequence_Repeat and the in-place
    forms: sq_* slots of builtins, the nb_add/nb_multiply fallbacks for classes with
    __getitem__, NotImplemented, raising, renaming the class before declining."""
    r = g.rng
    vals = [NOTIMPL, NOTIMPL, lit(1), ["list", [lit(9)]], NONE, name("s"), name("o")]
    for cname in ["S", "T"]:
        body = []
        if r.random() < 0.8:
            # Finite as an old-style iterable: list.extend and friends stop at the IndexError.
            body.append(meth(g, "__getitem__", f"{cname}.__getitem__", ["s", "i"], [
                ["log", f"{cname}.__getitem__"],
                ["if", ["cmp", ">=", name("i"), lit(r.choice([0, 1, 2]))],
                 [["raise", name(r.choice(["IndexError", "IndexError", "ValueError"]))]],
                 [["ret", name("i")]]]]))
        if r.random() < 0.6:
            body.append(meth(g, "__len__", f"{cname}.__len__", ["s"],
                             ret_or_raise(g, f"{cname}.__len__",
                                          [lit(2), lit(0), lit(-1), lit(True), lit("x"),
                                           lit(["bigint", str(2**63)])], p_raise=0.15)))
        for d in ["__add__", "__radd__", "__mul__", "__rmul__", "__iadd__", "__imul__"]:
            if r.random() < 0.4:
                if r.random() < 0.2:
                    body.append(meth(g, d, f"{cname}.{d}", ["s", "o"],
                                     [["log", f"{cname}.{d}"],
                                      ["setattr", name(cname), "__name__", lit(cname + "2")],
                                      ["ret", NOTIMPL]]))
                else:
                    body.append(meth(g, d, f"{cname}.{d}", ["s", "o"],
                                     ret_or_raise(g, f"{cname}.{d}", vals, p_raise=0.15)))
        cls(g, cname, r.choice([[], [], ["list"], ["tuple"], ["dict"]]) if cname == "T" else [],
            body or None)
    cls(g, "L", ["list"], None)
    objs = [call(name("S")), call(name("T")), ["list", [lit(1), lit(2)]], ["tuple", [lit(1)]],
            lit("ab"), lit(""), ["dict", [[lit(0), lit(1)]]], lit(3), NONE,
            call(name("L"), ["list", [lit(5)]]), ["list", []]]
    counts = [0, 1, 2, -1, 3, 2**62, -2**63]
    for _ in range(r.randrange(8, 16)):
        k = r.randrange(7)
        a, b = r.choice(objs), r.choice(objs)
        if k == 0:
            g.probe(call(name(r.choice(["PySequence_Concat", "PySequence_InPlaceConcat"])), a, b))
        elif k == 1:
            g.probe(call(name(r.choice(["PySequence_Repeat", "PySequence_InPlaceRepeat"])), a,
                         lit(r.choice(counts))))
        elif k == 2:
            g.probe(call(name("PySequence_Size"), a))
        elif k == 3:
            g.probe(call(name("PySequence_Check"), a))
        else:
            # In place on a fresh binding, then the binding itself: a list is extended in place.
            g.main.append(["probes", g.next_tag(), [["assign", "t", a]]])
            if k == 4:
                g.probe(call(name("PySequence_InPlaceConcat"), name("t"), b))
            else:
                g.probe(call(name("PySequence_InPlaceRepeat"), name("t"), lit(r.choice(counts[:5]))))
            g.probe(name("t"))


def fam_issub(g):
    """object_issubclass: exact type, unions, nested tuples, __subclasscheck__ on a metaclass
    (odd results, raising), the recursive_issubclass fallbacks for non-classes, through
    issubclass and PyObject_IsSubclass."""
    r = g.rng
    mbody = []
    if r.random() < 0.6:
        mbody.append(meth(g, "__subclasscheck__", "M.__subclasscheck__", ["c", "x"],
                          ret_or_raise(g, "M.__subclasscheck__",
                                       [lit(True), lit(False), lit(1), lit(""), NONE,
                                        ["list", []]])))
    cls(g, "M", ["type"], mbody or None)
    cls(g, "P", [], None, kw=[("metaclass", name("M"))] if r.random() < 0.6 else [])
    cls(g, "Q", ["P"], None)
    cls(g, "R", [], None)
    bb = [meth(g, "_b", "AB._b", ["s"],
               ret_or_raise(g, "AB._b", [["tuple", []], ["tuple", [name("P")]], lit(1),
                                         ["tuple", [name("R"), name("Q")]]],
                            p_raise=0.25, excs=["AttributeError", "ValueError"])),
          ["assign", "__bases__", call(name("property"), name("_b"))]]
    cls(g, "AB", [], bb)
    g.main.append(["probes", g.next_tag(), [["assign", "ab", call(name("AB"))]]])
    clss = [name("P"), name("Q"), name("R"), name("M"), name("int"), name("object"), name("ab"),
            lit(1), ["tuple", []], ["tuple", [name("R"), name("P")]],
            ["tuple", [["tuple", [name("Q"), ["tuple", [name("R")]]]], name("ab")]],
            ["tuple", [lit(1), name("P")]], ["bin", "|", name("int"), name("str")],
            ["bin", "|", name("P"), NONE], ["bin", "|", name("R"), name("Q")]]
    ders = [name("P"), name("Q"), name("R"), name("M"), name("int"), name("bool"), name("ab"),
            lit(1), NONE]
    for _ in range(r.randrange(8, 16)):
        f = r.choice(["issubclass", "issubclass", "PyObject_IsSubclass"])
        g.probe(call(name(f), r.choice(ders), r.choice(clss)))


def fam_misc(g):
    """PyObject_Format (fast paths, subclasses, __format__ results and errors, a non-str spec),
    PyObject_LengthHint (__len__ and __length_hint__ results and errors, TypeError swallowed),
    PyObject_SetItem/DelItem (mapping slot, index keys through __index__, refusals),
    PyIter_Check/PyIter_NextItem and PyAIter_Check/PyObject_GetAIter."""
    r = g.rng
    big = lit(["bigint", str(2**63)])
    cls(g, "SS", ["str"], None)
    fb = []
    if r.random() < 0.8:
        fb.append(meth(g, "__format__", "F.__format__", ["s", "spec"],
                       ret_or_raise(g, "F.__format__",
                                    [lit("x"), name("spec"), lit(1), NONE,
                                     call(name("SS"), lit("y"))], p_raise=0.2)))
    cls(g, "F", r.choice([[], [], ["str"], ["int"]]), fb or None)
    hb = []
    if r.random() < 0.5:
        hb.append(meth(g, "__len__", "H.__len__", ["s"],
                       ret_or_raise(g, "H.__len__", [lit(2), lit(0), lit(-1), lit("x"), big],
                                    p_raise=0.3, excs=["TypeError", "ValueError", "KeyError"])))
    if r.random() < 0.7:
        hb.append(meth(g, "__length_hint__", "H.__length_hint__", ["s"],
                       ret_or_raise(g, "H.__length_hint__",
                                    [NOTIMPL, lit(3), lit(0), lit(-1), big, lit("x"), lit(True),
                                     NONE], p_raise=0.3,
                                    excs=["TypeError", "ValueError", "KeyError"])))
    cls(g, "H", [], hb or None)
    kb = []
    for d, ps in [("__setitem__", ["s", "k", "v"]), ("__delitem__", ["s", "k"]),
                  ("__getitem__", ["s", "k"])]:
        if r.random() < 0.5:
            kb.append(meth(g, d, f"K.{d}", ps,
                           ret_or_raise(g, f"K.{d}", [NONE, lit(1)], p_raise=0.3)))
    cls(g, "K", r.choice([[], [], ["list"], ["dict"]]), kb or None)
    cls(g, "X", [], [meth(g, "__index__", "X.__index__", ["s"],
                          ret_or_raise(g, "X.__index__", [lit(0), lit(1), lit(-1), big, lit("x")],
                                       p_raise=0.2))])
    ib = []
    if r.random() < 0.8:
        ib.append(meth(g, "__next__", "I.__next__", ["s"],
                       ret_or_raise(g, "I.__next__", [lit(1), NONE],
                                    p_raise=0.5, excs=["StopIteration", "ValueError"])))
    cls(g, "I", [], ib or None)
    ab = []
    if r.random() < 0.8:
        ab.append(meth(g, "__aiter__", "A.__aiter__", ["s"],
                       ret_or_raise(g, "A.__aiter__", [name("s"), lit(1), call(name("I"))],
                                    p_raise=0.2)))
    if r.random() < 0.6:
        ab.append(meth(g, "__anext__", "A.__anext__", ["s"],
                       ret_or_raise(g, "A.__anext__", [lit(1)])))
    cls(g, "A", [], ab or None)
    fobjs = [lit(1), lit(-7), lit("s"), lit(""), call(name("F")), call(name("SS"), lit("q")),
             NONE, ["list", []], lit(True)]
    # Specs other than '' and 's' reach the format-spec mini-language, which is not this model's.
    specs = [lit(""), lit(""), lit("s"), call(name("SS"), lit("")), call(name("SS"), lit("s"))]
    hobjs = [call(name("H")), ["list", [lit(1), lit(2)]], lit(3), lit("abc"), call(name("I")),
             ["dict", []]]
    sobjs = [lambda: call(name("K")), lambda: ["list", [lit(1), lit(2), lit(3)]],
             lambda: ["tuple", [lit(1)]], lambda: ["dict", []], lambda: lit("ab"),
             lambda: lit(3)]
    keys = [lit(0), lit(-1), lit(-4), lit(5), call(name("X")), lit("k"), big, NONE]
    iobjs = [call(name("iter"), ["list", [lit(1)]]), call(name("iter"), lit("")),
             call(name("I")), ["list", [lit(1)]], lit(3), call(name("A"))]
    for _ in range(r.randrange(8, 16)):
        k = r.randrange(9)
        if k == 0:
            g.probe(call(name("format"), r.choice(fobjs), r.choice(specs)))
        elif k == 1:
            sp = r.choice(specs + [lit(5), NONE])
            g.probe(call(name("PyObject_Format"), r.choice(fobjs), sp))
        elif k == 2:
            g.probe(call(name("PyObject_LengthHint"), r.choice(hobjs), lit(r.choice([0, 7, -1]))))
        elif k in (3, 4):
            g.main.append(["probes", g.next_tag(), [["assign", "t", r.choice(sobjs)()]]])
            key = r.choice(keys)
            if r.random() < 0.5:
                f = r.choice(["PyObject_SetItem", "PyObject_DelItem"])
                args = [name("t"), key] + ([lit(9)] if f == "PyObject_SetItem" else [])
                g.probe(call(name(f), *args))
            else:
                st = (["setitem", name("t"), key, lit(9)] if r.random() < 0.5
                      else ["delitem", name("t"), key])
                g.main.append(["probes", g.next_tag(), [st]])
            g.probe(name("t"))
        elif k == 5:
            g.probe(call(name("PyIter_Check"), r.choice(iobjs)))
        elif k == 6:
            g.main.append(["probes", g.next_tag(), [["assign", "it", r.choice(iobjs)]]])
            for _ in range(2):
                g.probe(call(name(r.choice(["PyIter_NextItem", "next"])), name("it")))
        elif k == 7:
            g.probe(call(name("PyAIter_Check"), r.choice(iobjs + [call(name("A"))])))
        else:
            g.probe(call(name("PyObject_GetAIter"), r.choice(iobjs + [call(name("A"))])))


ELL = lit(["ellipsis"])  # a NULL object argument of the C-API probes


def cbytes(*bs):
    """A C string argument: the bytes of a `bytes` object."""
    return call(name("_bytes"), *[lit(b) for b in bs])


CKEYS = [lambda: cbytes(97), lambda: cbytes(98), lambda: cbytes(), lambda: cbytes(0xff),
         lambda: cbytes(97, 0xc3), lambda: cbytes(0xe0, 0x80), lambda: cbytes(0xed, 0xa0, 0x80),
         lambda: cbytes(0xc3, 0xa9), lambda: cbytes(0xf0, 0x9f, 0x98, 0x80),
         lambda: cbytes(0xf4, 0x90, 0x80, 0x80), lambda: cbytes(97, 0, 0xff),
         lambda: cbytes(0xe2, 0x82), lambda: cbytes(0xc0, 0x80), lambda: NONE]


def fam_capi_map(g):
    """The mapping protocol of the C API (PyMapping_Check, GetOptionalItem with the exact dict and
    frozendict fast path, the *String variants with C strings that are not UTF-8 or NULL, HasKey*
    with unraisable reports, Keys/Values/Items with method_output_as_list), PyObject_Type,
    PyObject_DelItemString, PySequence_List and PySequence_Fast, PyIter_Send. Hooks log, raise
    (KeyError, a KeyError subclass, TypeError, ValueError) and return odd values."""
    r = g.rng
    cls(g, "KE", ["KeyError"], None)
    cls(g, "TE", ["TypeError"], None)
    cls(g, "Stop", ["StopIteration"], None)
    excs = ["KeyError", "KE", "TypeError", "TE", "ValueError", "IndexError"]
    # A key whose __hash__ and __eq__ log, answer oddly or raise.
    kb = [meth(g, "__hash__", "Hk.__hash__", ["s"],
               # Not 0: hash("") is 0 in CPython and an opaque value in the model. 97, 33, 225
               # and 105 make the probe sequence of an 8-slot table visit a slot twice, so a
               # lookup can run the same stored key's __eq__ twice.
               ret_or_raise(g, "Hk.__hash__", [lit(1), lit(13), lit(5), lit(97), lit(33),
                                               lit(225), lit(105)], p_raise=0.3,
                            excs=["TypeError", "TE", "KeyError", "ValueError"])),
          meth(g, "__eq__", "Hk.__eq__", ["s", "o"],
               ret_or_raise(g, "Hk.__eq__", [lit(True), lit(False), lit(0), lit("y")],
                            p_raise=0.3, excs=excs))]
    cls(g, "Hk", [], kb)
    # A mapping-like class: __getitem__, keys/values/items returning lists, tuples, non-iterables,
    # iterators, or raising; __setitem__/__delitem__ for the *String setters.
    iterb = [meth(g, "__iter__", "It.__iter__", ["s"], [["log", "It.__iter__"], ["ret", name("s")]]),
             meth(g, "__next__", "It.__next__", ["s"], [
                 ["log", "It.__next__"],
                 ["if", ["cmp", ">=", attr(name("s"), "n"), lit(r.choice([0, 1, 2]))],
                  [["raise", r.choice([name("StopIteration"), call(name("Stop"), lit(5)),
                                       call(name("ValueError"), lit("nx"))])]],
                  [["setattr", name("s"), "n", ["bin", "+", attr(name("s"), "n"), lit(1)]],
                   ["ret", attr(name("s"), "n")]]]]),
             ["assign", "n", lit(0)]]
    if r.random() < 0.5:
        iterb.append(meth(g, "send", "It.send", ["s", "v"],
                          ret_or_raise(g, "It.send", [name("v"), lit(3), NONE], p_raise=0.4,
                                       excs=["StopIteration", "Stop", "ValueError", "TypeError"])))
    if r.random() < 0.3:
        iterb.append(meth(g, "__length_hint__", "It.__length_hint__", ["s"],
                          ret_or_raise(g, "It.__length_hint__", [lit(2), NOTIMPL, lit(-1)],
                                       p_raise=0.2)))
    cls(g, "It", [], iterb)
    rets = [["list", [lit(1), lit("a")]], ["tuple", [lit(2)]], lit(5), NONE, lit("ab"),
            call(name("It")), ["dict", [[lit("k"), lit(1)]]], ["list", []]]
    mb = []
    base = r.choice([[], [], ["dict"], ["list"]])
    if r.random() < 0.8:
        # Index 1 stops the sequence iteration a class with __getitem__ gets.
        mb.append(meth(g, "__getitem__", "Mp.__getitem__", ["s", "k"], [
            ["if", ["cmp", "==", name("k"), lit(1)], [["raise", name("IndexError")]],
             ret_or_raise(g, "Mp.__getitem__", [name("k"), lit(1), NONE], p_raise=0.5,
                          excs=excs)]]))
    for d in ["keys", "values", "items"]:
        # dict.values and dict.items are not in the model: a dict subclass overrides them.
        if r.random() < 0.75 or (base == ["dict"] and d != "keys"):
            mb.append(meth(g, d, f"Mp.{d}", ["s"],
                           ret_or_raise(g, f"Mp.{d}", rets, p_raise=0.2, excs=excs)))
        elif r.random() < 0.3:
            mb.append(["assign", d, r.choice([NONE, lit(3)])])
    for d, ps in [("__setitem__", ["s", "k", "v"]), ("__delitem__", ["s", "k"])]:
        if r.random() < 0.6:
            mb.append(meth(g, d, f"Mp.{d}", ps, ret_or_raise(g, f"Mp.{d}", [NONE], p_raise=0.3,
                                                             excs=excs)))
    cls(g, "Mp", base, mb or None)
    # A class with only __getitem__ (a sequence to PyObject_GetIter).
    cls(g, "Sq", [], [meth(g, "__getitem__", "Sq.__getitem__", ["s", "i"], [
        ["log", "Sq.__getitem__"],
        ["if", ["cmp", ">=", name("i"), lit(r.choice([0, 1, 2]))],
         [["raise", name(r.choice(["IndexError", "StopIteration", "KeyError"]))]],
         [["ret", ["bin", "+", name("i"), lit(10)]]]]])])
    cls(g, "Ni", [], [meth(g, "__iter__", "Ni.__iter__", ["s"],
                           ret_or_raise(g, "Ni.__iter__", [lit(1), call(name("It"))], p_raise=0.3,
                                        excs=["TypeError", "TE", "ValueError"]))])
    g.main.append(["probes", g.next_tag(), [["assign", "m", call(name("Mp"))]]])
    if r.random() < 0.3:
        # An instance attribute shadows the class's keys (PyObject_CallMethodNoArgs looks in the
        # instance dict first).
        g.main.append(["probes", g.next_tag(), [["setattr", name("m"), "keys", name("_kf")]]])
    g.main.append(["def", "_kf", "_kf", {"pos": [], "posonly": 0, "kwonly": [], "varargs": None,
                                         "varkw": None, "defaults": [], "kwdefaults": []},
                   g.code([["log", "_kf"], ["ret", ["list", [lit("i")]]]])])
    # Several Hk keys of one hash: inserting the later ones compares them with the earlier, and
    # a lookup meets them in probe order, some twice. No str key next to them: a str's hash is
    # randomised per process, so the slot it takes, and the slots the Hk keys then get, cannot
    # be reproduced.
    dct = lambda: r.choice([
        ["dict", [[lit(7), lit(1)], [lit(2), lit("b")], [call(name("Hk")), lit(3)]]],
        ["dict", [[lit(4), lit(1)], [call(name("Hk")), lit(3)], [call(name("Hk")), lit(4)]]],
        ["dict", [[call(name("Hk")), lit(3)], [lit(1), lit(2)], [call(name("Hk")), lit(4)],
                  [call(name("Hk")), lit(5)]]]])
    frz = lambda: call(name("frozendict"), ["dict", [[lit("a"), lit(1)], [lit(3), lit("c")]]])
    objs = [lambda: name("m"), dct, frz, lambda: ["list", [lit(1), lit(2)]],
            lambda: ["tuple", [lit(4)]], lambda: lit("ab"), lambda: lit(3), lambda: NONE,
            lambda: call(name("Sq")), lambda: call(name("It")), lambda: call(name("Ni")),
            lambda: ELL, lambda: name("Mp"), lambda: ["dict", []]]
    keys = [lit("a"), lit(2), lit(5), lit(0), call(name("Hk")), ["list", []], NONE, lit(-1),
            ELL]
    for _ in range(r.randrange(8, 16)):
        k = r.randrange(14)
        o = r.choice(objs)()
        if k in (3, 9, 10) and o[0] == "call" and o[1] == name("frozendict"):
            # frozendict's mp_subscript and tp_iter are not in the model; PyObject_GetItem and
            # iteration of it are not these rows.
            o = dct()
        if k == 0:
            g.probe(call(name(r.choice(["PyMapping_Check", "PyObject_Type"])), o))
        elif k == 1:
            g.probe(call(name(r.choice(["PyMapping_GetOptionalItem", "PyMapping_HasKeyWithError"])),
                         o if o != ELL else lit(1), r.choice(keys[:-1])))
        elif k == 2:
            g.probe(call(name("PyMapping_HasKey"), o, r.choice(keys)))
        elif k == 3:
            f = r.choice(["PyMapping_GetItemString", "PyMapping_GetOptionalItemString",
                          "PyMapping_HasKeyStringWithError"])
            g.probe(call(name(f), o if o != ELL else lit(1), r.choice(CKEYS)()))
        elif k == 4:
            g.probe(call(name("PyMapping_HasKeyString"), o, r.choice(CKEYS)()))
        elif k in (5, 6):
            g.main.append(["probes", g.next_tag(), [["assign", "t", r.choice(
                [lambda: call(name("Mp")), dct, lambda: ["list", [lit(1)]], frz])()]]])
            if r.random() < 0.5:
                g.probe(call(name("PyMapping_SetItemString"), name("t"), r.choice(CKEYS)(),
                             lit(9)))
            else:
                g.probe(call(name("PyObject_DelItemString"),
                             name("t") if r.random() < 0.9 else ELL, r.choice(CKEYS)()))
            g.probe(name("t"))
        elif k in (7, 8):
            g.probe(call(name(r.choice(["PyMapping_Keys", "PyMapping_Values", "PyMapping_Items"])),
                         o))
        elif k == 9:
            g.probe(call(name("PySequence_List"), o))
        elif k == 10:
            g.probe(call(name("PySequence_Fast"), o, lit(r.choice(["need a sequence", "", "é"]))))
        elif k == 11:
            g.main.append(["probes", g.next_tag(), [["assign", "t", r.choice(
                [lambda: call(name("Mp")), lambda: ["list", [lit(1)]], lambda: ["tuple", [lit(2)]],
                 lambda: ["tuple", []]])()]]])
            g.probe(["is", call(name("PySequence_Fast"), name("t"), lit("x")), name("t")])
        else:
            g.main.append(["probes", g.next_tag(), [["assign", "it", r.choice(
                [lambda: call(name("It")), lambda: call(name("iter"), ["list", [lit(1)]]),
                 lambda: call(name("Mp")), lambda: lit(3), lambda: call(name("Sq"))])()]]])
            for _ in range(r.randrange(1, 4)):
                g.probe(call(name("PyIter_Send"), name("it"),
                             r.choice([NONE, NONE, lit(1), lit("v")])))


FAMS = [fam_getitem, fam_binops, fam_iter, fam_isinstance, fam_numconv, fam_pow, fam_seqops,
        fam_issub, fam_misc, fam_bufconv, fam_capi_map]
WARN_FAMS = {"fam_numconv", "fam_bufconv"}

# `Objects/abstract.c` functions the scenarios call directly, with their ctypes signatures.
_O = None


def capi_env():
    """The C-API names of `capiCall` (TypeObj/Call.lean) bound to ctypes functions, each from its
    own `PyDLL` handle so no two share argtypes."""
    import ctypes
    O, I, S = ctypes.py_object, ctypes.c_int, ctypes.c_ssize_t
    sig = {"PyNumber_Index": (O, [O]), "_PyNumber_Index": (O, [O]), "PyNumber_Long": (O, [O]),
           "PyNumber_Float": (O, [O]), "PyNumber_ToBase": (O, [O, I]),
           "PyNumber_Power": (O, [O, O, O]), "PyNumber_Check": (I, [O]),
           "PyIndex_Check": (I, [O]), "PySequence_Check": (I, [O]), "PySequence_Size": (S, [O]),
           "PySequence_Concat": (O, [O, O]), "PySequence_InPlaceConcat": (O, [O, O]),
           "PySequence_Repeat": (O, [O, S]), "PySequence_InPlaceRepeat": (O, [O, S]),
           "PyObject_IsSubclass": (I, [O, O]), "PyObject_IsInstance": (I, [O, O]),
           "PyObject_Format": (O, [O, O]), "PyObject_LengthHint": (S, [O, S]),
           "PyObject_SetItem": (I, [O, O, O]), "PyObject_DelItem": (I, [O, O]),
           "PyIter_Check": (I, [O]), "PyAIter_Check": (I, [O]), "PyObject_GetAIter": (O, [O]),
           "PyIter_NextItem": (I, [O, ctypes.POINTER(ctypes.c_void_p)])}
    C = ctypes.c_char_p
    PP = ctypes.POINTER(ctypes.c_void_p)
    sig.update({"PyObject_Type": (O, [O]), "PyMapping_Check": (I, [O]),
                "PyMapping_GetOptionalItem": (I, [O, O, PP]),
                "PyMapping_GetItemString": (O, [O, C]),
                "PyMapping_GetOptionalItemString": (I, [O, C, PP]),
                "PyMapping_SetItemString": (I, [O, C, O]), "PyObject_DelItemString": (I, [O, C]),
                "PyMapping_HasKeyWithError": (I, [O, O]),
                "PyMapping_HasKeyStringWithError": (I, [O, C]), "PyMapping_HasKey": (I, [O, O]),
                "PyMapping_HasKeyString": (I, [O, C]), "PyMapping_Keys": (O, [O]),
                "PyMapping_Values": (O, [O]), "PyMapping_Items": (O, [O]),
                "PySequence_List": (O, [O]), "PySequence_Fast": (O, [O, C]),
                "PyIter_Send": (I, [O, O, PP]), "PyObject_CheckBuffer": (I, [O]),
                "PyObject_CheckReadBuffer": (I, [O]),
                "PyObject_AsReadBuffer": (I, [O, PP, ctypes.POINTER(S)])})
    env = {}
    for n, (res, args) in sig.items():
        f = getattr(ctypes.PyDLL(None), n)
        f.restype, f.argtypes = res, args
        env[n] = f
    # An exception from __release_buffer__ is reported as unraisable and dropped; the model drops
    # it the same way, and the report on stderr is not part of the trace.
    sys.unraisablehook = lambda u: None
    # The scenario helpers of the harness (Lean: `harnessExcFunctions`).
    env["_bytes"] = lambda *a: bytes(a)
    env["_bytearray"] = lambda *a: bytearray(a)
    env["_memoryview"] = memoryview
    env["_complex"] = lambda c: c()
    raw_next = env["PyIter_NextItem"]

    def next_item(it):
        p = ctypes.c_void_p()
        r = raw_next(it, ctypes.byref(p))
        # The item is a new reference; leaking it keeps the cast below valid.
        return (r, ctypes.cast(p, ctypes.py_object).value if r == 1 else None)
    env["PyIter_NextItem"] = next_item

    def nul(x):
        """`...` is a NULL object (an empty `py_object`)."""
        return ctypes.py_object() if x is Ellipsis else x

    def out_call(f):
        """`(rc, *result)` of a function with a `PyObject **` out-parameter; the item is a new
        reference, leaked so the cast stays valid."""
        def g(*a):
            p = ctypes.c_void_p()
            rc = f(*[nul(x) for x in a], ctypes.byref(p))
            return (rc, ctypes.cast(p, ctypes.py_object).value if p.value else None)
        return g

    def unraisable(f):
        """Log what `PyErr_FormatUnraisable` hands to `sys.unraisablehook` into the scenario's
        trace, as the model does."""
        def g(*a):
            log = sys._getframe(1).f_globals["_log"]
            old = sys.unraisablehook
            sys.unraisablehook = lambda u: log(
                f"unraisable {type(u.exc_value).__name__}: {u.err_msg}")
            try:
                return f(*[nul(x) for x in a])
            finally:
                sys.unraisablehook = old
        return g

    def plain(f):
        return lambda *a: f(*[nul(x) for x in a])

    for n in ["PyMapping_GetOptionalItem", "PyMapping_GetOptionalItemString", "PyIter_Send"]:
        env[n] = out_call(env[n])
    for n in ["PyMapping_HasKey", "PyMapping_HasKeyString"]:
        env[n] = unraisable(env[n])
    for n in ["PyObject_Type", "PyMapping_Check", "PyObject_DelItemString", "PyMapping_Keys",
              "PyMapping_Values", "PyMapping_Items", "PySequence_List"]:
        env[n] = plain(env[n])
    for n in ["PyObject_CheckBuffer", "PyObject_CheckReadBuffer"]:
        env[n] = plain(env[n])
    read_buf = env["PyObject_AsReadBuffer"]

    def as_read_buffer(o, outs):
        """`(0, buffer_len)`; `outs` False passes NULL for both out-pointers."""
        p, n = ctypes.c_void_p(), S(-1)
        rc = read_buf(nul(o), ctypes.byref(p) if outs else None,
                      ctypes.byref(n) if outs else None)
        return (rc, n.value)
    env["PyObject_AsReadBuffer"] = as_read_buffer
    fast = env["PySequence_Fast"]
    env["PySequence_Fast"] = lambda o, m: fast(nul(o), m.encode())
    return env


def gen_buffer(rng):
    """A _testbuffer.ndarray view: shape, strides (multiples of the item size, possibly
    negative or zero), offset chosen so the view fits, with or without suboffsets, or a
    re-export without strides."""
    fmt, itemsize = rng.choice([("B", 1), ("i", 4), ("d", 8)])
    ndim = rng.choice([0, 1, 1, 2, 2, 2, 3, 3])
    shape = [rng.choice([0, 1, 1, 2, 3, 4]) for _ in range(ndim)]
    kind = rng.random()
    if kind < 0.3 and ndim > 0:
        # Contiguous strides in C or Fortran order, then perhaps one perturbed.
        order = rng.choice("CF")
        dims = range(ndim - 1, -1, -1) if order == "C" else range(ndim)
        strides = [0] * ndim
        sd = itemsize
        for i in dims:
            strides[i] = sd
            sd *= shape[i]
        if rng.random() < 0.5:
            i = rng.randrange(ndim)
            strides[i] = rng.choice([0, itemsize, -strides[i], strides[i] * 2, 2 * itemsize])
    else:
        strides = [rng.choice([-3, -2, -1, 0, 1, 2, 3, 4, 6, 12]) * itemsize for _ in range(ndim)]
    lo = sum((s - 1) * st for s, st in zip(shape, strides) if st < 0 and s > 0)
    hi = sum((s - 1) * st for s, st in zip(shape, strides) if st > 0 and s > 0)
    offset = -lo
    nitems = max(1, (hi - lo) // itemsize + 1)
    pil = ndim > 0 and rng.random() < 0.15
    noStrides = ndim > 0 and not pil and rng.random() < 0.2
    case = {"mod": "typeobj", "fn": "buffer_contig", "fmt": fmt, "itemsize": itemsize,
            "ndim": ndim, "shape": shape, "strides": strides, "offset": offset,
            "nitems": nitems, "pil": pil, "nostrides": noStrides,
            "order": rng.choice("CFA")}
    return case


def run_buffer(case):
    import _testbuffer as tb
    flags = tb.ND_WRITABLE | (tb.ND_PIL if case["pil"] else 0)
    kw = {}
    if case["ndim"] > 0:
        kw = {"shape": case["shape"], "strides": case["strides"], "offset": case["offset"]}
    else:
        kw = {"shape": []}
    try:
        nd = tb.ndarray([0] * case["nitems"], format=case["fmt"], flags=flags, **kw)
        if case["nostrides"]:
            nd = tb.ndarray(nd, getbuf=tb.PyBUF_ND)
    except (ValueError, TypeError, BufferError) as e:
        return {"skip": str(e)}
    # The Py_buffer of the view, as PyBuffer_IsContiguous reads it.
    case["len"] = nd.nbytes
    case["suboffsets"] = bool(nd.suboffsets)
    case["strides"] = None if case["nostrides"] or case["ndim"] == 0 else list(nd.strides)
    case["shape"] = list(nd.shape)
    return {"ok": tb.is_contiguous(nd, case["order"])}


# ---------------------------------------------------------------------------------------------
# The Py_buffer C API and the sequence slice functions (TypeObj/AbstractBufC.lean), called through
# ctypes: PyBuffer_FillInfo, PyObject_GetBuffer, PyObject_AsWriteBuffer, PyBuffer_Release and the
# _PyBuffer_ReleaseInInterpreter pair, PyBuffer_GetPointer, PyBuffer_FromContiguous,
# PyBuffer_SizeFromFormat, PySequence_GetSlice/SetSlice/DelSlice. Every result is
# {"ok": {...}} with the exception as "err": [class, message], so logs and export counts are
# compared on failure too.

BUFC_FNS = ["bufc_fill", "bufc_get", "bufc_write", "bufc_release", "bufc_ptr", "bufc_fromc",
            "bufc_size", "bufc_slice"]
_BC = {}

FLAGS = [0, 1, 4, 8, 0x18, 0x1c, 0x1d, 0x38, 0x58, 0x98, 0x118, 0x11d, 0x11c, 0x100, 0x200,
         0x101, 0x300, 0x110, 0x10, 0x2, 0x5, 0x9, -1, -2, -256, 2**31 - 1, -2**31, 0x10100,
         0x1ff]
NAMES = ["C", "Klass", "é" * 49 + "x", "é" * 50, "é" * 51, "a" * 99 + "é", "a" * 100,
         "a" * 101, "€" * 34, "😀" * 26, "a" * 199 + "é", "b" * 200 + "c", "é" * 100 + "z"]
EXCS = ["ValueError", "TypeError", "IndexError", "RuntimeError"]


def bufc_api():
    """ctypes bindings, each from its own PyDLL handle so no two share argtypes."""
    if _BC:
        return _BC
    import ctypes as C

    class Py_buffer(C.Structure):
        _fields_ = [("buf", C.c_void_p), ("obj", C.c_void_p), ("len", C.c_ssize_t),
                    ("itemsize", C.c_ssize_t), ("readonly", C.c_int), ("ndim", C.c_int),
                    ("format", C.c_void_p), ("shape", C.c_void_p), ("strides", C.c_void_p),
                    ("suboffsets", C.c_void_p), ("internal", C.c_void_p)]
    V, O, S, I = C.c_void_p, C.py_object, C.c_ssize_t, C.c_int
    sig = {"PyBuffer_FillInfo": (I, [V, O, V, S, I, I]), "PyObject_GetBuffer": (I, [O, V, I]),
           "PyObject_AsWriteBuffer": (I, [O, V, V]), "PyBuffer_Release": (None, [V]),
           "_PyBuffer_ReleaseInInterpreter": (I, [V, V]),
           "_PyBuffer_ReleaseInInterpreterAndRawFree": (I, [V, V]),
           "PyInterpreterState_Get": (V, []), "PyMem_RawMalloc": (V, [C.c_size_t]),
           "PyBuffer_GetPointer": (V, [V, V]), "PyBuffer_FromContiguous": (I, [V, V, S, C.c_char]),
           "PyBuffer_SizeFromFormat": (S, [C.c_char_p]),
           "PySequence_GetSlice": (O, [O, S, S]), "PySequence_SetSlice": (I, [O, S, S, O]),
           "PySequence_DelSlice": (I, [O, S, S]), "PyByteArray_AsString": (V, [O]),
           "PyBytes_AsString": (V, [O])}
    for n, (res, args) in sig.items():
        fn = getattr(C.PyDLL(None), n)
        fn.restype, fn.argtypes = res, args
        _BC[n] = fn
    _BC["C"], _BC["Py_buffer"] = C, Py_buffer
    return _BC


def err_of(e):
    return [type(e).__name__, str(e)]


def gen_bufobj(r, write=False):
    k = r.choice(["bytes", "bytes", "bytearray", "bytearray", "str", "int", "none", "cls",
                  "raise", "raise"] + (["null"] if write else []))
    o = {"kind": k}
    if k in ("bytes", "bytearray"):
        o["data"] = [r.randrange(256) for _ in range(r.choice([0, 1, 3, 8]))]
    if k in ("cls", "raise"):
        o["name"] = r.choice(NAMES)
    if k == "raise":
        o["exc"] = r.choice(EXCS)
    return o


def make_bufobj(o, log):
    k = o["kind"]
    if k == "bytes":
        return bytes(o["data"])
    if k == "bytearray":
        return bytearray(o["data"])
    if k == "str":
        return "ab"
    if k == "int":
        return 7
    if k == "none":
        return None
    if k == "cls":
        return type(o["name"], (), {})()
    if k == "raise":
        exc = getattr(__builtins__, o["exc"]) if not isinstance(__builtins__, dict) \
            else __builtins__[o["exc"]]

        def __buffer__(self, flags):
            log.append(f"buffer {flags}")
            raise exc("boom")
        return type(o["name"], (), {"__buffer__": __buffer__})()
    raise ValueError(k)


def view_json(v, obj, data):
    """A Py_buffer as the model renders it: pointers at its own fields by name."""
    C = _BC["C"]
    base = C.addressof(v)

    def ptr(p):
        if not p:
            return None
        return {base + 16: "len", base + 24: "itemsize"}.get(p, "other")
    return {"buf": "data" if data is not None and v.buf == data else (v.buf or 0),
            "obj": None if not v.obj else ("self" if v.obj == id(obj) else "other"),
            "len": v.len, "itemsize": v.itemsize, "readonly": v.readonly, "ndim": v.ndim,
            "format": list(C.string_at(v.format)) if v.format else None,
            "shape": ptr(v.shape), "strides": ptr(v.strides), "suboffsets": ptr(v.suboffsets),
            "internal": None if not v.internal else "other"}


def garbage_view():
    v = _BC["Py_buffer"]()
    v.buf, v.len, v.itemsize, v.readonly, v.ndim = 0x5151, 77, 77, 77, 77
    v.format = v.shape = v.strides = v.suboffsets = v.internal = 0x5353
    return v


def gen_bufc_fill(r):
    return {"view_null": r.random() < 0.1, "obj": r.choice(["x", "x", "null"]),
            "buf": r.choice([0, 1, 4096, 2**63 + 5, 2**64 - 1]),
            "len": r.choice([0, 1, 5, -1, 2**63 - 1, -2**63]),
            "ro": r.choice([0, 1, 1, 2, -1, 2**31 - 1, -2**31]),
            "flags": r.choice(FLAGS) if r.random() < 0.9 else r.randrange(-2**31, 2**31)}


def run_bufc_fill(c):
    A = _BC
    C = A["C"]
    obj = object()
    v = garbage_view()
    try:
        A["PyBuffer_FillInfo"](None if c["view_null"] else C.byref(v),
                               obj if c["obj"] == "x" else C.py_object(), c["buf"], c["len"],
                               c["ro"], c["flags"])
    except Exception as e:
        return {"err": err_of(e), "view": None}
    out = view_json(v, obj, None)
    if v.obj:
        C.pythonapi.Py_IncRef(C.py_object(obj))  # the view's reference, kept alive
    return {"err": None, "view": out}


def exports_of(o):
    C = _BC["C"]
    return C.c_ssize_t.from_address(id(o) + 48).value if isinstance(o, bytearray) else None


def data_of(o):
    if isinstance(o, bytes):
        return _BC["PyBytes_AsString"](o)
    if isinstance(o, bytearray):
        return _BC["PyByteArray_AsString"](o)
    return None


def gen_bufc_get(r):
    return {"obj": gen_bufobj(r), "flags": r.choice(FLAGS)}


def run_bufc_get(c):
    A = _BC
    C = A["C"]
    log = []
    o = make_bufobj(c["obj"], log)
    v = garbage_view()
    try:
        A["PyObject_GetBuffer"](o, C.byref(v), c["flags"])
    except Exception as e:
        return {"err": err_of(e), "view": None, "exports": exports_of(o), "log": log}
    out = {"err": None, "view": view_json(v, o, data_of(o)), "exports": exports_of(o),
           "log": log}
    A["PyBuffer_Release"](C.byref(v))
    return out


def gen_bufc_write(r):
    return {"obj": gen_bufobj(r, write=True), "outs": r.random() < 0.85}


def run_bufc_write(c):
    A = _BC
    C = A["C"]
    log = []
    o = None if c["obj"]["kind"] == "null" else make_bufobj(c["obj"], log)
    p, n = C.c_void_p(), C.c_ssize_t(-9)
    try:
        A["PyObject_AsWriteBuffer"](C.py_object() if c["obj"]["kind"] == "null" else o,
                                    C.byref(p) if c["outs"] else None,
                                    C.byref(n) if c["outs"] else None)
    except Exception as e:
        return {"err": err_of(e), "res": None, "exports": exports_of(o), "log": log}
    d = data_of(o)
    return {"err": None, "res": ["data" if p.value == d else p.value, n.value],
            "exports": exports_of(o), "log": log}


def gen_bufc_release(r):
    setup = r.choice(["ba", "ba", "bytes", "rlog", "rraise", "plain", "null"])
    via = r.choice(["direct", "direct", "interp", "interp_free"])
    flags = r.choice([0, 0x1d, 0x11d, 8, 1])
    if setup == "bytes":
        flags &= ~1  # bytes refuses PyBUF_WRITABLE (a bufc_get case)
    # The setup must succeed: no PyBUF_WRITABLE request on a read-only FillInfo.
    ro = 0 if flags & 1 else r.choice([0, 1])
    return {"setup": setup, "via": via, "times": 1 if via == "interp_free" else r.choice([1, 2]),
            "flags": flags, "len": r.choice([0, 1, 5]), "ro": ro}


def run_bufc_release(c):
    A = _BC
    C = A["C"]
    log = []

    class R:
        def __release_buffer__(self, mv):
            log.append(f"rel {len(mv)}")

    class R2:
        def __release_buffer__(self, mv):
            log.append("rel2")
            raise IndexError("x")
    arena = C.create_string_buffer(8)
    if c["via"] == "interp_free":
        mem = A["PyMem_RawMalloc"](C.sizeof(A["Py_buffer"]))
        v = A["Py_buffer"].from_address(mem)
        pv = mem
    else:
        v = A["Py_buffer"]()
        pv = C.addressof(v)
    o = None
    flags = c["flags"]
    s = c["setup"]
    if s in ("ba", "bytes"):
        o = bytearray(b"abc") if s == "ba" else b"abc"
        A["PyObject_GetBuffer"](o, pv, flags)
    else:
        o = {"rlog": R, "rraise": R2, "plain": object, "null": None}[s]
        o = o() if o else None
        A["PyBuffer_FillInfo"](pv, o if o is not None else C.py_object(),
                               C.addressof(arena), c["len"], c["ro"], flags)
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: log.append(
        f"unraisable {type(u.exc_value).__name__}: {u.err_msg}")
    steps = []
    try:
        for _ in range(c["times"]):
            rc = None
            if c["via"] == "direct":
                A["PyBuffer_Release"](pv)
            elif c["via"] == "interp":
                rc = A["_PyBuffer_ReleaseInInterpreter"](A["PyInterpreterState_Get"](), pv)
            else:
                rc = A["_PyBuffer_ReleaseInInterpreterAndRawFree"](
                    A["PyInterpreterState_Get"](), pv)
            # After RawFree the view is freed memory: nothing of it is read.
            objf = None if c["via"] == "interp_free" else (
                None if not v.obj else ("self" if v.obj == id(o) else "other"))
            steps.append({"rc": rc, "obj": objf, "exports": exports_of(o), "log": list(log)})
    finally:
        sys.unraisablehook = old
    return {"steps": steps}


def gen_bufc_ptr(r):
    """A PIL-style view in a 512-byte arena: per dimension a stride and an index, and, with
    suboffsets, a pointer cell (written at the address the walk reaches) when the suboffset is
    not negative. Offsets are from the arena's start."""
    while True:
        ndim = r.choice([0, 1, 1, 2, 2, 3, 4])
        p = r.randrange(64, 448)
        start = p
        strides, idx, subs, cells = [], [], [], {}
        use_subs = r.random() < 0.6
        ok = True
        for _ in range(ndim):
            s = r.choice([-16, -8, -3, -1, 0, 1, 2, 4, 8, 24])
            i = r.choice([0, 0, 1, 2, 3])
            strides.append(s)
            idx.append(i)
            p += s * i
            if use_subs:
                so = r.choice([-1, -1, -5, 0, 0, 1, 3, 8])
                subs.append(so)
                if so >= 0:
                    if not (0 <= p <= 504) or any(abs(p - q) < 8 for q in cells):
                        ok = False
                        break
                    t = r.randrange(32, 480)
                    cells[p] = t
                    p = t + so
        if ok:
            return {"ndim": ndim, "buf": start, "strides": strides, "indices": idx,
                    "subs": subs if use_subs else None, "cells": sorted(cells.items())}


def run_bufc_ptr(c):
    A = _BC
    C = A["C"]
    arena = (C.c_char * 512)()
    base = C.addressof(arena)
    for off, t in c["cells"]:
        C.c_void_p.from_address(base + off).value = base + t
    n = max(1, c["ndim"])
    st = (C.c_ssize_t * n)(*c["strides"])
    ix = (C.c_ssize_t * n)(*c["indices"])
    v = A["Py_buffer"]()
    v.buf, v.ndim, v.strides = base + c["buf"], c["ndim"], C.addressof(st)
    if c["subs"] is not None:
        so = (C.c_ssize_t * n)(*c["subs"])
        v.suboffsets = C.addressof(so)
    return {"off": A["PyBuffer_GetPointer"](C.byref(v), C.addressof(ix)) - base}


ARENA = 256


def sim_fromc(c):
    """Whether every element copy of PyBuffer_FromContiguous lands inside the arena (a filter
    for the generator; the expected result comes from CPython)."""
    shape, strides, isz = c["shape"], c["strides"], c["itemsize"]
    ln = min(c["len"], c["vlen"])
    if c["subs"] is not None:
        return False
    elems = ln // isz
    nd = len(shape)
    idx = [0] * nd
    dims = range(nd) if c["order"] == "F" else range(nd - 1, -1, -1)
    for _ in range(elems):
        p = c["buf"] + sum(s * i for s, i in zip(strides, idx))
        if not (0 <= p and p + isz <= ARENA):
            return False
        for k in dims:
            if idx[k] < shape[k] - 1:
                idx[k] += 1
                break
            idx[k] = 0
    return True


def gen_fromc_pil(r):
    """A view with suboffsets (never contiguous, so always the element loop): pointer cells are
    placed where the walk dereferences, pointing anywhere in the arena; no element copy may touch
    a cell (overwriting one would make CPython write through a garbage pointer)."""
    while True:
        isz = r.choice([1, 2, 4])
        nd = r.choice([1, 2, 2, 3])
        shape = [r.choice([1, 2, 3]) for _ in range(nd)]
        strides = [r.choice([8, 16, -8, isz, 2 * isz, -isz]) for _ in range(nd)]
        subs = [r.choice([-1, -1, 0, 0, 3, 8]) for _ in range(nd)]
        n = 1
        for d in shape:
            n *= d
        vlen = n * isz
        ln = r.choice([vlen, vlen, vlen + 5, max(0, vlen - 1), 0])
        order = r.choice("CFAX")
        buf = r.randrange(16, ARENA - 16)
        cells, ranges, ok = {}, [], True
        idx = [0] * nd
        dims = range(nd) if order == "F" else range(nd - 1, -1, -1)
        for _ in range(min(ln, vlen) // isz):
            p = buf
            for k in range(nd):
                p += strides[k] * idx[k]
                if subs[k] >= 0:
                    if p not in cells:
                        if not (0 <= p <= ARENA - 8) or any(abs(p - q) < 8 for q in cells):
                            ok = False
                            break
                        cells[p] = r.randrange(0, ARENA - 16)
                    p = cells[p] + subs[k]
            if not ok:
                break
            ranges.append((p, p + isz))
            for k in dims:
                if idx[k] < shape[k] - 1:
                    idx[k] += 1
                    break
                idx[k] = 0
        if not ok or any(a < 0 or b > ARENA or any(a < q + 8 and q < b for q in cells)
                         for a, b in ranges):
            continue
        init = [r.randrange(256) for _ in range(ARENA)]
        for q, t in cells.items():
            init[q:q + 8] = list(t.to_bytes(8, "little"))
        return {"itemsize": isz, "shape": shape, "strides": strides, "vlen": vlen, "buf": buf,
                "subs": subs, "len": ln, "order": order, "init": init,
                "cells": sorted(cells.items()), "src": [r.randrange(256) for _ in range(max(ln, 1))]}


def gen_bufc_fromc(r):
    if r.random() < 0.3:
        return gen_fromc_pil(r)
    while True:
        isz = r.choice([1, 1, 2, 4, 8])
        nd = r.choice([0, 1, 1, 2, 2, 3])
        shape = [r.choice([0, 1, 2, 3, 4]) for _ in range(nd)]
        if r.random() < 0.4 and nd > 0:
            o = r.choice("CF")
            strides = [0] * nd
            sd = isz
            for i in (range(nd - 1, -1, -1) if o == "C" else range(nd)):
                strides[i] = sd
                sd *= shape[i]
        else:
            strides = [r.choice([-3, -2, -1, 1, 2, 3]) * isz for _ in range(nd)]
        n = 1
        for d in shape:
            n *= d
        vlen = n * isz
        # No strides (a C-contiguous view) only where CPython takes the memcpy path: the element
        # loop would read strides[i] through NULL.
        nostrides = r.random() < 0.15
        order = r.choice("CA") if nostrides else r.choice("CFAX")
        c = {"itemsize": isz, "shape": shape, "strides": None if nostrides else strides,
             "vlen": vlen, "buf": r.randrange(0, ARENA // 2), "subs": None,
             "len": r.choice([vlen, vlen, vlen + 3, max(0, vlen - 1), max(0, vlen - isz), 0,
                              vlen + 100]),
             "order": order}
        # Either path must stay inside the arena: the memcpy of min(len, view.len) bytes from
        # buf, and every element copy of the loop.
        if c["buf"] + min(c["len"], vlen) > ARENA:
            continue
        if not nostrides and not sim_fromc(dict(c, strides=strides)):
            continue
        c["init"] = [r.randrange(256) for _ in range(ARENA)]
        c["src"] = [r.randrange(256) for _ in range(max(c["len"], 1))]
        c["cells"] = []
        return c


def run_bufc_fromc(c):
    A = _BC
    C = A["C"]
    arena = (C.c_char * ARENA)(*[bytes([b]) for b in c["init"]])
    base = C.addressof(arena)
    # A pointer cell holds base + target in CPython and the target in the model's memory.
    for q, t in c["cells"]:
        C.c_void_p.from_address(base + q).value = base + t
    nd = len(c["shape"])
    n = max(1, nd)
    sh = (C.c_ssize_t * n)(*c["shape"])
    v = A["Py_buffer"]()
    v.buf, v.len, v.itemsize, v.ndim, v.shape = base + c["buf"], c["vlen"], c["itemsize"], nd, \
        C.addressof(sh)
    if c["strides"] is not None:
        st = (C.c_ssize_t * n)(*c["strides"])
        v.strides = C.addressof(st)
    if c["subs"] is not None:
        so = (C.c_ssize_t * n)(*c["subs"])
        v.suboffsets = C.addressof(so)
    sb = bytes(c["src"])
    try:
        A["PyBuffer_FromContiguous"](C.byref(v), sb, c["len"], c["order"].encode())
    except Exception as e:
        return {"err": err_of(e), "arena": None}
    out = list(bytes(arena))
    for q, t in c["cells"]:
        if bytes(out[q:q + 8]) == (base + t).to_bytes(8, "little"):
            out[q:q + 8] = list(t.to_bytes(8, "little"))
    return {"err": None, "arena": out}


SIZE_FMTS = [b"i", b"3d", b"<hh", b"@P", b"!q", b"", b"0s", b"xxx", b"2147483647s",
             b"999999999999999999999s", b"z", b"3", b"i i", b"\xff", b"\xc3\xa9", b"\xe2\x82",
             b"i\x80", b"e", b"n", b"?", b"5p", b"=l", b"i\x00d", b"\xed\xa0\x80", b"\xf0\x9f\x98",
             b"ii!", b"P3", b">Q2H"]


def gen_bufc_size(r):
    imp = r.choice(["real", "real", "real", "none", "noattr", "custom", "custom"])
    c = {"imp": imp}
    if r.random() < 0.8:
        c["fmt"] = list(r.choice(SIZE_FMTS))
    else:
        c["fmt"] = [r.choice(b"0123456789xcbB?hHiIlLqQnNefdspP@=<>! \xc3\x80")
                    for _ in range(r.randrange(5))]
    if imp == "custom":
        k = r.choice(["ret", "ret", "float", "len", "ord0", "raise"])
        c["cust"] = {"kind": k}
        if k == "ret":
            c["cust"]["v"] = r.choice([0, 7, -1, -5, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 10**30])
        if k == "raise":
            c["cust"]["exc"] = r.choice(EXCS)
    return c


def run_bufc_size(c):
    import struct as _st
    A = _BC
    saved_mod = sys.modules["struct"]
    saved_cs = _st.calcsize
    try:
        if c["imp"] == "none":
            sys.modules["struct"] = None
        elif c["imp"] == "noattr":
            del _st.calcsize
        elif c["imp"] == "custom":
            k = c["cust"]
            if k["kind"] == "ret":
                _st.calcsize = lambda s: k["v"]
            elif k["kind"] == "float":
                _st.calcsize = lambda s: 1.5
            elif k["kind"] == "len":
                _st.calcsize = lambda s: len(s)
            elif k["kind"] == "ord0":
                _st.calcsize = lambda s: ord(s[0]) if s else -7
            else:
                exc = getattr(__import__("builtins"), k["exc"])

                def boom(s):
                    raise exc("boom")
                _st.calcsize = boom
        try:
            return {"err": None, "res": A["PyBuffer_SizeFromFormat"](bytes(c["fmt"]))}
        except Exception as e:
            return {"err": err_of(e), "res": None}
    finally:
        sys.modules["struct"] = saved_mod
        _st.calcsize = saved_cs


SLICE_IDX = [0, 1, 2, -1, -3, 5, 2**63 - 1, -2**63, 2**62, -100]


def gen_act(r):
    if r.random() < 0.15:
        return None
    if r.random() < 0.3:
        return {"raise": r.choice(EXCS)}
    return {"ret": r.choice([0, 7, "r", None])}


def gen_bufc_slice(r):
    op = r.choice(["get", "set", "del"])
    k = r.choice(["cls", "cls", "cls", "cls", "int", "none", "tuple", "str", "null"])
    o = {"kind": k}
    if k == "cls":
        o["name"] = r.choice(NAMES)
        for m in ("get", "set", "del"):
            o[m] = gen_act(r)
    if k in ("tuple", "str") and op == "get":
        o = {"kind": "int"}
    return {"op": op, "obj": o, "i1": r.choice(SLICE_IDX), "i2": r.choice(SLICE_IDX),
            "val": r.choice([None, 3, "v"]) if op == "set" else None,
            "valnull": op == "set" and r.random() < 0.2}


def run_bufc_slice(c):
    A = _BC
    C = A["C"]
    log = []
    o = c["obj"]
    k = o["kind"]
    builtins = __import__("builtins")

    def act(m, a):
        def run(*args):
            key = args[1]
            extra = f" {args[2]!r}" if m == "set" else ""
            log.append(f"{m} {key.start} {key.stop} {key.step}{extra}")
            if "raise" in a:
                raise getattr(builtins, a["raise"])("boom")
            return a["ret"]
        return run
    if k == "cls":
        ns = {}
        for m, dn in (("get", "__getitem__"), ("set", "__setitem__"), ("del", "__delitem__")):
            if o[m] is not None:
                ns[dn] = act(m, o[m])
        s = type(o["name"], (), ns)()
    else:
        s = {"int": 7, "none": None, "tuple": (1,), "str": "ab", "null": C.py_object()}[k]
    try:
        if c["op"] == "get":
            res = repr(A["PySequence_GetSlice"](s, c["i1"], c["i2"]))
        elif c["op"] == "set":
            res = A["PySequence_SetSlice"](s, c["i1"], c["i2"],
                                           C.py_object() if c["valnull"] else c["val"])
        else:
            res = A["PySequence_DelSlice"](s, c["i1"], c["i2"])
    except Exception as e:
        return {"err": err_of(e), "res": None, "log": log}
    return {"err": None, "res": res, "log": log}


def gen_bufc(rng):
    fn = rng.choice(BUFC_FNS)
    c = globals()["gen_" + fn](rng)
    c["mod"], c["fn"] = "typeobj", fn
    return c


def run_bufc(case):
    bufc_api()
    return {"ok": globals()["run_" + case["fn"]](case)}


def gen_case(rng):
    only = os.environ.get("ABSTRACT_FAM")  # restrict to one family while debugging
    if only:
        if only == "bufc":
            return gen_bufc(rng)
        if only == "buffer":
            while True:
                c = gen_buffer(rng)
                py = run_buffer(c)
                if "skip" not in py:
                    c["expected"] = py
                    return c
        g = G(rng)
        globals()[only](g)
        case = {"mod": "typeobj", "fn": "scenario", "codes": g.codes, "main": g.main}
        if only in WARN_FAMS and rng.random() < 0.4:
            case["warn"] = "error"
        return case
    if rng.random() < 0.15:
        return gen_bufc(rng)
    if rng.random() < 0.25:
        while True:
            c = gen_buffer(rng)
            py = run_buffer(c)
            if "skip" not in py:
                c["expected"] = py
                return c
    g = G(rng)
    fam = rng.choice(FAMS)
    fam(g)
    case = {"mod": "typeobj", "fn": "scenario", "codes": g.codes, "main": g.main}
    if fam.__name__ in WARN_FAMS and rng.random() < 0.4:
        case["warn"] = "error"
    return case


def run_python(case):
    global _O
    if case["fn"] == "buffer_contig":
        return case["expected"]
    if case["fn"] in BUFC_FNS:
        return run_bufc(case)
    if _O is None:
        _O = capi_env()
    return td.run_python(case, _O)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=2000)
