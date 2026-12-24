"""Differential test of the bytecode machine against the running CPython.

Each case is a random small program. Python compiles it, the code objects are
dumped, and the Lean machine runs the bytecode from a fresh heap; real CPython
runs the same code object. They must agree on everything `print` wrote and on
the uncaught exception (class and message). `quicken` cases run the same program
twice in the model, the second time on a program rewritten to specialized forms
from a profile of the first run, so the specialized step rules and their deopts
are exercised too. `names` cases (`p_names`) run a setup module, then
`exec(inner, NS_G, NS_L)` with namespaces the setup built (a locals mapping class that
prints, raises or mutates, a dict subclass as globals, a builtins mapping class), then
a module that prints the namespaces.

Whatever the model cannot run yet is not silently steered around: the generator
draws the case, `exclude` counts it under a name, and the run prints the counts. Each
name but `syntax-error` is a `.open` entry (`bytecode-gap-*`) in `lean/PyLean/Bytecode.lean`:

  str-percent-conversion    a `%` conversion in a str or bytes template
  float-pow-complex         `float ** float` with a complex result: no complex value
  huge-int-pow              int ** int with |base| > 1, exponent > 1000 (time, memory)
  huge-shift                nonzero int << 2**20 or more (memory)
  huge-seq-repeat           sequence * count > 1000 (memory, MemoryError paths)
  is-on-immediates          `is` on ints, floats, strs: CPython's identity of equal
                            immutable values depends on caching the model does not have
  set-iteration-order       printing a set: order depends on the table layout
  refcount-finalizer-order  when a finalizer prints depends on reference counts
  syntax-error              the generated source does not compile

Allocator choice, not an exclusion: `compare_generic`'s re-check `dk == mp->ma_keys` compares the
address of the keys object, and after an `__eq__` that frees the table (`d.clear()`, a resize) and
makes a new one, the allocator may give the new table the old address (the model's `Rt.keysReuse`
oracle). For the dict families (`ALT_FAMILIES`) the model also runs each program with the oracle
true, and when that run ends normally with another outcome it is reported as `alt`; CPython's
result must equal one of the two.
"""

import atexit
import collections
import contextlib
import dis
import gc
import io
import os
import random
import struct
import sys
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import common
from common import main

sys.unraisablehook = lambda u: None

EXCLUDED = collections.Counter()


def exclude(name):
    EXCLUDED[name] += 1


ALT_FAMILIES = ("p_dictprobe", "p_dictset")
ALT_USED = collections.Counter()
_agree = common.agree


def agree_alt(py, lean):
    """`common.agree`, or agreement with the model's run under the other allocator choice."""
    if "alt" not in lean:
        return _agree(py, lean)
    ALT_USED["alt-offered"] += 1
    if _agree(py, {"ok": lean["ok"]}):
        return True
    if _agree(py, {"ok": lean["alt"]}):
        ALT_USED["matched-alt"] += 1
        return True
    return False


common.agree = agree_alt


INTS = ["0", "1", "-1", "2", "3", "7", "10", "-3", "255", "256", "1000", "2**30-1", "2**30", "-(2**30)",
        "-(2**30)+1", "2**31", "2**62", "2**63-1", "2**63", "-(2**63)", "2**64", "10**20"]
FLOATS = ["0.0", "-0.0", "1.5", "-2.5", "0.1", "3.0", "1e16", "1e22", "1e-5", "1e300", "2.0**53"]
STRS = ["''", "'a'", "'abc'", "'é'", "'a b'", "'x'*3", "'10'", "'\\n'", "\"it's\"", "'%d'", "'%s %s'", "'100%'"]
ATOMS = ["None", "True", "False", "[]", "[1]", "[1, 2, 3]", "()", "(1,)", "(1, 2)", "{}", "{1: 2}", "{'a': 1}",
         "set()", "{1, 2}", "range(3)", "range(0)", "[[1], [2]]", "b'ab'", "b'%d'", "...", "NotImplemented"]
BINOPS = ["+", "-", "*", "/", "//", "%", "**", "&", "|", "^", "<<", ">>"]
CMPOPS = ["==", "!=", "<", "<=", ">", ">=", "is", "is not", "in", "not in"]


def value(r):
    k = r.random()
    if k < 0.4:
        return r.choice(INTS)
    if k < 0.55:
        return r.choice(FLOATS)
    if k < 0.75:
        return r.choice(STRS)
    return r.choice(ATOMS)


def unmodelled_binop(op, a, b):
    """The exclusion name for `a op b`, or None when the model runs it."""
    x, y = eval(a), eval(b)
    is_int = lambda v: isinstance(v, int)
    if op == "%" and ((isinstance(x, str) and "%" in x) or (isinstance(x, bytes) and b"%" in x)):
        return "str-percent-conversion"
    if op == "**":
        if is_int(x) and is_int(y) and abs(x) > 1 and y > 1000:
            return "huge-int-pow"
        if isinstance(x, (int, float)) and isinstance(y, (int, float)):
            try:
                if isinstance(x ** y, complex):
                    return "float-pow-complex"
            except (OverflowError, ZeroDivisionError):
                pass
    if op == "<<" and is_int(x) and x != 0 and is_int(y) and y >= 2**20:
        return "huge-shift"
    if op == "*":
        seqs = (str, bytes, list, tuple)
        if (isinstance(x, seqs) and is_int(y) and y > 1000) or (is_int(x) and isinstance(y, seqs) and x > 1000):
            return "huge-seq-repeat"
    return None


IDENTITY_SAFE = ("None", "True", "False", "[]")


def guarded(body, r=None):
    lines = body.split("\n")
    out = ["try:"] + ["    " + l for l in lines]
    out += ["except Exception as e:", "    print(type(e).__name__, e)"]
    return "\n".join(out)


def p_arith(r):
    out = []
    for _ in range(r.randint(2, 6)):
        a, b = value(r), value(r)
        k = r.random()
        if k < 0.45:
            op = r.choice(BINOPS)
            why = unmodelled_binop(op, a, b)
            if why:
                exclude(why)
                continue
            out.append(guarded(f"x = {a}\ny = {b}\nprint(x {op} y)"))
        elif k < 0.7:
            op = r.choice(CMPOPS)
            if op in ("is", "is not"):
                if a not in IDENTITY_SAFE or b not in IDENTITY_SAFE:
                    exclude("is-on-immediates")
                a, b = r.choice(["None", "True", "[]"]), r.choice(["None", "False", "x"])
                out.append(guarded(f"x = None\ny = {a}\nprint(y {op} {b})"))
            else:
                out.append(guarded(f"x = {a}\ny = {b}\nprint(x {op} y)"))
        elif k < 0.8:
            op = r.choice(["-", "~", "+", "not "])
            out.append(guarded(f"x = {a}\nprint({op}x)"))
        elif k < 0.9:
            op = r.choice(["+=", "-=", "*=", "|=", "&="])
            why = unmodelled_binop(op[:-1], a, b)
            if why:
                exclude(why)
                continue
            out.append(guarded(f"x = {a}\nx {op} {b}\nprint(x)"))
        else:
            fn = r.choice(["bool", "len", "str", "repr", "abs", "int", "list", "tuple", "sorted", "sum", "min", "max",
                           "iter", "hash"])
            if fn == "iter":
                out.append(guarded(f"print(list(iter({a})))"))
            elif fn == "hash":
                out.append(guarded(f"d = {{}}\nd[{a}] = 1\nprint(len(d), {a} in d)"))
            elif fn in ("str", "repr") and ("set" in a or "{1, 2}" in a):
                exclude("set-iteration-order")
                out.append(guarded(f"print(len({a}))"))
            else:
                out.append(guarded(f"print({fn}({a}))"))
    return "\n".join(out)


def p_seq(r):
    out = []
    seqs = ["[1, 2, 3, 4]", "(1, 2, 3)", "'abcd'", "b'xyz'", "range(5)", "range(10, 0, -3)", "[]", "()", "''"]
    idx = ["0", "1", "-1", "2", "3", "10", "-10", "2**31", "2**63", "-(2**63)", "'a'", "None", "1.5", "True"]
    for _ in range(r.randint(2, 5)):
        s = r.choice(seqs)
        k = r.random()
        if k < 0.35:
            out.append(guarded(f"s = {s}\nprint(s[{r.choice(idx)}])"))
        elif k < 0.7:
            a, b, c = [r.choice(["", "0", "1", "-1", "2", "10", "-10", "None"]) for _ in range(3)]
            st = r.choice(["", ":" + c, ":-1", ":2", ":0"])
            out.append(guarded(f"s = {s}\nv = s[{a}:{b}{st}]\nprint(list(v), len(v))"))
        elif k < 0.85:
            out.append(guarded(f"l = list({s})\nl[{r.choice(idx)}] = 9\nprint(l)"))
        else:
            out.append(guarded(f"l = list({s})\ndel l[{r.choice(idx)}]\nprint(l)"))
    d = r.choice(["{}", "{1: 'a'}", "{'x': 1, 'y': 2}", "{1: 1, 1.0: 2, True: 3}"])
    k = r.choice(["1", "'x'", "[]", "{}", "None", "(1, 2)", "1.0", "True", "(1, [])"])
    out.append(guarded(f"d = {d}\nprint(d[{k}])"))
    out.append(guarded(f"d = {d}\nd[{k}] = 5\nprint(d, len(d))"))
    out.append(guarded(f"d = {d}\ndel d[{k}]\nprint(d)"))
    out.append(guarded(f"s = {{1, 2}}\nprint({k} in s, {k} in {d})"))
    out.append(guarded(f"s = set()\ns.add({k})\nprint(sorted(s, key=repr))"))
    return "\n".join(out)


def p_unpack(r):
    out = []
    srcs = ["[1, 2]", "(1, 2)", "[1, 2, 3]", "(1,)", "[]", "'ab'", "'abc'", "{1: 2, 3: 4}", "range(2)", "5", "None",
            "iter([1, 2])", "(i for i in range(2))", "{1: 2, 3: 4, 5: 6}", "It(1)", "It(2)", "It(3)", "It(4)",
            "L([1, 2, 3])", "Q()", "D()", "(1, 2, 3)", "[1, 2, 3, 4]", "{1: 2}", "{}", "'abcd'",
            "V(0)", "V(1)", "V(2)", "V(3)", "V(4)", "V(5)", "V(6)"]
    for _ in range(r.randint(3, 6)):
        s = r.choice(srcs)
        tgt = r.choice(["a, b", "a, *b", "*a, b", "a, b, *c", "a, *b, c", "a,", "[a, b]", "(a, (b, c))", "*a,",
                        "a, b, c", "a, *b, c, d", "a, b, *c, d"])
        out.append(guarded(f"{tgt} = {s}\nprint(a)"))
    # How many times `__next__` ran, the exhausting call included
    out.append("for n in range(4):\n    it = It(n)\n    try:\n        a, b = it\n    except ValueError as e:\n        print(e)\n    print(it.calls)\n"
               "    it = It(n)\n    try:\n        a, *b, c = it\n        print(a, b, c)\n    except ValueError as e:\n        print(e)\n    print(it.calls)\n")
    head = ("class It:\n    def __init__(self, n):\n        self.n, self.calls = n, 0\n    def __iter__(self):\n        return self\n"
            "    def __next__(self):\n        self.calls += 1\n        if self.calls > self.n:\n            raise StopIteration\n        return self.calls\n"
            "class L(list):\n    pass\nclass Q:\n    __iter__ = None\nclass D:\n    def __iter__(self):\n        raise TypeError('x')\n"
            # `PySequence_List(it)` goes through `_PyList_Extend`: `iter(it)` and `__length_hint__`
            # of the iterator run before the drain (`list_extend_iter_lock_held`)
            "class W:\n    def __init__(self, k):\n        self.k, self.n = k, 0\n    def __iter__(self):\n"
            "        if self.k == 1:\n            raise ValueError('w-iter')\n        if self.k == 2:\n            return iter([7, 8, 9])\n        return self\n"
            "    def __next__(self):\n        self.n += 1\n        if self.k == 6 and self.n == 3:\n            raise KeyError('w-next')\n"
            "        if self.n > 3:\n            raise StopIteration\n        return self.n\n"
            "    def __length_hint__(self):\n        if self.k == 3:\n            raise KeyError('w-lh')\n        if self.k == 4:\n            return 'x'\n"
            "        if self.k == 5:\n            return -1\n        if self.k == 0:\n            raise TypeError('w-lh-type')\n        return NotImplemented\n"
            "class V:\n    def __init__(self, k):\n        self.k = k\n    def __iter__(self):\n        return W(self.k)\n")
    return head + "\n".join(out)


def p_loops(r):
    it = r.choice(["[1, 2, 3]", "(4, 5)", "range(4)", "range(5, 0, -2)", "'xyz'", "{1: 2, 3: 4}", "[]", "()",
                   "{'a': 1}.items()", "enumerate([7, 8])", "zip([1, 2], 'ab')", "map(str, [1, 2])",
                   "filter(None, [0, 1, 2])", "reversed([1, 2, 3])", "(i * 2 for i in range(3))", "iter([1])"])
    brk = r.choice(["", "if i == 1:\n        break\n    ", "if i == 1:\n        continue\n    "])
    els = r.choice(["", "else:\n    print('else')\n"])
    n = r.randint(0, 4)
    return (f"t = 0\nfor i in {it}:\n    {brk}print(i)\n{els}"
            f"n = {n}\nwhile n > 0:\n    n -= 1\n    if n == 2:\n        continue\n    t += n\nelse:\n    print('w', t)\n"
            "l = [1, 2, 3]\nfor x in l:\n    if x == 1:\n        l.append(9)\n    print(x)\n"
            "l = [1, 2, 3]\nfor x in l:\n    l.pop()\n    print(x)\n"
            "d = {1: 1}\ntry:\n    for k in d:\n        d[k + 1] = 1\nexcept RuntimeError as e:\n    print(e)\n")


def p_calls(r):
    params = r.choice(["", "a", "a, b", "a, b=2", "a=1, b=2", "*a", "a, *b", "**k", "a, **k", "a, *, b", "a, *, b=1",
                       "a, /", "a, /, b", "a, b=2, *c, d, e=5, **f", "a, /, b=1, *, c=2"])
    calls = ["f()", "f(1)", "f(1, 2)", "f(1, 2, 3)", "f(a=1)", "f(b=1)", "f(1, a=1)", "f(1, b=2)", "f(1, c=3)",
             "f(d=4)", "f(1, d=4)", "f(*[1, 2])", "f(**{'a': 1})", "f(*(1,), **{'b': 2})", "f(1, **{'a': 2})",
             "f(*5)", "f(**5)", "f(**{1: 2})", "f(1, 2, d=1)", "f(a=1, b=2, c=3)", "f(*'ab')"]
    body = r.choice(["return locals()", "return 1", "return sorted(locals().items())"])
    if params == "" and "locals" in body:
        body = "return 1"
    out = [f"def f({params}):\n    {r.choice(['return (1, 2)', 'return None', 'pass'])}"]
    for c in r.sample(calls, min(len(calls), r.randint(3, 8))):
        out.append(guarded(f"print({c})"))
    out.append(guarded("print((lambda x, y=1: x + y)(1), (lambda *a: a)(1, 2))"))
    out.append(guarded(r.choice(["print(len(1, 2))", "print(1())", "print('a'())", "print([].append())",
                                 "print(int('x'))", "print(print.__name__)", "print(str.upper('a'))",
                                 "print(list.append(1, 2))", "print(len.__qualname__)"])))
    return "\n".join(out)


def p_binding(r):
    """`initialize_locals` (`Python/ceval.c:1737-1984`): keyword suggestions
    (`_Py_CalculateSuggestions`), `__defaults__` longer or shorter than the parameters (the
    `Py_ssize_t` `m = co_argcount - defcount` going negative), positional-only names passed by
    keyword, and keyword-only defaults."""
    params = r.choice(["abc", "abc, *, defg=1", "abc, /, defg", "ab, abc, /, *, abcd", "Name, name2=0",
                       "a, b, *, c", "a, b=1, *, c=2", "x, y, z", "xx, /", "alpha, beta, **kw", "a, b, *args"])
    names = [q.split("=")[0].strip(" *") for q in params.split(",") if q.strip() not in ("*", "/")]
    out = [f"def f({params}):\n    return {r.choice(['(' + ', '.join(names) + ',)', '1', 'None'])}"]
    if r.random() < 0.5:
        out.append(f"f.__defaults__ = {r.choice(['(5, 6, 7)', '(9,)', '()', 'None', '(1, 2)', '(1, 2, 3, 4, 5)'])}")
    if r.random() < 0.3:
        out.append(f"f.__kwdefaults__ = {r.choice(['None', '{}', dict(c=3), dict(defg=4), dict(abcd=5)])}")
    elif r.random() < 0.3:
        # a non-str key with a keyword-only name's hash: PyDict_GetItemRef on __kwdefaults__
        # (Python/ceval.c:1951) runs its __eq__
        name = r.choice(["c", "defg", "abcd"])
        eq = r.choice(["True", "False", "1 // 0", "o == 'c'"])
        out.append(f"class K:\n    def __hash__(self):\n        return hash({name!r})\n"
                   f"    def __eq__(self, o):\n        return {eq}")
        out.append(f"f.__kwdefaults__ = {{K(): 7, {name!r}: 8}}" if r.random() < 0.5
                   else "f.__kwdefaults__ = {K(): 7}")
    elif r.random() < 0.3:
        # a one-shot __eq__ that changes __kwdefaults__ during the lookup: the value is read after
        # the comparison, from the dict as it now is (_Py_dict_lookup, Objects/dictobject.c)
        name = r.choice(["c", "defg", "abcd"])
        act = r.choice([f"f.__kwdefaults__[{name!r}] = 55", f"del f.__kwdefaults__[{name!r}]"])
        out.append(f"FIRED = [1]\nclass K:\n    def __hash__(self):\n        return hash({name!r})\n"
                   f"    def __eq__(self, o):\n        if not FIRED:\n            FIRED.append(1)\n"
                   f"            {act}\n        return False")
        out.append(f"f.__kwdefaults__ = {{K(): 7, {name!r}: 8}}\nFIRED.clear()")
    calls = ["f()", "f(1)", "f(1, 2)", "f(1, 2, 3)", "f(1, 2, 3, 4)", "f(abd=1)", "f(1, defh=2)", "f(Abc=1)",
             "f(abc=1, abcd=2)", "f(1, abcde=2)", "f(name=1)", "f(1, Name2=2)", "f(xy=1)", "f(1, alpha=2)",
             "f(ab=1, abc=2)", "f(1, 2, abcd=3)", "f(c=1)", "f(1, c=1)", "f(1, b=2, c=3)", "f(xx=1)",
             "f(1, 2, c=3, d=4)", "f(**{'abc': 1})", "f(1, **{'bta': 2})", "f(1, zz=2, yy=3)",
             "f(alpha=1, beta=2, gamma=3)", "f(beta=1)", "f(1, y=2, z=3)", "f(1, z=2)"]
    if r.random() < 0.4:
        # A str subclass key from a ** mapping: initialize_locals compares it with
        # PyObject_RichCompareBool (Python/ceval.c:1697, :1832), running this __eq__.
        # the last two run Python code that changes the function mid-binding: C reads
        # func_defaults and func_qualname again after the keyword loop
        mode = r.choice(["True", "False", "str.__eq__(self, o)", "1 // 0", "o == 'abc'", "[]", "[1]",
                         "setattr(f, '__defaults__', (8, 9, 10)) or str.__eq__(self, o)",
                         "setattr(f, '__qualname__', 'g') or str.__eq__(self, o)"])
        out.append(f"class S(str):\n    def __eq__(self, o):\n        return {mode}\n"
                   "    def __hash__(self):\n        return hash(str(self))")
        calls = calls + ["f(**{S('zz'): 1})", "f(1, **{S('abc'): 2})", "f(**{S('abc'): 1})",
                         "f(1, **{S('defg'): 2})", "f(1, **{S('xx'): 2})", "f(1, 2, 3, **{S('zz'): 2})",
                         "f(**{S('a'): 1, 'b': 2})", "f(1, **{S('kw'): 3})", "f(**{S('ab'): 1})",
                         "f(1, **{S('c'): 2})", "f(1, 2, **{S('zz'): 1, 'zz': 2})",
                         "f(**{S('xx'): 1, 'xx': 2})", "f(1, **{'zz': 1, S('zz'): 2})"]
    for c in r.sample(calls, r.randint(3, 8)):
        out.append(guarded(f"print({c})"))
    return "\n".join(out)


def p_scope(r):
    return r.choice([
        "def f():\n    print(x)\n    x = 1\n" + guarded("f()"),
        "def f():\n    x = 1\n    del x\n    print(x)\n" + guarded("f()"),
        "def f():\n    del x\n    x = 1\n" + guarded("f()"),
        "def f():\n    def g():\n        return y\n    r = g()\n    y = 1\n    return r\n" + guarded("f()"),
        "def f():\n    y = 1\n    def g():\n        return y\n    del y\n    return g()\n" + guarded("print(f())"),
        "def f():\n    global z\n    z = 1\n    del z\n    print(z)\n" + guarded("f()"),
        "def f():\n    n = 0\n    def g():\n        nonlocal n\n        n += 1\n        return n\n    g()\n    return g(), n\nprint(f())",
        "def f(a):\n    def g():\n        return a\n    a = a + 1\n    return g()\nprint(f(1))",
        "fs = [lambda: i for i in range(3)]\nprint([f() for f in fs])\n",
        "x = 10\nclass C:\n    x = x + 1\n    y = [x for _ in range(1)]\n    def m(self):\n        return x\nprint(C.x, C.y, C().m())",
        guarded("print(undefined)"),
        guarded("del undefined"),
        "x = 1\ndel x\n" + guarded("print(x)"),
        guarded("class C:\n    print(missing)"),
        "def f():\n    x = 1\n    return [x + i for i in range(3)], x\nprint(f())",
        # `_PyEval_FormatExcCheckArg` sets `.name` on a NameError, not on an UnboundLocalError
        "def f():\n    return nope_q\ndef g():\n    y = y\ndef h():\n    def k():\n        return w\n    k()\n    w = 1\n"
        "for fn in (f, g, h):\n    try:\n        fn()\n    except NameError as e:\n        print(type(e).__name__, e.name)\n"
        "try:\n    del nope_r\nexcept NameError as e:\n    print(e.name)\nprint(NameError('m').name)",
        "def f():\n    x = 5\n    r = [x for x in range(2)]\n    return x, r\nprint(f())",
        # a NUL in the name (`NUL_`, see `mark_iterable_coroutines`): the message is cut there
        "def f():\n    print(aNUL_b)\n    aNUL_b = 1\ndef g():\n    def k():\n        return cNUL_d\n    k()\n    cNUL_d = 1\n"
        "def h():\n    return eNUL_f\n"
        "for fn in (f, g, h):\n    try:\n        fn()\n    except NameError as e:\n        print(type(e).__name__, str(e), repr(e.name))\n",
        "def f():\n    try:\n        return [1 / i for i in [1, 0]]\n    except ZeroDivisionError:\n        return i\n" + guarded("f()"),
    ])


def p_exc(r):
    kinds = ["ValueError('v')", "KeyError('k')", "TypeError", "ZeroDivisionError('z')", "StopIteration(5)", "RuntimeError()",
             "1", "'x'", "None", "Exception('a', 'b')", "AttributeError('at')", "ImportCycleError('c')",
             "_IncompleteInputError('i')"]
    e = r.choice(kinds)
    # `T(...)`: a tuple subclass, which `_PyEval_CheckExceptTypeValid` and
    # `PyErr_GivenExceptionMatches` take item by item (`PyTuple_Check`)
    h = r.choice(["ValueError", "(KeyError, TypeError)", "Exception", "BaseException", "ArithmeticError", "1", "(1, 2)", "()", "LookupError",
                  "ImportError", "SyntaxError",
                  "T((KeyError, ValueError))", "T((ValueError,))", "T(())", "T((1,))", "T((KeyError, T((ValueError,))))"])
    t = r.choice([
        f"try:\n    raise {e}\nexcept {h} as x:\n    print('h', repr(x))\nelse:\n    print('else')\nfinally:\n    print('f')\n",
        f"def f():\n    try:\n        raise {e}\n    finally:\n        return 1\nprint(f())\n",
        f"def f():\n    for i in range(2):\n        try:\n            raise {e}\n        except Exception:\n            continue\n        finally:\n            print('fin', i)\n    return 'done'\nprint(f())\n",
        f"def f():\n    try:\n        return 1\n    finally:\n        print('f')\nprint(f())\n",
        f"def f():\n    while True:\n        try:\n            raise {e}\n        finally:\n            break\n    return 2\nprint(f())\n",
        f"try:\n    try:\n        raise {e}\n    except Exception as a:\n        raise ValueError('second') from a\nexcept Exception as b:\n    print(repr(b), repr(b.__cause__), repr(b.__context__), b.__suppress_context__)\n",
        f"try:\n    try:\n        raise {e}\n    except Exception as a:\n        raise ValueError('second')\nexcept Exception as b:\n    print(repr(b), repr(b.__cause__), repr(b.__context__), b.__suppress_context__)\n",
        f"try:\n    try:\n        raise {e}\n    finally:\n        print('inner')\nexcept Exception as b:\n    print(repr(b))\n",
        "try:\n    raise\nexcept RuntimeError as e:\n    print(e)\n",
        f"try:\n    raise ValueError('a') from {r.choice(['None', '1', 'KeyError', 'KeyError(1)'])}\nexcept Exception as e:\n    print(repr(e), repr(e.__cause__), e.__suppress_context__)\n",
        f"def f():\n    try:\n        raise {e}\n    except Exception:\n        raise\n" + guarded("f()"),
        f"try:\n    raise {e}\nexcept Exception as x:\n    pass\n" + guarded("print(x)"),
        f"class E(Exception):\n    def __init__(self, a):\n        self.a = a\n    def __str__(self):\n        return 'E:' + str(self.a)\ntry:\n    raise E(1)\nexcept E as x:\n    print(x, x.args, x.a)\n",
        "class E(ValueError):\n    pass\nclass F(E):\n    pass\ntry:\n    raise F('x')\nexcept (KeyError, E) as x:\n    print(type(x).__name__, x)\n",
        "assert 1 == 1\n" + guarded("assert 1 == 2, 'msg'") + "\n" + guarded("assert False"),
    ])
    t = "class T(tuple):\n    pass\n" + t
    return guarded(t) if r.random() < 0.7 else t


def p_with(r):
    enter = r.choice(["return self", "return 1", "raise ValueError('enter')"])
    ret = r.choice(["True", "False", "None", "1", "0", "raise KeyError('exit')"])
    exit_body = f"print('x', t, repr(v))\n        {'return ' + ret if not ret.startswith('raise') else ret}"
    body = r.choice(["print('body')", "raise TypeError('b')", "return_"])
    cls = f"class C:\n    def __enter__(self):\n        print('e')\n        {enter}\n    def __exit__(self, t, v, tb):\n        {exit_body}\n"
    if body == "return_":
        t = cls + "def f():\n    with C() as a:\n        return 5\n" + guarded("print(f())")
    else:
        t = cls + guarded(f"with C() as a:\n    {body}\nprint('after')")
    extra = r.choice(["", guarded("with 1:\n    pass"),
                      "class D:\n    def __enter__(self):\n        return 1\n" + guarded("with D():\n    pass"),
                      "class A:\n    async def __aenter__(self):\n        pass\n    async def __aexit__(self, *a):\n        pass\n" + guarded("with A():\n    pass"),
                      "class E:\n    __enter__ = 1\n    __exit__ = 2\n" + guarded("with E():\n    pass"),
                      # `%T` is the qualified name; the suggestion needs `tp_descr_get` on both
                      "class O:\n    class I:\n        pass\n" + guarded("with O.I():\n    pass"),
                      "def mk():\n    class L:\n        pass\n    return L\n" + guarded("with mk()():\n    pass"),
                      "class NS:\n    __aenter__ = " + r.choice(["1", "len", "staticmethod(len)", "lambda s: 1"]) + "\n"
                      "    async def __aexit__(self, *a):\n        pass\n" + guarded("with NS():\n    pass"),
                      "class NA:\n    __enter__ = " + r.choice(["1", "len", "lambda s: 1"]) + "\n"
                      "    def __exit__(self, *a):\n        pass\n" + guarded("async def f():\n    async with NA():\n        pass\nf().send(None)"),
                      cls + guarded("with C() as a, C() as b:\n    print('both')\n"),
                      ])
    return t + "\n" + extra


def p_gen(r):
    body = r.choice([
        "x = yield 1\nprint('got', x)\ny = yield 2\nprint('got', y)\nreturn 3",
        "try:\n    yield 1\nfinally:\n    print('cleanup')",
        "try:\n    yield 1\nexcept ValueError as e:\n    print('caught', e)\n    yield 2\nyield 3",
        "try:\n    yield 1\nexcept GeneratorExit:\n    yield 2",
        "try:\n    yield 1\nexcept GeneratorExit:\n    return 7",
        "yield 1\nraise StopIteration('s')",
        "yield 1\nraise ValueError('g')",
        "yield from [1, 2]\nr = yield from sub()\nprint('r', r)\nyield r",
        "for i in range(3):\n    yield i",
        "return 1\nyield",
        "yield from sub()",
    ])
    sub = "def sub():\n    try:\n        x = yield 'a'\n        print('s', x)\n        return 'ret'\n    finally:\n        print('sub done')\n"
    indented = "\n".join("    " + l for l in body.split("\n"))
    ops = r.choices(["next(g)", "g.send(1)", "g.send(None)", "g.close()", "g.throw(ValueError('t'))", "g.throw(KeyError)",
                     "g.throw(GeneratorExit)", "g.throw(1)", "list(g)", "g.gi_running", "g.gi_suspended", "g.gi_yieldfrom is None", "g.__name__"],
                    k=r.randint(2, 7))
    out = [sub, f"def f():\n{indented}", "g = f()"]
    # `throw(1)` on a delegating generator drops the subiterator, and what its
    # finalizer prints depends on reference counts, which the model does not have.
    if "sub()" in body and "g.throw(1)" in ops:
        exclude("refcount-finalizer-order")
        ops = [o for o in ops if o != "g.throw(1)"]
    for o in ops:
        out.append(guarded(f"print({o})"))
    out.append(r.choice(["", "def h():\n    next(me)\n    yield\nme = h()\n" + guarded("next(me)"),
                         "def h():\n    me.close()\n    yield\nme = h()\n" + guarded("next(me)"),
                         "def h():\n    me.send(1)\n    yield\nme = h()\n" + guarded("next(me)\nprint(me.gi_running)"),
                         "print(sum(i * i for i in range(4)), list(x for x in 'ab' if x != 'a'))",
                         "def h():\n    yield from 1\n" + guarded("next(h())"),
                         "def h():\n    a = yield\n    yield a\n" + guarded("x = h()\nx.send(1)"),
                         ]))
    return "\n".join(out)


def p_class(r):
    pool = [
        "class V:\n    def __init__(self, x):\n        self.x = x\n    def __add__(self, o):\n        return V(self.x + (o.x if isinstance(o, V) else o))\n    def __radd__(self, o):\n        return V(o + self.x)\n    def __repr__(self):\n        return f'V({self.x})'\n    def __eq__(self, o):\n        return isinstance(o, V) and o.x == self.x\n    def __lt__(self, o):\n        return self.x < o.x\n    def __hash__(self):\n        return hash(self.x)\n    def __bool__(self):\n        return self.x != 0\n    def __len__(self):\n        return 3\n    def __getitem__(self, i):\n        if i > 2:\n            raise IndexError(i)\n        return i * self.x\n    def __call__(self, *a):\n        return a\n    def __contains__(self, o):\n        return o == 1\nv = V(2)\nprint(v + 1, 1 + v, v + v, v == V(2), v != V(3), v < V(3), V(3) > v, bool(v), len(v), list(v), v(1, 2), 1 in v, 2 in v)\nprint(sorted([V(3), V(1)]), {V(1): 1}[V(1)])\n" + guarded("print(v > 1)") + "\n" + guarded("print(v - 1)"),
        "class It:\n    def __init__(self):\n        self.n = 0\n    def __iter__(self):\n        return self\n    def __next__(self):\n        self.n += 1\n        if self.n > 2:\n            raise StopIteration\n        return self.n\nprint(list(It()), [x for x in It()])\na, b = It()\nprint(a, b)\n",
        "class S:\n    __slots__ = ('a', 'b')\ns = S()\ns.a = 1\nprint(s.a)\n" + guarded("print(s.b)") + "\n" + guarded("s.c = 1") + "\n" + guarded("del s.b"),
        "class D:\n    def __get__(self, o, t=None):\n        return 'got'\n    def __set__(self, o, v):\n        print('set', v)\nclass A:\n    d = D()\na = A()\nprint(a.d, A.d)\na.d = 1\n",
        "class A:\n    x = 1\n    def m(self):\n        return 'A.m'\na = A()\nprint(a.x, A.x, a.m(), A.m(a))\na.x = 2\nprint(a.x, A.x)\nA.x = 3\nprint(a.x, A.x)\ndel a.x\nprint(a.x)\n" + guarded("del a.x") + "\n" + guarded("print(a.nope)") + "\n" + guarded("print(A.nope)"),
        "class A:\n    def __getattr__(self, n):\n        return n + '!'\nprint(A().foo)\nclass B:\n    def __getattribute__(self, n):\n        return 'ga:' + n\nprint(B().foo)\nclass C:\n    def __setattr__(self, n, v):\n        print('sa', n, v)\n    def __delattr__(self, n):\n        print('da', n)\nc = C()\nc.x = 1\ndel c.x\n",
        "class A:\n    def f(self):\n        return 'A'\nclass B(A):\n    def f(self):\n        return 'B' + super().f()\nclass C(A):\n    def f(self):\n        return 'C' + super().f()\nclass D(B, C):\n    def f(self):\n        return 'D' + super().f()\nprint(D().f(), [k.__name__ for k in D.__mro__])\n",
        "class P:\n    @property\n    def x(self):\n        return 1\n    @x.setter\n    def x(self, v):\n        print('set', v)\n    @staticmethod\n    def s():\n        return 's'\n    @classmethod\n    def c(cls):\n        return cls\np = P()\nprint(p.x, p.s(), P.s(), p.c(), P.c())\np.x = 2\n" + guarded("del p.x"),
        "class I:\n    def __init__(self):\n        return 1\n" + guarded("I()") + "\nclass J:\n    pass\n" + guarded("J(1)") + "\nclass K:\n    def __new__(cls, a):\n        print('new', a)\n        return 5\nprint(K(1))\n",
        "class B:\n    def __bool__(self):\n        return 1\n" + guarded("print(not B())") + "\nclass L:\n    def __len__(self):\n        return -1\n" + guarded("print(len(L()))") + "\n" + guarded("print(bool(L()))") + "\nclass H:\n    __hash__ = None\n" + guarded("print({H(): 1})"),
        "class N(int):\n    pass\nn = N(3)\nprint(n, n + 1, str(n), isinstance(n, int), type(n).__name__)\nclass T(str):\n    pass\nt = T('ab')\nprint(t, len(t))\n",
        "class E:\n    def __eq__(self, o):\n        print('eq')\n        return True\nprint(E() == 1, 1 == E(), E() != 1, E() in [1], [E()] == [1])\n",
        "class G:\n    def __iter__(self):\n        yield 1\n        yield 2\nprint(list(G()), sum(G()))\nclass H:\n    def __iter__(self):\n        return 1\n" + guarded("iter(H())") + "\nclass Q:\n    __iter__ = None\n" + guarded("iter(Q())"),
        "class C:\n    pass\nc = C()\nc.a = 1\nc.b = 2\nfor _ in range(3):\n    print(c.a + c.b)\ndel c.a\n" + guarded("print(c.a)") + "\nC.z = 5\nprint(c.z)\ndel C.z\n" + guarded("print(c.z)"),
    ]
    return r.choice(pool)


def p_comp(r):
    pool = [
        "print([x * y for x in range(3) for y in range(x) if y])",
        "print({x: y for x, y in zip('ab', [1, 2])})",
        "print(sorted({x % 2 for x in range(5)}))",
        "print(list((x, y) for x in [1, 2] for y in 'ab'))",
        guarded("print([1 / x for x in [1, 0]])"),
        "def f():\n    x = 'o'\n    try:\n        [x for x in [1, 0] if 1 / x]\n    except ZeroDivisionError:\n        pass\n    return x\nprint(f())",
        "def f(g):\n    x = 'o'\n    try:\n        return [x for x in g()], x\n    except ValueError:\n        return x\ndef g():\n    yield 1\n    raise ValueError\nprint(f(g))",
        "print([[j for j in range(i)] for i in range(3)])",
        "print([f'{x}' for x in range(2)], [str(x) for x in 'a'])",
        "print(*[1, 2], *'ab', sep='-')\nprint([*range(2), *[3]], {**{'a': 1}, 'b': 2}, (*[1], 2))\n" + guarded("print([*1])") + "\n" + guarded("print({**1})") + "\n" + guarded("print({*1})"),
    ]
    return r.choice(pool) + "\n" + r.choice(pool)


def p_match(r):
    subj = r.choice(["1", "2", "'a'", "None", "[1, 2]", "(1, 2, 3)", "{'a': 1}", "{'a': 1, 'b': 2}", "P(1, 2)", "[]", "{}", "1.0", "True", "'ab'", "b'ab'", "range(2)"])
    pat = r.choice(["1", "'a'", "None", "True", "[a, b]", "(a, *b)", "{'a': x}", "{'a': x, **rest}", "P(x=1)", "P(a, b)", "P(1)", "int()", "int(q)", "str(q)", "list()", "dict()", "[1, _]", "1 | 2", "[a] | (a, _)", "float(q)", "bool()", "Q(1)", "tuple(z)"])
    g = r.choice(["", " if 1 > 0", " if 0 > 1"])
    return ("class P:\n    __match_args__ = ('x', 'y')\n    def __init__(self, x, y):\n        self.x = x\n        self.y = y\n"
            "class Q:\n    __match_args__ = 1\n"
            + guarded(f"match {subj}:\n    case {pat}{g}:\n        print('m')\n    case _:\n        print('nm')"))


def p_strs(r):
    return r.choice([
        "x = 3\nprint(f'{x}', f'{x!r}', f'{x:>4}', f'{x:04}', f'{\"a\":<3}|', f'{x}{x}', f'{x!s}')",
        "print('a' 'b', 'a' * 2, 'abc'[1], 'abc'[-1], 'a' in 'abc', 'x' + 'y')",
        "print(repr('a\\n'), repr(\"it's\"), repr('\"'), str(1.5), repr(1e22), 1e16, 1.0, 0.1 + 0.2, -0.0)",
        "print(', '.join(['a', 'b']), 'A'.lower(), 'a'.upper(), ' a '.strip(), 'a b'.split(), 'ab'.startswith('a'))\n" + guarded("print(', '.join([1]))"),
        # the empty needle and separators other than space, tab, CR and LF
        "print('abc'.find(''), ''.find(''), 'abc'.find('c'), 'ab'.replace('', '-'), 'a\\x0bb\\x1cc\\u3000d'.split(), "
        "repr('\\x1f a\\x0c\\x85'.strip()), 'a,b'.split(','))\n" + guarded("print('ab'.split(''))"),
        "print(1 == 1.0, 2**53 == 2.0**53, 2**53 + 1 == 2.0**53, 1 < 1.5, True + 1, 3 / 2, 7 // 2, -7 // 2, -7 % 3, 2**-1)",
        "print(10**20 / 3, 1 / 3, 2**64 * 2**64, -(2**63) - 1, (2**31) * (2**31), 2**30 + 2**30, 1 << 40, -1 >> 3, 5 & -2, 5 | -2, 5 ^ -2)",
        "print(1e300 * 1e300, -1e300 * 1e300, 1.5 + 1, 2 * 1.5, 1.5 - 2, 1e16 + 1, 0.1 * 3)",
        "print(True and 1, False or 'x', None or [], not [], 1 if [] else 2, 0 or 0.0 or '' or None)",
        "print(isinstance(1, int), isinstance(True, int), isinstance('a', (int, str)), issubclass(bool, int))\n" + guarded("isinstance(1, 1)"),
        "print(type(1).__name__, type('').__name__, type(None).__name__, type([]).__name__, type(print).__name__)",
    ])


def p_async(r):
    drv = ("def drive(c):\n    try:\n        while True:\n            x = c.send(None)\n            print('y', x)\n    except StopIteration as e:\n        return e.value\n"
           "class A:\n    def __await__(self):\n        x = yield 'aw'\n        return 5\n")
    return drv + r.choice([
        "async def f():\n    a = await A()\n    return a + 1\nprint(drive(f()))\n",
        "async def f():\n    return 1\nasync def g():\n    return await f() + 1\nprint(drive(g()))\n",
        "async def f():\n    await 1\n" + guarded("drive(f())"),
        "class C:\n    async def __aenter__(self):\n        print('ae')\n        return 1\n    async def __aexit__(self, *a):\n        print('ax')\nasync def f():\n    async with C() as x:\n        print(x)\nprint(drive(f()))\n",
        "class I:\n    def __init__(self):\n        self.n = 0\n    def __aiter__(self):\n        return self\n    async def __anext__(self):\n        self.n += 1\n        if self.n > 2:\n            raise StopAsyncIteration\n        return self.n\nasync def f():\n    async for x in I():\n        print(x)\n    return 'd'\nprint(drive(f()))\n",
        "async def f():\n    async for x in 1:\n        pass\n" + guarded("drive(f())"),
        "async def f():\n    async with 1:\n        pass\n" + guarded("drive(f())"),
        "async def f():\n    return 1\nc = f()\ndrive(c)\n" + guarded("drive(c)"),
        "async def f():\n    await A()\nc = f()\nprint(c.send(None))\n" + guarded("c.close()\nprint('closed')") + "\n" + guarded("c.send(None)"),
        # `_PyCoro_GetAwaitableIter`: the coroutine test comes first on 3.15
        "async def co():\n    return 1\nclass R:\n    def __await__(self):\n        return co()\nasync def f():\n    await R()\n" + guarded("drive(f())"),
        "class R:\n    def __await__(self):\n        return 1\nasync def f():\n    await R()\n" + guarded("drive(f())"),
        "class R:\n    def __await__(self):\n        return iter([1, 2])\nasync def f():\n    return await R()\nprint(drive(f()))\n",
        # `yield from` on a coroutine, and `await` on a coroutine that is already being awaited
        "async def co():\n    return 1\ndef g():\n    yield from co()\n" + guarded("next(g())"),
        "async def f():\n    await A()\nc = f()\nc.send(None)\nasync def g():\n    await c\n" + guarded("drive(g())") + "\n" + guarded("c.close()"),
        # `_PyEval_GetANext`: whatever `_PyCoro_GetAwaitableIter` raises becomes the cause and the
        # context of the TypeError, also inside a handler (`_PyErr_FormatFromCause`)
        "class W:\n    def __await__(self):\n        raise " + r.choice(["ValueError('w')", "TypeError('t')", "KeyError(1)"]) + "\n"
        "class AI:\n    def __aiter__(self):\n        return self\n    def __anext__(self):\n        return " + r.choice(["W()", "5", "None", "iter([1])"]) + "\n"
        "async def f():\n    async for x in AI():\n        pass\n"
        "def show():\n    try:\n        drive(f())\n    except Exception as e:\n"
        "        print(type(e).__name__, e, repr(e.__cause__), repr(e.__context__), e.__suppress_context__)\n"
        "show()\ntry:\n    raise OSError('handled')\nexcept OSError:\n    show()\n",
        "class NA:\n    def __aiter__(self):\n        return " + r.choice(["1", "self", "[]"]) + "\nasync def f():\n    async for x in NA():\n        pass\n" + guarded("drive(f())"),
        # `%T` (qualified name) in `_PyCoro_GetAwaitableIter`, `%.100s` of `tp_name` in the rest
        "class O:\n    class R:\n        def __await__(self):\n            return " + r.choice(["1", "co()", "iter([])"]) + "\n"
        "    class Q:\n        pass\n"
        "    class CM:\n        async def __aenter__(self):\n            return 1\n        def __aexit__(self, *a):\n            return " + r.choice(["2", "O.Q()", "None"]) + "\n"
        "    class CM2:\n        def __aenter__(self):\n            return " + r.choice(["O.Q()", "3", "O.R()"]) + "\n        async def __aexit__(self, *a):\n            return 2\n"
        "async def co():\n    return 1\n"
        "async def f(x):\n    await x\n"
        + guarded("drive(f(O." + r.choice(["R()", "Q()"]) + "))") + "\n"
        "async def g(cm):\n    async with cm:\n        pass\n"
        + guarded("drive(g(O." + r.choice(["CM()", "CM2()"]) + "))"),
    ])


def p_agen(r):
    """Async generators under `async for`: `GET_AITER` (`am_aiter = PyObject_SelfIter`),
    `GET_ANEXT` (the `PyAsyncGen_CheckExact` fast path, `async_gen_anext`), the `asend` awaitable
    driven by `SEND` (`am_send = _PyAsyncGenASend_Send`), `INTRINSIC_ASYNC_GEN_WRAP` and
    `async_gen_unwrap_value`, `END_ASYNC_FOR`. Nothing here is left suspended with a `finally`
    that prints, since when a finalizer runs depends on reference counts."""
    drv = ("def drive(c):\n    try:\n        while True:\n            x = c.send(None)\n            print('y', x)\n    except StopIteration as e:\n        return e.value\n"
           "class A:\n    def __await__(self):\n        x = yield 'aw'\n        return 5\n")
    body = r.choice([
        "    yield 1\n    yield 2\n",
        "    yield 1\n    x = await A()\n    print('got', x)\n    yield x\n",
        "    for i in range(" + r.choice(["0", "1", "3"]) + "):\n        yield i * " + r.choice(["1", "10", "'s'"]) + "\n",
        "    yield 1\n    raise " + r.choice(["ValueError('v')", "StopIteration(3)", "StopAsyncIteration", "KeyError(2)"]) + "\n",
        "    return\n    yield\n",
        "    try:\n        yield 1\n        raise ValueError('in')\n    except ValueError as e:\n        yield str(e)\n    yield None\n",
        "    yield await A()\n",
    ])
    gen = "async def ag():\n" + body
    use = r.choice([
        "async def f():\n    async for x in ag():\n        print(x)\n    return 'd'\n" + guarded("print(drive(f()))"),
        "async def f():\n    return [x async for x in ag()]\n" + guarded("print(drive(f()))"),
        "async def f():\n    g = ag()\n    async for x in g:\n        print('a', x)\n        break\n    async for x in g:\n        print('b', x)\n    async for x in g:\n        print('c', x)\n    return 'e'\n" + guarded("print(drive(f()))"),
        "class C:\n    def __aiter__(self):\n        return ag()\nasync def f():\n    async for x in C():\n        print(x)\n" + guarded("drive(f())"),
        "async def ag2():\n    async for x in ag():\n        yield (x, x)\nasync def f():\n    async for x in ag2():\n        print(x)\n" + guarded("drive(f())"),
        "async def f():\n    async for x in ag():\n        print(x)\n        if x == " + r.choice(["1", "2", "None"]) + ":\n            raise OSError('body')\n" + guarded("drive(f())"),
        "async def f():\n    for k in range(2):\n        async for x in ag():\n            print(k, x)\n" + guarded("drive(f())"),
        "print(type(ag()).__name__)\n",
    ])
    return drv + gen + use


def p_tb(r):
    """Tracebacks: `PyTraceBack_Here` at `label(error)` for each frame an exception passes through
    (not for `RERAISE`, which goes to `exception_unwind`), `__traceback__`, `tb_next`, `tb_lasti`,
    `with_traceback`, and the traceback `WITH_EXCEPT_START` hands to `__exit__`."""
    head = ("def f():\n    raise ValueError('x')\n"
            "def g():\n    f()\n"
            "def depth(tb):\n    n = 0\n    while tb is not None:\n        n += 1\n        tb = tb.tb_next\n    return n\n"
            "class CM:\n    def __enter__(self):\n        return self\n"
            "    def __exit__(self, t, v, tb):\n        print(t.__name__, tb is None, type(tb).__name__, tb is v.__traceback__, depth(tb)"
            + r.choice(["", ", tb.tb_lasti"]) + ")\n        return " + r.choice(["True", "False", "None"]) + "\n")
    body = r.choice([
        "raise ValueError('a')", "f()", "g()", "1 / 0", "[][1]",
        "raise ValueError('b').with_traceback(None)",
        "try:\n        f()\n    except ValueError as e:\n        raise e.with_traceback(None)",
        "try:\n        g()\n    except ValueError:\n        raise",
    ])
    use = r.choice([
        "with CM():\n    " + body + "\nprint('after')\n",
        "def h():\n    with CM():\n        " + body.replace("\n", "\n    ") + "\n    return 'r'\nprint(h())\n",
        "try:\n    " + body.replace("\n    ", "\n        ").replace("\n        ", "\n        ") + "\nexcept Exception as e:\n    print(type(e).__name__, depth(e.__traceback__)"
        + r.choice(["", ", e.__traceback__.tb_lasti"]) + ")\n",
        "e = ValueError('n')\nprint(e.__traceback__ is None)\n" + guarded("e.with_traceback(" + r.choice(["5", "None", "'s'"]) + ")\nprint(e.__traceback__)"),
        "def gen():\n    yield 1\n    " + body.replace("\n    ", "\n    ") + "\ntry:\n    list(gen())\nexcept Exception as e:\n    print(type(e).__name__, depth(e.__traceback__))\n",
    ])
    return head + use


def p_virtual(r):
    """`GET_ITER` on 3.15: the sequence and a tagged index for exact list, tuple, str and bytes
    (`_tp_iteritem`), the iterator and NULL for the rest, and the opcodes that read the two
    slots. The loop runs twice, so that `quick` has seen one type when it meets the other."""
    seqs = ["[1, 2, 3]", "(4, 5)", "'xé'", "b'ab'", "[]", "()", "''", "b''", "range(3)", "iter([1, 2])",
            "L([7, 8])", "(i for i in [1, 2])", "{'k': 1}", "{1}", "map(str, [1])"]
    a, b = r.choice(seqs), r.choice(seqs)
    head = "class L(list):\n    pass\n"
    k = r.random()
    if k < 0.3:
        return head + f"def f(s):\n    t = []\n    for x in s:\n        t.append(x)\n    return t\nprint(f({a}), f({b}), f({a}))\n"
    if k < 0.6:
        return (head + "def g(s):\n    r = yield from s\n    yield 'end', r\n"
                + f"print(list(g({a})), list(g({b})))\n"
                # what the exhausted path leaves on the stack shows only with values below it
                + "def h(s):\n    for n in [1, 2]:\n        yield from s\n        yield n\n    t = [0, (yield from s), 1]\n    yield t\n    yield [(yield from s), (yield from s)]\n"
                + f"print(list(h({a})), list(h({b})))\n"
                # a sub-iterator that ends on a throw: `CLEANUP_THROW` takes the value out of the `StopIteration`
                + "def inner():\n    try:\n        yield 1\n    except ValueError:\n        return 5\n"
                + "class T:\n    def __iter__(self):\n        return self\n    def __next__(self):\n        return 1\n    def throw(self, *a):\n        raise StopIteration(7)\n"
                + "def w(s):\n    q = [0, (yield from s), 2]\n    yield q\n"
                + guarded("x = w(inner())\nprint(next(x))\nprint(x.throw(ValueError('t')))") + "\n"
                + guarded("x = w(T())\nprint(next(x))\nprint(x.throw(ValueError('t')))") + "\n"
                + guarded("x = w(T())\nprint(next(x))\nprint(x.throw(KeyError('k')))") + "\n"
                + guarded(f"x = g({a})\nprint(next(x))\nprint(x.send({r.choice(['None', '5'])}))\nprint(x.gi_yieldfrom is None, x.gi_running, x.gi_suspended)")
                + "\n" + guarded(f"x = g({b})\nprint(next(x))\nprint(x.throw(ValueError('t')))")
                + "\n" + guarded(f"x = g({a})\nprint(next(x))\nprint(x.close(), x.gi_suspended)")
                + "\n" + guarded(f"x = g({b})\nprint(next(x))\nprint(x.throw(GeneratorExit))"))
    if k < 0.8:
        return ("l = [1, 2, 3, 4]\nfor x in l:\n    print(x)\n    if x == 1:\n        l.pop()\n    if x == 2:\n        l.append(9)\n"
                "l = [1, 2]\nfor x in l:\n    l.clear()\n    print(x)\n"
                "l = []\nfor x in l:\n    print(x)\nl.append(1)\nprint(list(l))\n"
                "def g(l):\n    yield from l\nl = [1, 2, 3]\nx = g(l)\nprint(next(x))\nl.pop()\nl.pop()\nprint(list(x))\n"
                "def h():\n    for a in [1, 2]:\n        for b in 'xy':\n            for c in (3,):\n                if b == 'y':\n                    break\n                yield a, b, c\nprint(list(h()))\n")
    return ("class I:\n    def __iter__(self):\n        return self\n    def __next__(self):\n"
            f"        {r.choice(['del I.__next__', 'I.__next__ = None', 'raise StopIteration'])}\n        return 1\n"
            + guarded("for x in I():\n    print('item', x)")
            + "\nclass J:\n    def __iter__(self):\n        return self\n    def __next__(self):\n        del J.__next__\n        return 1\n"
            + "def g():\n    yield from J()\n" + guarded("print(list(g()))"))


def p_iter_loops(r):
    """`FOR_ITER` and its forms (`_LIST`, `_TUPLE`, `_RANGE`, `_GEN`, `_VIRTUAL`) and `SEND_VIRTUAL`
    on warm loops: each loop is in a function called several times with iterables of one kind,
    then another kind, so a specialized form meets the exit to the generic one. Custom
    iterators whose `__next__` raises (StopIteration and a subclass end the loop, ValueError
    propagates with the loop's slots kept), mutation during iteration, huge and
    sys.maxsize-bounded ranges, and generators that stop or raise."""
    seqs = ["[1, 2, 3]", "(4, 5)", "'xé'", "b'ab'", "[]", "()", "''", "range(3)", "range(5, 0, -2)",
            "range(0)", "range(2**62, 2**62 + 3)", "range(M - 2, M)",
            "range(-M - 1, -M + 1)", "range(2**63 - 1, 2**63 + 1)", "range(2**64, 2**64 + 2)",
            "range(10, -10, -7)", "iter([1, 2])", "(i for i in [1, 2])", "Its(2)", "Its(0)", "Stop1()", "Raise2()",
            "L([7, 8])", "{'k': 1}", "{1}", "reversed((1, 2))", "gen(2)", "genraise()"]
    head = ("M = 9223372036854775807\nclass L(list):\n    pass\n"
            "class Its:\n    def __init__(self, n):\n        self.n = n\n    def __iter__(self):\n        return self\n"
            "    def __next__(self):\n        if self.n <= 0:\n            raise StopIteration\n        self.n -= 1\n        return self.n\n"
            "class MyStop(StopIteration):\n    pass\n"
            "class Stop1:\n    def __iter__(self):\n        self.i = 0\n        return self\n"
            "    def __next__(self):\n        self.i += 1\n        if self.i > 1:\n            raise MyStop('done')\n        return 'one'\n"
            "class Raise2:\n    def __iter__(self):\n        self.i = 0\n        return self\n"
            "    def __next__(self):\n        self.i += 1\n        if self.i > 2:\n            raise ValueError('boom')\n        return self.i\n"
            "def gen(n):\n    for i in range(n):\n        yield i * 10\n    return 'r'\n"
            "def genraise():\n    yield 1\n    raise KeyError('g')\n")
    a, b, c = r.choice(seqs), r.choice(seqs), r.choice(seqs)
    k = r.random()
    if k < 0.45:
        body = ("def f(s):\n    t = []\n    for x in s:\n        t.append(x)\n"
                "        " + r.choice(["", "if len(t) > 3:\n            break", "if x == 1:\n            continue"]) + "\n"
                "    else:\n        t.append('else')\n    return t\n")
        calls = "\n".join(guarded(f"print(f({x}))") for x in [a, a, a, b, b, c, a])
        return head + body + calls + "\n"
    if k < 0.65:
        return (head + "def g(s):\n    r = yield from s\n    yield ('end', r)\n"
                + "\n".join(guarded(f"print(list(g({x})))") for x in [a, a, b, a]) + "\n"
                + guarded(f"x = g({a})\nprint(next(x))\nprint(x.send(" + r.choice(["None", "5", "'s'"]) + "))") + "\n")
    if k < 0.85:
        m = r.choice(["l.append(x * 2) if len(l) < 6 else None", "l.pop() if l else None", "l.clear()",
                      "l.insert(0, 0) if len(l) < 6 else None", "l[:] = l[1:]", "del l[0]"])
        return (head + "def f(l):\n    t = []\n    for x in l:\n        t.append(x)\n"
                f"        {m}\n    return t, l\n"
                + "\n".join(guarded(f"print(f([1, 2, 3]))") for _ in range(3)) + "\n"
                + guarded("print(f([]))") + "\n"
                + "def h(n):\n    t = 0\n    for i in range(n, n + 3):\n        t += i\n    return t\n"
                + "\n".join(guarded(f"print(h({v}))") for v in
                             [0, 2**62, "M - 1", "M", "-M - 2", "2**64", 5]) + "\n")
    return (head + "def f(s):\n    out = []\n    for x in s:\n        for y in s:\n            out.append((x, y))\n    return out\n"
            + "\n".join(guarded(f"print(f({x}))") for x in [a, a, b]) + "\n"
            + "def gg(s):\n    for x in s:\n        yield x\n"
            + guarded(f"z = gg({a})\nprint(next(z, 'empty'))\nprint(list(z))\nprint(list(z))") + "\n")


def p_fastpath(r):
    """The specialized forms whose bodies changed on 3.15, on both sides of their guards. Each
    runs twice with different operands, so `quick` deopts on the second."""
    big = ["2**30-1", "2**30", "-(2**30)+1", "-(2**30)", "2**31", "1", "0", "-1", "2**62", "10**20", "True"]
    a, b, c = r.choice(big), r.choice(big), r.choice(big)
    idx = ["0", "1", "-1", "-3", "-4", "3", "2**30", "-(2**30)", "2**63", "True", "'a'"]
    i, j = r.choice(idx), r.choice(idx)
    op = r.choice(["+", "-", "*"])
    s = r.choice(["'abc'", "'aé'", "'é'", "''"])
    pool = [
        f"def f(x, y):\n    return x {op} y\nprint(f({a}, {b}), f({b}, {c}), f({c}, {a}), f(1.5, 2.5), f(1, 2))\n",
        f"def f(l, i):\n    return l[i]\n" + guarded(f"print(f([1, 2, 3], {i}))") + "\n" + guarded(f"print(f([1, 2, 3], {j}))")
        + "\n" + guarded(f"print(f((1, 2), {i}))") + "\n" + guarded(f"print(f({s}, {j}))") + "\n" + guarded(f"print(f({s}, {i}))"),
        f"def f():\n    s = {s}\n    t = s\n    for x in 'ab':\n        s += x\n        s = s + 'c'\n    return s, t\nprint(f())\n",
        "def f(l, v):\n    l.append(v)\n    return l\nprint(f([], 1), f([1], 2), f(L(), 3))\n".replace("def f", "class L(list):\n    pass\ndef f", 1),
        "def f(*a, **k):\n    return a, sorted(k.items())\ndef g(x, *a):\n    return f(x, *a), f(*a, **{'k': x})\n"
        "print(g(1), g(1, 2), g(1, 2, 3), f(*(1, 2)), f(*[3], **{'z': 1}))\n"
        + guarded("print(len(*[1, 2]))") + "\n" + guarded("print(f(**{'a': 1}, **{'a': 2}))"),
        f"def f(o, c):\n    return isinstance(o, c)\nprint(f(1, int), f('a', int), f(1, (str, int)))\n" + guarded("print(f(1, 1))")
        + "\nclass C:\n    def m(self, c):\n        return isinstance(self, c)\nprint(C().m(C), C.m(C(), int))\n",
        "class P:\n    def __init__(self):\n        self.n = 0\n    @property\n    def p(self):\n        self.n += 1\n        return self.n\n"
        "def f(o):\n    return o.p\nx = P()\nprint(f(x), f(x), f(x))\n"
        "class Q:\n    def __getattribute__(self, n):\n        return 'ga:' + n\ndef g(o):\n    return o.p\nprint(g(Q()), g(Q()), g(x))\n",
        # TO_BOOL_INT and COMPARE_OP_INT exit on an int past one digit (3.15 `_GUARD_TOS_INT`);
        # `-x`/`~x` raising keeps the operand (`ERROR_NO_POP`); a raising `__next__` ends a loop
        f"def t(x):\n    return 1 if x else 0\ndef c(x, y):\n    return x < y, x == y, x >= y\n"
        f"print(t(0), t({a}), t({b}), t(0), t({c}))\nprint(c(1, 2), c({a}, {b}), c({b}, {c}), c(1, 2))\n"
        "class N:\n    def __neg__(self):\n        raise ValueError('neg')\n    def __invert__(self):\n        raise KeyError('inv')\n"
        + guarded("print(-N())") + "\n" + guarded("print(~N())") + "\n"
        + "class It:\n    def __init__(self):\n        self.n = 0\n    def __iter__(self):\n        return self\n    def __next__(self):\n"
        "        self.n += 1\n        if self.n > 2:\n            raise ValueError(self.n)\n        return self.n\n"
        + guarded("for v in It():\n    print(v)"),
        # one site per form: a site first reached by another type specializes to that type
        "def f(s, i):\n    return s[i]\n" + guarded(f"print(f('aé☃', {r.choice(['0', '1', '2', '3', '-1', 'True', '-4'])}))")
        + "\n" + guarded(f"print(f('aé☃', {j}))") + "\n" + guarded(f"print(f('abc', {i}))"),
        "class G:\n    def __getitem__(self, k):\n        return k * 2\nclass H(G):\n    def __getitem__(self, k):\n        return super().__getitem__(k) + 1\n"
        "class B:\n    def __getitem__(self, k, extra):\n        return k\n"
        "def f(o, k):\n    return o[k]\nprint(f(G(), 2), f(G(), 'a'))\n" + guarded("print(f(H(), 3))") + "\n" + guarded("print(f(B(), 3))")
        + "\n" + guarded(f"print(f([1], {i}))") + "\nG.__getitem__ = lambda self, k: 'new'\nprint(f(G(), 2))\n",
        "class M:\n    def __init__(self):\n        self.v = 1\n    def m(self, a, b=2):\n        return self.v + a + b\n    def n(self):\n        return self.v\n"
        "def f(o):\n    return o.n(), o.m(1), o.m(1, 2), o.m(a=1), o.m(1, b=3)\nprint(f(M()), f(M()))\n"
        "def t(o):\n    return 1 if o else 0\nclass E:\n    def __len__(self):\n        return 0\nprint(t(M()), t(M()), t(E()))\n"
        "b = M().m\nprint(b(1), b(1, 2), b(a=1), b(1, b=3))\n"
        "M.__len__ = lambda self: 0\nprint(t(M()))\n",
        # `fixup_getiter`: a coroutine is fine in an iterable coroutine and refused in a plain generator
        "async def c():\n    return 1\ndef itercoro_g(x):\n    r = yield from x\n    yield r\ndef plain(x):\n    r = yield from x\n    yield r\n"
        + guarded("print(list(itercoro_g(c())))") + "\n" + guarded("print(list(plain(c())))") + "\n" + guarded("print(list(itercoro_g([1, 2])))") + "\n"
        + "def drive(o):\n    out = []\n    try:\n        while True:\n            out.append(o.send(None))\n    except StopIteration as e:\n        return out, e.value\n"
        + "def itercoro_h():\n    yield 7\n    return 8\nasync def a():\n    return await itercoro_h()\n" + guarded("print(drive(a()))") + "\n",
        # `LOAD_COMMON_CONSTANT` only feeds the `is` test that picks the inlined call for a
        # generator argument, so a wrong constant shows only with the name rebound
        "def f(x):\n    return set(i for i in x), list(i for i in x), tuple(i for i in x), all(i for i in x), any(i for i in x)\n"
        "a, *c = f([1, 1, 0])\nprint(sorted(a), c)\n"
        "set = list\nlist = tuple\ntuple = sorted\nall = any\nany = len\n" + guarded("print(f([1, 1, 0]))") + "\n",
    ]
    return r.choice(pool)


def p_messages(r):
    """Error messages that moved to the `%T...must return` form on 3.15, and the `**` and
    `%` paths around them."""
    bad = ["1", "None", "[]"]
    v = r.choice(bad)
    pool = [
        f"class A:\n    def __str__(self):\n        return {v}\n" + guarded("print(str(A()))"),
        f"class A:\n    def __repr__(self):\n        return {v}\n" + guarded("print(repr(A()))") + "\n" + guarded("print(str(A()))"),
        f"class A:\n    def __index__(self):\n        return {r.choice(['None', '[]', chr(39) + 'a' + chr(39)])}\n" + guarded("print([1, 2][A()])"),
        f"class A:\n    def __format__(self, s):\n        return {v}\n" + guarded("print(f'{A()}')") + "\n" + guarded("print(f'{A():>3}')") + "\n" + guarded("print(format(A()))"),
        f"class A:\n    def __iter__(self):\n        return {v}\n" + guarded("print(list(A()))") + "\n" + guarded("for x in A():\n    pass"),
        f"class A:\n    def __bool__(self):\n        return {v}\n" + guarded("print(not A())") + "\n" + guarded("print(bool(A()))"),
        "class K:\n    def keys(self):\n        raise AttributeError('inner')\ndef f(**k):\n    return k\n" + guarded("print(f(**K()))") + "\n" + guarded("print(f(**1))") + "\n" + guarded("print(f(*1))"),
        "class K:\n    @property\n    def keys(self):\n        raise AttributeError('p')\ndef f(**k):\n    return k\n" + guarded("print(f(**K()))"),
        f"print('a' % ())\n" + guarded(f"print('a' % ({r.choice(['1', 'None', chr(39) + 'x' + chr(39)])}))") + "\n" + guarded("print('a' % (1, 2))") + "\n"
        + guarded("print(b'a' % (1, 2, 3))") + "\n" + guarded("print(b'a' % 1)") + "\n" + guarded("print('a' % {})") + "\n" + guarded("print('a' % [])"),
    ]
    return r.choice(pool)


def p_builders(r):
    """`DICT_MERGE`/`DICT_UPDATE`/`LIST_EXTEND`/`SET_ADD` on 3.15: the `dupkey` of
    `_PyDict_MergeUniq` and `_PyObject_FunctionStr` (a `KeyError` from the mapping is no longer a
    duplicate), the `keys` probe that decides whether an `AttributeError` becomes the `TypeError`,
    the `__context__` it leaves, and the exact-set check of `SET_ADD` (gh-154902)."""
    head = (
        "def f(**k):\n    return sorted(k.items())\n"
        "class C:\n    def m(self, **k):\n        return k\n"
        "class M:\n    def keys(self):\n        return ['a']\n    def __getitem__(self, k):\n        raise KeyError('zz')\n"
        "class N:\n    def keys(self):\n        raise AttributeError('inner')\n"
        "class P:\n    @property\n    def keys(self):\n        raise ValueError('vk')\n"
        "class Q:\n    def __getattr__(self, n):\n        raise AttributeError(n)\n"
        "class T:\n    n = 0\n    @property\n    def keys(self):\n        T.n += 1\n        if T.n % 2:\n            raise AttributeError('first')\n        raise ValueError('second')\n"
        "class G:\n    def keys(self):\n        return ['a', 'b']\n    def __getitem__(self, k):\n        return k * 2\n"
        "class FQ:\n    def __getattribute__(self, n):\n        if n == '__qualname__':\n            raise ValueError('q')\n        return object.__getattribute__(self, n)\n    def __call__(self, **k):\n        return k\n"
        "class NoQ:\n    def __getattribute__(self, n):\n        if n == '__qualname__':\n            raise AttributeError('q')\n        return object.__getattribute__(self, n)\n    def __call__(self, **k):\n        return k\n    def __str__(self):\n        return 'NOQ'\n"
        "class StrQ:\n    def __getattribute__(self, n):\n        if n == '__qualname__':\n            return 5\n        if n == '__module__':\n            return 'builtins'\n        return object.__getattribute__(self, n)\n    def __call__(self, **k):\n        return k\n"
        "class Inner:\n    class K:\n        pass\n"
    )
    exprs = ["f(a=1, **{'a': 2})", "f(**{'a': 1}, **{'a': 2})", "C().m(**{'a': 1}, **{'a': 2})",
             "(lambda **k: k)(**{'a': 1}, **{'a': 2})", "print(**{'sep': 1}, **{'sep': 2})",
             "f(**M())", "f(a=1, **M())", "f(**N())", "f(**P())", "f(**Q())", "f(**1)", "f(**Inner.K())",
             "{**1}", "{**N()}", "{**P()}", "{**Inner.K()}", "{**M()}", "[*1]", "{*1}", "f(**G())",
             "f(**G(), **{'c': 1})", "f(**G(), **{'a': 1})", "{**G(), 'z': 0}", "FQ()(**{'a': 1}, **{'a': 2})",
             "NoQ()(**{'a': 1}, **{'a': 2})", "StrQ()(**{'a': 1}, **{'a': 2})", "f(**{'a': 1}, b=2, **{'b': 3})",
             "[*[1], *(2,), *'ab', *range(2)]", "{*[1], *{2: 3}, *(1,)}"]
    out = [head]
    for x in r.sample(exprs, r.randint(4, 10)):
        out.append(guarded(f"print({x})"))
    # `_PyObject_FunctionStr`: both lookups and the comparison come before `str()`, the module first
    fs = r.choice(["raise ValueError('m')", "raise AttributeError('m')", "return QS('m')", "return 'builtins'",
                   "return None", "return QS('builtins')", "return NE(0)", "return NE(1)", "return NE(2)",
                   "return NE(3)", "return QS('bad')"])
    qn = r.choice(["QS('q')", "QS('q')", "QS('bad')"])
    # `PyObject_RichCompareBool(module, "builtins", Py_NE)` raising or its result's truth test
    # raising, `str(qualname)` raising, `str(x)` raising with no `__qualname__`: all NULL, so
    # 'function'; a raising `str(dupkey)` is the exception DICT_MERGE raises
    out.append("class QS:\n    def __init__(self, t):\n        self.t = t\n    def __str__(self):\n        print('str', self.t)\n"
               "        if self.t == 'bad':\n            raise KeyError('str-bad')\n"
               "        return self.t\n"
               "class TB:\n    def __bool__(self):\n        raise KeyError('tb')\n"
               "class NE:\n    def __init__(self, k):\n        self.k = k\n    def __ne__(self, o):\n        print('ne', o)\n"
               "        if self.k == 0:\n            raise ValueError('ne')\n        if self.k == 1:\n            return TB()\n"
               "        return self.k == 2\n    def __str__(self):\n        return 'NE' + str(self.k)\n"
               "class NoQS:\n    def __getattribute__(self, n):\n        if n == '__qualname__':\n            raise AttributeError('q')\n"
               "        return object.__getattribute__(self, n)\n    def __call__(self, **k):\n        return k\n"
               "    def __str__(self):\n        raise KeyError('nostr')\n"
               "class SS(str):\n    def __str__(self):\n        print('dupkey str')\n        raise ValueError('dup-str')\n"
               "class SK(str):\n    pass\n"
               + guarded("print(NoQS()(**{'a': 1}, **{'a': 2}))") + "\n"
               + guarded(f"print(f(**{{'a': 1}}, **{{{r.choice(['SS', 'SK'])}('a'): 2}}))") + "\n"
               + guarded(f"print(f(**{{{r.choice(['SS', 'SK'])}('a'): 1}}, a=2))") + "\n"
               "class FX:\n    def __getattribute__(self, n):\n        if n == '__qualname__':\n"
               f"            return {qn}\n"
               f"        if n == '__module__':\n            {fs}\n        return object.__getattribute__(self, n)\n"
               "    def __call__(self, **k):\n        return k\n" + guarded("print(FX()(**{'a': 1}, **{'a': 2}))"))
    # a failed SET_ADD / MAP_ADD / LIST_APPEND leaves the container for the cleanup handler
    out.append(r.choice([
        "def h():\n    x = 'keep'\n    try:\n        {[] for x in range(1)}\n    except TypeError as e:\n        print(e)\n    return x\nprint(h())",
        "def h():\n    x = 'keep'\n    try:\n        {x: [] for x in [1, []]}\n    except TypeError as e:\n        print(e)\n    return x\nprint(h())",
        "def h():\n    x = 'keep'\n    try:\n        {[]: x for x in range(2)}\n    except TypeError as e:\n        print(e)\n    return x\nprint(h())",
        "def h(n):\n    try:\n        return [{y for y in [x, []]} for x in range(n)]\n    except TypeError as e:\n        return str(e)\nprint(h(0), h(2))",
        guarded("print({x for x in [1, [], 2]})"),
        guarded("print({k: v for k, v in [(1, 2), ([], 3)]})"),
        "class G:\n    def __init__(self):\n        self.n = 0\n    def __iter__(self):\n        return self\n    def __next__(self):\n"
        "        self.n += 1\n        if self.n > 2:\n            raise ValueError('g')\n        return self.n\nl = [0]\n"
        + guarded("l.extend(G())") + "\nprint(l)\nl += [5]\nl.extend(l)\nprint(l)\nl.extend((7,))\nl.extend({8: 9})\nl.extend({8: 9}.items())\nprint(l)",
    ]))
    out.append(r.choice([
        "for _ in range(2):\n    try:\n        f(**T())\n    except Exception as e:\n        print(type(e).__name__, e, repr(e.__context__))\n",
        "for _ in range(2):\n    try:\n        {**T()}\n    except Exception as e:\n        print(type(e).__name__, e, repr(e.__context__))\n",
        "__conditional_annotations__ = " + r.choice(["[]", "{}", "1", "frozenset()", "set()"]) + "\n"
        + guarded("if True:\n    x: int = 1\nprint('annotated')"),
        "print({x for x in [1, 2, 1]} == {1, 2}, {k: v for k, v in [(1, 2), (1, 3)]})",
    ]))
    return "\n".join(out)


def p_call_generic(r):
    """`CALL`, `CALL_KW`, `CALL_FUNCTION_EX` on every kind of callable: a bound method object
    (expanded by `_MAYBE_EXPAND_METHOD`), a function (inlined, the frame failing on bad arguments),
    a builtin, a class, an instance with `__call__` (`tp_call`: `PyObject_Call` hands it the dict),
    `*` of a non-tuple iterable (`_MAKE_CALLARGS_A_TUPLE`), and `**` with a non-str key."""
    head = ("class P:\n    def __init__(self):\n        self.v = 1\n    def m(self, a=0, *r, k=0, **kw):\n"
            "        return (self.v, a, r, k, sorted(kw.items()))\n"
            "class D:\n    @property\n    def __call__(self):\n        print('lookup')\n        return lambda *a, **k: (a, sorted(k.items()))\n"
            "class E:\n    def __call__(self, *a, **k):\n        return ('E', a, sorted(k.items()))\n"
            "class It:\n    def __iter__(self):\n        print('iter')\n        return iter([1, 2])\n"
            "class Bad:\n    def __iter__(self):\n        raise " + r.choice(["TypeError('inner')", "ValueError('v')"]) + "\n"
            "def f(a, b=2, *c, d=4, **e):\n    return (a, b, c, d, sorted(e.items()))\n"
            "def g(x, /, y):\n    return (x, y)\n"
            "class K:\n    def __init__(self, *a, **k):\n        self.a = (a, sorted(k.items()))\n"
            # `_PyStack_UnpackDict` takes any key whose type has Py_TPFLAGS_UNICODE_SUBCLASS
            "class S(str):\n    pass\n"
            "class S2(S):\n    pass\n"
            "class NS:\n    def __hash__(self):\n        return 1\n")
    # builtins only where the model's argument parsing is CPython's: their messages for bad
    # arguments belong to the builtins, not to the call instructions
    callees = ["P().m", "bm", "f", "g", "D()", "E()", "K", "(lambda *a, **k: (a, k))", "P.m"]
    argss = ["", "1", "1, 2", "1, 2, 3", "a=1", "k=5", "1, k=5", "1, d=5", "x=1", "1, y=2", "*[1, 2]", "*It()",
             "*(1,)", "*Bad()", "*5", "**{'a': 1}", "**{1: 2}", "*[1], **{'k': 3}", "*It(), **{'zz': 0}",
             "1, *[2], **{'b': 3}", "**{'d': 1, 'k': 2}", "**{S('a'): 1}", "**{S('k'): 1}", "1, **{S2('d'): 7}",
             "**{S('zz'): 1}", "**{'a': 1, NS(): 2}", "**{S('a'): 1, 3: 2}", "**{b'a': 1}", "1, **{S('x'): 0}"]
    out = [head, "bm = P().m", guarded("print(*It(), sep='-')"), guarded("print(len(*[[1, 2]]), dict(**{'a': 1}))"),
           guarded("print(*Bad())"), guarded("print(**{1: 2})")]
    for _ in range(r.randint(4, 10)):
        c, a = r.choice(callees), r.choice(argss)
        out.append(guarded(f"print(K({a}).a if {c!r} == 'K' else {c}({a}))"))
    # the specialized Python calls: exact-args functions and methods, defaults, keyword-only
    # parameters (never EXACT_ARGS), *args, keywords to a bound method, f(*t, **d)
    out.append("def x2(a, b):\n    return (a, b)\n"
               "def xd(a, b=7):\n    return (a, b)\n"
               "def xk(a, *, b=3):\n    return (a, b)\n"
               "def xv(a, *r):\n    return (a, r)\n"
               "class XM:\n    def m(self, a):\n        return ('m', a)\n    def n(self, a, b=1):\n        return ('n', a, b)\n"
               "xo = XM()\n"
               "for _ in range(4):\n"
               "    print(x2(1, 2), xd(1), xd(1, 2), xk(1), xk(1, b=4), xv(1), xv(1, 2), xo.m(5), xo.n(5), xo.n(a=5, b=6),\n"
               "          x2(*(1, 2)), xd(*[1], **{'b': 9}), xo.m(*(3,)), xk(*(1,), **{S('b'): 8}))\n")
    out.append(guarded("for _ in range(3):\n    print(x2(1))") + "\n" + guarded("for _ in range(3):\n    print(xo.m(a=1, z=2))"))
    # a site that specialized to CALL_EX_PY, then gets a non-function: `_MAKE_CALLARGS_A_TUPLE` has
    # already converted the iterable when `_CHECK_IS_PY_CALLABLE_EX` exits, and CALL_FUNCTION_EX
    # does not iterate it again
    out.append("def site(h, x):\n    return h(*x)\n"
               "for _ in range(4):\n    print(site(x2, It()), site(x2, [3, 4]))\n"
               + guarded("print(site(" + r.choice(["E()", "max", "bm", "P().m"]) + ", " + r.choice(["It()", "[5, 6]", "Bad()", "5", "(7, 8)"]) + "))"))
    out.append(guarded("print(dict(**{S('a'): 1}), sorted(dict(**{S('b'): 2, 'c': 3}).items()))"))
    out.append(guarded("print(dict(**{S('a'): 1, 2: 3}))"))
    out.append("def loop(h):\n    for _ in range(3):\n        print(h(1), h(1, k=2), h(*[1]), h(*(1,), **{'k': 2}), h(1, **{S('k'): 3}))\n"
               + guarded("loop(" + r.choice(["bm", "P().m", "E()", "f", "(lambda *a, **k: (a, sorted(k.items())))"]) + ")"))
    return "\n".join(out)


def p_classfunc(r):
    """Class bodies, function objects and `super`: `MAKE_FUNCTION` + `SET_FUNCTION_ATTRIBUTE`
    (defaults, keyword defaults, closures, `__annotate__`, docstrings, `__module__`),
    `LOAD_FROM_DICT_OR_DEREF` (a class body reading a free variable, bound or deleted),
    `LOAD_SUPER_ATTR` and its specializations (zero-argument and two-argument `super`, a class that stops being a type, a non-instance second argument, `super()` with
    no arguments or no `__class__` cell, `__class__` rebound to a non-type, a `__getattribute__`
    override; a shadowing global `super` is in the `names` family), sequence unpacking, the calls of builtins, classes and callable instances with
    keywords and `*`/`**` (`CALL_NON_PY_GENERAL`, `CALL_KW_NON_PY`, `CALL_EX_NON_PY_GENERAL`, warm
    then given a function), and `__init__` returning something other than `None` (`EXIT_INIT_CHECK`)."""
    # (no `super` at module level: any use of the name there makes the compiler emit `super()` in
    # every method as an ordinary CALL, whose zero-argument form the object model does not have)
    head = ("class A:\n    x = 5\n    def f(self):\n        return 'A'\n    def __repr__(self):\n        return 'a'\n"
            "class B(A):\n    def f(self):\n        return 'B' + super().f() + super(B, self).f()\n"
            "    def g(self):\n        return super().x\n"
            "    @classmethod\n    def c(cls):\n        return super().f.__name__\n"
            "    def h(self, o):\n        return super(B, o).f()\n"
            "    def h2(self, t):\n        return super(t, self).f()\n"
            "    def one(self):\n        return super(B).f\n"
            "    def nx(self):\n        return super().nope\n")
    pool = [
        "def mk(a):\n    def f(x=a, *, y=a + 1) -> int:\n        'mkdoc'\n        return x + y + a\n    return f\n"
        "g = mk(" + r.choice(["2", "'s'", "None"]) + ")\n"
        + guarded("print(g(), g(1), g(1, y=5))") + "\n"
        "print(g.__defaults__, g.__kwdefaults__, len(g.__closure__), g.__annotate__ is None, g.__name__,"
        " g.__qualname__, g.__doc__, g.__module__)\n"
        "def p(a, b=[1], *c, d, e=2, **k):\n    return a\n"
        "print(p.__defaults__, p.__kwdefaults__, p.__closure__, p.__annotate__, p.__doc__)\n"
        "h = lambda q=3: q\nprint(h(), h.__defaults__, h.__name__, h.__doc__)\n",
        "def outer():\n    x = 1\n    class C:\n        y = x\n        print(x)\n    "
        + r.choice(["x = 2", "del x", "pass"]) + "\n    class D:\n        print(x)\n    return C.y\n"
        + guarded("print(outer())"),
        head + "b = B()\n"
        "for _ in range(" + r.choice(["1", "4"]) + "):\n    print(b.f(), b.g(), B.c())\n"
        + guarded("print(b.h(" + r.choice(["5", "A()", "B()", "'s'", "int"]) + "))") + "\n"
        + guarded("print(b.nx())") + "\n"
        + guarded("print(b.h2(" + r.choice(["5", "B", "A", "int"]) + "))") + "\n"
        + guarded("print(b.one())"),
        head + "b = B()\n"
        "for _ in range(4):\n    print(b.f())\n"
        "B2 = B\nB = " + r.choice(["5", "A", "'s'"]) + "\n"
        + guarded("print(B2.f(b))") + "\n" + guarded("print(B2.g(b))"),
        "class A:\n    def f(self):\n        return 'A'\n"
        "class G(A):\n    def __getattribute__(self, n):\n        print('ga', n)\n        return object.__getattribute__(self, n)\n"
        "    def f(self):\n        return 'G' + super().f()\n"
        "for _ in range(3):\n    print(G().f())\n",
        # (a module that binds `super`, or a function without a `__class__` cell, compiles
        # `super()` as an ordinary CALL, whose frame-reading zero-argument form the object model
        # does not have)
        "class A:\n    def f(self):\n        return 'A'\n"
        "class R(A):\n    def f(self):\n        nonlocal_cls()\n        return super().f()\n"
        "def nonlocal_cls():\n    pass\n"
        "class W(A):\n    def f(self):\n        def inner():\n            nonlocal __class__\n            __class__ = "
        + r.choice(["5", "A", "'s'"]) + "\n        inner()\n        return super().f()\n"
        + guarded("print(W().f())") + "\n"
        "class Z(A):\n    def f(self):\n        del self\n        return super().f()\n" + guarded("print(Z().f())"),
        "t = (1, 2)\nfor _ in range(4):\n    a, b = (b, a) if 0 else (1, 2)\n    c, d, e = t + (3,)\n"
        "    f, g = t\n    h, i, j, k = [1, 2, 3, 4]\n    print(a, b, c, d, e, f, g, h, i, j, k)\n"
        + guarded("x, y = (1, 2, 3)") + "\n" + guarded("x, y, z = t"),
        "class E:\n    def __call__(self, *a, **k):\n        return ('E', a, sorted(k.items()))\n"
        "class K:\n    def __init__(self, *a, **k):\n        self.v = (a, sorted(k.items()))\n"
        "    def __repr__(self):\n        return 'K' + repr(self.v)\n"
        "def fn(*a, **k):\n    return ('fn', a, sorted(k.items()))\n"
        "def site(c):\n    return (c(1), c(1, 2), c(*[3]), c(*(4,), **{'q': 5}))\n"
        "def sitek(c):\n    return c(1, q=2)\n"
        "for _ in range(4):\n    print(site(E()), sitek(E()), len('ab'), max(1, 2, key=abs), max(*[1, 5]),"
        " sorted(dict(**{'a': 1}).items()), K(1, k=2).v, str(5), isinstance(1, int))\n"
        "print(site(fn), sitek(fn), site(" + r.choice(["E().__call__", "max", "fn", "K"]) + ") if 0 else 0)\n"
        + guarded("print(sitek(" + r.choice(["K", "E()", "fn", "E().__call__"]) + "))") + "\n"
        + guarded("print(site(" + r.choice(["len", "K", "E()", "fn"]) + "))"),
    ]
    # one program per case: the quick run's caches hold addresses from the profiled run, and code
    # run after some warm loops allocates differently there (a harness limit, on main too)
    init = ("class I:\n    def __init__(self, v):\n        self.v = v\n        return " + r.choice(["None", "1", "'x'", "[]", "v"])
            + "\nfor v in [None, None, None, None, 1]:\n" + "\n".join("    " + ln for ln in guarded("print(I(v).v)").split("\n")))
    return r.choice(pool + [init])


def p_float_repr(r):
    """`repr` around powers of two, where the rounding interval is uneven."""
    lines = []
    for _ in range(6):
        e = r.choice([r.randint(-1074, 1023), r.randint(-60, 60), -24, -44])
        lines.append(f"x = 2.0 ** {e}\nprint(x, -x, x * 3, x / 3, x + x)")
    return "\n".join(lines)


WARM_FLOATS = ["0.0", "-0.0", "1.0", "-1.0", "1.5", "0.1", "5e-324", "-5e-324", "2.2250738585072014e-308", "1e308",
               "-1e308", "1e309", "-1e309", "(1e309 - 1e309)", "3.0", "7.0"]
WARM_INTS = ["0", "1", "-1", "5", "-5", "-6", "1023", "1024", "1025", "2**30-1", "2**30", "-(2**30)+1", "-(2**30)",
             "46341", "-46341", "2**62", "2**64", "-(2**63)"]


def p_warm(r):
    """Warm loops that let a `BINARY_OP`/`UNARY_*` site specialize on floats or compact ints,
    then feed it IEEE edges (signed zeros, subnormals, infinities, NaN), ints past one digit, a
    zero divisor (message and both signs) and finally a type change that deopts the site. The
    temporaries (`x * 1.0`, `x + 0`) are the operands the 3.15 tier-2 `_INPLACE` uops reuse."""
    op = r.choice(["+", "-", "*", "/"])
    kind = r.choice(["float", "int"])
    pool = WARM_FLOATS if kind == "float" else WARM_INTS
    if kind == "int" and op == "/":
        op = r.choice(["+", "-", "*"])
    tmp = "(x * 1.0)" if kind == "float" else "(x + 0)"
    y = r.choice(pool)
    left = r.random() < 0.5
    expr = f"{tmp} {op} y" if left else f"y {op} {tmp}"
    warm = "2.5" if kind == "float" else "7"
    edges = ", ".join(r.sample(pool, 6))
    # no sequence for an int site: `'s' * (2**30 - 1)` would build a gigabyte
    other = r.choice(["'s'", "[1]", "True", "2", "None"] if kind == "float" else ["True", "2.0", "None", "-0.0"])
    return (f"def f(xs, y):\n    out = []\n    for x in xs:\n        try:\n            out.append({expr})\n"
            f"        except Exception as e:\n            out.append(type(e).__name__ + ': ' + str(e))\n    return out\n"
            f"f([{warm}] * 40, {y})\nprint(f([{edges}], {y}))\nprint(f([{edges}], {other}))\n"
            f"def g(xs):\n    out = []\n    for x in xs:\n        out.append(-{tmp})\n"
            + ("" if kind == "float" else f"        out.append(~{tmp})\n")
            + f"    return out\ng([{warm}] * 40)\nprint(g([{edges}]))\n" + guarded("print(g(['s']))"))


# Identifiers around the 200 bytes of `%.200s`, which cuts UTF-8 bytes, not characters:
# 2-, 3- and 4-byte characters, a cut that falls inside one, and ASCII on both sides of it.
LONG_NAMES = ["é" * 101, "a" + "é" * 100, "é" * 100, "中" * 67, "ab" + "中" * 66,
              "\U00010000" * 51, "x" * 199 + "é", "x" * 201, "ж" * 99 + "xyz"]


def p_long_names(r):
    """`%.200s` of a name or a `tp_name` (NameError, unpack, `*`), and `%T` (`**`), with long
    non-ASCII identifiers."""
    n = r.choice(LONG_NAMES)
    return r.choice([
        guarded(f"print({n})"),
        f"def f():\n    return {n}\n" + guarded("f()"),
        f"class {n}:\n    pass\n" + guarded(f"a, b = {n}()"),
        f"class {n}:\n    pass\n" + guarded(f"print(*{n}())"),
        f"class {n}:\n    pass\n" + guarded(f"print([*{n}()])"),
        f"class {n}:\n    pass\n" + guarded(f"print({{**{n}()}})"),
        f"class {n}:\n    pass\n" + guarded(f"print(type({n}()).__name__ == {n!r})"),
    ])


def p_genflags(r):
    """`_Py_MakeCoro` (`Objects/genobject.c:1117-1162`) on code whose generator flags were
    rewritten (`flags_<mask>_*`, see `mark_flags`): exactly CO_GENERATOR or exactly
    CO_ASYNC_GENERATOR pick those types, anything else (no flag, two at once) a coroutine."""
    mask = r.choice([0, 0x20, 0x80, 0x200, 0xa0, 0x220, 0x280, 0x2a0])
    name = f"flags_{mask:x}_f"
    body = r.choice([
        f"def {name}():\n    x = yield 1\n    print('in', x)\n    return 2\n",
        f"def {name}():\n    yield 1\n    yield 2\n",
        f"async def {name}():\n    print('body')\n    return 3\n",
    ])
    ops = r.choices(["print(r.send(None))", "print(r.send(7))", "print(next(r))", "r.close()\nprint('closed')",
                     "print(r.throw(ValueError('t')))", "print(list(r))", "print([*r])", "a, b = r\nprint(a, b)",
                     "a, *b = r\nprint(a, b)", "for x in r:\n    print(x)", "print(iter(r) is r)"], k=r.randint(1, 4))
    out = [body, f"r = {name}()", "print(type(r).__name__, r.__name__, r.__qualname__)"]
    out += [guarded(o) for o in ops]
    return "\n".join(out)


def p_ceval(r):
    """Error paths of `Python/ceval.c` helpers: `missing_arguments`/`format_missing` (names by
    `repr`, so a ZWJ identifier is escaped; one, two and three-or-more names joined "A and B" /
    "A, B, and C"; `__qualname__` read at the call), `_PyEval_MatchClass` (3.15 message, the
    duplicate check only with a positional sub-pattern, `_Py_TPFLAGS_MATCH_SELF` inherited by
    subclasses, `__match_args__` validation), `_PyEval_MatchKeys` (`PySet_Contains` then `PySet_Add`
    hash each key twice; duplicates by equality; an unhashable key) and the `except*` type check."""
    k = r.random()
    if k < 0.35:
        names = ["a", "b", "c", "d", "e", "\u00e9t\u00e9", "a\u200d", "\u01c5x", "_", "x1"]
        r.shuffle(names)
        npos = r.randint(0, 5)
        nkw = r.randint(0, 4)
        pos = names[:npos]
        kw = names[npos:npos + nkw]
        defaults = [f"{n}={i}" for i, n in enumerate(kw) if r.random() < 0.3]
        dset = {d.split("=")[0] for d in defaults}
        params = ", ".join(pos + (["*"] + [f"{n}=0" if n in dset else n for n in kw] if kw else []))
        out = [f"def f({params}):\n    return 1"]
        if r.random() < 0.3:
            out.append(f"f.__qualname__ = {r.choice(['C.m', 'g', '<lambda>'])!r}")
        if pos and r.random() < 0.3:
            out.append(f"f.__defaults__ = {tuple(range(r.randint(1, len(pos))))!r}")
        out.append("class C:\n    def m(self, " + (", ".join(pos) or "q") + "):\n        pass")
        calls = ["f()", "f(1)", "f(1, 2)", "f(1, 2, 3)", "f(1, 2, 3, 4, 5)", "C().m()", "C().m(1)", "C.m()"]
        for n in kw:
            calls.append(f"f(*range({npos}), **{{{n!r}: 1}})")
        calls.append("f(*range(%d))" % npos)
        for c in r.sample(calls, min(len(calls), r.randint(3, 6))):
            out.append(guarded(f"print({c})"))
        return "\n".join(out)
    if k < 0.65:
        ma = r.choice(["('x', 'y')", "('x',)", "()", "['x']", "('x', 1)", "('x', 'x')", "('w',)", "T(('x', 'y'))",
                       "('y', 'x', 'z')", None])
        cls = "class T(tuple):\n    pass\nclass P:\n"
        if ma is not None:
            cls += f"    __match_args__ = {ma}\n"
        cls += ("    def __init__(self):\n        self.x = 1\n        self.y = 2\n        self.z = 3\n"
                "class MyInt(int):\n    tag = 't'\nclass MyStr(str):\n    __match_args__ = ('tag',)\n    tag = 'T'\n"
                "class Sub(MyInt):\n    pass\n")
        subj = r.choice(["P()", "MyInt(5)", "Sub(7)", "5", "True", "'abc'", "MyStr('q')", "[1, 2]", "(1,)", "{'a': 1}",
                         "2.5", "b'x'", "None"])
        pat = r.choice(["P(a)", "P(a, b)", "P(a, x=b)", "P(a, y=b)", "P(a, b, c)", "P(a, b, c, d)", "P(x=a, y=b)",
                        "P(y=a, x=b)", "P()", "MyInt(v)", "MyInt(v, tag=w)", "MyInt(v, w)", "Sub(v)", "int(v)",
                        "int(v, w)", "bool(v)", "str(v)", "MyStr(v)", "list(v)", "tuple(v)", "dict(v)", "float(v)",
                        "bytes(v)", "len(v)", "C.f(v)", "C.g()", "object(v)", "object()", "Sub(tag=v)",
                        "P(x=a, z=c)", "P(w=q)"])
        body = (cls + "class C:\n    f = len\n    g = 3\n"
                + guarded(f"match {subj}:\n    case {pat}:\n        print('m', {', '.join(sorted(set(c for c in 'abcdvwq' if c + ')' in pat or c + ',' in pat or c + '=' in pat))) or 1})\n"
                          "    case _:\n        print('nm')"))
        return body
    if k < 0.9:
        pre = ("class K:\n    def __init__(self, n):\n        self.n = n\n    def __repr__(self):\n        return 'K' + str(self.n)\n"
               "    def __hash__(self):\n        print('hash', self.n)\n        return " + r.choice(["self.n % 2", "1", "self.n"]) + "\n"
               "    def __eq__(self, o):\n        print('eq', self.n, getattr(o, 'n', o))\n        return "
               + r.choice(["isinstance(o, K) and self.n == o.n", "True", "False", "1 // 0"]) + "\n"
               "class H:\n    def __hash__(self):\n        raise " + r.choice(["ValueError('h')", "TypeError('t')"]) + "\n"
               "class M(dict):\n    def get(self, k, d=None):\n        print('get', getattr(k, 'n', k))\n        return "
               + r.choice(["dict.get(self, k, d)", "d", "7"]) + "\n"
               "class C:\n    a = K(1)\n    b = K(1)\n    c = K(3)\n    l = [1]\n    s = 'x'\n    t = 'x'\n    one = 1.0\n    h = H()\n")
        # a dict subclass only gets str and int keys: the model rehashes a dict copied into one
        subj = r.choice(["{C.a: 1, C.c: 2}", "{}", "{'x': 1, 1: 2}", "M({1: 3, 'x': 4})", "M({'x': 5})", "{1: 'one'}", "[1]"])
        pat = r.choice(["{C.a: x}", "{C.a: x, C.b: y}", "{C.a: x, C.c: y}", "{C.c: x, C.a: y}", "{C.l: x}", "{C.s: x, C.t: y}",
                        "{1: x, C.one: y}", "{C.h: x}", "{'x': x}", "{'x': x, **rest}", "{C.a: x, C.c: y, C.b: z}", "{}"])
        return pre + guarded(f"match {subj}:\n    case {pat}:\n        print('m')\n    case _:\n        print('nm')")
    h = r.choice(["ExceptionGroup", "BaseExceptionGroup", "(ValueError, BaseExceptionGroup)", "(ValueError, ExceptionGroup)",
                  "1", "(ValueError, 1)", "T((ValueError, ExceptionGroup))", "T((1,))", "(1, ExceptionGroup)"])
    return ("class T(tuple):\n    pass\n"
            + guarded(f"try:\n    raise ValueError(1)\nexcept* {h}:\n    print('caught')"))


IDX_PRE = ("class I:\n    def __init__(self, n):\n        self.n = n\n    def __index__(self):\n"
           "        print('index', self.n)\n        return self.n\n"
           "class Bad:\n    def __index__(self):\n        raise ZeroDivisionError('idx')\n"
           "class NotInt:\n    def __index__(self):\n        return 'x'\n"
           "def tn(v):\n    return v if v is None or type(v) in (int, bool, str, float) else type(v).__name__\n"
           "class G:\n    def __getitem__(self, k):\n        print('getitem', type(k).__name__, tn(k.start), tn(k.stop), tn(k.step))\n        return 'g'\n"
           "    def __setitem__(self, k, v):\n        print('setitem', type(k).__name__, tn(k.start), tn(k.stop), tn(k.step), v)\n")
SLICE_PLAIN = ["None", "0", "1", "2", "-1", "-2", "5", "100", "-100", "2**62", "-(2**62)", "2**64", "-(2**64)",
               "2**30", "True", "False", "1.5", "'a'"]
# `__index__` objects go only where BINARY_SLICE converts them itself (exact list, tuple, str) or
# hands them over unconverted (a class with __getitem__/__setitem__): the model's PySlice_Unpack for
# other containers (range, bytes, list assignment) takes ints only, a gap of those rows, not of these
SLICE_IDX = SLICE_PLAIN + ["I(1)", "I(-1)", "I(2**64)", "I(-(2**64))", "Bad()", "NotInt()", "Mut(1)"]


def p_slices(r):
    """`BINARY_SLICE` and `STORE_SLICE`: `_PyEval_SliceIndex` (None, compact ints, `__index__`
    objects that print, raise, return a non-int or mutate the list, huge ints that clamp, other
    types), the exact list, tuple and str fast paths (a whole-tuple slice is the tuple itself) and
    `PyObject_GetItem`/`PyObject_SetItem` with a new slice for anything else."""
    out = [IDX_PRE, "L = [0, 1, 2, 3, 4]\nT = (0, 1, 2, 3)\nS = 'h\u00e9llo'\n"
           "class Mut:\n    def __init__(self, n):\n        self.n = n\n    def __index__(self):\n"
           "        L.append(9)\n        return self.n\n"
           "class LS(list):\n    def __getitem__(self, k):\n        return 'ls'\n"]
    for _ in range(r.randint(2, 5)):
        c = r.choice(["L", "T", "S", "G()", "LS([1, 2])", "[1, 2, 3]", "''", "()", "b'abc'", "range(5)", "5"])
        pool = SLICE_IDX if c in ("L", "T", "S", "G()", "[1, 2, 3]", "''", "()") else SLICE_PLAIN
        a, b = r.choice(pool), r.choice(pool)
        k = r.random()
        if k < 0.6:
            out.append(guarded(f"print({c}[{a}:{b}])"))
        elif k < 0.75:
            # `is` on strs is the excluded is-on-immediates: the model's strs are values
            if c in ("S", "''", "b'abc'"):
                exclude("is-on-immediates")
                c = r.choice(["L", "T", "()", "[1, 2, 3]"])
            out.append(guarded(f"x = {c}\nprint(x[{a}:{b}] is x)"))
        else:
            tgt = r.choice(["L", "G()", "T", "S", "[1, 2, 3]"])
            pool = SLICE_IDX if tgt in ("G()", "T", "S") else SLICE_PLAIN
            a, b = r.choice(pool), r.choice(pool)
            # a list target gets an iterable: list_ass_slice's order and messages for a non-iterable
            # are the listobject rows' business
            vals = ['[7]', '[]', '(8, 9)'] + (['5'] if tgt in ("G()", "T", "S") else [])
            show = "" if tgt == "G()" else f"\nprint({tgt})"
            out.append(guarded(f"{tgt}[{a}:{b}] = {r.choice(vals)}{show}"))
    out.append("print(L)")
    return "\n".join(out)


DICTSET_PRE = (
    "LOG = []\n"
    "class K:\n"
    "    def __init__(self, n, h=15, act=None, eq=False):\n"
    "        self.n, self.h, self.act, self.eq = n, h, act, eq\n"
    "    def __hash__(self):\n"
    "        if self.h == 'T':\n            raise TypeError('kt')\n"
    "        if self.h == 'TE':\n            raise TE('kte')\n"
    "        if self.h == 'V':\n            raise ValueError('kv')\n"
    "        return self.h\n"
    "    def __eq__(self, o):\n"
    "        LOG.append(str(self.n) + '==' + str(getattr(o, 'n', o)))\n"
    "        if self.act is not None:\n            a, self.act = self.act, None\n            a()\n"
    "        if self.eq == 'R':\n            raise KeyError('eq-' + str(self.n))\n"
    "        return self.eq\n"
    "    def __repr__(self):\n        return 'K' + str(self.n)\n"
    "class TE(TypeError):\n    pass\n"
    "class MD(dict):\n    def __missing__(self, k):\n        LOG.append('miss ' + repr(k))\n        return 'md'\n"
    "class MR(dict):\n    def __missing__(self, k):\n        raise LookupError('mr')\n"
    "class MP(dict):\n    @property\n    def __missing__(self):\n        raise ValueError('mp')\n"
    "class MN(dict):\n    __missing__ = 5\n"
    "class GD(dict):\n    def __getitem__(self, k):\n        return 'gd'\n"
    "class SD(dict):\n    def __setitem__(self, k, v):\n        LOG.append('sd')\n"
    "class DD(dict):\n    def __delitem__(self, k):\n        pass\n"
    "class FD(frozendict):\n    def __missing__(self, k):\n        return 'fd'\n"
    "class PD(dict):\n    pass\n"
    "class S(set):\n    pass\n"
    "class S2(set):\n    def __hash__(self):\n        raise ValueError('s2')\n"
    "class S4(set):\n    def __hash__(self):\n        raise TE('s4')\n"
    "class I:\n    def __init__(self, n, mut=None):\n        self.n, self.mut = n, mut\n"
    "    def __index__(self):\n        LOG.append('idx ' + str(self.n))\n"
    "        if self.mut is not None:\n            self.mut.append(9)\n"
    "        if self.n == 'R':\n            raise KeyError('idx')\n"
    "        return self.n\n"
    "def put(d, k, v):\n    d[k] = v\n"
    "def show(f, *a):\n"
    "    LOG.clear()\n"
    "    try:\n        r = f(*a)\n    except Exception as e:\n        r = type(e).__name__ + ': ' + str(e)\n"
    "    print(r, LOG)\n"
)

DS_KEYS = ["'a'", "'zz'", "1", "(1, 2)", "()", "[1]", "{1}", "frozenset({1})", "K(1)", "K(2, 5)", "K(3, 'T')",
           "K(4, 'TE')", "K(5, 'V')", "K(6, 15, None, True)", "K(7, 15, None, 'R')", "A", "B", "None", "1.0", "True"]
DS_MAPS = ["{'a': 1, 1: 2}", "MD(a=1)", "MR(a=1)", "MP(a=1)", "MN(a=1)", "GD(a=1)", "frozendict(a=1)",
           "frozendict({1: 2, 'a': 3})", "FD(a=1)", "PD(a=1)", "SD(a=1)", "DD(a=1)", "frozendict()", "{}", "[1, 2]"]
DS_SETS = ["{1, 2}", "frozenset({1, frozenset({1})})", "set()", "{frozenset({1}), 'a'}", "S({1})", "{A, B}",
           "frozenset({A, B})", "{1.0, 'a'}"]
DS_SKEYS = ["1", "'a'", "[1]", "{1}", "set()", "frozenset({1})", "S({1})", "S2({1})", "S4({1})", "K(1)",
            "K(3, 'T')", "K(4, 'TE')", "K(5, 'V')", "A", "B", "K(6, 15, None, True)", "K(7, 15, None, 'R')", "{K(1)}"]
DS_SLICE = ["None", "0", "1", "-1", "2", "-2", "3", "-3", "7", "-7", "2**63", "-(2**63)", "10**30", "True", "I(1)",
            "I(-2)", "I('R')", "I(1, L)", "'a'", "1.5"]
DS_STEP = ["None", "1", "-1", "2", "-2", "3", "-3", "0", "2**63", "-(2**63)", "-(2**63)+1", "I(2)", "I(-1, L)", "I('R')", "'a'"]


DS_EQ = ["True", "False", "'R'", "0", "1", "''", "'x'", "None"]


def readd_case(r, call):
    """A stored key `A` whose `__eq__` deletes it and inserts it again (`del d[A]; d[A] = v`, a new
    slot) one or two times before answering, each answer drawn separately: CPython's lookup restarts
    after each (`compare_generic`'s `ep->me_key == startkey` fails) and compares `A` again, so only
    the last answer decides."""
    n = r.randint(1, 2)
    eqs = [r.choice(DS_EQ) for _ in range(n + 1)]
    # the innermost act sets the last answer; each act before it re-adds the key and arms the next
    act = f"lambda: setattr(A, 'eq', {eqs[n]})"
    for i in range(n, 0, -1):
        act = f"lambda: (readd(d, A, {10 + i}), setattr(A, 'act', {act}), setattr(A, 'eq', {eqs[i - 1]}))"
    # no other key with A's hash: CPython puts the re-added key back in its old index slot, ahead of
    # an equal-hash key inserted after it, which the model's insertion order does not (Ceval.dictProbeLive)
    other = r.choice(["'z': 0", "K('C', 7): 3", ""])
    pre = r.choice(["", "d['y'] = 5\n", "del d['z']\n" if other == "'z': 0" else ""])
    return (f"def readd(d, k, v):\n    del d[k]\n    d[k] = v\n"
            f"A = K('A', 15, None, False)\nd = {{A: 1{', ' + other if other else ''}}}\n{pre}A.act = {act}\n"
            f"{call}\nprint(list(d.items()), A.eq)")


def p_dictset(r):
    """The 3.15 dict, set and list-slice fast paths, each site warmed on one operand kind, then fed
    others (so `quick` deopts or takes the fast path on another kind): `d[k]` on dicts, dict
    subclasses with `__missing__` (returning, raising, a raising property, not callable), an overriding
    `__getitem__`, frozendicts and a frozendict subclass; `d[k] = v` on dicts and subclasses that
    override `__setitem__`/`__delitem__` and on frozendicts; `k in d` on dicts, frozendicts, sets,
    frozensets and subclasses; keys whose `__hash__` raises (`TypeError`, a subclass of it, another
    error), whose `__eq__` prints, raises or deletes/adds entries while it runs, set keys of a set
    (the frozenset retry); and `l[i:j:k]` with odd steps, huge and negative indices and `__index__`
    objects that print, raise or append to the list."""
    out = [DICTSET_PRE, "A = K('A')\nB = K('B')\nL = [0, 1, 2, 3, 4, 5]\n"]
    k = r.random()
    if k < 0.3:
        warm = r.choice(DS_MAPS[:12])
        out.append(f"def f(d, k):\n    return d[k]\nw = {warm}\nfor _ in range(3):\n    show(f, w, 'a')")
        for _ in range(r.randint(2, 5)):
            out.append(f"show(f, {r.choice(DS_MAPS)}, {r.choice(DS_KEYS)})")
        if r.random() < 0.5:
            act = r.choice(["d.pop(A)", "d.pop(B)", "d.clear()", "put(d, K('D'), 4)"])
            out.append(f"A = K('A')\nB = K('B')\nd = {{A: 1, B: 2, K('C'): 3}}\nB.act = lambda: {act}\n"
                       f"show(f, d, K('X'))\nshow(f, d, A)")
        if r.random() < 0.5:
            out.append(readd_case(r, "show(f, d, K('X'))"))
    elif k < 0.5:
        warm = r.choice(["{}", "MD()", "PD()", "SD()", "DD()"])
        out.append(f"def s(d, k, v):\n    d[k] = v\n    return 'ok'\nw = {warm}\nfor _ in range(3):\n    show(s, w, 'a', 1)")
        for _ in range(r.randint(2, 5)):
            m = r.choice(["{}", "{'a': 1}", "MD(a=1)", "PD()", "SD()", "DD()", "frozendict(a=1)", "FD()", "GD()", "[1]"])
            kk = r.choice(DS_KEYS)
            out.append(f"x = {m}\nshow(s, x, {kk}, 5)\nshow(lambda: x[{kk}])" if not m.startswith(("frozendict", "FD", "[1]"))
                       else f"x = {m}\nshow(s, x, {kk}, 5)")
        if r.random() < 0.5:
            act = r.choice(["d.pop(A)", "d.pop(B)", "d.clear()", "put(d, K('D'), 4)"])
            out.append(f"A = K('A')\nB = K('B')\nd = {{A: 1, B: 2, K('C'): 3}}\nB.act = lambda: {act}\n"
                       f"show(s, d, K('X'), 9)\nshow(lambda: len(d))")
        if r.random() < 0.5:
            out.append(readd_case(r, "show(s, d, K('X'), 9)"))
    elif k < 0.8:
        warm = r.choice(["{1: 2}", "frozendict({1: 2})", "{1, 2}", "frozenset({1})"])
        out.append(f"def c(k, d):\n    return k in d, k not in d\nw = {warm}\nfor _ in range(3):\n    show(c, 1, w)")
        for _ in range(r.randint(2, 5)):
            if r.random() < 0.5:
                out.append(f"show(c, {r.choice(DS_KEYS)}, {r.choice(DS_MAPS[:9] + ['PD(a=1)'])})")
            else:
                out.append(f"show(c, {r.choice(DS_SKEYS)}, {r.choice(DS_SETS)})")
        if r.random() < 0.6:
            st = r.choice(["set", "frozenset", "lambda xs: {x: 0 for x in xs}", "lambda xs: frozendict({x: 0 for x in xs})"])
            if st == "set":
                act = r.choice(["s.discard(A)", "s.discard(B)", "s.add(K('D'))", "s.clear()"])
            elif st.startswith("lambda xs: {"):
                act = r.choice(["s.pop(A)", "s.pop(B)", "s.clear()", "put(s, K('D'), 0)"])
            else:
                act = "LOG.append('act')"
            out.append(f"A = K('A')\nB = K('B')\nmk = {st}\ns = mk([A, B, K('C')])\nB.act = lambda: {act}\n"
                       f"show(c, K('X'), s)\nshow(c, A, s)")
        if r.random() < 0.5:
            out.append(readd_case(r, "show(c, K('X'), d)"))
    else:
        out.append("def g(l, s):\n    return l[s]\nfor _ in range(3):\n    show(g, [1, 2, 3], slice(0, 2))")
        for _ in range(r.randint(2, 6)):
            a, b, st = r.choice(DS_SLICE), r.choice(DS_SLICE), r.choice(DS_STEP)
            tgt = r.choice(["L", "[1, 2, 3]", "[]", "list(range(9))", "(1, 2, 3)", "'abc'"])
            if tgt in ("(1, 2, 3)", "'abc'"):
                # tuple and str slicing with `__index__` parts are the generic model's business
                a, b, st = (r.choice(DS_SLICE[:14]) for _ in range(3))
            out.append(f"show(g, {tgt}, slice({a}, {b}, {st}))")
        out.append("print(L)")
    return "\n".join(out)


PROBE_PRE = (
    "LOG = []\n"
    "class Q:\n"
    "    def __init__(self, n, h, eqs=(), act=None):\n"
    "        self.n, self.h, self.eqs, self.act = n, h, list(eqs), act\n"
    "    def __hash__(self):\n        return self.h\n"
    "    def __eq__(self, o):\n"
    "        LOG.append(str(self.n) + '==' + str(getattr(o, 'n', o)))\n"
    "        if self.act is not None:\n            a, self.act = self.act, None\n            a()\n"
    "        if self.eqs:\n"
    "            r = self.eqs.pop(0)\n"
    "            if r == 'R':\n                raise KeyError('eq-' + str(self.n))\n"
    "            return r\n"
    "        return False\n"
    "    def __repr__(self):\n        return 'Q' + str(self.n)\n"
    "def look(d, k):\n    return d[k]\n"
    "def has(k, d):\n    return k in d, k not in d\n"
    "def put(d, k, v):\n    d[k] = v\n    return 'ok'\n"
    "def readd(d, k, v):\n    del d[k]\n    d[k] = v\n"
    "def grow(d, n):\n    for i in range(100, 100 + n):\n        d[i] = i\n"
    "def popk(d, k, *a):\n    return d.pop(k, *a)\n"
    "class ZC:\n"
    "    def __init__(self, d, h):\n        self.d, self.h = d, h\n"
    "    def __hash__(self):\n        LOG.append('hash-clear')\n        self.d.clear()\n        return self.h\n"
    "    def __eq__(self, o):\n        LOG.append('ZC==')\n        return True\n"
    "    def __repr__(self):\n        return 'ZC'\n"
    "def show(f, *a):\n"
    "    LOG.clear()\n"
    "    try:\n        r = f(*a)\n    except Exception as e:\n        r = type(e).__name__ + ': ' + str(e)\n"
    "    print(r, LOG)\n"
    "for _ in range(3):\n"
    "    show(look, {1: 2}, 1)\n    show(has, 1, {1: 2})\n    show(put, {}, 1, 2)\n"
)

# 224 and -2 bring the probe back to the same slot (perturb), -1 hashes as -2, the rest share
# slots of small tables; no str keys (str hashes are randomized in CPython and stand-ins in the model)
PROBE_HASHES = [224, -2, -1, 0, 8, 16, 1, 9, 7, 15, 32, 2 ** 61 - 2, 2 ** 40, -8, 1000, 5]
PROBE_EQS = ["()", "(False,)", "(True,)", "(False, True)", "(False, False, True)", "('R',)", "(False, 'R')", "(0, 1)"]


def p_dictprobe(r):
    """Colliding hashes in the dict fast paths, every `__eq__` call logged: dicts of `Q` keys (and ints)
    with hashes 224 and -2 (whose probe sequences come back to the same slot), -1 (hashed as -2) and
    hashes sharing slots of small tables, built by a literal (presized past five keys), a
    comprehension or item assignments, with deletions and re-insertions (a deleted key's slot is
    reused); then `k in d`, `d[k]` and `d[k] = v` at specialized sites with keys of the same hashes,
    stored keys whose `__eq__` answers False then True or raises, and `__eq__` that resizes the
    table, deletes and re-adds its key, clears the dict or pops another key while it runs."""
    pool = r.sample(PROBE_HASHES, r.randint(1, 3))
    n = r.randint(1, 7)
    out = [PROBE_PRE]
    ks = []
    for i in range(n):
        if r.random() < 0.15:
            ks.append(str(r.choice(pool) if r.random() < 0.5 else r.choice([0, 8, 16, 224, -2, -1, 1000])))
        else:
            ks.append(f"Q({i}, {r.choice(pool)})")
    out.append("K = [" + ", ".join(ks) + "]")
    how = r.choice(["lit", "assign", "comp", "frozen"]) if n <= 5 else r.choice(["lit", "assign", "comp"])
    if how == "lit":
        out.append("d = {" + ", ".join(f"K[{i}]: {i}" for i in range(n)) + "}")
    elif how == "assign":
        out.append("d = {}\nfor i, k in enumerate(K):\n    d[k] = i")
    elif how == "comp":
        out.append("d = {k: i for i, k in enumerate(K)}")
    else:
        out.append("d = frozendict({k: i for i, k in enumerate(K)})")
    frozen = how == "frozen"
    if not frozen:
        for _ in range(r.randint(0, 2)):
            j = r.randrange(n)
            op = r.choice(["del", "readd", "pop", "grow"])
            if op == "del":
                out.append(f"d.pop(K[{j}], None)")
            elif op == "readd":
                out.append(f"d.pop(K[{j}], None)\nd[K[{j}]] = 'r{j}'")
            elif op == "pop":
                out.append(f"if K[{j}] in d:\n    del d[K[{j}]]")
            else:
                out.append(f"grow(d, {r.choice([1, 3, 6, 12])})")
    for _ in range(r.randint(1, 4)):
        # arm a stored key
        j = r.randrange(n)
        if ks[j].startswith("Q"):
            out.append(f"K[{j}].eqs = list({r.choice(PROBE_EQS)})")
            if not frozen and r.random() < 0.5:
                act = r.choice([f"grow(d, {r.choice([3, 6, 12, 30])})", f"readd(d, K[{j}], 'z')", "d.clear()",
                                f"d.pop(K[{r.randrange(n)}], None)", f"put(d, Q('n', {r.choice(pool)}), 1)"])
                out.append(f"K[{j}].act = lambda: {act}")
        x = r.choice([f"Q('X', {r.choice(pool)}, {r.choice(PROBE_EQS)})", f"K[{r.randrange(n)}]",
                      str(r.choice(pool)), f"Q('X', {r.choice(PROBE_HASHES)})"])
        q = r.choice(["has", "look", "put", "pop"] if not frozen else ["has", "look"])
        if q == "pop":
            # dict.pop: pop_lock_held answers for an empty dict before hashing, so an unhashable key
            # with or without a default; a key whose __hash__ empties the dict (the second check)
            x = r.choice([x, x, "[]", "{}", f"ZC(d, {r.choice(pool)})"])
            dflt = r.choice(["", ", 'dflt'"])
            out.append(f"show(popk, d, {x}{dflt})")
        elif q == "has":
            out.append(f"show(has, {x}, d)")
        elif q == "look":
            out.append(f"show(look, d, {x})")
        else:
            out.append(f"show(put, d, {x}, 'v')")
    if not frozen and r.random() < 0.3:
        out.append(r.choice(["d.clear()", "d = {}", "d = dict()"]))
        out.append(f"show(popk, d, {r.choice(['[]', '{}', 'set()', 'Q(9, 0)'])}{r.choice(['', ', 1'])})")
    out.append("print('end')" if frozen else "print(list(d.items()), len(d))")
    return "\n".join(out)


TSTR_EXPRS = ["x", "y", "x + 1", "s", "[1]", "None"]


def p_tstrings(r):
    """`BUILD_INTERPOLATION` (conversion `oparg >> 2`, format spec when `oparg & 1`) and
    `BUILD_TEMPLATE`; `badconv_<n>_*` functions get conversion `n` written into each
    `BUILD_INTERPOLATION` (4 and 5 raise SystemError), as `code.replace` can."""
    parts = []
    for _ in range(r.randint(0, 3)):
        lit = r.choice(["", "a", "b c", "{{", "}}", "\u00e9"])
        e = r.choice(TSTR_EXPRS)
        conv = r.choice(["", "", "!r", "!s", "!a"])
        spec = r.choice(["", "", ":>4", ":04", ":{y}", ":"])
        parts.append(lit + "{" + e + conv + spec + "}")
    parts.append(r.choice(["", "z"]))
    body = "".join(parts)
    pre = "x = 3\ny = 5\ns = '\u00e9'\n"
    show = ("def show(t):\n    print(type(t).__name__, t.strings)\n    for i in t.interpolations:\n"
            "        print(type(i).__name__, i.value, i.expression, i.conversion, repr(i.format_spec))\n")
    if r.random() < 0.3:
        n = r.choice([0, 1, 2, 3, 4, 5])
        return pre + show + f"def badconv_{n}_f():\n    return t'{body}{{x!r}}'\n" + guarded("show(badconv_%d_f())" % n)
    return pre + show + guarded(f"show(t'{body}')") + "\n" + guarded(f"show(t'{body}' t'{{x}}')")


def p_nolocals(r):
    """`STORE_NAME` and `DELETE_NAME` with no locals: in a `nolocals_*` function every
    `STORE_GLOBAL`/`DELETE_GLOBAL` becomes `STORE_NAME`/`DELETE_NAME` (same oparg, no cache), as
    `code.replace` can, so the SystemError with the name's repr is reached."""
    name = r.choice(["g", "a\u00e9", "q'", "zz"])
    stmt = r.choice([f"{name} = 1", f"del {name}", f"{name} = 1\n    del {name}"])
    return f"def nolocals_f():\n    global {name}\n    {stmt}\n" + guarded("nolocals_f()") + "\nprint('done')"


def p_inline_attrs(r):
    """The instance attribute specializations and their guards: inline values indexed by the class's
    shared keys (`LOAD_ATTR_INSTANCE_VALUE`, `STORE_ATTR_INSTANCE_VALUE`), the materialized dict
    (`LOAD_ATTR_WITH_HINT`, `STORE_ATTR_WITH_HINT`), class attributes behind the keys version
    (`LOAD_ATTR_METHOD_WITH_VALUES`, `LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES`) and `TO_BOOL_ALWAYS_TRUE`.
    Each accessor is one site warmed on one object, then the object, its `__dict__` or its class
    (or a base class) is changed and the site runs again: attribute deletion and re-insertion,
    `__dict__` materialized and written, more keys than the shared keys hold, instance attributes
    shadowing methods and class attributes, descriptors (data and non-data) and `__bool__`/`__len__`
    added to the class later, `__slots__` and exception instances on the dict path."""
    head = ("class A:\n    k = 5\n    def __init__(self, x):\n        self.x = x\n        self.y = 'y'\n"
            "    def m(self):\n        return ('A.m', self.x)\n"
            "class B(A):\n    def __init__(self, x):\n        self.z = 0\n        A.__init__(self, x)\n"
            "class C:\n    k = 'C.k'\n    def m(self):\n        return 'C.m'\n"
            "class S:\n    __slots__ = ('x', 'y')\n    k = 5\n    def __init__(self, x):\n        self.x = x\n"
            "    def m(self):\n        return ('S.m', self.x)\n"
            "class E(Exception):\n    k = 5\n    def m(self):\n        return 'E.m'\n"
            "class D:\n    def __get__(self, o, t=None):\n        return 'D.get'\n"
            "class DD:\n    def __get__(self, o, t=None):\n        return 'DD.get'\n    def __set__(self, o, v):\n        print('DD.set', v)\n"
            "def mkprop():\n    def x(self):\n        return 'prop'\n    return property(x)\n"
            "def mkE(x):\n    e = E('e')\n    e.x = x\n    e.y = 'y'\n    return e\n"
            "def mkC(x):\n    c = C()\n    " + r.choice(["c.x = x\n    c.y = 'y'", "c.y = 'y'\n    c.x = x", "c.x = x"]) + "\n    return c\n"
            "def ga(o):\n    return o.x\ndef gy(o):\n    return o.y\ndef gm(o):\n    return o.m()\ndef gk(o):\n    return o.k\n"
            "def sx(o, v):\n    o.x = v\ndef tb(o):\n    return 'T' if o else 'F'\n"
            "def run(o):\n    out = []\n    for f in (ga, gy, gm, gk):\n        try:\n            out.append(f(o))\n"
            "        except AttributeError as e:\n            out.append(str(e))\n    return out\n"
            "def store(o, v):\n    try:\n        sx(o, v)\n    except AttributeError as e:\n        print(e)\n")
    kind = r.choice(["A", "A", "B", "C", "S", "E"])
    make = {"A": "A({})", "B": "B({})", "C": "mkC({})", "S": "S({})", "E": "mkE({})"}[kind]
    cls = "A" if kind in ("A", "B") else kind
    muts = [
        "del o.x", "o.x = 'reset'", "print(list(o.__dict__))", "o.__dict__['x'] = 'via dict'", "o.__dict__['w'] = 1",
        "for i in range(33):\n    setattr(o, 'a' + str(i), i)\nprint(o.a32, o.a0)",
        "o.m = lambda: 'inst m'", "o.k = 'inst k'", "del o.m", "del o.k", "del o.y", "o.y = 'y2'",
        "del o.x\no.x = 're'\nprint(list(o.__dict__))",
        f"{cls}.m = lambda self: 'patched'", f"{cls}.k = 6", f"del {cls}.k",
        f"{cls}.m = D()", f"{cls}.k = DD()",
        f"{cls}.__bool__ = lambda self: False", f"{cls}.__len__ = lambda self: 0",
    ]
    if kind != "S":
        # a class attribute named like a slot replaces its member descriptor, which the machine's
        # slots (by name, not descriptors) do not model
        muts += [f"{cls}.x = D()", f"{cls}.x = DD()", f"{cls}.x = mkprop()", f"{cls}.y = 'class y'"]
    muts += [
        "o2 = " + make.format("2") + "\no2.q = 1\nprint(run(o2), tb(o2))",
        "o = " + make.format("'fresh'"),
        "print(list(o.__dict__))\no.__dict__.clear()",
    ]
    if kind == "B":
        muts += ["A.m = lambda self: 'base patched'", "A.k = 'base k'", "A.x = DD()", "A.__len__ = lambda self: 0",
                 "B.k = 'B.k'"]
    body = "o = " + make.format("1") + "\n"
    for rnd in range(r.choice([2, 3])):
        body += ("for i in range(3):\n    print(run(o), tb(o))\n    store(o, i)\n")
        for _ in range(r.choice([1, 1, 2])):
            body += guarded(r.choice(muts)) + "\n"
    body += "print(run(o), tb(o))\n" + "print(run(" + make.format("7") + "))\n"
    return head + body



FAMILIES = [p_arith, p_seq, p_unpack, p_loops, p_calls, p_scope, p_exc, p_with, p_gen, p_class, p_comp, p_match, p_strs, p_async,
            p_agen, p_tb,
            p_virtual, p_iter_loops, p_fastpath, p_messages, p_float_repr, p_long_names, p_builders, p_call_generic, p_classfunc, p_genflags, p_binding, p_ceval,
            p_slices, p_tstrings, p_nolocals, p_warm, p_dictset, p_dictprobe, p_inline_attrs]


NAMES_PRE = (
    "BUILTINS = __builtins__\n"
    "class L:\n"
    "    def __init__(self, mode):\n        self.d = {'a': 1, 'v': 2}\n        self.mode = mode\n"
    "    def __getitem__(self, k):\n"
    "        if self.mode == 'print' and len(k) < 3:\n            print('L get', k)\n"
    "        if k == 'v' and self.mode == 'raise':\n            raise ValueError('L ' + k)\n"
    "        if self.mode == 'mutate' and k == 'a':\n            self.d.pop('v', None)\n"
    "        return self.d[k]\n"
    "    def __setitem__(self, k, v):\n"
    "        if self.mode == 'raise' and k == 'v':\n            raise TypeError('L set ' + k)\n"
    "        self.d[k] = v * 2 if self.mode == 'mutate' and type(v) is int else v\n"
    "    def __delitem__(self, k):\n"
    "        if self.mode == 'raise':\n            raise ValueError('L del ' + k)\n"
    "        del self.d[k]\n"
    "    def keys(self):\n        return self.d.keys()\n"
    "NO = object()\n"
    "class GD(dict):\n"
    "    def __getitem__(self, k):\n        if len(k) < 3:\n            print('GD get', k)\n"
    "        w = dict.get(self, k, NO)\n        if w is NO:\n            raise KeyError(k)\n        return w\n"
    "    def __setitem__(self, k, v):\n        if len(k) < 3:\n            print('GD set', k)\n        dict.update(self, {k: v})\n"
    "    def __delitem__(self, k):\n        print('GD del', k)\n        dict.pop(self, k)\n"
    "class FS:\n    f = staticmethod(lambda: 'fake')\n    x = 'fx'\n"
    "SHADOW = lambda *a: (print('shadow', len(a)), FS)[1]\n"
    "class MD(dict):\n"
    "    def __missing__(self, k):\n        if len(k) < 3:\n            print('MD missing', k)\n        raise KeyError(k)\n"
    "class B:\n"
    "    def __init__(self, mode):\n        self.mode = mode\n"
    "    def __getitem__(self, k):\n"
    "        if k == 'magic':\n            return 42\n"
    "        if k == 'boom':\n            raise " + "ValueError('B boom')\n"
    "        if self.mode == 'print' and k in ('len', 'gx', 'zz', '__build_class__'):\n            print('B get', k)\n"
    "        return BUILTINS[k]\n"
)
NAMES_STMTS = ["print(a)", "print(v)", "print(gx)", "print(zz)", "print(len('ab'))", "print(magic)", "print(boom)",
               "a = 5\nprint(a)", "v = 6", "zz = 7\nprint(zz)", "del a", "del v", "del zz", "del gx", "gx = 8",
               "def f():\n    return gx\nprint(f())", "def f():\n    return magic\nprint(f())",
               "def f():\n    return len('abc')\nprint(f())", "def f():\n    return boom\nprint(f())",
               "def f():\n    global gx\n    del gx\nf()\nprint('deleted')",
               "def f():\n    global gy\n    gy = 1\n    del gy\n    del gy\nf()",
               "def f():\n    global gx\n    gx = 9\nf()",
               "print([a for q in (1,)])", "print(a, v, gx)",
               "gk = 4\nprint(gk)", "del gk", "del gq", "print(gk)",
               "def f():\n    global zz\n    del zz\nf()",
               # LOAD_BUILD_CLASS reads the builtins mapping; MAKE_FUNCTION takes __module__ from the
               # globals' storage and __builtins__ from the globals' '__builtins__' entry
               "class Q:\n    z = 1\nprint(Q.z, Q.__name__)",
               "def f():\n    'doc'\n    return 1\nprint(f.__doc__, f.__module__, type(f.__builtins__).__name__)",
               "__name__ = 'mm'\ndef f():\n    pass\nprint(f.__module__)",
               "def f():\n    x = 1\n    'not doc'\nprint(f.__doc__, f.__defaults__)",
               "class SA:\n    x = 5\n    def f(self):\n        return 'A'\nclass SB(SA):\n    def f(self):\n"
               "        return 'B' + super().f() + super(SB, self).f()\n    def g(self):\n        return super().x\n"
               "for _ in range(3):\n    print(SB().f(), SB().g())"]
NAMES_ANN = ["x: int = 3\nprint(x)", "y: str", "print(__annotations__['x'])", "a: int\nprint(a)",
             "v: 'q' = 4\nprint(v)"]


def p_names(r):
    """A `names` case: `exec(inner, NS_G, NS_L)` after `setup`, then `post`. Locals that are a
    mapping class which prints, raises or mutates; globals that are a dict, a dict subclass whose
    `__getitem__`/`__setitem__`/`__delitem__` print (LOAD_GLOBAL calls `__getitem__`, LOAD_NAME and
    DELETE_GLOBAL use the dict storage) or one with `__missing__`, or a frozendict copy of the dict
    (`frozen`: STORE_GLOBAL and DELETE_GLOBAL raise TypeError, LOAD_GLOBAL and LOAD_NAME read it, a
    frozendict as locals refuses STORE_NAME); builtins that are the dict or a mapping class that
    answers, raises or prints. `LOAD_NAME`, `STORE_NAME`, `DELETE_NAME`, `LOAD_GLOBAL`, `STORE_GLOBAL`
    and `DELETE_GLOBAL` through `_PyEval_LoadName`, `_PyEval_LoadGlobalStackRef`, `PyDict_SetItem`
    and `PyDict_Pop`. Returns the three sources and `frozen`."""
    g = r.choice(["{", "GD(", "MD("])
    frozen = g == "{" and r.random() < 0.5
    b = r.choice(["BUILTINS", "BUILTINS", "B('plain')", "B('print')"])
    # a `super` in the globals that the compiler cannot see: LOAD_SUPER_ATTR calls it
    shadow = ", 'super': SHADOW" if r.random() < 0.25 else ""
    d = f"{{'gx': 'G', 'gk': 'K', '__builtins__': {b}{shadow}}}"
    setup = NAMES_PRE + "NS_G = " + (d if g == "{" else g + d + ")") + "\n"
    lk = r.random()
    if lk < 0.6:
        setup += f"NS_L = L({r.choice(['plain', 'print', 'raise', 'mutate'])!r})\n"
    elif lk < 0.8:
        setup += "NS_L = {'a': 1, 'v': 2}\n"
    # `gk` and `gq` are declared global for the whole module: STORE_GLOBAL, DELETE_GLOBAL and
    # LOAD_GLOBAL at module level
    # `future`: the inner code is compiled with `from __future__ import annotations`, so annotations
    # at its top level run SETUP_ANNOTATIONS on the locals mapping and store into `__annotations__`
    future = r.random() < 0.3
    pool = NAMES_STMTS + (NAMES_ANN * 3 if future else [])
    inner = "global gk, gq\n" + "\n".join(guarded(r.choice(pool)) for _ in range(r.randint(1, 4)))
    post = ("def items(m):\n    d = m.d if type(m) is L else m\n"
            "    return sorted((k, w) for k, w in d.items() if type(w) in (int, str))\n"
            "print(items(NS_G))\n" + ("print(items(NS_L))\n" if lk < 0.8 else ""))
    return setup, inner, post, frozen, future


ANN_FLAG = __import__("__future__").annotations.compiler_flag


def enc_const(c, table):
    if c is None:
        return ["n"]
    if c is Ellipsis:
        return ["e"]
    if c is True:
        return ["t"]
    if c is False:
        return ["F"]
    if isinstance(c, int):
        return ["i", str(c)]
    if isinstance(c, float):
        return ["f", str(struct.unpack("<Q", struct.pack("<d", c))[0])]
    if isinstance(c, str):
        return ["s", c]
    if isinstance(c, bytes):
        return ["b", list(c)]
    if isinstance(c, tuple):
        return ["T", [enc_const(x, table) for x in c]]
    if isinstance(c, frozenset):
        return ["Z", [enc_const(x, table) for x in c]]
    if isinstance(c, slice):
        return ["S", [enc_const(c.start, table), enc_const(c.stop, table), enc_const(c.step, table)]]
    if isinstance(c, types.CodeType):
        return ["c", dump(c, table)]
    raise TypeError(type(c))


def dump(co, table):
    idx = len(table)
    table.append(None)
    names = []
    n = 0
    while True:
        try:
            names.append(co._varname_from_oparg(n))
            n += 1
        except (IndexError, ValueError):
            break
    table[idx] = dict(name=co.co_name, qualname=co.co_qualname, flags=co.co_flags, argcount=co.co_argcount,
                      posonly=co.co_posonlyargcount, kwonly=co.co_kwonlyargcount, nlocalsplus=n,
                      ncellvars=len(co.co_cellvars), nfreevars=len(co.co_freevars), stacksize=co.co_stacksize,
                      consts=[enc_const(c, table) for c in co.co_consts], names=list(co.co_names),
                      localsplus=names, code=list(co.co_code), exctable=list(co.co_exceptiontable), index=idx)
    return idx


def mark_iterable_coroutines(co):
    """Set `CO_ITERABLE_COROUTINE` on every function named `itercoro_*`, as `types.coroutine`
    does: these programs cannot import. Both sides run the marked code."""
    consts = tuple(mark_iterable_coroutines(c) if isinstance(c, types.CodeType) else c for c in co.co_consts)
    flags = co.co_flags | 0x100 if co.co_name.startswith("itercoro_") else co.co_flags
    # `flags_<hex>_*`: the generator flags (CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR) set
    # to exactly <hex>, as `code.replace(co_flags=...)` can
    if co.co_name.startswith("flags_"):
        flags = (flags & ~0x2a0) | int(co.co_name.split("_")[1], 16)
    # `NUL_` in a variable or global name becomes a NUL character, as `code.replace` can: the
    # `'%s'` of `_PyEval_FormatExcCheckArg` stops there, `.name` keeps the whole name
    nul = lambda ns: tuple(n.replace("NUL_", "\x00") for n in ns)
    code = co.co_code
    # `badconv_<n>_*`: conversion n in every BUILD_INTERPOLATION; `nolocals_*`: STORE_GLOBAL and
    # DELETE_GLOBAL become STORE_NAME and DELETE_NAME (same oparg, neither has a cache)
    if co.co_name.startswith("badconv_") or co.co_name.startswith("nolocals_"):
        b = bytearray(code)
        op = dis.opmap
        for i in range(0, len(b), 2):
            if co.co_name.startswith("badconv_") and b[i] == op["BUILD_INTERPOLATION"]:
                b[i + 1] = (int(co.co_name.split("_")[1]) << 2) | (b[i + 1] & 3)
            if co.co_name.startswith("nolocals_"):
                if b[i] == op["STORE_GLOBAL"]:
                    b[i] = op["STORE_NAME"]
                elif b[i] == op["DELETE_GLOBAL"]:
                    b[i] = op["DELETE_NAME"]
        code = bytes(b)
    return co.replace(co_code=code, co_consts=consts, co_flags=flags, co_varnames=nul(co.co_varnames),
                      co_cellvars=nul(co.co_cellvars), co_freevars=nul(co.co_freevars), co_names=nul(co.co_names))


def gen_names_case(rng):
    *srcs, frozen, future = p_names(rng)
    table = []
    idx = []
    for i, src in enumerate(srcs):
        co = mark_iterable_coroutines(compile(src, "<prog>", "exec", ANN_FLAG if future and i == 1 else 0, True))
        idx.append(dump(co, table))
    return dict(mod="bytecode", fn="names", codes=table, setup=idx[0], inner=idx[1], post=idx[2], srcs=list(srcs),
                frozen=frozen, future=future, family="p_names")


def gen_case(rng):
    if os.environ.get("BYTECODE_FAMILIES", "") in ("", "p_names") and rng.random() < (
            1.0 if os.environ.get("BYTECODE_FAMILIES") == "p_names" else 0.08):
        return gen_names_case(rng)
    # `BYTECODE_FAMILIES=p_agen,p_calls` draws from those families only (for debugging a family)
    only = [f for f in FAMILIES if f.__name__ in os.environ.get("BYTECODE_FAMILIES", "").split(",")]
    fam = rng.choice(only or FAMILIES)
    src = fam(rng)
    try:
        import warnings
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            co = mark_iterable_coroutines(compile(src, "<prog>", "exec"))
    except SyntaxError:
        exclude("syntax-error")
        return None
    table = []
    main_idx = dump(co, table)
    fn = "quick" if rng.random() < 0.5 else "run"
    case = dict(mod="bytecode", fn=fn, codes=table, main=main_idx, src=src, family=fam.__name__)
    if fam.__name__ in ALT_FAMILIES:
        case["keys_reuse_alt"] = True
    return case


def run_names(case):
    import warnings
    buf = io.StringIO()
    exc = None
    g = {"__name__": "__main__"}
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        setup, inner, post = (mark_iterable_coroutines(compile(
            s, "<prog>", "exec", ANN_FLAG if case.get("future") and i == 1 else 0, True))
            for i, s in enumerate(case["srcs"]))
        with contextlib.redirect_stdout(buf):
            try:
                exec(setup, g)
                ng = g.get("NS_G", g)
                if case.get("frozen"):
                    ng = frozendict(ng)
                nl = g.get("NS_L", ng)
                try:
                    exec(inner, ng, nl)
                except BaseException as e:
                    print("!exc", type(e).__name__, e)
                exec(post, g)
            except BaseException as e:
                exc = [type(e).__name__, str(e)]
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter("ignore")
        g.clear()
        gc.collect(1)
    return {"ok": {"out": buf.getvalue(), "exc": exc}}


def run_python(case):
    if case["fn"] == "names":
        return run_names(case)
    import warnings
    buf = io.StringIO()
    exc = None
    g = {"__name__": "__main__"}
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        co = mark_iterable_coroutines(compile(case["src"], "<prog>", "exec"))
        with contextlib.redirect_stdout(buf):
            try:
                exec(co, g)
            except BaseException as e:
                exc = [type(e).__name__, str(e)]
    # Finalizers of objects still alive at the end are not part of the program's
    # output, and must not run during a later case.
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter("ignore")
        g.clear()
        e = None
        gc.collect(1)
    return {"ok": {"out": buf.getvalue(), "exc": exc}}


if __name__ == "__main__":
    atexit.register(lambda: print("excluded", dict(sorted(EXCLUDED.items())), "allocator", dict(ALT_USED)))
    main(gen_case, run_python)
