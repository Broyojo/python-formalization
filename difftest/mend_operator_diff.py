"""Differential test of the tables of lean/PyLean/CoreLibs/Operator/Table.lean: which operator each function of `operator` and
`_operator` is.

Usage: python3 difftest/mend_operator_diff.py [--cases N] [--seed S]

Every function of the tables is called, the Python ones from a copy of Lib/operator.py that was imported without `_operator`. An operand is
an int or an instance of a class. A class has scripted methods, usually for most of the operators at once, and each one says in its result or
in its exception which method of which class it is and what its operands were, so that a function that runs the method of another operator
gives another answer. Class names have up to 300 bytes, because the texts of the TypeErrors cut them. The second class is unrelated, the same or a subclass that defines some of the methods again.
"""

import _operator
import random

import common
from test.support import import_helper

PY = import_helper.import_fresh_module("operator", blocked=["_operator"])
BIN = {"and_": "and", "floordiv": "floordiv", "lshift": "lshift", "mod": "mod", "matmul": "matmul", "or_": "or", "rshift": "rshift",
       "sub": "sub", "truediv": "truediv", "xor": "xor"}
INP = {"i" + v: v for v in BIN.values()}
UN = {"abs": "abs", "inv": "invert", "neg": "neg", "pos": "pos"}
CMP = ["lt", "le", "eq", "ne", "ge", "gt"]
NAMES = [*BIN, *INP, *UN, *CMP]
C_NAMES = [f"_operator_{n}_impl" for n in [*BIN, *INP, *CMP]] + [f"_operator_{n}" for n in ["neg", "pos", "abs", "inv", "invert"]]
METHODS = [f"__{p}{v}__" for v in BIN.values() for p in ("", "r", "i")] + [f"__{v}__" for v in UN.values()] + [f"__{c}__" for c in CMP]
assert "pow" not in NAMES and len(NAMES) == 30 and len(C_NAMES) == 31


def related(name):
    """The methods that have to do with the function, so that they can be made to give way more often."""
    n = name.removeprefix("_operator_").removesuffix("_impl")
    v = BIN.get(n) or INP.get(n)
    if v:
        return [f"__{v}__", f"__r{v}__", f"__i{v}__"]
    if n in CMP:
        return [f"__{n}__", "__%s__" % {"lt": "gt", "gt": "lt", "le": "ge", "ge": "le"}.get(n, n), "__eq__"]
    return [f"__{UN.get(n, n)}__"]


def script(rng, owner, name, dense):
    out = {}
    for m in METHODS:
        if rng.random() < dense:
            out[m] = [owner, "val"]
    for m in related(name):
        out.pop(m, None)
        k = rng.choice(["val", "val", "ni", "ni", "raise", "none", None, None])
        if k:
            out[m] = [owner, k]
    return out


def class_name(rng):
    """Short, or near the 100 and 200 bytes at which the texts cut a name, with characters of 1 to 4 bytes, one of them often at the cut."""
    if rng.random() < .4:
        return rng.choice(["A", "B", "é", "Klass", "x.y", "a'b", "", " "])
    size = rng.choice([98, 99, 100, 101, 102, 103, 198, 199, 200, 201, 202, 203, 300])
    kind = rng.choice(["a", "é", "€", "\U0001f40d", "mix", "mix"])
    out, n = "", 0
    while n < size:
        c = rng.choice("ab_é€\U0001f40d\ufffd\u0301") if kind == "mix" else kind if n + len(kind.encode()) <= size else "a"
        out, n = out + c, n + len(c.encode())
    return "z" * rng.choice([0, 0, 1, 2, 3]) + out


def gen(rng):
    name = rng.choice(NAMES + C_NAMES)
    case = {"mod": "corelibs", "fn": "operator.table", "name": name, "identical": False, "rel": "other", "x": "a", "y": "b", "a": None,
            "b": None, "na": class_name(rng), "nb": class_name(rng)}
    kinds = rng.choice(["cc", "cc", "cc", "cc", "ic", "ci", "ii"])
    dense = rng.choice([0, .5, 1])
    if kinds[0] == "c":
        case["a"] = script(rng, "A", name, dense)
    else:
        case["x"] = str(rng.choice([0, 1, -1, 2, 3, rng.randrange(-50, 50), rng.randrange(-2**70, 2**70)]))
    if kinds[1] == "c":
        case["b"] = script(rng, "B", name, dense)
    else:
        case["y"] = str(rng.randint(1, 2) if "truediv" in name else rng.choice([1, 2, 3, rng.randrange(1, 60)]))
    if "truediv" in name and kinds == "ii":
        case["x"] = str(rng.randrange(-50, 50))
    if kinds == "ii":
        case["rel"] = "same"
    if kinds == "cc":
        case["rel"] = rng.choice(["other", "sub", "same"])
        if case["rel"] == "sub":
            case["b"] = case["a"] | {m: v for m, v in case["b"].items() if rng.random() < .6}
        if case["rel"] == "same":
            case["b"] = case["a"]
            if rng.random() < .4:
                case["identical"], case["y"] = True, "a"
    return case


def method(owner, name, kind):
    if kind == "none":
        return None

    def f(self, *other):
        s = f"{owner}.{name}({','.join(map(str, (self, *other)))})"
        if kind == "raise":
            raise ValueError(s)
        return NotImplemented if kind == "ni" else s
    return f


def make(cls, name, bases, script):
    # a method that the subclass inherits is not put into its dict
    ns = {m: method(o, m, k) for m, (o, k) in script.items() if o == cls}
    return type(name, bases, ns | {"__str__": lambda self: self.n, "__hash__": None})


def run_python(case):
    a, b = case["a"], case["b"]
    A = None if a is None else make("A", case["na"], (), a)
    if A is None:
        x = int(case["x"])
    else:
        x = A()
        x.n = case["x"]
    if b is None:
        y = int(case["y"])
    elif case["identical"]:
        y = x
    else:
        B = {"same": lambda: A, "sub": lambda: make("B", case["nb"], (A,), b), "other": lambda: make("B", case["nb"], (), b)}[case["rel"]]()
        y = B()
        y.n = case["y"]
    name = case["name"]
    f = getattr(_operator, name[10:].removesuffix("_impl")) if name.startswith("_operator_") else getattr(PY, name)
    assert (type(f).__name__ == "function") == (not name.startswith("_operator_"))
    unary = name in UN or name in C_NAMES[-5:]
    return common.py_result(lambda: str(f(x) if unary else f(x, y)))


if __name__ == "__main__":
    common.main(gen, run_python)
