"""Comparison, hash, repr and the keys of constants of code objects, Objects/codeobject.c: lean/PyLean/CoreLibs/Ckc against real code objects.

Two code objects are made with code.replace(), the second mostly as the first with at most one change. Hashes of the parts are asked for here and go with the case, because the hash of a str is another one in each process."""

import importlib.util
import os
import struct
import subprocess
import sys
import sysconfig
import tempfile
from opcode import _inline_cache_entries, opmap
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_ckc_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, str(Path(__file__).with_name("corelibs_ckc_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_ckc_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
SYM = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", os.path.realpath(sys.executable)], check=True, capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
shim.setup(SYM["PyCode_Addr2Line"])
CACHES = [[opmap[n], k] for n, k in _inline_cache_entries.items() if n in opmap]
OPS = [opmap[n] for n in ("NOP", "POP_TOP", "LOAD_FAST", "LOAD_CONST", "RETURN_VALUE", "TO_BOOL", "BINARY_OP", "LOAD_ATTR", "CALL", "LOAD_GLOBAL")]
log = []
COUNT = {}


def base():
    pass


BASE = base.__code__.replace(co_consts=(), co_names=(), co_linetable=b"", co_exceptiontable=b"")
ERR = ValueError("E")


class Own(str):
    def __eq__(self, other):
        log.append("eq %s %s" % (self.word, getattr(other, "word", None) or "str " + str(other)))
        if self.word.split()[2] == "raise":
            raise ERR
        return self.word.split()[2] == "yes"

    def __hash__(self):
        log.append("hash " + self.word)
        if self.word.split()[3] == "raise":
            raise ERR
        return int(self.word.split()[3])


class Pair(tuple):
    pass


class Real(float):
    pass


NANS = [float("nan"), struct.unpack("<d", struct.pack("<Q", 2**64 - 1))[0]]
OTHERS = [[], [1], {}, Pair((1, 2)), Pair((1, 2)), Real(-0.0), Real(1.0), object(), range(3)]


CODES = [BASE, BASE.replace(co_firstlineno=77), BASE.replace(co_consts=(1,)), BASE.replace(co_consts=(True,))]


def dbl(s):
    return struct.unpack("<d", struct.pack("<Q", int(s)))[0]


def build(c):
    k, t = c[0], c[1]
    if t and t.startswith("code "):
        # A code object of its own, equal to the one in the list
        return CODES[int(t.split()[1])].replace()
    if k in ("one", "typed"):
        return eval(t.split(" ", 1)[1])
    if k == "float":
        return NANS[int(t.split()[1])] if t.startswith("nan") else dbl(c[2])
    if k == "complex":
        return complex(dbl(c[2]), dbl(c[3]))
    if k == "tuple":
        return tuple(map(build, c[2]))
    if k == "fset":
        return frozenset(map(build, c[2]))
    if k == "slice":
        return slice(*map(build, c[2:]))
    return OTHERS[int(t.split()[1])]


def show(o):
    """The text of a constant, as gen_const() gives it"""
    for i, x in enumerate(OTHERS):
        if o is x:
            return "other %d" % i
    for i, x in enumerate(NANS):
        if o is x:
            return "nan %d" % i
    if type(o) is type(BASE):
        return "code %d" % CODES.index(o)
    if type(o) is tuple:
        return "tuple (%s)" % ", ".join(map(show, o))
    if type(o) is frozenset:
        return "frozenset (%s)" % ", ".join(sorted(map(show, o)))
    if type(o) is slice:
        return "slice (%s, %s, %s)" % (show(o.start), show(o.stop), show(o.step))
    return "%s %r" % (type(o).__name__, o)


def show_key(k, op=None):
    if type(k) is not tuple:
        assert op is None or k is op
        return "same " + show(k)
    x, o = k[:2]
    assert op is None or o is op
    if isinstance(x, type):
        assert x is type(o) and len(k) < 4
        return "typed %s %s" % (show(o), k[2] if len(k) == 3 else "-")
    assert len(k) == 2
    if type(x) is tuple:
        return "tuple [%s] %s" % (", ".join(show_key(a, b) for a, b in zip(x, o, strict=True)), show(o))
    if type(x) is frozenset:
        return "frozenset [%s] %s" % (", ".join(sorted(map(show_key, x))), show(o))
    if type(x) is slice:
        return "slice [%s, %s, %s] %s" % (show_key(x.start, o.start), show_key(x.stop, o.stop), show_key(x.step, o.step), show(o))
    assert x == id(o)
    return "id " + show(o)


def make(c):
    if c["name"].startswith("own "):
        name = Own("own")
        name.word = c["name"]
    else:
        name = c["name"][4:]
    return BASE.replace(co_name=name, co_consts=build(c["consts"]), co_names=eval(c["names"]), co_varnames=eval(c["locals"]), co_nlocals=len(eval(c["locals"])), co_linetable=eval(c["linetable"]), co_exceptiontable=eval(c["exceptiontable"]),
                        co_argcount=int(c["argcount"]), co_posonlyargcount=int(c["posonly"]), co_kwonlyargcount=int(c["kwonly"]), co_flags=int(c["flags"]), co_firstlineno=int(c["line"]), co_code=bytes(x for u in c["units"] for x in u))


def told(f):
    log.clear()
    try:
        r = f()
    except ValueError as e:
        assert e is ERR
        r = "raise E"
    except TypeError as e:
        r = "TypeError: %s" % e
    return "%s [%s]" % (r, ", ".join(log))


def run_python(case):
    a, b = make(case["a"]), make(case["b"])
    out = [told(lambda: getattr(type(a), m)(a, b)) for m in ("__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__")]
    key = "== " + out[2].split()[0]
    COUNT[key] = COUNT.get(key, 0) + 1
    out.append(told(lambda: type(a).__eq__(a, a)))
    out.append(told(lambda: type(a).__eq__(a, 5)))
    for c in (a, b):
        out.append(told(lambda: hash(c)))
        out.append(show_key(shim.key(c.co_consts, SYM["_PyCode_ConstantKey"])))
    r = a.replace(co_name=case["reprname"], co_filename=case["file"])
    out.append(repr(r).replace(hex(id(r)), "ADDR"))
    texts = [shim.nofile(r, i).replace(hex(id(r)), "ADDR") for i in (0, 1)]
    assert texts[0] == texts[1]
    out.append(texts[0])
    return {"ok": out}


ZERO, MINUS = "0", str(2**63)


def gen_const(rng, depth=2, hashable=False):
    q = rng.random()
    if q < 0.25 or depth == 0 and q < 0.6:
        if rng.random() < 0.1:
            return ["one", "code %d" % rng.randrange(len(CODES))]
        v = rng.choice([None, ..., 0, 1, -1, 2, 2**70, "", "a", "0", "1"])
        c = ["one", None]
    elif q < 0.4 or depth == 0 and q < 0.75:
        v = rng.choice([True, False, True, False, b"", b"a"])
        c = ["typed", None]
    elif q < 0.55 or depth == 0:
        bits = rng.choice([ZERO, MINUS, ZERO, MINUS, str(0x3FF0000000000000), str(0x7FF0000000000000), "1", str(2**63 + 1)])
        if rng.random() < 0.1:
            i = rng.randrange(2)
            return ["float", "nan %d" % i, str(struct.unpack("<Q", struct.pack("<d", NANS[i]))[0])]
        v = dbl(bits)
        c = ["float", None, bits]
    elif q < 0.65:
        c = ["complex", None, rng.choice([ZERO, MINUS, str(0x3FF0000000000000)]), rng.choice([ZERO, MINUS, str(0x3FF0000000000000)])]
        v = build(c)
    elif q < 0.8:
        c = ["tuple", None, [gen_const(rng, depth - 1, hashable) for _ in range(rng.randrange(4))]]
        v = build(c)
    elif q < 0.88:
        items = [gen_const(rng, depth - 1, True) for _ in range(rng.randrange(4))]
        # Items that are equal are one item; the first of them stays.
        kept = []
        for i in items:
            if not any(build(i) == build(k) or i == k for k in kept):
                kept.append(i)
        c = ["fset", None, kept]
        v = build(c)
    elif q < 0.95 or hashable:
        c = ["slice", None] + [gen_const(rng, 0, hashable) for _ in range(3)]
        v = build(c)
    else:
        i = rng.randrange(len(OTHERS))
        return ["other", "other %d" % i]
    c[1] = show(v)
    return c


def top(items):
    c = ["tuple", None, items]
    c[1] = show(build(c))
    return c


def twin(rng, c):
    """An item that is easily taken for c"""
    t = c[1]
    near = {"int 0": ["bool False", "float"], "int 1": ["bool True"], "bool True": ["int 1"], "bool False": ["int 0"], "float 0.0": ["float"], "float -0.0": ["float"]}
    if t == "int 0" and rng.random() < 0.5 or t == "float -0.0":
        return ["float", "float 0.0", ZERO]
    if t == "float 0.0":
        return ["float", "float -0.0", MINUS]
    if t in ("code 2", "code 3"):
        return ["one", {"code 2": "code 3", "code 3": "code 2"}[t]]
    if t in near:
        w = near[t][0]
        return ["typed" if w.startswith("bool") else "one", w]
    if c[0] == "complex":
        d = [c[0], None, c[2] if rng.random() < 0.5 else {ZERO: MINUS, MINUS: ZERO}.get(c[2], c[2]), {ZERO: MINUS, MINUS: ZERO}.get(c[3], c[3])]
        d[1] = show(build(d))
        return d
    if c[0] == "tuple" and c[2]:
        i = rng.randrange(len(c[2]))
        return top(c[2][:i] + [twin(rng, c[2][i])] + c[2][i + 1:])
    return gen_const(rng)


def gen_units(rng):
    out = []
    for _ in range(rng.randrange(1, 5)):
        op = rng.choice(OPS)
        out.append([op, rng.choice([0, 1, 255])])
        out += [[rng.choice([0, 0, 3]), rng.choice([0, 7])] for _ in range(dict(map(tuple, CACHES)).get(op, 0))]
    return out


def gen_name(rng):
    if rng.random() < 0.15:
        return "own %d %s %s" % (rng.randrange(9), rng.choice(["yes", "yes", "yes", "no", "raise"]), rng.choice(["5", "-2", "raise"]))
    return "str " + rng.choice(["f", "g", "", "\u00e9"])


FIELD = {
    "name": gen_name,
    "names": lambda rng: repr(tuple(rng.choice([[], ["a"], ["a", "b"], ["b"]]))),
    "locals": lambda rng: repr(tuple(rng.choice([["x", "y", "z", "u"], ["x", "y", "z", "w"], ["x", "y", "z", "u", "v"]]))),
    "linetable": lambda rng: repr(rng.choice([b"", b"\x80\x00", b"\xf8"])),
    "exceptiontable": lambda rng: repr(rng.choice([b"", b"\x01", b"\x00"])),
    "argcount": lambda rng: rng.choice(["2", "1"]),
    "posonly": lambda rng: rng.choice(["0", "1"]),
    "kwonly": lambda rng: rng.choice(["0", "1"]),
    "flags": lambda rng: rng.choice(["0", "3", "67108864", "64"]),
    "line": lambda rng: rng.choice(["0", "1", "7", "2147483647"]),
    "units": gen_units,
    "consts": lambda rng: top([gen_const(rng) for _ in range(rng.randrange(4))]),
}


def hashes(c):
    out = []
    for k in ("name", "consts", "names", "locals", "linetable", "exceptiontable"):
        w = c[k]
        if k == "consts":
            w, v = w[1], build(w)
        elif w.startswith("own "):
            out.append([w, "raise E" if w.split()[3] == "raise" else w.split()[3]])
            continue
        else:
            v = w[4:] if k == "name" else eval(w)
        try:
            out.append([w, str(hash(v))])
        except TypeError as e:
            out.append([w, "TypeError: %s" % e])
    return out


def gen_case(rng):
    a = {k: f(rng) for k, f in FIELD.items()}
    b = dict(a)
    q = rng.random()
    if q < 0.35:
        pass
    elif q < 0.7:
        items = list(a["consts"][2]) or [["one", "int 1"]]
        i = rng.randrange(len(items))
        items[i] = twin(rng, items[i])
        b["consts"] = top(items)
    elif q < 0.8:
        # Other cache entries, the same instructions
        width, units, i = dict(map(tuple, CACHES)), [list(u) for u in a["units"]], 0
        while i < len(units):
            n = width.get(units[i][0], 0)
            for k in range(i + 1, i + 1 + n):
                units[k] = [0, rng.choice([0, 9])]
            i += 1 + n
        b["units"] = units
    else:
        k = rng.choice(list(FIELD))
        b[k] = FIELD[k](rng)
    if b["name"].startswith("own "):
        # The number says which object it is, and the names of the two code objects are two.
        w = b["name"].split()
        b["name"] = " ".join([w[0], str(int(w[1]) + 10)] + w[2:])
    return {"mod": "corelibs", "fn": "ckc.run", "a": a, "b": b, "caches": CACHES, "hashes": hashes(a) + hashes(b), "reprname": rng.choice(["f", "", "<lambda>", "\u00e9", "%s"]), "file": rng.choice(["a.py", "", "<stdin>", 'q"x', "%d"])}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print(COUNT)
