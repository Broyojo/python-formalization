"""Names of a code object before it is made, and the check of its parts, Objects/codeobject.c: lean/PyLean/CoreLibs/Cin against the C functions.

A case is a string, a tuple of names, or a struct _PyCodeConstructor. The objects of a tuple are told to the model with their sort; the objects in the answer are compared by identity."""

import sys

import common
from corelibs_cln import SRC, build

shim = build("corelibs_cln_shim")
COUNT = {}
RESULT = {}


class Sub(str):
    pass


class Sub2(Sub):
    def __str__(self):
        return "other"


class Meta(type):
    pass


Long = type("N" * 600, (), {})
Wide = type("x" + "é" * 300, (), {})
NO = [1, None, b"a", 2.5, (), ["a"], str, Long(), Wide(), Meta("K", (), {})(), object()]
TEXTS = ["a", "b1", "_x", "", "a b", "é", "a.b", "A_9", "日本", "x" * 40, "-", "\0", "a\n", "{", "`", "@", "[", "/", ":"]
serial = [0]


def item(rng):
    r = rng.random()
    if r < 0.6:
        t = rng.choice(TEXTS)
        if rng.random() < 0.5:
            serial[0] += 1
            t += "%d_%d" % (serial[0], rng.randrange(9))
        return "".join(list(t))
    if r < 0.9:
        return rng.choice([Sub, Sub2])(rng.choice(TEXTS))
    return rng.choice(NO)


def gen_case(rng):
    fn = rng.choice(["should", "names", "names", "strings", "strings", "validate", "validate"])
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    c = {"mod": "corelibs", "fn": "cin." + fn}
    if fn == "should":
        t = "".join(rng.choice(["a", "z", "A", "Z", "0", "9", "_", "m", "é", " ", "/", ":", "@", "[", "`", "{", "\x7f", "\x80", "ÿ", "Ā", "\0", "😀"][:rng.choice([8, 8, 8, 22])]) for _ in range(rng.choice([0, 1, 2, 5, 20])))
        c["t"] = t
        r = shim.should(t)
        n[1] += r
        RESULT[id(c)] = {"ok": [str(r)]}
        return c
    if fn == "validate":
        kinds = bytes(rng.choice([0x20, 0x26, 0x26, 0x66, 0x40, 0x80, 0x2A, 0x30]) for _ in range(rng.choice([0, 1, 2, 4, 7, 9])))
        nl = len(kinds) + rng.choice([0, 0, 0, 0, 0, 0, 0, 0, 1, -1])
        i = lambda *v: rng.choice([0, 1, 2] * 6 + list(v))
        args = i(3, 4, -1, 2**31 - 1)
        nums = [args, rng.choice([0, 0, 0, args, args + 1, -1]) if args < 2**31 - 1 else 0, i(3, -1, 2**31 - 1, -(2**31)), i(-1, 2**31 - 1), rng.choice([0, 3, 3, 4, 7, 8, 11, 12, 15, 2**31 - 1, -1, 64])]
        objs = [b"\x80\0" * rng.choice([0, 1, 3]) + rng.choice([b"", b"", b"", b"", b"", b"x"]), (), (), ("a",) * max(nl, 0), kinds, "f", "q", "n", b"", b""]
        good = [b"", (), (), (), b"", "", "", "", b"", b""]
        slots = []
        for k in range(10):
            r = rng.random()
            if r < 0.01:
                objs[k] = shim.NULL
                slots.append("null")
            elif r < 0.02:
                objs[k] = rng.choice([1, None, bytearray(b"ab"), ["a"]])
                slots.append("wrong")
            else:
                if r < 0.1:
                    objs[k] = type("S", (type(good[k]),), {})(objs[k])
                slots.append("good")
        c.update(nums=nums, slots=slots, size=len(objs[0]) if slots[0] == "good" else 0, even=slots[0] != "good" or shim.even(objs[0]), lnames=len(objs[3]) if slots[3] == "good" else 0, kinds=list(kinds), file=str(SRC / "Objects/codeobject.c"))
        try:
            r = str(shim.validate(tuple(nums), tuple(objs)))
            n[1] += 1
        except Exception as e:
            r = "%s: %s" % (type(e).__name__, e)
        RESULT[id(c)] = {"ok": [r]}
        return c
    items = tuple(item(rng) for _ in range(rng.choice([0, 1, 2, 3, 6])))
    null = fn == "strings" and rng.random() < 0.1 and len(items) > 0
    c["items"] = [{"s": "exact" if type(x) is str else "sub" if isinstance(x, str) else "other", "t": type(x).__name__} for x in items]
    if fn == "names":
        # What asks for memory: the tuple, unless it is the empty one, and each copy of a text that is not empty. With a wrong item no memory is refused behind it, since the text of the TypeError needs some too.
        first = next((k for k, x in enumerate(items) if not isinstance(x, str)), len(items))
        asks = (len(items) > 0) + sum(type(x) is not str and len(x) > 0 for x in items[:first])
        c["empty"] = [isinstance(x, str) and len(x) == 0 for x in items]
        c["nomem"] = nomem = rng.randrange(asks) if asks and rng.random() < 0.3 else -1
        try:
            t = shim.copy(items, nomem)
            n[1] += 1
            assert type(t) is tuple and len(t) == len(items)
            out = ["same" if x is y else "copy" if type(y) is str and y == str.__str__(x) else "?" for x, y in zip(items, t)] + ["new" if t is not items else "the same tuple"]
        except (TypeError, MemoryError) as e:
            out = ["%s: %s" % (type(e).__name__, e)]
        if items == ():
            out = out[:-1] + ["new"] if out[-1] == "the same tuple" else out
        RESULT[id(c)] = {"ok": out}
        return c
    t = list(items)
    if rng.random() < 0.1 and t:
        k = rng.randrange(len(t))
        t[k] = shim.NULL
        c["items"][k] = None
    # Some texts have a str that stands for them already; the texts with a number in them are new, and have none else.
    objs, known = [], {}

    def label(x):
        for k, y in enumerate(objs):
            if x is y:
                return k
        objs.append(x)
        return len(objs) - 1

    for x in t:
        if type(x) is str and x not in known and (rng.random() < 0.5 or x in TEXTS):
            known[x] = label(sys.intern("".join(list(x))))
    c["known"] = [{"v": k, "id": v} for k, v in known.items()]
    for x, d in zip(t, c["items"]):
        if d is not None:
            d["id"] = label(x)
            d["v"] = x if type(x) is str else ""
    after, err = shim.strings(t)
    n[1] += err is None
    RESULT[id(c)] = {"ok": ["0" if err is None else "%s: %s" % (type(err).__name__, err)] + ["NULL" if y is shim.NULL else str(label(y)) for y in after]}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
