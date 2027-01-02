"""Python/suggestions.c: lean/PyLean/CoreLibs/Sug against the C functions.

corelibs_sug_shim.c compiles the file as a whole. The names are real strings; the objects are told apart by identity. What is compared: the answer, or the exception, and the calls in their order."""

import common
from corelibs_cln import build

shim = build("corelibs_sug_shim")
COUNT = {}
WORDS = ["foo", "Foo", "FOO", "bar", "name", "names", "Name", "nmae", "eman", "value", "self", "length", "lenght", "index", "indent", "__init__", "__int__", "x", "X", "y", "", "a_b", "A_B", "AB", "ab", "aB", "é", "É", "naïve", "naive", "日本", "日木", "𝔘", "@", "`", "[", "{", "\x00", " ", "p" * 41, "P" * 40, "q" * 39]
ALPHA = "abcxyzABCXYZ_09@`[{é日"


def text(rng, n):
    return "".join(rng.choice(ALPHA) for _ in range(n))


def near(rng, s):
    """A text made from s by some changes"""
    s = list(s)
    for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 3, 5])):
        k = rng.randrange(5)
        i = rng.randrange(len(s) + 1)
        if k == 0:
            s.insert(i, rng.choice(ALPHA))
        elif k == 1 and s:
            del s[i % len(s)]
        elif k == 2 and s:
            s[i % len(s)] = rng.choice(ALPHA)
        elif k == 3 and s:
            s[i % len(s)] = s[i % len(s)].swapcase()[:1]
        elif s:
            j = rng.randrange(len(s))
            i %= len(s)
            s[i], s[j] = s[j], s[i]
    return "".join(s)


def word(rng):
    k = rng.randrange(12)
    if k < 7:
        return rng.choice(WORDS)
    if k < 11:
        return text(rng, rng.choice([1, 2, 3, 4, 5, 6, 8, 12, 20]))
    return text(rng, rng.choice([38, 39, 40, 41, 42, 60, 100, 130]))


def codes(s):
    return [ord(c) for c in s]


def gen_case(rng):
    k = rng.randrange(20)
    if k == 0:
        a = rng.randrange(256)
        return dict(mod="corelibs", fn="sug.sub", a=a, b=rng.choice([a, a ^ 32, a ^ 64, a ^ 96, a ^ 128, rng.randrange(256), rng.choice(b"AZaz@[`{")]))
    if k < 6:
        a = word(rng).encode()
        b = rng.choice([near(rng, a.decode()).encode(), near(rng, a.decode()).encode(), word(rng).encode(), bytes(rng.randrange(256) for _ in range(rng.randrange(6)))])
        same = rng.random() < .05
        m = rng.choice([0, 1, 2, 3, 4, 5, 6, 8, 12, 20, 80, 200, 2**63 - 2, 2**63 - 1, 2**63, 2**64 - 2])
        return dict(mod="corelibs", fn="sug.dist", same=same, a=list(a), b=list(a if same else b), max=m)
    bad = lambda s: s[:1] + "\ud800" + s[1:] if rng.random() < .03 else s
    fail = rng.choice([0, 1, 2, 3, 5]) if rng.random() < .04 else -1
    memory = rng.random() > .03
    if k < 9:
        a = word(rng)
        b = rng.choice([near(rng, a), near(rng, a), word(rng)])
        return dict(mod="corelibs", fn="sug.cost", names=[codes(bad(a)), codes(bad(b))], same=rng.random() < .05, max=rng.choice([-1, -1, -1, 0, 1, 2, 3, 4, 6, 10, 100, -2, -3, 2**63 - 1, -2**63]), fail=fail, memory=memory)
    name = word(rng)
    n = rng.choice([0, 1, 1, 2, 3, 5, 8, 12]) if rng.random() < .995 else rng.choice([748, 749, 750, 751])
    names = [bad(name)]
    for _ in range(n):
        names.append(bad(rng.choice([near(rng, name), near(rng, name), near(rng, name), word(rng), rng.choice(names)]) if n < 50 else rng.choice(WORDS)).replace("\ud800", "\ud800"))
    return dict(mod="corelibs", fn="sug.calc", names=[codes(s) for s in names], own=rng.random() < .1, fail=fail, memory=memory)


def run_python(c):
    fn = c["fn"]
    if fn == "sug.sub":
        r = shim.sub(c["a"], c["b"])
        COUNT["sub %d" % r] = COUNT.get("sub %d" % r, 0) + 1
        return {"ok": r}
    if fn == "sug.dist":
        r = shim.dist(c["same"], bytes(c["a"]), bytes(c["b"]), c["max"])
        k = "dist %s" % ("0" if r == 0 else "max + 1" if r % 2**64 == c["max"] + 1 else "less" if r <= c["max"] else "over max + 1")
        COUNT[k] = COUNT.get(k, 0) + 1
        return {"ok": r}
    # new objects, each with its own buffer
    objects = ["".join(map(chr, l)) for l in c["names"]]
    log, left = [], [c["fail"]]

    def told(what, o, n):
        if what == "utf8":
            log.append("utf8 %s" % objects_id[id(o)])
            left[0] -= 1
            return left[0] != -1
        log.append("%s %d" % (what, n))
        return what != "malloc" or c["memory"]
    if fn == "sug.calc" and c["own"]:
        objects.append(objects[0])
    if fn == "sug.cost" and c["same"]:
        objects[1] = objects[0]
    objects_id = {}
    for i, o in enumerate(objects):
        objects_id.setdefault(id(o), i)
    try:
        r = shim.cost(told, *objects[:2], c["max"]) if fn == "sug.cost" else shim.calc(told, objects[1:], objects[0])
        out = str(r if fn == "sug.cost" else -1 if r is None else objects_id[id(r)])
        k = fn[4:] + (" a name" if fn == "sug.calc" and r is not None else " none" if r is None else " a number")
    except Exception as e:
        out = "%s: %s" % (type(e).__name__, e)
        k = fn[4:] + " " + type(e).__name__
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": log + [out]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
