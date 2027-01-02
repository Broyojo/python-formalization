"""The lock objects of Modules/_threadmodule.c: lean/PyLean/CoreLibs/Tlk against the C functions.

A case is one call for an object with any fields, and what the calls out of the file answer; while one of them waits, the fields can change, as by another thread. Compared are the result, the exception, the fields at the end, and the calls in order with the fields at that time. corelibs_tlk_shim.c compiles the file as a whole."""

import struct

import common
from corelibs_cln import build

shim = build("corelibs_tlk_shim")
COUNT = {}
MAX = 2**63 - 1
NAMES = ["_thread.lock", "_thread.RLock", "RLock", "my lock", "é", "x" * 120]
FNS = ["time", "acquire", "acquire_lock", "release", "release_lock", "enter", "exit", "locked", "locked_lock", "repr", "atfork", "dealloc", "new", "rlocked'", "rdealloc", "racquire", "renter", "rrelease", "rexit", "rlocked", "restore", "save", "count", "owned", "rrepr", "ratfork", "rnew"]
WEIGHT = [8, 8, 4, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 12, 3, 4, 3, 1, 6, 5, 3, 1, 4, 1, 1]


def obj(rng):
    k = rng.randrange(12)
    if k < 3:
        return ["int", str(rng.choice([0, 1, 5, -1, -1, -2, 60, 9223372036, 9223372037, -9223372037, 2**63, -2**70, rng.randint(0, 10**10)]))]
    if k < 9:
        x = rng.choice([0.0, -0.0, 0.1, 1.5, 1e-9, 1e-10, -1e-10, -0.5, -1.0, -1.0, 5e-324, 9223372036.0, 9223372036.854774, 9223372036.854775, 9.3e9, 1e300, float("inf"), float("nan"), rng.random() * 100, rng.random() * 1e-6, rng.random() * 2e10])
        return ["float", struct.unpack("<q", struct.pack("<d", x))[0]]
    if k < 11:
        return ["ns", rng.choice([0, 1, -1, -10**9, -10**9 + 1, MAX, MAX - 807, MAX - 808, MAX - 806, MAX - rng.randint(0, 3000)])]
    return ["str", rng.choice(["", "1", "x"])]


def fields(rng, me):
    k = rng.randrange(8)
    other = rng.choice([1, (me + 1) % 2**64, 2**64 - 1, me // 2 + 3])
    if k < 2:
        return [rng.choice([0, 0, 2]), 0, 0]
    if k < 5:
        return [rng.choice([1, 1, 3]), me, rng.choice([0, 0, 1, 1, 2, 7, 2**63 - 1, 2**63, 2**64 - 1, 2**64 - 2])]
    if k < 7:
        return [rng.choice([1, 1, 3]), other, rng.choice([0, 0, 1, 2, 5, 2**64 - 1])]
    return [rng.randrange(4), rng.choice([0, me, other]), rng.choice([0, 1, 2**64 - 1])]


def state(rng):
    """The argument of _acquire_restore(), and what PyArg_Parse() makes of it"""
    n = rng.choice([1, 1, 2, 3, 0, -1, MAX, -MAX - 1, 1, 2, rng.randint(1, 1000)])
    t = rng.choice([0, 1, 12345, 2**64 - 1, 140000000000000, -1, 2**64 + 5, rng.randrange(2**64)])
    k = rng.random()
    if k < .7:
        return [rng.choice(["pair", "pair", "list"]), str(n), str(t)], [str(n), str(t % 2**64)]
    if k < .8:
        # range(n, n + 2 * d, d)
        d = rng.choice([1, -1, 7])
        return ["range", str(n), str(n + d)], [str(n), str((n + d) % 2**64)]
    return [rng.choice(list(OBJECTS))], None


OBJECTS = {"none": None, "int": 5, "one": (1,), "three": (1, 2, 3), "strs": ("a", "b"), "big": (2**63, 1), "float": (1, 2.0), "str": "ab", "bytes": b"ab", "bytearray": bytearray(b"ab"), "onelist": [1], "threelist": [1, 2, 3], "norange": range(0), "longrange": range(3), "set": {1, 2}, "dict": {1: 2, 3: 4}, "liststrs": ["a", 1]}


def gen_case(rng):
    me = rng.choice([1, 7, 139637976727552, 2**64 - 1])
    good = rng.choice([1, 1, .8])
    st, ans = state(rng)
    waits = [[rng.choice([0, 1, 1, 2]), int(rng.random() < .3), fields(rng, me)] for _ in range(rng.randrange(3))]
    return dict(mod="corelibs", fn="tlk.run", f=rng.choices(FNS, WEIGHT)[0], m=[str(x) for x in fields(rng, me)], ident=str(me), name=rng.choice(NAMES), blocking=rng.choice([0, 0, 1, 1, 1, -1, 5]), timeout=None if rng.random() < .3 else obj(rng),
                state=st, parsed=ans, waits=[[a, b, [str(x) for x in c]] for a, b, c in waits], makes=[int(rng.random() < good) for _ in range(rng.randrange(3))], next=rng.choice([0, 0, 0, 1, 2, 3]))


def run_python(c):
    log, waits, makes = [], list(c["waits"]), list(c["makes"])

    def told(now, call):
        what, *a = call
        bits, thread, level = now or (0, 0, 0)
        if what == "make":
            n = makes.pop(0) if makes else 1
            log.append("make %s" % a[0])
            return n, 0, None
        log.append(" ".join(map(str, [what, *a, *(now if now and "dealloc" not in c["f"] else ())])))
        if what == "locktimed":
            if waits:
                n, e, f = waits.pop(0)
                return n, int(n == 2 or n == 0 and e), tuple(map(int, f))
            return 1, 0, (bits | 1, thread, level)
        if what == "lock":
            return 0, 0, (tuple(map(int, waits.pop(0)[2])) if waits else (bits | 1, thread, level))
        if what == "tryunlock":
            return (-1, 0, None) if not bits % 2 else (0, 0, (c["next"], thread, level))
        if what == "unlock":
            return 0, 0, (c["next"], thread, level)
        if what == "alloc":
            return (makes.pop(0) if makes else 1), 0, None
        return 0, 0, None

    o = None
    if c["timeout"]:
        kind, v = c["timeout"]
        o = int(v) if kind == "int" else struct.unpack("<d", struct.pack("<q", v))[0] if kind == "float" else (v,) if kind == "ns" else v
    s = c["state"]
    if s[0] in OBJECTS:
        s = OBJECTS[s[0]]
    else:
        a, b = int(s[1]), int(s[2])
        s = (a, b) if s[0] == "pair" else [a, b] if s[0] == "list" else range(a, a + 2 * (b - a), b - a)
    r, e, m, p = shim.run(told, c["f"], tuple(map(int, c["m"])), int(c["ident"]), c["name"], c["blocking"], o, s)
    exc = "NULL" if e is None else "parse" if c["f"] == "restore" else "%s: %s" % (type(e).__name__, e)
    r = "NULL" if r is ... else str(r).replace(hex(p), "0xfeed")
    k = "%s %s %s" % (c["f"], r if r in ("NULL", "None", "True", "False") else "value", exc)
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [r, exc, " ".join(map(str, m)) if "dealloc" not in c["f"] else "", *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
