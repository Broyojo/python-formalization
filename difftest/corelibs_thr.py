"""Python/thread.c: lean/PyLean/CoreLibs/Thr against the C functions.

A case is one call, with what the calls out of the file answer. Compared are the result, what is written, the exception, the fields of the runtime and the calls with their arguments in order. corelibs_thr_shim.c compiles the file as a whole."""

import struct

import common
from corelibs_cln import build

shim = build("corelibs_thr_shim")
COUNT = {}
MAX = 2**63 - 1
TMAX = MAX // 1000
FNS = ["init", "alloc", "free", "timed", "release", "reinit", "acquire", "getstack", "setstack", "parse", "retries", "tssalloc", "tssfree", "tsscreated", "info", "fini"]
WEIGHT = [3, 3, 1, 6, 1, 1, 2, 1, 8, 20, 30, 1, 3, 1, 8, 1]


def ns(rng):
    return rng.choice([0, 0, 1, 999, 1000, 1001, 1999, 10**6, 10**9, -1, -999, -1000, -1001, -10**9, rng.randint(1, 10**4), rng.randint(1, 10**12), MAX, MAX - 1, MAX - 806, MAX - 807, MAX - 808, MAX - rng.randint(0, 3000)])


def obj(rng):
    k = rng.randrange(11)
    if k == 10:
        return ["ns", ns(rng)]
    if k < 3:
        return ["int", str(rng.choice([0, 1, 5, -1, -2, 60, 9223372036, 9223372037, -9223372037, 2**63, -2**70, rng.randint(0, 10**10)]))]
    if k < 9:
        x = rng.choice([0.0, -0.0, 0.1, 1.5, 1e-9, 1e-10, -1e-10, -0.5, -1.0, 5e-324, 9223372036.0, 9223372036.854774, 9223372036.854775, 9223372036.854776, 9.3e9, 1e300, float("inf"), float("-inf"), float("nan"), rng.random() * 100, rng.random() * 1e-6, rng.random() * 2e10])
        return ["float", struct.unpack("<q", struct.pack("<d", x))[0]]
    return ["str", rng.choice(["", "1", "x"])]


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    a = b = 0
    o = ["int", "0"]
    big = rng.choice([131072, 16384, 32768, 32769, -1, 0])
    if f == "timed":
        a, b = rng.choice([ns(rng), ns(rng), TMAX + rng.randint(-2, 2)]), rng.choice([0, 0, 1, 1, -1, 2])
    elif f == "acquire":
        a = rng.choice([0, 1, 1, -1, 2])
    elif f == "free":
        a = rng.randrange(2)
    elif f == "setstack":
        a = rng.choice([0, 1, 32767, 32768, 32769, 131071, 131072, 131073, big, big - 1, big + 1, 2**20, 2**24, MAX])
        a = max(a, 0)
    elif f == "parse":
        a, b = rng.choice([0, 1, 1, 2, 2, 2, 2, 2, 2, 2]), rng.choice([0, 1, 1, 1, 1, 1, -1, 2])
        o = obj(rng)
    elif f == "retries":
        a = ns(rng)
    elif f == "tssfree":
        a, b = rng.choice([0, 1, 1, 1, -1, 5]), rng.choice([-1, 0, 1, 7, 2**31 + 1])
    elif f == "tsscreated":
        a = rng.choice([0, 1, -1, 5])
    good = rng.choice([1, 1, .9, .6])
    many = lambda g, n: [g() for _ in range(rng.randrange(n))]
    name = lambda: rng.choice([b"NPTL 2.39\0", b"NPTL 2.39\0", b"\0", b"x\0", b"v" * 252 + b"\0", b"v" * 253 + b"\0", b"v" * 254 + b"\0", b"\xc3\xa9\xff\0"])
    def conf():
        t = name()
        return [rng.choice([len(t), len(t), len(t), 0, 256, 300]), list(t)]
    tapes = {"yes": many(lambda: int(rng.random() < good), 6), "zero": many(lambda: rng.choice([0, 0, 0, 0, 22, -1]), 5), "new": many(lambda: rng.choice([0] * 12 + [-1]), 2),
             "try": many(lambda: int(rng.random() < .15), 6), "wait": many(lambda: rng.choice([0, 1, 2, 2, 2, 2]), 6), "pending": many(lambda: rng.choice([0, 0, 0, 0, -1]), 6),
             "clock": many(lambda: rng.choice([0, 1, 999, 10**3, 10**6, max(a, 0) // 2, max(a, 0), max(a, 0) + 1, rng.randint(0, 10**9)]), 7)}
    return dict(mod="corelibs", fn="thr.run", f=f, rt=[rng.choice([0, 0, 1, 2]), rng.randrange(2), rng.choice([0, 32768, 2**20])], a=a, b=b, o=o, min=big, start=rng.choice([0, 1, 10**9, 10**15, MAX - 10**9, MAX]), conf=conf(), tapes=[[k, v] for k, v in tapes.items()])


DEFAULT = {"yes": 1, "zero": 0, "new": 0, "try": 0, "wait": 1, "pending": 0, "clock": 1000}
KIND = {"malloc": "yes", "new": "yes", "str": "yes", "decode": "yes", "condattrinit": "zero", "condattrsetclock": "zero", "attrinit": "zero", "attrsetstacksize": "zero", "attrdestroy": "zero", "keydelete": "zero", "inittype": "new", "pending": "pending", "clock": "clock"}


def run_python(c):
    log, tapes, now = [], {k: list(v) for k, v in c["tapes"]}, [c["start"]]

    def told(what, *a):
        if what == "decode":
            log.append("decode %s" % list(a[0]))
        else:
            log.append(" ".join([what, *map(str, a)]))
        if what == "confstr":
            return c["conf"][0], bytes(c["conf"][1])
        kind = ("try" if a[0] == 0 and a[1] == 0 else "wait") if what == "lock" else KIND.get(what)
        if not kind:
            return 0, None
        n = tapes[kind].pop(0) if tapes[kind] else DEFAULT[kind]
        if kind == "clock":
            n = now[0] = min(now[0] + n, MAX)
        return n, None

    kind, v = c["o"]
    o = int(v) if kind == "int" else struct.unpack("<d", struct.pack("<q", v))[0] if kind == "float" else (v,) if kind == "ns" else v
    x, y, r, e, *rt = shim.run(told, c["f"], tuple(c["rt"]), c["a"], c["b"], o, c["min"])
    exc = "%s: %s" % (type(e).__name__, e) if e is not None else "NULL"
    k = "%s %s %s" % (c["f"], x if c["f"] not in ("getstack", "tsscreated") else "", exc if e is not None else "None" if r is None else "object" if r[2] else "object, None")
    COUNT[k] = COUNT.get(k, 0) + 1
    if r is not None:
        r = " ".join("None" if i is None else str(list(i.encode("latin-1"))) for i in r)
    return {"ok": ["%d %s" % (x, y), str(r), exc, " ".join(map(str, rt)), *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
