"""The entry points of Modules/_randommodule.c on scripted objects, for the rand area of corelibs_diff.py ("rand.obj").

The model is lean/PyLean/CoreLibs/Rand/MtObjects.lean, run by Rand/MtDiff.lean. A `__hash__` or an `__index__` writes a line
to a log, may draw from or seed the same generator, and then returns or raises what its script says."""

import _random
import struct
import warnings

ERR = {"ValueError": ValueError, "TypeError": TypeError, "OverflowError": OverflowError, "RuntimeError": RuntimeError,
       "KeyboardInterrupt": KeyboardInterrupt, "MemoryError": MemoryError}
INTS = [0, 1, -1, 2, 623, 624, 625, 2**31, 2**32 - 1, 2**32, -2**32, 2**32 + 5, 2**63 - 1, 2**63, -2**63, -2**63 - 1,
        2**64 - 1, 2**64, -2**64, 2**64 + 1, 2**96, 2**700 + 17, -3**90]
BITS = [0, 1, 7, 31, 32, 33, 63, 64, 65, 96, 100, 1000, -1, -2**64, 2**63, 2**64 - 1, 2**64, 2**100]
WORDS = [0, 1, 2**31, 2**32 - 1, 2**32, 2**64 - 1]


class ISub(int):
    __module__ = "m"

    def __abs__(self):
        raise RuntimeError("__abs__ called")

    def __index__(self):
        raise RuntimeError("__index__ called")


class Plain(_random.Random):
    pass


class Own(_random.Random):
    def __new__(cls, *args, **kwargs):
        return super().__new__(cls)


ISub.__qualname__ = "ISub"
OTHER = {"float": 1.5, "NoneType": None, "str": "7", "list": [1]}


def gen_script(rng, ret):
    c = {"draw": rng.choice([0, 0, 1, 3, 624])}
    if rng.random() < 0.3:
        c["reseed"] = rng.choice(INTS)
    if rng.random() < 0.25:
        c["exc"] = [rng.choice(list(ERR)), rng.choice(["", "e1", "e2"])]
    else:
        c["ret"] = ret()
    return c


def gen_obj(rng, ints):
    def ret():
        k = rng.random()
        return {"i": rng.choice(ints)} if k < 0.6 else {"s": rng.choice(ints)} if k < 0.85 else {"o": rng.choice(list(OTHER))}
    k = rng.random()
    if k < 0.35:
        return {"i": rng.choice(ints)}
    if k < 0.45:
        return {"s": rng.choice(ints)}
    if k < 0.55:
        return {"o": rng.choice(list(OTHER))}
    return {"x": gen_script(rng, ret)}


def gen_seed(rng):
    k = rng.random()
    n = rng.choice(INTS) if rng.random() < 0.7 else rng.getrandbits(rng.randrange(1, 300)) * rng.choice([1, -1])
    if k < 0.3:
        return {"i": n}
    if k < 0.45:
        return {"s": n}
    return {"h": gen_script(rng, lambda: rng.choice([0, 1, -2, 5, 2**32, -2**32, 2**63 - 1, -2**63]))}


def gen(rng):
    m = rng.choice(["seed", "seed", "init", "init", "bits", "bits", "random", "set", "set", "set"])
    c = {"fn": "rand.obj", "m": m, "seed": rng.randrange(50), "burn": rng.choice([0, 0, 1, 227, 622, 623, 624, 625]),
         "werr": rng.random() < 0.3}
    if m in ("seed", "init"):
        c["args"] = [gen_seed(rng) for _ in range(rng.choice([1, 1, 1, 1, 1, 1, 2, 3]))]
    if m == "init":
        c["cls"] = rng.choice(["base", "plain", "own"])
        c["own"] = c["cls"] == "own"
        c["nkw"] = rng.choice([0, 0, 0, 1, 2])
    if m == "bits":
        c["k"] = gen_obj(rng, BITS if rng.random() < 0.6 else [rng.randrange(200), rng.randrange(3000)])
    if m == "set":
        c["list"] = rng.random() < 0.05
        c["words"] = [rng.choice(WORDS) if rng.random() < 0.5 else rng.getrandbits(33) for _ in range(rng.randrange(1, 6))]
        n = c["len"] = 625 if rng.random() < 0.9 else rng.choice([0, 1, 624, 626])
        put = []
        if rng.random() < 0.3:
            for _ in range(rng.randrange(1, 4)):
                put.append([rng.choice([0, 1, 300, 623]), gen_obj(rng, INTS)])
        put.append([624, gen_obj(rng, [0, 1, 5, 623, 624, 624, 625, -1, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64])])
        c["put"] = [p for p in put if p[0] < n]
    return c


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def dec(v):
    return int(v["x"], 16) if isinstance(v, dict) else v


def run(c, fingerprint, py_result):
    r = {"plain": Plain, "own": Own}.get(c.get("cls"), _random.Random)(c["seed"])
    for _ in range(c["burn"]):
        r.getrandbits(32)
    log = []

    def play(name, s, ret):
        log.append(name)
        for _ in range(s["draw"]):
            r.getrandbits(32)
        if "reseed" in s:
            r.seed(s["reseed"])
        if "exc" in s:
            raise ERR[s["exc"][0]](s["exc"][1])
        return ret(s["ret"])

    def value(d):
        return d["i"] if "i" in d else ISub(d["s"]) if "s" in d else OTHER[d["o"]]

    def obj(d):
        if "x" not in d:
            return value(d)
        cls = type("Index", (), {"__module__": "m", "__index__": lambda self: play("index", d["x"], value)})
        return cls()

    def seed(d):
        if "h" not in d:
            return value(d)
        return type("Hash", (), {"__hash__": lambda self: play("hash", d["h"], lambda n: n)})()

    def call():
        m = c["m"]
        if m == "seed":
            return r.seed(*map(seed, c["args"]))
        if m == "init":
            return _random.Random.__init__(r, *map(seed, c["args"]), **{f"k{i}": i for i in range(c["nkw"])})
        if m == "bits":
            return r.getrandbits(obj(c["k"]))
        if m == "random":
            return bits(r.random())
        xs = [c["words"][i % len(c["words"])] for i in range(c["len"])]
        for i, d in c["put"]:
            xs[i] = obj(d)
        return r.setstate(xs if c["list"] else tuple(xs))

    def guarded():
        try:
            return call()
        except KeyboardInterrupt as e:
            res.append({"exc": "KeyboardInterrupt", "msg": str(e)})

    res = []
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["werr"] else "always")
        warnings.showwarning = lambda message, *a, **k: log.append("warn " + str(message))
        got = py_result(guarded)
    got = res[0] if res else got
    return {"ok": [{"ok": {"r": got, "fp": fingerprint(r)}}, log]}
