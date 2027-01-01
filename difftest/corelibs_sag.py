"""Options that C keeps before the start, and sys.path and sys.argv set from C, Python/sysmodule.c: lean/PyLean/CoreLibs/Sag against the C functions.

corelibs_sqa_shim.c has the source with stand-ins for what the functions call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails."""

import common
from corelibs_sqa import KEEP, LOG, NOW, NULL, E, Obj, label, shim, told, told_now

FNS = ["alloc", "append", "clear", "readWarn", "readX", "makepath", "setPath", "makeArgv", "setArgvEx", "setArgv"]
PLAIN = ["calloc", "wcsdup", "append"]
CALLS = {"alloc": ["calloc", "wcsdup"], "append": ["calloc", "wcsdup"], "readWarn": ["append"], "readX": ["append"], "makepath": ["newlist", "wstr"], "setPath": ["newlist", "wstr", "setkey"], "makeArgv": ["newlist", "wstr"], "setArgvEx": ["newlist", "wstr", "intern", "setkey", "path0", "getref", "insert"]}
CALLS["setArgv"] = CALLS["setArgvEx"]
NUMBERS = {"calloc", "wcsdup", "append", "free", "setitem", "setkey", "insert"}
TEXTS = ["", "a", "-c", "-m", "script.py", "/usr/lib", "error", "ignore::DeprecationWarning", "a=1", "ä", "\U0001f40d", "x y", "default"]
PATHS = ["", ":", "::", "a", "a:b", "/usr/lib:/usr/lib/python", ":a", "a:", "a::b", "ä:\U0001f40d", ".", "a;b", "a:b;c:", "/x y:z"]
COUNT = {}
RESULT = {}


def gen_case(rng):
    i = rng.randrange(len(FNS))
    fn = FNS[i]
    fail = None
    if fn in CALLS and rng.random() < 0.35:
        name = rng.choice(CALLS[fn])
        fail = (name, rng.randrange(4) if name in ("wstr", "append") else 0, None if name in PLAIN else rng.choice([MemoryError("m"), ValueError("v"), E("e"), KeyboardInterrupt("k")]))
    pending = E("p") if i > 4 and rng.random() < 0.1 else None
    entries = tuple(rng.choice(TEXTS) for _ in range(rng.choice([0, 1, 1, 2, 3, 5])))
    other = tuple(rng.choice(TEXTS) for _ in range(rng.choice([0, 1, 1, 2, 3])))
    delim = rng.choice([58, 58, 58, 59, 97, 0xe4]) if fn == "makepath" else 58
    text = rng.choice(PATHS) if fn in ("makepath", "setPath") else rng.choice(TEXTS)
    if fn in ("makepath", "setPath") and rng.random() < 0.4:
        text = "".join(rng.choice("ab:;ä") for _ in range(rng.randrange(12)))
    argv = tuple(rng.choice(TEXTS) for _ in range(rng.choice([1, 1, 2, 3, 4])))
    n = len(argv)
    if fn in ("setArgvEx", "setArgv") and rng.random() < 0.2:
        n = rng.choice([0, -1, -2**31])
    elif rng.random() < 0.15:
        n = rng.randrange(1, n + 1)
    null = fn in ("setArgvEx", "setArgv") and rng.random() < 0.1
    nums = {"path0": rng.choice([0, 1, 1, 1, 1]), "getref": rng.choice([0, 1, 1, 1, 1]), "insert": rng.choice([0, 0, 1]), "setkey": 0}
    update, isolated, dict_ = rng.choice([0, 1, 1, 1, -1]), rng.choice([0, 0, 1, 2]), rng.random() < 0.93
    c = {"mod": "corelibs", "fn": "sag." + fn, "fail": fail and [fail[0], fail[1], label(fail[2])], "nums": list(map(list, nums.items())), "pending": pending and label(pending), "dict": dict_, "isolated": isolated, "update": update,
         "entries": [list(map(ord, x)) for x in entries], "other": [list(map(ord, x)) for x in other], "text": list(map(ord, text)), "number": delim if fn == "makepath" else n, "argv": None if null else [list(map(ord, x)) for x in argv]}
    told_now(fail, {**nums, "calloc": 1, "wcsdup": 1, "append": 1, "calloc!": 0, "wcsdup!": 0, "append!": 0}, {"path0!": (-1, NULL), "getref!": (-1, NULL)}, NUMBERS)

    def answer(name, args, pending):
        r, e = told(name, args, pending)
        if name in ("path0", "getref") and r.__class__ is Obj:
            r = nums[name], r if nums[name] else NULL
            KEEP.append(r)
        return r, e

    d = Obj("D")
    end, out, e, warn, xs, lost = shim.argv(i, pending, d if dict_ else NULL, entries, other, text, c["number"], NULL if null else argv, update, isolated, answer)
    assert lost == 0 and (i == 4 or xs == list(other)) and (1 <= i < 4 or warn == list(entries)), (c, warn, xs, lost)
    if i < 5:
        res = [end] + (["|".join(warn)] if i else []) + (["|".join(xs)] if i > 2 else []) + LOG
        good = end not in ("NULL", "-1") and "told" not in end
        if i == 2:
            res = res[1:]
    elif fn in ("makepath", "makeArgv"):
        res = [label(out), "-" if e is None else label(e)] + LOG
        good = out is not NULL
    else:
        res = [end, "-" if e is None else label(e)] + LOG
        good = end == "returns"
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += good
    RESULT[id(c)] = {"ok": res}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an error
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
