"""How the module sys is made, Python/sysmodule.c: lean/PyLean/CoreLibs/Sin against the C functions.

corelibs_sqa_shim.c has the source with stand-ins for what the functions call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails. At the start the test compares what the stand-ins are asked for with the module sys of this python3."""

import sys

import common
from corelibs_sqa import LOG, NULL, E, Obj, label, shim, told, told_now

FNS = ["versionInfo", "setFlags", "makeFlags", "implInfo", "abiInfo", "builtinNames", "stdlibNames", "stderr", "initCore", "updateConfig", "create", "finiTypes"]
NUMBERS = {"setitem", "setkey", "init", "sort", "fileno", "fixup", "fini"}
NEVER = {"setitem", "fini", "fileno", "funcdef"}
TABLE = shim.table()
TEXTS = [None, None, "/usr", "/usr/bin/python3", "lib", "", "ä", "x y"]
STRS = ["", "a", "-c", "/usr/lib", "error", "ä", "x=1", "-X"]
SWITCH = [0, 0, 0, 1, 1, 2, -1]
COUNT = {}
RESULT = {}
SEEN = {}


def run(i, pending, c, d, o, fail, nums):
    told_now(fail, nums, {"funcdef": (b"siphash13", 64, 128)}, NUMBERS)
    lists = tuple(tuple(c[k]) for k in ("paths", "argv", "orig_argv", "warnoptions", "xoptions"))
    return shim.start(i, pending, tuple(c["ints"]), tuple(c["texts"]), lists, c["cachetag"], len(c["names"]), d, o, told)


def gen_case(rng):
    i = rng.randrange(len(FNS) + 2)
    i = i if i < len(FNS) else 9
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.06 and fn != "create" else None
    ints = [rng.choice(SWITCH) for _ in range(23)]
    ints[12] = rng.choice([0, 0, 1, 42, 2**32 - 1])
    ints[18] = rng.choice([-1, 0, 640, 4300, 2**31 - 1])
    ints[22] = rng.choice([0, 1, 1])
    strs = lambda: [rng.choice(STRS) for _ in range(rng.choice([0, 1, 2, 3]))]
    c = {"mod": "corelibs", "fn": "sin." + fn, "ints": ints, "texts": [rng.choice(TEXTS) if rng.random() < 0.7 else "/p%d" % k for k in range(9)], "paths": strs(), "argv": strs(), "orig_argv": strs(), "warnoptions": strs(), "xoptions": strs(), "cachetag": rng.choice(["cpython-315", "cpython-315", None, "t"]),
         "names": TABLE if fn == "stdlibNames" and rng.random() < 0.02 else TABLE[:rng.randrange(5)], "pending": pending and label(pending), "object": "the object"}
    fail = None
    if fn in SEEN and fn != "finiTypes" and rng.random() < 0.5:
        name = rng.choice(SEEN[fn])
        fail = (name[0], name[1], rng.choice([MemoryError("m"), ValueError("v"), E("e")]))
    nums = {"fileno": rng.choice([2, 2, -1, 7]), "setkey!": rng.choice([-1, -1, 1]), "sort!": rng.choice([-1, 1]), "init!": -1, "fixup!": -1}
    c["fail"], c["nums"] = fail and [fail[0], fail[1], label(fail[2])], list(map(list, nums.items()))
    o = Obj("the object")
    end, out, e, d, k = run(i, pending, c, Obj("D"), o, fail, nums)
    if not fail and not pending:
        seen, names = {}, []
        for x in LOG:
            x = x[:x.index("(")]
            n = seen[x] = seen.get(x, -1) + 1
            if x not in NEVER:
                names.append((x, n))
        SEEN[fn] = names or [("setkey", 0)]
    if fn == "create":
        r = "%s, %s, %s, %s" % (end, label(out), label(d), label(k))
    else:
        r = end if i in (1, 7, 8, 9, 11) else label(out)
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += r.startswith(("OK", "0")) or r == "-" or i in (0, 2, 3, 4, 5, 6) and out is not NULL
    RESULT[id(c)] = {"ok": [r, "-" if e is None else label(e)] + [x for x in LOG if not x.startswith("funcdef()")]}
    return c


def check():
    """What the stand-ins are asked for, against the module sys of this python3"""
    c = {"ints": [0] * 23, "texts": [None] * 9, "paths": [], "argv": [], "orig_argv": [], "warnoptions": [], "xoptions": [], "cachetag": sys.implementation.cache_tag, "names": TABLE}
    c["ints"][4] = c["ints"][5] = c["ints"][6] = c["ints"][7] = 1
    o = Obj("the object")

    def items(what):
        return [x.split(", ", 2)[2][:-1] for x in LOG if x.startswith(what)]

    def show(v):
        return repr(v) if v in (None, True, False) and type(v) is not int else "str(%s)" % v if isinstance(v, str) else "long(%d)" % v

    run(0, None, c, o, o, None, {})
    assert items("setitem") == list(map(show, sys.version_info)), LOG
    run(1, None, c, o, o, None, {})
    names = [x for x in dir(type(sys.flags)) if type(getattr(type(sys.flags), x)).__name__ == "member_descriptor"]
    assert len(items("setitem")) == len(names) == 22 and items("setitem")[:13] == [show(0)] * 11 + [show(1), show(0)], (names, LOG)
    assert [type(v) is bool for v in sys.flags] == [x in ("True", "False") for x in items("setitem")[:18]]
    run(3, None, c, o, o, None, {})
    got = {x.split(", ", 2)[1]: x.split(", ", 2)[2][:-1] for x in LOG if x.startswith("setkey")}
    assert got == {k: show(v) if k != "version" else "the object" for k, v in vars(sys.implementation).items()}, got
    run(4, None, c, o, o, None, {})
    got = {x.split(", ", 2)[1]: x.split(", ", 2)[2][:-1] for x in LOG if x.startswith("setkey")}
    assert got == {k: show(v) if k != "byteorder" else v for k, v in vars(sys.abi_info).items()}, got
    assert set(TABLE) == sys.stdlib_module_names and len(TABLE) == len(set(TABLE))
    run(8, None, c, o, o, None, {})
    core = [x.split(", ", 2)[1] for x in LOG if x.startswith("setkey(the")]
    got = {x.split(", ", 2)[1]: x.split(", ", 2)[2][:-1] for x in LOG if x.startswith("setkey(the")}
    for k in ("hexversion", "api_version", "maxunicode"):
        assert got[k] == show(getattr(sys, k))
    assert got["maxsize"] == "ssize(%d)" % sys.maxsize and got["byteorder"] == sys.byteorder and got["float_repr_style"] == sys.float_repr_style
    c["texts"] = ["x"] * 9
    c["ints"][22] = 1
    run(9, None, c, o, o, None, {})
    core += [x.split(", ", 2)[1] for x in LOG if x.startswith("setkey(the")]
    # What else is in sys is made by other files, or by the three other functions.
    assert set(core) <= set(sys.__dict__) and len(core) == len(set(core)) + 1 and core.count("flags") == 2, set(core) - set(sys.__dict__)
    order = [k for k in sys.__dict__ if k in core]
    assert order == list(dict.fromkeys(core)), (order, core)


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an error
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
