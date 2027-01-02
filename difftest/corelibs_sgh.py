"""The handlers of signals, the waits for a signal with its siginfo_t and the module of Modules/signalmodule.c, and _Py_Sigset_Converter() of Modules/posixmodule.c: lean/PyLean/CoreLibs/Sgh against the C functions.

A case is one call with any handlers and marks, and the answers of the calls that it makes, given by their number; each of them can also change a handler, a mark or another field, as a signal or a handler of Python does. Compared are the result, all the fields at the end, and the calls with their arguments in order. corelibs_sgh_shim.c compiles the file as a whole."""

import os
import re
import tempfile

import common
from corelibs_cln import SRC, build

with tempfile.TemporaryDirectory() as tmp:
    text = (SRC / "Modules/posixmodule.c").read_text()
    with open(tmp + "/converter_text.h", "w") as f:
        f.write(re.search(r"^int\n_Py_Sigset_Converter\(.*?^}\n", text, re.M | re.S).group())
    os.environ["CPATH"] = tmp
    shim = build("corelibs_sgh_shim")
    del os.environ["CPATH"]
COUNT = {}


class Thing:
    pass


BIG = 2**70
# NULL, None, SIG_DFL, SIG_IGN, two other ints that are equal, a bool, a float, then things
TABLE = [None, None, 0, 1, int(str(BIG)), int(str(BIG)), True, 0.0] + [Thing() for _ in range(92)]
assert TABLE[4] is not TABLE[5] and shim.set_objects(TABLE) == len(TABLE)
INTS = [2, 2, 3, 3, 4, 5]
FNS = dict(get=2, set=2, compare=3, report=2, trip=6, handler=4, signal=14, getsignal=3, wakeup=8, capiwakeup=1, checksignals=8, checktstate=12, checkprivate=3, interruptex=5, interrupt=2, occurred=2, capioccurred=1, clearpending=1, afterfork=1, ismain=1,
           install=2, restore=1, init=2, fini=1, constants=1, getset=1, exec=2, clear=2, free=1, initmodule=1, fill=4, waitinfo=6, timedwait=8, converter=10)
# how many calls a function makes, about
LONG = dict(fini=130, constants=43, getset=197, exec=260)
OBJECTS = {"long", "uid", "voidptr", "args", "call", "import", "dict", "getitem", "newexception", "newstructtype", "structnew", "definit", "iter", "frameobject"}
LESS = {"setsig", "fstat", "intconst", "setitem", "addtype", "raiseasync", "warn", "fromseconds", "astimespec", "emptyset", "addsig"}


def change(rng):
    k = rng.choice([1, 1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9])
    v = {1: lambda: rng.randrange(2), 2: lambda: function(rng), 3: lambda: rng.randrange(2), 4: lambda: rng.choice([-1, 5, 7]), 5: lambda: rng.randrange(2), 6: lambda: rng.choice([0, *INTS]), 7: lambda: rng.choice([0, *INTS])}.get(k, lambda: rng.choice([0, 40, 41]))()
    return [k, rng.choice([2, 2, 1, 10, 64, 0, rng.randrange(65)]), v]


def function(rng):
    return rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 20, 20, 21, 22, 23])


def number(rng):
    return rng.choice([0, 1, 2, 10, 64, 64, rng.randint(1, 64), rng.randint(1, 64), 65, -1, -2, 2**31 - 1, -2**31, 300])


def words(rng, f):
    if f == "converter":
        n = rng.choice([rng.randint(1, 64), 1, 64, 2, 32]) if rng.random() < .85 else rng.choice([0, 65, -1, -1, -2, 2**62, -2**63])
        return [n, rng.choice([0, 0, 0, 1, -1]) if n == -1 else 0, 0, 0, 0, 0]
    if f == "checksignals":
        return [rng.choice([0, 8, 16, 24, 7, 2**32 - 1, rng.getrandbits(20)]), 0, 0, 0, 0, 0]
    if f == "timedwait" and rng.random() < .5:
        return [rng.choice([0, 1, 10**9, 2**40, 2**40, -1, -2**40]), rng.randrange(10**9), 0, 0, 0, 0]
    if f == "wakeup":
        return [rng.choice([5, 6, 0, 1023, 2**31 - 1, -1, -2]), 0, 0, 0, 0, 0]
    return [rng.choice([rng.randint(1, 64), 10]), rng.choice([0, 22]), rng.choice([0, -6, -1, 128]), rng.choice([0, 1, 4711, 2**31 - 1, -1, -2**31]), rng.choice([0, 1000, 2**31, 2**32 - 1]), rng.choice([0, 9, -1, 2**31 - 1])]


def gen_case(rng):
    f = rng.choices(list(FNS), list(FNS.values()))[0]
    bad = rng.choice([0, 0, .1, .3]) if f not in ("trip", "handler", "waitinfo", "timedwait") else rng.choice([.1, .5])
    moves = rng.choice([0, 0, .15])
    at = range(rng.choice([6, 15, 25])) if f not in LONG else sorted(rng.sample(range(LONG[f]), rng.choice([1, 2, 10])))
    tape = [[i, int(rng.random() < bad), rng.randrange(1000), rng.choice([4, 4, 11, 22, 22, 9, 0]), words(rng, f), change(rng) if rng.random() < moves else [0, 0, 0]] for i in at]
    hs = {}
    for _ in range(rng.choice([0, 1, 1, 2, 3, 8])):
        hs[rng.choice([2, 2, 1, 10, 64, 0, rng.randrange(65)])] = [rng.choice([0, 1, 1, 1]), function(rng) if rng.random() < .5 else rng.randrange(20, 24)]
    usual = rng.random() < .8
    runtime = [2, 3, 2, 3] if usual else [rng.choice([0, *INTS]) for _ in range(4)]
    fields = [int(rng.random() < .85), rng.choice([-1, 5, 5, 7]), rng.choice([0, 1, 1]), *runtime, rng.choice([0, 40]), rng.choice([0, 41, 42]), rng.choice([0, 11, 33])]
    n = number(rng) if f not in ("get", "set", "trip", "handler") else rng.choice([1, 2, 10, 64, rng.randint(1, 64)])
    return dict(mod="corelibs", fn="sgh.run", f=f, n=n, m=rng.choice([0, 1, 1, -5]), o=max(1, function(rng)) if f != "compare" else function(rng), p=rng.choice([0, *INTS]), k=rng.choice([0, 1, 1 << 63, rng.getrandbits(64)]), hs=[[i, *x] for i, x in sorted(hs.items())], fields=fields, si=words(rng, ""), tape=tape)


def run_python(c):
    log, tape = [], {t[0]: t[1:] for t in c["tape"]}

    def told(what, *a):
        item = tape.get(len(log))
        bad, v, err, x, (k, i, new) = item or [0, 0, 0, [0] * 6, [0, 0, 0]]
        log.append(" ".join(map(str, (what, *a))))
        r = 0
        if what in OBJECTS:
            r = 0 if bad else 10 + v % 80
        elif what in LESS:
            r = -bad
        elif what in ("canhandle", "maininterp"):
            r = 1 - bad
        elif what == "occurred":
            r = bad
        elif what == "callable":
            r = 0 if bad else (v + 1) % 2
        elif what == "getraised":
            r = 10 + v % 80 if v % 2 else 0
        elif what == "frame":
            r = 10 + v % 80 if v % 4 else 0
        elif what == "next":
            r = 10 + v % 80 if item and not bad else 0
        elif what == "getsig":
            r = v % 4
        elif what == "write":
            r = -1 if bad else 1
        elif what in ("asint", "sigwaitinfo", "sigtimedwait"):
            r = -1 if bad else x[0]
        elif what == "blocking":
            r = -1 if bad else int(v % 4 == 1)
        return (r, *(x if what != "breaker" else [x[0] % 2**32, *x[1:]]), err, k, i, new)

    r, hs, fields = shim.run(told, c["f"], c["n"], c["m"], c["o"], c["p"], c["k"], [tuple(h) for h in c["hs"]], tuple(c["fields"]), tuple(c["si"]))
    calls = {x.split()[0] for x in log}
    k = "%s %s" % (c["f"], r if str(r) in ("0", "-1", "no", "void", "1") else "fine")
    for x in log:
        if x.startswith("raise "):
            k += " " + re.sub(r"-?\d+", "N", x, count=1)[:60]
            break
    else:
        for x in ("unraisable", "fromerrno", "pending", "warn", "call"):
            if x in calls:
                k += " " + x
                break
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [str(r), " ".join("%d:%d:%d" % tuple(h) for h in hs if tuple(h[1:]) != (0, 2)), " ".join(map(str, fields)), *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
