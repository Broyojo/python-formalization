"""The clocks and sleep() of Modules/timemodule.c: lean/PyLean/CoreLibs/Tmc against the C functions.

A case is one call, with the answers of the calls that it makes. Compared are the result, what a clock stores, and the calls with their arguments in order. corelibs_tmc_shim.c compiles the file as a whole."""

import struct

import common
from corelibs_cln import build

shim = build("corelibs_tmc_shim")
COUNT = {}
FNS = "state float time timens mono monons perf perfns ticks times process thread processtime processtimens threadtime threadtimens clockid gettime gettimens settime settimens getres cpuclock pause sleep info".split()
WEIGHT = [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 12, 4, 5, 5, 2, 2, 3, 2, 3, 6, 6, 3, 3, 5, 9, 15]
OBJECTS = {"float", "int64", "long", "str", "bool", "newdict", "namespace", "modulestate"}
CLOCKS = ["time", "monotonic", "perf_counter", "process_time", "thread_time"]


def nanos(rng):
    return rng.choice([0, 1, -1, 999999999, 10**9, 1500000000, -1500000000, 2**63 - 1, -2**63, rng.randint(0, 2**62), rng.randint(0, 10**15), rng.randint(-10**12, 10**12)])


def answer(rng, bad):
    r = rng.choice([-1, -1, 1, 4, 4, 22]) if rng.random() < bad else 0
    x = rng.choice([1e-9, 1e-6, 1.0, 0.5, rng.random()])
    return [r, 0 if rng.random() < bad / 2 else rng.randrange(10, 99), nanos(rng) if rng.random() < .6 else rng.randrange(0, 2000000000), rng.choice([0, 1, 999999999, 999999, rng.randrange(10**9)]), rng.choice([0, 1, rng.randrange(10**6)]), rng.randrange(10**6), struct.unpack("<q", struct.pack("<d", x))[0], rng.choice(["int", "str", "NoneType", "mach_time()", "float"])]


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    bad = rng.choice([0, 0, .05, .2, .6, .9]) if f in ("process", "processtime", "processtimens") else rng.choice([0, .5, .9]) if f == "clockid" else rng.choice([0, 0, 0, .05, .2, .5])
    args, parsed = [], [0, 0, 0, ""]
    ok = rng.random() < .93
    clk = rng.choice([0, 1, 2, 3, 4, 7, 11, -6, 2**31 - 1, -2**31])
    o = rng.randrange(10, 99)
    if f in ("settime", "settimens"):
        args, parsed = ([clk, o], [1, clk, o, ""]) if ok else (rng.choice([[], [clk], [clk, o, o], [2**31, o], ["x", o], [1.0, o]]), parsed)
    elif f == "getres":
        args, parsed = ([clk], [1, clk, 0, ""]) if ok else (rng.choice([[], [clk, o], [-2**31 - 1], ["x"], [None]]), parsed)
    elif f == "cpuclock":
        t = rng.choice([0, 139637976727552, 2**63 - 1, 1])
        args, parsed = ([t], [1, t, 0, ""]) if ok else (rng.choice([[], [t, t], ["x"], [1.5]]), parsed)
    elif f == "info":
        n = rng.choice(CLOCKS * 3 + ["", "clock", "Time", "time ", "monotonic_ns", "é", "process_time_"])
        args, parsed = ([n], [1, 0, 0, n]) if ok else (rng.choice([[], [1], ["time\0"], [b"time"], ["time", "time"], ["\ud800"]]), parsed)
    tape = [answer(rng, bad) for _ in range(rng.choice([0, 6, 20, 40]))]
    for t in tape if f == "cpuclock" else []:
        # a clockid_t has 32 bits
        t[2] = (t[2] + 2**31) % 2**32 - 2**31
    return dict(mod="corelibs", fn="tmc.run", f=f, n=clk if f in ("gettime", "gettimens") else nanos(rng), o=rng.choice([1, o, o]), info=rng.randrange(2), parsed=parsed, args=repr(args), tape=tape)


def run_python(c):
    log, tape = [], list(c["tape"])

    def told(what, *a):
        log.append(" ".join(map(str, (what, *a))))
        r, o, a1, b, c1, d, x, t = tape.pop(0) if tape else (0, 50, 5, 6, 7, 8, 0, "")
        return o if what in OBJECTS else a1 if what == "fraction" else r, a1, b, c1, d, struct.unpack("<d", struct.pack("<q", x))[0], t

    r = shim.run(told, c["f"], c["n"], c["o"], c["info"], tuple(eval(c["args"])))
    if isinstance(r, tuple) and len(r) == 6:
        shown = "%s %s %s" % (r[0], "-" if r[1] == -12345 else r[1], " ".join(map(str, r[2:])) if c["info"] else "-")
    elif isinstance(r, tuple):
        shown = "%d %s" % (r[0], r[1] if r[0] else "-")
    else:
        shown = str(r)
    k = "%s %s" % (c["f"], shown.split()[0] if shown.split()[0] in ("0", "-1") else "fine")
    raised = [x for x in log if x.startswith("raise")]
    if k[-1] != "e" and log:
        k += " " + raised[0] if raised else " after " + [x for x in log if not x.startswith("decref")][-1].split()[0]
    if c["f"].startswith("process") and k.endswith("fine"):
        k += " by " + [x.split()[0] for x in log if x.split()[0] in ("gettime", "getrusage", "times", "clock")][-1]
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [shown, *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
