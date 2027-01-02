"""The timers, the sets of signals and the functions that send a signal or wait for one of Modules/signalmodule.c: lean/PyLean/CoreLibs/Sgt against the C functions.

A case is one call, with the answers of the calls that it makes: the answers are taken in turn from a short list, and the calls that fail are given by their number. Compared are the result and the calls with their arguments in order. corelibs_sgt_shim.c compiles the file as a whole."""

import common
from corelibs_cln import build

shim = build("corelibs_sgt_shim")
COUNT = {}
FNS = "state time double retval defaultint alarm pause raise strsignal siginterrupt setitimer getitimer setof sigmask sigpending sigwait valid kill".split()
WEIGHT = [1, 6, 4, 5, 1, 2, 3, 5, 12, 10, 14, 7, 5, 8, 5, 5, 6, 8]
OBJECTS = {"modulestate", "newset", "long", "float", "pair", "str"}
# the calls that can fail, by their number, for each function
PLACES = dict(time=[0, 1], retval=[0, 1, 2], pause=[3], setitimer=[1, 2, 3, 4, 5, 6, 7, 8], getitimer=[1, 2, 3, 4], siginterrupt=[0, 1], kill=[0, 1, 2], sigwait=[1, 3], strsignal=[1], setof=[0, 1, 2, 4, 5], sigmask=[0, 1, 2, 3, 4, 6, 7], sigpending=[0, 1, 2, 3, 6], valid=[0, 1, 2, 3, 4, 7])
PLACES["raise"] = [1, 3]
TEXTS = [None, "Hangup", "Interrupt", "", "Unknown signal 32", "Real-time signal 5", "x Unknown signal", "Unknown signa", "unknown signal 3", "Unknown Unknown signal", "Unknown signaUnknown signal"]


def mask(rng):
    k = 0
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        k |= 1 << rng.choice([0, 1, 31, 32, 62, 63, rng.randrange(64)])
    return k if rng.random() < .97 else rng.choice([2**64 - 1, rng.getrandbits(64)])


def number(rng):
    return rng.choice([0, 1, 499999, 999999, 2**62, -1, rng.randrange(10**6), rng.randint(-2**40, 2**40)])


def signed(k):
    return k - 2**64 if k >= 2**63 else k


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    pool = []
    for _ in range(rng.choice([1, 2, 3, 5])):
        a = signed(mask(rng)) if f in ("sigmask", "sigpending", "valid") else rng.choice([0, 0x10000000, 0x14000000, 0xEFFFFFFF, 2**32 - 1, rng.getrandbits(32)]) if f == "siginterrupt" else number(rng)
        b = rng.choice([number(rng), rng.randint(1, 64)]) if f != "sigwait" else rng.choice([1, 64, rng.randint(-2**31, 2**31 - 1)])
        pool.append([rng.randrange(10, 99), a, b, number(rng), number(rng), rng.choice(TEXTS), rng.choice([0, 0, 0, 22])])
    fails = [[rng.choice(PLACES.get(f, [0])), rng.choice([-1, -1, 1, 22, 4])] for _ in range(rng.choice([0, 1, 1, 2]))]
    n = rng.choice([1, 64, 15, 2, 9, rng.randint(1, 64)]) if rng.random() < .8 else rng.choice([0, -1, 65, 66, 2**31 - 1, -2**31])
    return dict(mod="corelibs", fn="sgt.run", f=f, n=n, m=rng.choice([0, 0, 1, 2, -1]), t=number(rng), u=number(rng), k=mask(rng) if f != "kill" else rng.choice([0, 139637976727552, 2**64 - 1]), o=rng.choice([0, 1, 20, 30, rng.randrange(10, 99)]), i=rng.choice([0, 0, 1, 40]), fails=fails, pool=pool)


def run_python(c):
    log, fails = [], {}
    for i, e in c["fails"]:
        fails.setdefault(i, e)

    def told(what, *a):
        o, x, b, c1, d, text, err = c["pool"][len(log) % len(c["pool"])]
        fail = fails.get(len(log), 0)
        log.append(" ".join(map(str, (what, *a))))
        r = (0 if fail else o) if what in OBJECTS else fail
        return r, x % 2**32 if what in ("alarm", "getaction") else x, b, c1, d, text, err

    r = shim.run(told, c["f"], c["n"], c["m"], c["t"], c["u"], c["k"], c["o"], c["i"])
    shown = " ".join(map(str, r)) if isinstance(r, tuple) else str(r)
    k = "%s %s" % (c["f"], shown if shown in ("0", "-1") else "fine")
    raised = [x for x in log if x.startswith("raise ")]
    if not k.endswith("fine") and log:
        k += " " + raised[0] if raised else " after " + [x for x in log if not x.startswith("decref")][-1].split()[0]
    elif c["f"] == "strsignal":
        k += " None" if shown == "1" else " a text"
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [shown, *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
