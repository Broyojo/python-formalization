"""The locks of Python/lock.c: lean/PyLean/CoreLibs/Lkc against the C functions.

A case is one call with any words of the locks, and what comes before each atomic operation and call: the answer of the outside, and a change of a word by another thread. Compared are the result, the words at the end, and the operations and calls with their words in order. corelibs_lkc_shim.c compiles the whole file, and _PyTime_Add() out of Python/pytime.c."""

import os
import re
import tempfile

import common
from corelibs_cln import SRC, build

with tempfile.TemporaryDirectory() as tmp:
    text = (SRC / "Python/lock.c").read_text()
    a, b = text.split("#undef PyMutex_Lock\n")
    assert "#include" not in b
    for name, part in (("lock_text.h", a), ("lock_end.h", re.sub(r"^#undef \w+\n", "", b, flags=re.M))):
        with open(tmp + "/" + name, "w") as f:
            f.write(part)
    with open(tmp + "/time_text.h", "w") as f:
        f.write(re.search(r"^static inline int\npytime_add\(.*?^}\n.*?^}\n", (SRC / "Python/pytime.c").read_text(), re.M | re.S).group())
    os.environ["CPATH"] = tmp
    shim = build("corelibs_lkc_shim")
    del os.environ["CPATH"]
COUNT = {}

# the word that a function works on
WORD = dict(locktimed=1, tryunlock=1, lock=1, unlock=1, islocked=1, unpark=1, rawlock=4, rawunlock=4, isset=2, notify=2, wait=2, waittimed=2, unlockonce=2, once=2, ownedby=5, recislocked=5, reclock=5, reclocktimed=1, rectryunlock=5, recunlock=5, recatfork=5,
            setparked=3, rlock=3, runlock=3, wlock=3, wunlock=3, seqlock=7, seqabandon=7, sequnlock=7, seqbegin=7, seqend=7, seqafterfork=7)
WEIGHT = dict(locktimed=16, tryunlock=4, lock=3, unlock=3, rawlock=6, rawunlock=4, unpark=3, waittimed=4, wait=2, once=6, unlockonce=2, reclocktimed=6, rectryunlock=3, recunlock=2, rlock=4, wlock=4, setparked=2, seqlock=3)
FNS = [*WORD, "yield", "readercount"]
IDS = [7, 7, 8, 2**62 + 5, 0]


def value(rng, kind):
    if kind == 1:
        return rng.choice([0, 1, 1, 2, 3, 3])
    if kind == 2:
        return rng.choice([0, 0, 1, 1, 2, 3, 3, 4])
    if kind == 3:
        return rng.choice([0, 0, 1, 2, 3, 4, 6, 8, 4 * rng.randint(1, 2**60) + rng.choice([0, 2])])
    if kind == 4:
        return rng.choice([0, 1, 1]) + 2 * rng.choice([0, 0, 1, 2, rng.randint(1, 8)])
    if kind == 5:
        return rng.choice(IDS)
    if kind == 6:
        return rng.choice([0, 0, 1, 2, 2**64 - 1, 2**64 - 2])
    return rng.choice([0, 1, 2, 3, 2**32 - 1, 2**32 - 2, rng.randrange(2**32)])


def gen_case(rng):
    f = rng.choices(FNS, [WEIGHT.get(f, 1) for f in FNS])[0]
    k = WORD.get(f, 1)
    byte = [0, 1, 1, 2] if f in ("isset", "notify", "wait", "waittimed") else [0, 0, 1, 3, 4]
    now = rng.choice([10**9, 10**15, 0, 2**63 - 2 * 10**6])
    val = lambda: rng.choice(byte) if k == 2 else value(rng, k)
    busy = rng.choice([.1, .3, .6])
    tape = []
    for i in range(rng.choice([4, 8, 20, 40])):
        r = rng.choice([0, 0, 0, -1, -2, -3, -3, 0, 1]) if f != "rawlock" else rng.choice([0, 0, -3])
        if f in ("once", "locktimed", "reclocktimed") and rng.random() < .3:
            r = 0
        a = rng.choice(IDS) if f.startswith("rec") and rng.random() < .8 else rng.choice([now, now + 1, now + 10**6, now + 10**6 + 1, 0, -5, 1, 1000])
        change = [0, 0]
        if f == "unlockonce" or rng.random() < busy:
            change = [k, val()]
            if f == "runlock" and change[1] < 4:
                change[1] += 4
        if f.startswith("rec") and rng.random() < .1:
            change = [6, value(rng, 6)]
        tape.append([i, r, a, rng.choice([0, 0, 1, now + 10**6, now]), rng.choice([0, 1, 5]), *change])
    s = [value(rng, i) for i in range(1, 8)]
    s[1] = rng.choice(byte)
    if f == "runlock" and s[2] < 4:
        s[2] += 4
    n = rng.choice([0, 1, -1, 2, 7]) if f not in ("setparked", "readercount", "seqend", "ownedby") else value(rng, k if k != 1 else 3)
    if f == "ownedby" and n >= 2**63:
        n = 8
    if f == "seqend" and rng.random() < .5:
        n = s[6]
    t = rng.choice([0, -1, -1, 1, 1000, 10**9, 2**63 - 1]) if f != "unpark" else rng.choice([now, now - 1, now + 1, 0])
    # another thread stops in the end, and lets the function go on
    last = {1: 0, 2: rng.choice([1, 1]) if byte[-1] == 2 else 4, 3: 0, 4: 0, 7: 2}.get(k)
    if last is not None:
        tape.append([len(tape) + rng.choice([0, 3]), 0, 7, 1, 0, k, last])
    return dict(mod="corelibs", fn="lkc.run", f=f, n=n, t=t, flags=rng.choice([0, 1, 1, 2, 3, 4, 5, 8, 11, 11, 15]), s=s, nexts=[0] + [rng.choice([0, rng.randint(1, 8)]) for _ in range(8)], tape=tape)


class Long(Exception):
    pass


def run_python(c):
    log, tape = [], {t[0]: t[1:] for t in c["tape"]}

    def told(line):
        e = tape.get(len(log), [0] * 6)
        log.append(line)
        return tuple(e)

    r, s = shim.run(told, c["f"], c["n"], c["t"], c["flags"], tuple(c["s"]), c["nexts"])
    k = "%s %s" % (c["f"], r if r in ("0", "-1", "1", "2", "no", "void", "fatal") else "n")
    calls = {x.split()[0] for x in log}
    for x in ("raise", "pendingcalls", "park", "unpark", "unparkall", "semawait", "semawakeup", "once", "yield"):
        if x in calls:
            k += " " + x
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [r, " ".join(map(str, s)), *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
