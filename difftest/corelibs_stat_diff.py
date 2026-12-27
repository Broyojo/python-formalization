"""Differential test of Lib/stat.py and Modules/_stat.c against lean/PyLean/CoreLibs/StatLib/.

Usage: python3 difftest/corelibs_stat_diff.py [--cases N] [--seed S]

Lib/stat.py is loaded without `_stat`, whose functions replace its own. The argument is an int, a bool or an object `S` whose `&`, `==` and
truth write to a log and take their outcome from a tape. `_stat`, on a platform with a 32-bit mode_t, gets the same ints.
"""

import sys

import _stat
import common

real, sys.modules["_stat"] = _stat, None
sys.modules.pop("stat", None)
import stat  # noqa: E402

sys.modules["_stat"] = real
assert stat.filemode is not _stat.filemode

STATE = {}


def show(x):
    return f"S{x.k}" if type(x) is S else str(x)


def take(line):
    STATE["log"].append(line)
    if not STATE["tape"]:
        return 0
    o = STATE["tape"].pop(0)
    if o is None:
        raise ValueError("S")
    return dec(o)


class S:
    __hash__ = None

    def __init__(self, k):
        self.k = k

    def __and__(self, o):
        return take(f"S{self.k}&{o}")

    def __eq__(self, o):
        return take(f"S{self.k}=={o}")

    def __bool__(self):
        r = take(f"bool S{self.k}")
        return True if type(r) is S else r != 0


def dec(j):
    return S(j["s"]) if isinstance(j, dict) else j


NAMES = "S_IMODE S_IFMT S_ISDIR S_ISCHR S_ISBLK S_ISREG S_ISFIFO S_ISLNK S_ISSOCK filemode filemode filemode".split()


def gen(rng):
    k = rng.random()
    if k < 0.6:
        n = rng.randrange(65536)
    elif k < 0.7:
        n = rng.choice([0, 1, -1, 2**16, 2**32, 2**63, 2**64, 2**16 - 1, 2**32 - 1, 2**64 - 1, -(2**64), 10**30, True, False])
    elif k < 0.8:
        n = rng.randrange(-(2**70), 2**70) >> rng.randrange(70)
    else:
        n = {"s": 0}
    tape = []
    if isinstance(n, dict):
        for _ in range(rng.randrange(1, 60)):
            t = rng.random()
            tape.append(None if t < 0.02 else {"s": rng.randrange(1, 9)} if t < 0.6 else rng.choice(
                [True, False, False, 0, 1, 0o100000, 0o40000, 0o400, 0o200, 0o100, 0o4100]))
    return {"mod": "corelibs", "fn": "stat." + rng.choice(NAMES), "arg": n, "tape": tape}


def outcome(f, *a):
    try:
        return show(f(*a))
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def run(case):
    STATE.update(log=[], tape=list(case["tape"]))
    a, name = case["arg"], case["fn"].split(".")[1]
    r = outcome(getattr(stat, name), dec(a))
    return {"ok": [r, STATE["log"], outcome(getattr(_stat, name), a) if type(a) is int else None]}


if __name__ == "__main__":
    common.main(gen, run)
