"""Differential test of Lib/secrets.py against lean/PyLean/CoreLibs/SecretsLib/.

Usage: python3 difftest/corelibs_secrets_diff.py [--cases N] [--seed S]

`random._urandom` is replaced by a function that logs its argument and returns the bytes of the case, of any length, or raises. An object
`S` takes the outcome of `<= 0` from the case, and so does `_randbelow` of an `S`; for an int, `_randbelow` is the one of SystemRandom.
"""

import random
import secrets

import common

STATE = {}


def show(x):
    return "None" if x is None else f"S{x.k}" if type(x) is S else str(x)


def urandom(n):
    STATE["log"].append("urandom " + show(n))
    if not STATE["bytes"]:
        return b""
    b = STATE["bytes"].pop(0)
    if b is None:
        raise ValueError("S")
    return bytes(b)


def answer(what):
    STATE["log"].append(what)
    if not STATE["answers"]:
        return 0
    a = STATE["answers"].pop(0)
    if a is None:
        raise ValueError("S")
    return a


class S:
    def __init__(self, k):
        self.k = k

    def __le__(self, o):
        return answer(f"S{self.k}<={o}") % 2 == 1


below = random.SystemRandom._randbelow


def randbelow(self, n):
    return S(answer(f"below S{n.k}")) if type(n) is S else below(self, n)


random._urandom = urandom
random.SystemRandom._randbelow = randbelow


def rbytes(rng, n):
    return [rng.choice([0, 1, 62, 63, 127, 128, 251, 255, rng.randrange(256)]) for _ in range(n)]


def gen(rng):
    fn = rng.choice(["randbelow", "randbelow", "token_bytes", "token_hex", "token_urlsafe"])
    if fn == "randbelow":
        n = rng.choice([0, 1, 2, 3, 5, 7, 8, 9, 255, 256, 257, 2**63, 2**64 + 1, 10**30, -1, -(2**70), rng.randrange(1, 1000)])
        size = (max(n, 0).bit_length() + 7) // 8
        # Mostly high bytes, so that draws are rejected.
        draws = [[rng.choice([255, 255, 254, 128, 127, 0, rng.randrange(256)]) for _ in range(size)] for _ in range(rng.randrange(8))]
    else:
        n = rng.choice([0, 1, 2, 3, 4, 5, 16, 31, 32, 33, -1, rng.randrange(80)])
        draws = [rbytes(rng, max(n, 0)) for _ in range(rng.randrange(1, 3))]
    if rng.random() < 0.2:
        draws = [rbytes(rng, rng.randrange(6)) for _ in range(3)]
    if draws and rng.random() < 0.15:
        draws[rng.randrange(len(draws))] = None
    k = rng.random()
    arg = None if k < 0.1 else {"s": rng.randrange(5)} if k < 0.25 else n
    answers = [rng.choice([0, 0, 1, 2, None]) for _ in range(rng.randrange(4))]
    return {"mod": "corelibs", "fn": "secrets." + fn, "arg": arg, "bytes": draws, "answers": answers}


def run(case):
    STATE.update(log=[], bytes=list(case["bytes"]), answers=list(case["answers"]))
    a = case["arg"]
    f = getattr(secrets, case["fn"].split(".")[1])
    try:
        r = f(S(a["s"]) if isinstance(a, dict) else a)
        out = list(r) if type(r) is bytes else [ord(c) for c in r] if type(r) is str else show(r)
    except Exception as e:
        out = {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": [out, STATE["log"]]}


if __name__ == "__main__":
    common.main(gen, run)
