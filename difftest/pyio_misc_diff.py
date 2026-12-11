"""Differential test: pure helpers of _pyio against the Lean models.

Usage: python3 difftest/pyio_misc_diff.py [--cases N] [--seed S]

TextIOWrapper._pack_cookie / _unpack_cookie (called unbound: they do not use self),
_new_buffersize, and text_encoding under every value of sys.flags.utf8_mode and
sys.flags.warn_default_encoding (by swapping the `sys` that _pyio reads for a stand-in
whose `flags` carry them), with warnings.warn swapped for a scripted callback that logs
its arguments and returns or raises. Exits non-zero on any
mismatch. See difftest/common.py.
"""

import builtins
import types
import warnings

import _pyio

import common
import pyio_diff

P = _pyio.TextIOWrapper
B64 = [0, 1, 2, 2**32, 2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1]
EDGE = [0, 1, -1, 2, 255, 256, 2**64 - 1, 2**64, 2**64 + 1, 2**128 - 1, 2**128, 2**192,
        2**256 - 1, 2**256, 2**256 + 1, 2**257 - 1, 2**257, 2**257 + 5, 2**300, -2**64, -2**257]
NB = [0, 1, 255, 256, 65535, 65536, 65537, 65543, 131072, 2**20 - 1, 2**20, 2**20 + 7,
      2**20 + 8, 2**20 + 9, 2**31, 2**63 - 1, 2**64, -1, -5]


def field(rng):
    r = rng.random()
    if r < 0.5:
        return rng.choice(B64)
    if r < 0.8:
        return rng.randrange(0, 2**64)
    if r < 0.9:
        return rng.choice([2**64, 2**64 + 3, 2**70, 2**200])
    return rng.choice([-1, -2**63, -2**64 - 1, -(2**100)])


def gen_case(rng):
    k = rng.random()
    if k < 0.35:
        return {"mod": "pyio", "fn": "cookie_pack", "p": field(rng), "d": field(rng),
                "b": field(rng), "e": rng.random() < 0.5, "c": field(rng)}
    if k < 0.7:
        r = rng.random()
        if r < 0.3:
            x = rng.choice(EDGE)
        elif r < 0.8:
            x = rng.randrange(0, 2**257)
        else:
            x = rng.randrange(-2**300, 2**300)
        return {"mod": "pyio", "fn": "cookie_unpack", "x": x}
    if k < 0.85:
        n = rng.choice(NB) if rng.random() < 0.5 else rng.randrange(0, 2**rng.randint(1, 40))
        return {"mod": "pyio", "fn": "newbuf", "n": n}
    enc = rng.choice([None, None, None, {"s": [ord(c) for c in "utf-8"]}, {"s": []},
                      {"s": [ord(c) for c in "locale"]}, 5, 0, False, True])
    fails = None if rng.random() < 0.5 else {"raise": rng.choice(WEXC), "msg": rng.choice(["m", ""])}
    return {"mod": "pyio", "fn": "textenc", "enc": enc,
            "stacklevel": rng.choice([1, 2, 3, 0, -1, 2**63, -2**64]),
            "utf8": rng.random() < 0.5, "warn": rng.random() < 0.5, "fails": fails}


WEXC = ["EncodingWarning", "ValueError", "RuntimeError", "TypeError"]


def run_python(c):
    fn = c["fn"]
    if fn == "cookie_pack":
        return {"ok": P._pack_cookie(None, c["p"], c["d"], c["b"], c["e"], c["c"])}
    if fn == "cookie_unpack":
        return {"ok": list(P._unpack_cookie(None, c["x"]))}
    if fn == "newbuf":
        return {"ok": _pyio._new_buffersize(c["n"])}
    enc = c["enc"]
    if isinstance(enc, dict):
        enc = "".join(map(chr, enc["s"]))
    real, real_warn = _pyio.sys, warnings.warn
    calls = []

    def warn(message, category, stacklevel):
        calls.append([message, category.__name__, stacklevel])
        if c["fails"] is not None:
            raise getattr(builtins, c["fails"]["raise"])(c["fails"]["msg"])

    _pyio.sys = types.SimpleNamespace(flags=types.SimpleNamespace(
        utf8_mode=int(c["utf8"]), warn_default_encoding=int(c["warn"])))
    warnings.warn = warn
    try:
        try:
            r = {"ok": pyio_diff.enc(_pyio.text_encoding(enc, c["stacklevel"]))}
        except Exception as e:
            r = pyio_diff.norm(e)
    finally:
        _pyio.sys, warnings.warn = real, real_warn
    return {"ok": {"r": r, "calls": calls}}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
