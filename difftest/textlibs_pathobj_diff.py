"""Differential test of posixpath.join, split and splitext over arbitrary arguments: str, bytes, objects with a
`__fspath__` that logs its call and gives a str, a bytes or another object or raises, and other objects
(`TextLibs/PathPxJoin.lean`, `splitP` and `splitextP` of `TextLibs/PathModel.lean`).
"""

import posixpath
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main, py_result  # noqa: E402


class TE(TypeError):
    pass


class BW(BytesWarning):
    pass


EXC = {c.__name__: c for c in (ValueError, TypeError, AttributeError, BytesWarning, KeyboardInterrupt, OSError, RuntimeError, TE, BW)}
NAMES = ["PL", "PathLike", "é", "a'b", "a\"b", "a'\"b", "x" * 250, "é" * 120, "x" + "é" * 120]
BAD = {"int": 5, "NoneType": None, "bytearray": bytearray(b"a"), "list": []}
OTHER = {**BAD, "tuple": (), "type": int}
LOG = []


def text(rng):
    r = rng.random()
    if r < 0.12:
        return ""
    if r < 0.25:
        return "/" * rng.randint(1, 3)
    s = "".join(rng.choice("//..ab\\") for _ in range(rng.randint(1, 8)))
    return s if r < 0.9 else s + rng.choice(["é", "\ud800", "\0", "€.x"])


def value(rng, isb):
    t = [ord(c) for c in text(rng)]
    return {"b": [c % 256 for c in t]} if isb else {"s": t}


def gen_arg(rng, isb, p_bad):
    if rng.random() < p_bad * 0.5:
        isb = not isb
    r = rng.random()
    if r < 0.6:
        return value(rng, isb)
    if r < 0.6 + 0.15 * p_bad:
        c = rng.choice([*OTHER, *NAMES])
        return {"cls": c, "repr": repr(c)}
    n = rng.choice(NAMES)
    a = {"cls": n, "repr": repr(n), "id": f"p{rng.randrange(1000)}"}
    r = rng.random()
    if r < p_bad:
        e = rng.choice(list(EXC))
        return {**a, "raise": [e, rng.choice(["x", ""])], "caught": issubclass(EXC[e], (TypeError, AttributeError, BytesWarning))}
    if r < p_bad * 1.3:
        return {**a, "bad": rng.choice(list(BAD))}
    return {**a, **value(rng, isb)}


def gen_case(rng):
    isb = rng.random() < 0.5
    if rng.random() < 0.6:
        p = rng.choice([0, 0.2, 0.5])
        return {"mod": "textlibs", "fn": "path.pjoinobj", "args": [gen_arg(rng, isb, p / 2)] + [gen_arg(rng, isb, p) for _ in range(rng.randint(0, 5))]}
    a = gen_arg(rng, isb, 0.15)
    if "cls" in a:
        n = a["cls"] if a["cls"] in OTHER else "NoneType"
        a = {"o": n} if "id" not in a else {"pl": a if "raise" in a or "bad" in a else {k: a[k] for k in a if k in "bs"}}
    return {"mod": "textlibs", "fn": rng.choice(["path.psplit", "path.psplitext", "path.psplitext"]), "args": [a]}


def plain(a):
    return bytes(a["b"]) if "b" in a else "".join(map(chr, a["s"]))


def build(a, name=None):
    if "pl" in a:
        a, name = {**a["pl"], "id": "p"}, "PL"
    if "o" in a:
        return OTHER[a["o"]]
    if "id" not in a:
        return plain(a) if "cls" not in a else OTHER[a["cls"]] if a["cls"] in OTHER else type(a["cls"], (), {})()

    def fspath(self):
        LOG.append(a["id"])
        if "raise" in a:
            raise EXC[a["raise"][0]](a["raise"][1])
        return BAD[a["bad"]] if "bad" in a else plain(a)
    return type(name or a["cls"], (), {"__fspath__": fspath})()


def enc(v):
    return [isinstance(v, bytes), list(v) if isinstance(v, bytes) else list(map(ord, v))]


def outcome(thunk):
    try:
        return py_result(thunk)
    except KeyboardInterrupt as e:
        return {"exc": "KeyboardInterrupt", "msg": str(e)}


def run_python(c):
    args = [build(a) for a in c["args"]]
    if c["fn"] == "path.pjoinobj":
        LOG.clear()
        r = outcome(lambda: enc(posixpath.join(*args)))
        return {"ok": {"r": r, "log": list(LOG)}}
    f = posixpath.split if c["fn"] == "path.psplit" else posixpath.splitext
    return outcome(lambda: list(map(enc, f(args[0]))))


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=20000)
