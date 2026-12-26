"""Differential test of posixpath.join, split and splitext and of ntpath.join, splitdrive and splitext over arbitrary arguments:
str, bytes, objects with a `__fspath__` that logs its call and gives a str, a bytes or another object or raises, and other objects;
`__class__` can be a property that logs its call and claims to be str or bytes, or raises (`TextLibs/PathPxJoin.lean`,
`PathPxExt.lean`, `PathNtExt.lean`, `PathNtJoin.lean`). ntpath runs with the pure-Python `splitroot`, as it does outside Windows.
"""

import ntpath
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


DRIVES = ["c:", "C:", "d:", "é:", "É:", "ı:", "I:", "İ:", "ß:", "::", "//a/b", "\\\\A\\b", "//s/é", "//S/É", "//s/", "//s", "//", "///a",
          "\\\\?\\UNC\\s\\t", "//?/unc/S/t", "//?/UnC/s", "\\\\?\\UNC", "//?/uŉc/a", "\\\\.\\dev", "//?/c:", "//s/ΑΣ", "//s/ας", "//ſ/b"]


def text(rng, nt):
    r = rng.random()
    if r < 0.12:
        return ""
    if r < 0.25:
        return rng.choice("/\\" if nt else "/") * rng.randint(1, 3)
    s = "".join(rng.choice("//..ab\\" + ":" * nt) for _ in range(rng.randint(1, 8)))
    if nt and rng.random() < 0.6:
        s = rng.choice(DRIVES) + rng.choice(["", "/", "\\", "a", ".a", s])
    return s if r < 0.9 else s + rng.choice(["é", "\ud800", "\0", "€.x"])


def value(rng, isb, nt):
    t = [ord(c) for c in text(rng, nt)]
    return {"b": [c % 256 for c in t]} if isb else {"s": t}


def gen_class(rng, c, a):
    """What `__class__` gives in the three questions of _check_arg_types: isinstance(s, str), isinstance(s, bytes), the name."""
    tape = [rng.choice(["str", "bytes", "own", "AE", "VE"]) for _ in range(2)] + [rng.choice(["str", "bytes", "own", "VE"])]
    if rng.random() < 0.5:
        tape = [rng.choice(["str", "bytes"])] * 3
    ask = lambda t, k: "r" if t == "VE" else t == k
    a |= {"tape": tape, "log": 1, "str": ask(tape[0], "str"), "bytes": ask(tape[1], "bytes")}
    a["repr"] = None if tape[2] == "VE" else repr(c if tape[2] == "own" else tape[2])
    return a


def gen_arg(rng, isb, p_bad, nt):
    if rng.random() < p_bad * 0.5:
        isb = not isb
    r = rng.random()
    if r < 0.6:
        return value(rng, isb, nt)
    if r < 0.6 + 0.15 * p_bad:
        c = rng.choice([*OTHER, *NAMES])
        a = {"cls": c, "repr": repr(c)}
        return gen_class(rng, c, a) if c in NAMES and rng.random() < 0.5 else a
    n = rng.choice(NAMES)
    a = {"cls": n, "repr": repr(n), "id": f"p{rng.randrange(1000)}"}
    if rng.random() < 0.5:
        a = gen_class(rng, n, a)
    r = rng.random()
    if r < p_bad:
        e = rng.choice(list(EXC))
        return {**a, "raise": [e, rng.choice(["x", ""])], "caught": issubclass(EXC[e], (TypeError, AttributeError, BytesWarning))}
    if r < p_bad * 1.3:
        return {**a, "bad": rng.choice(list(BAD))}
    return {**a, **value(rng, isb, nt)}


FNS = {"path.psplitobj": posixpath.split, "path.psplitextobj": posixpath.splitext,
       "path.nsplitdriveobj": ntpath.splitdrive, "path.nsplitextobj": ntpath.splitext}


def gen_case(rng):
    isb = rng.random() < 0.4
    if rng.random() < 0.6:
        p = rng.choice([0, 0.2, 0.5])
        nt = rng.random() < 0.6
        return {"mod": "textlibs", "fn": "path.njoinobj" if nt else "path.pjoinobj",
                "args": [gen_arg(rng, isb, p / 2, nt)] + [gen_arg(rng, isb, p, nt) for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 3, 5]))]}
    fn = rng.choice(list(FNS))
    return {"mod": "textlibs", "fn": fn, "args": [gen_arg(rng, isb, 0.15, fn[5] == "n")]}


def plain(a):
    return bytes(a["b"]) if "b" in a else "".join(map(chr, a["s"]))


def build(a):
    if "cls" not in a:
        return plain(a)
    if a["cls"] in OTHER:
        return OTHER[a["cls"]]
    k, ns = a.get("id", ""), {}
    if "tape" in a:
        tape = list(a["tape"])

        def get(self):
            LOG.append(k + ":class")
            t = tape.pop(0)
            if t in ("AE", "VE"):
                raise (AttributeError if t == "AE" else ValueError)("cls")
            return {"str": str, "bytes": bytes, "own": type(self)}[t]
        ns["__class__"] = property(get)

    def fspath(self):
        LOG.append(k)
        if "raise" in a:
            raise EXC[a["raise"][0]](a["raise"][1])
        return BAD[a["bad"]] if "bad" in a else plain(a)
    if "id" in a:
        ns["__fspath__"] = fspath
    return type(a["cls"], (), ns)()


def enc(v):
    return [isinstance(v, bytes), list(v) if isinstance(v, bytes) else list(map(ord, v))]


def outcome(thunk):
    try:
        return py_result(thunk)
    except KeyboardInterrupt as e:
        return {"exc": "KeyboardInterrupt", "msg": str(e)}


def run_python(c):
    args = [build(a) for a in c["args"]]
    LOG.clear()
    if c["fn"] in FNS:
        r = outcome(lambda: list(map(enc, FNS[c["fn"]](args[0]))))
    else:
        r = outcome(lambda: enc((ntpath if c["fn"] == "path.njoinobj" else posixpath).join(*args)))
    return {"ok": {"r": r, "log": list(LOG)}}


if __name__ == "__main__":
    assert ntpath.splitroot.__module__ == "ntpath"
    main(gen_case, run_python, default_cases=20000)
