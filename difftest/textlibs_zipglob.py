"""Lib/zipfile/_path/glob.py on scripted objects and globals (scripted.py), against lean/PyLean/TextLibs/Zg/Body.lean, and `Translator('/').translate`
on texts, against Text.lean and Law.lean.

    python3 difftest/textlibs_zipglob.py [--cases N] [--seed S]
"""
import re
import types
import zipfile._path.glob as M

import common
import scripted as X
from scripted import G, I, T, dec, enc, step

Base = X.Base
for _op, _name in (("__ne__", "ne"), ("__le__", "le"), ("__ge__", "ge")):
    setattr(Base, _op, (lambda n: lambda s, o: step(n, s, o))(_name))


class Endless(BaseException):
    """An iterator is asked when the tape is empty: it would give None for ever."""


def _next(self):
    if not X.ST.tape:
        raise Endless
    return step("next", self)


Base.__next__ = _next
X.CLOSURES.add("handle_segment")
REAL = M.Translator("/")
FNS = {n: getattr(M.Translator, n) for n in ("__init__", "translate", "extend", "match_dirs", "translate_core", "replace", "restrict_rglob", "star_not_empty")}
FNS["separate"] = M.separate
_got = []
_re, M.re = M.re, types.SimpleNamespace(escape=re.escape, sub=lambda p, f, t: _got.append(f))
REAL.star_not_empty("a")
M.re = _re
FNS["handle_segment"] = _got[0]
NEW = {"re": types.SimpleNamespace(**{n: G("re." + n) for n in ("escape", "split", "sub", "finditer")}), "set": G("set"), "map": G("map"), "separate": G("separate"),
       "_default_seps": G("_default_seps")}


def patched(thunk):
    old = {k: vars(M).get(k, X) for k in NEW}
    vars(M).update(NEW)
    try:
        return thunk()
    finally:
        for k, v in old.items():
            if v is X:
                del vars(M)[k]
            else:
                setattr(M, k, v)


def gv(rng):
    if rng.random() < .6:
        return {"e": rng.randint(1, 7)}
    return rng.choice([None, True, False, I(rng.randint(-3, 9)), T(rng.choice(["", "*", "**", "a**", "/"]))])


def gact(rng, p):
    return {"ret": gv(rng)} if rng.random() < p else X.g_raise(rng)


E = lambda n: {"e": n}
R = lambda v: {"ret": v}


def gen_case(rng):
    if rng.random() < .5:
        al = rng.choice(["*/ab", "*/?.a", "*/[]?a!-", "*/\\+ab.[", "*/?\n[]é", "a-~ #&{}()|^$\t"])
        t = "".join(rng.choice(al) for _ in range(rng.randrange(9)))
        if rng.random() < .4:
            t = "/".join(rng.choice(["*", "**", "a", "*.py", "?", "[a*]b", "", "a?*b", "\\*", "[", "x]"]) for _ in range(rng.randrange(5)))
        return {"mod": "textlibs", "fn": "zipglob." + rng.choice(["text", "text", "separate_text"]), "args": [T(t)], "tape": [], "lim": 4300}
    fn = rng.choice([*FNS, "replace", "restrict_rglob", "restrict_rglob", "__init__"])
    p = rng.choice([1, .95, .8])
    args = [E(1), gv(rng)] if fn not in ("separate", "handle_segment") else [gv(rng) if fn == "separate" else E(2)]
    tape = [gact(rng, p) for _ in range(rng.randint(0, 14))]
    yes = lambda q=.7: R(rng.random() < q)
    tx = lambda: R(rng.choice([T("x"), T("/"), T(""), E(5)]))
    if fn == "translate":
        tape = [R(E(2)), R(E(3)), R(E(4))] + tape
    elif fn == "__init__" and rng.random() < .7:
        args[1] = rng.choice([T("/"), E(2), E(2)])
        tape = ([yes()] if args[1] == E(2) else []) + [R(E(3)), R(E(4)), rng.choice([yes(), R(E(5))])] + [yes()] + tape
    elif fn == "translate_core" and rng.random() < .8:
        tape = [R(E(2)), R(None), R(E(3)), R(E(4)), R(gv(rng)), R(gv(rng)), R({"l": [T(rng.choice(["a", "", "bc"])) for _ in range(rng.randrange(4))]})]
        if rng.random() < .3:
            tape[rng.randrange(7)] = X.g_raise(rng)
    elif fn == "replace" and rng.random() < .8:
        args[1] = E(2)
        tape = [R(E(3)), rng.choice([R(None), R(T("")), R(T("[a]")), R(E(4))])]
        if tape[1] == R(E(4)):
            tape.append(yes(.3))
        tape += [R(E(3)), R(gv(rng)), R(E(5)), R(E(6)), R(E(5)), R(E(6)), R(E(7)), R(gv(rng)), tx(), tx(), R(E(4)), R(E(3)), R(gv(rng))]
        if rng.random() < .3:
            tape[rng.randrange(len(tape))] = X.g_raise(rng)
    elif fn == "restrict_rglob" and rng.random() < .9:
        segs = rng.choice([E(3), {rng.choice("tl"): [rng.choice([T("**"), T("a"), T("*"), T("a**"), T(""), E(4), E(5)]) for _ in range(rng.randrange(6))]}])
        tape = [R(gv(rng)), rng.choice([tx(), R(T("/")), R(T("/"))]), R(segs)]
        if tape[1] == R(E(5)):
            tape.insert(2, R(T("s")))
        if segs == E(3):
            tape += [R(E(6))] + [x for _ in range(rng.randrange(5)) for x in rng.choice([[R(T("**"))], [R(T("a"))], [R(E(4)), yes(.5), rng.choice([yes(.5), R(E(5))])]])] + [{"stop": None}]
        else:
            tape += [rng.choice([yes(.5), yes(.5), R(E(6))]) for _ in range(9)]
        if rng.random() < .3:
            tape[rng.randrange(len(tape))] = X.g_raise(rng)
    elif fn in ("star_not_empty",) and rng.random() < .8:
        tape = [R(gv(rng)), rng.choice([tx(), R(T("/"))])] + tape
    elif fn == "handle_segment":
        tape = [R(E(3)), rng.choice([R(T("*")), R(T("a")), R(E(4))])] + tape
    c = {"mod": "textlibs", "fn": "zipglob." + fn, "args": args, "tape": tape, "lim": 4300}
    return c if in_model(c) else None


OUT = ["has no attribute", "'in <string>'", "is not iterable", "not a container", "argument of type", "can only join an iterable", "sequence item", "<", "'G' object", "not type"]


def bad_log(v):
    return type(v) is dict and "?" in v or type(v) in (list, tuple) and any(map(bad_log, v)) or type(v) is dict and any(map(bad_log, v.values()))


def in_model(c):
    """No operation that the scripted world leaves out: an attribute of a built-in value, `in` on a value that has none, `''.join` of a scripted object."""
    try:
        r = run_python(c)["ok"]
    except Endless:
        return False
    return not ("msg" in r[0] and any(x in r[0]["msg"] for x in OUT) or bad_log(r)) and not (c["fn"].endswith("core") and any(l[0] == {"g": "iter"} for l in r[1]))


def run_python(c):
    fn = c["fn"][8:]
    args = [dec(a) for a in c["args"]]
    if fn == "text":
        r = X.run(c, lambda: REAL.translate(args[0]))
        # the text segment by segment
        ret = r["ok"][0]
        r["seg"] = None if "[" in args[0] else ret["ret"] if "ret" in ret else False
        return r
    if fn == "separate_text":
        return {"ok": enc([(m["set"], m[0]) for m in M.separate(args[0])])}
    return X.run(c, lambda: patched(lambda: FNS[fn](*args)))


if __name__ == "__main__":
    common.main(gen_case, run_python)
