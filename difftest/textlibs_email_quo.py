"""Lib/email/quoprimime.py and base64mime.py against lean/PyLean/TextLibs/Em/: the bodies on scripted objects and globals (scripted.py), and the
functions as they stand on texts and bytes, encoded ones damaged too.

    python3 difftest/textlibs_email_quo.py [--cases N] [--seed S]
"""
import email.base64mime as B
import email.quoprimime as Q
import types

import common
import scripted as X
import textlibs_cookies as C
from scripted import G, I, T, step

E, R = C.E, C.R
X.Base.__neg__ = lambda s: step("neg", s)
X.Base.__mul__ = lambda s, o: step("mul", s, o)
X.NAMES += [(getattr(Q, n), n) for n in ("_QUOPRI_HEADER_MAP", "_QUOPRI_BODY_MAP", "_QUOPRI_MAP", "_QUOPRI_BODY_ENCODE_MAP")]


def enc(v):
    return next(({"g": n} for o, n in X.NAMES if v is o), None) or C.enc(v)


X.enc = enc


def fake(name):
    g = G(name)
    return lambda *a, **k: step("call", g, *a, *k.items())


NEW = {Q: {n: fake(n) for n in ("chr", "ord", "int", "len", "quote", "unquote")}
       | {"_unquote_match": G("_unquote_match"), "re": types.SimpleNamespace(sub=fake("re.sub"), ASCII=G("re.ASCII"))},
       B: {n: fake(n) for n in ("len", "divmod", "b64encode", "b2a_base64", "a2b_base64", "bytes")}}
FNS = {f"{m.__name__[6:]}.{n}": (m, getattr(m, n)) for m, l in
       ((Q, "header_check body_check header_length body_length _max_append unquote quote _unquote_match header_encode header_decode body_encode decode"),
        (B, "header_length header_encode body_encode decode")) for n in l.split()}


def patched(m, name, thunk):
    new = {k: v for k, v in NEW[m].items() if k != name}
    old = {k: vars(m).get(k, X) for k in new}
    vars(m).update(new)
    try:
        return thunk()
    finally:
        for k, v in old.items():
            if v is X:
                del vars(m)[k]
            else:
                setattr(m, k, v)


def text(rng, top=256):
    r = rng.random()
    n = rng.choice([0, 1, 2, 3, 5, 8, 13, 30, 80])
    if r < .4:
        return "".join(rng.choice("ab =_\t\n\r\x0b\x85é.") for _ in range(rng.randrange(n + 1)))
    if r < .7:
        return "".join(rng.choice(["word", " ", "  ", "=", "\n", "\r\n", "\r", "é", "\t", " \n", "x" * rng.randrange(9), "=41", "=zz", "."]) for _ in range(rng.randrange(n + 1)))
    return "".join(chr(rng.choice([rng.randrange(128), rng.randrange(32, 127), rng.randrange(top), 32])) for _ in range(rng.randrange(n + 1)))


def damage(rng, t):
    t = list(t)
    for _ in range(rng.randrange(3)):
        if t:
            i = rng.randrange(len(t))
            t[i:i + rng.randrange(2)] = rng.choice(["", "=", " ", "\n", "=4", "=g1", "_", "\u2028", "=c3"])
    return "".join(t)


BY = lambda b: {"b": list(b)}


def real_case(rng):
    fn = rng.choice([f for f in FNS if f.split(".")[1] not in ("_max_append", "_unquote_match")] + ["quoprimime.body_encode", "quoprimime.decode"] * 4 + ["base64mime.body_encode"])
    m, name = fn.split(".")
    m = {"quoprimime": Q, "base64mime": B}[m]
    t = text(rng)
    data = t.encode("latin1")
    eol = rng.choice(["\n", "\n", "\r\n", "", "--", "\r"])
    if name in ("header_check", "body_check"):
        args = [I(rng.choice([rng.randrange(256), rng.randrange(-300, 300)]))]
    elif name in ("header_length", "body_length"):
        args = [BY(data)]
    elif name == "unquote":
        args = [T("=%02X" % rng.randrange(256))]
    elif name == "quote":
        args = [T(chr(rng.randrange(300)))]
    elif name == "header_encode":
        args = [BY(data), T(rng.choice(["utf-8", "iso-8859-1", ""]))]
    elif name == "header_decode":
        args = [T(damage(rng, Q.header_encode(data)[15:-2] if rng.random() < .8 else text(rng, 0x3000)))]
    elif fn == "quoprimime.body_encode":
        args = [T(text(rng, 0x2100) if rng.random() < .2 else t), I(rng.choice([4, 5, 6, 7, 10, 76, 3, 2 ** 70])), T(eol)]
    elif fn == "quoprimime.decode":
        args = [T(damage(rng, Q.body_encode(t, rng.choice([4, 5, 7, 20, 76]), rng.choice(["\n", "\r\n"]))) if rng.random() < .8 else text(rng, 0x2100)), T(eol)]
    elif name == "body_encode":
        args = [BY(data), I(rng.choice([4, 5, 6, 7, 8, 10, 76, 3, 1, 0, -1, 2 ** 70])), T(eol)]
    else:
        t = B.body_encode(data, rng.choice([4, 10, 76])) if rng.random() < .8 else t
        args = [rng.choice([lambda: T(damage(rng, t)), lambda: BY(damage(rng, t).encode("utf-8"))])()]
    return {"mod": "textlibs", "fn": "em." + fn, "args": args, "tape": [], "lim": 4300, "real": True}


def gen_case(rng):
    if rng.random() < .5:
        return real_case(rng)
    fn = rng.choice(list(FNS) + ["quoprimime.body_encode", "quoprimime.decode"] * 3)
    m, f = FNS[fn]
    p = rng.choice([1, .95, .85])
    act = lambda v: R(v) if rng.random() < p else X.g_raise(rng)
    args = [C.gv(rng) for _ in range(f.__code__.co_argcount)]
    tape = [C.gact(rng, p) for _ in range(rng.randint(0, 25))]
    small = lambda: I(rng.randrange(14))
    yes = lambda q=.7: R(rng.random() < q)
    tx = lambda: T(text(rng))
    if fn == "quoprimime.body_encode":
        args = [rng.choice([tx, tx, lambda: E(1)])(), rng.choice([I(4), I(5), I(7), I(4), I(3), E(2)]), rng.choice([T("\n"), T("\r\n"), E(3), None])]
        if rng.random() < .7:
            args[1:] = [rng.choice([I(4), I(5), I(9)]), T("\n")]
        tape = [act(rng.choice([small(), small(), small(), T("=20"), E(4)])) for _ in range(20)]
        if args[0] == E(1):
            tape = [yes(.9), act(rng.choice([tx(), E(5)])), R({"l": [tx(), tx()]})] + tape
    elif fn == "quoprimime.decode":
        args = [rng.choice([tx, tx, lambda: E(1)])(), rng.choice([T("\n"), T("\n"), T(""), E(3)])]
        tape = [act(rng.choice([small(), small(), small(), T("x"), E(4)])) for _ in range(20)]
        if args[0] == E(1):
            tape = [yes(.9), R({"l": [tx(), E(2)]})] + tape
    elif fn.endswith("_length") and m is Q:
        args = [rng.choice([BY(b"a c="), {"l": [I(3), I(300), E(1)]}, {"l": [I(3), I(-3)]}, E(1)])]
        tape = [act(rng.choice([small(), small(), E(2)])) for _ in range(9)]
        if args[0] == E(1):
            tape = [R(E(2)), act(small()), act(small()), act(small()), act(small()), {"stop": None}] + tape
    elif fn == "quoprimime._max_append":
        args[1] = rng.choice([tx(), I(65), E(2)])
        args[2] = rng.choice([small(), E(3)])
        tape = ([R({"g": "str"})] if args[1] == E(2) else [R(tx())] if "i" in args[1] else []) + [yes(.8), R(tx()), act(small()), act(small()), R(tx())] + tape
        args[0] = E(1)
    elif fn == "base64mime.header_length":
        tape = [act(small()), act(rng.choice([{"t": [small(), small()]}, {"l": [E(2), I(0)]}, {"t": [E(2), E(3)]}]))] + tape
    elif m is B:
        args[0] = rng.choice([tx(), BY(b"abc"), BY(b""), E(1), E(1), None])
        if fn.endswith(".header_encode") and "s" in (args[0] or {}):
            args = [T("abc"), T("ascii")]
        if fn.endswith("body_encode"):
            args[2] = rng.choice([T("\n"), T("\r\n"), T(""), E(3)])
        if rng.random() < .8 and args[0] != E(1):
            tape = [act(BY(b"QUJD\nRA==\n"))] + tape
    c = {"mod": "textlibs", "fn": "em." + fn, "args": args, "tape": tape, "lim": 4300}
    return c if in_model(c) else None


OUT = C.OUT + ["must be str", "expected str", "first arg must", "is not a", "ordinal", "codec", "decode() argument", "encode() argument", "replace() argument", "Empty", "unsupported operand"]


def in_model(c):
    try:
        r = run_python(c)["ok"]
    except C.Endless:
        return False
    return not ("msg" in r[0] and any(x in r[0]["msg"] for x in OUT) or C.bad_log(r))


def run_python(c):
    m, f = FNS[c["fn"][3:]]
    args = [X.dec(a) for a in c["args"]]
    if c.get("real"):
        return X.run(c, lambda: f(*args), enc)
    return X.run(c, lambda: patched(m, f.__name__, lambda: f(*args)), enc)


if __name__ == "__main__":
    common.main(gen_case, run_python)
