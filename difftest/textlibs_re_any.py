"""`re.Scanner` and `re.PatternError.__init__` on scripted objects (scripted.py), against lean/PyLean/TextLibs/ReAnyObj.lean,
and `Scanner(lexicon, flags).scan(text)` with real phrases and texts and scripted actions (ReAnyLaw.lean)."""

import re
import re._constants as C
import types
import warnings

import common
import scripted as X
from scripted import G, I, T, dec, enc, g_act, g_raise, g_val, step

warnings.simplefilter("ignore")
P, K = re._parser, re._compiler


class Below(Exception):
    def __init__(self, msg):
        step("super.__init__", self, msg)


class Err(C.PatternError, Below):
    """Its attributes are scripted, and so is what `super().__init__` of `PatternError` calls."""

    def __init__(self):
        pass

    def __getattribute__(self, k):
        return step("get", self, G(k))

    def __setattr__(self, k, v):
        step("set", self, G(k), v)


ENC = X.enc
X.enc = lambda v: {"e": 0} if type(v) is Err else ENC(v)


class Parsed:
    """What the scripted parser gives: `(groups, lo, hi)`."""

    def __init__(self, v):
        self.v = v
        self.state = types.SimpleNamespace(groups=v[0])

    def getwidth(self):
        return self.v[1:]


def s_parse(phrase, flags):
    return Parsed(step("parse", phrase, flags))


def s_compile(p):
    s = p.state
    (op, (none, alts)), = p.data
    assert op is C.BRANCH and none is None and s.groupdict == {} and s.groupwidths[0] is None
    out = []
    for a in alts:
        (op, (gid, x, y, sub)), = a.data
        assert op is C.SUBPATTERN and x == y == 0 and a.state is s
        out.append((gid, sub.v))
    return step("compile", s.flags, s.groupwidths[1:], out)


ALPHA = ["a", "b", "ab", "a+", "b*", "[ab]", ".", "\\w", "\\w+", "\\s+", "\\d", "c|d", "(?:ab)+", "a*?", "", "^a", "a$", "\n", "é", "(?i)a",
         "A", "(a)", "(?P<x>b)", "(", "a{2}", "\\Z", "(?=a)a", "[^a]"]


def gen_real(rng, c):
    n = rng.choice([0, 1, 2, 2, 3, 4])
    mode = rng.random()
    phrases = []
    for _ in range(n):
        b = mode < 0.6 or (mode > 0.8 and rng.random() < 0.5)
        p = rng.choice(ALPHA[:24] if rng.random() < 0.85 else ALPHA)
        if rng.random() < 0.8 and "(" in p:
            p = "a"
        a = rng.choice([None, {"e": 200}, I(3), {"e": 1}, {"e": 2}, {"e": 100}, T("x")])
        phrases.append([b, X.cps(p) if b else list(p.encode()), a])
    text = "".join(rng.choice(["a", "b", "ab", "aab", " ", "c", "A", "é", "\n", "1"][:rng.choice([4, 10])])
                   for _ in range(rng.randint(0, 7)))
    s = T(text) if rng.random() < (0.5 if mode > 0.8 else mode < 0.6) else {"b": list(text.encode())}
    flags = rng.choice([0, 0, 0, 2, 8, 16, 32, 256, 32 | 2, 256 | 2, 2 | 8 | 16, 64])
    c.update(phrases=phrases, s=s, flags=flags, as_flag=rng.random() < 0.3, tape=[g_act(rng) for _ in range(8)])


def g_flags(rng):
    return rng.choice([I(0), I(2), {"f": 2}, {"f": 0}, {"f": 34}, {"e": 2}, {"e": 101}, None, True, T("a")])


def gen_init(rng, c):
    n = rng.randint(0, 4)
    p = 1 if rng.random() < 0.6 else 0.85
    ok = lambda v: {"ret": v} if rng.random() < p else g_raise(rng)
    item = lambda: {rng.choice("tl"): [rng.choice([T("a"), {"b": [98]}, {"e": 7}, None]), g_val(rng)]} if rng.random() < (1 + p) / 2 \
        else rng.choice([{"t": []}, {"t": [T("a")]}, {"l": [None] * 3}, T("ab"), T("abc"), T(""), None, I(4), {"b": [1, 2]}])
    flags, tape = g_flags(rng), []
    if type(flags) is dict and "e" in flags:
        tape.append(ok(rng.choice([None, {"g": "RegexFlag"}, {"g": "int"}, {"e": 3}])))
        if tape[-1] == {"ret": {"g": "RegexFlag"}}:
            tape.append(ok(rng.choice([I(2), None])))
    tape.append(ok(None))
    parsed = lambda: {"ret": {"t": [I(1 if rng.random() < (4 + p) / 5 else rng.choice([2, 3])), I(rng.randint(0, 3)), I(rng.randint(3, 9))]}} \
        if rng.random() < (1 + p) / 2 else g_raise(rng)
    items = [item() for _ in range(n)]
    if rng.random() < 0.5:
        lexicon = {rng.choice("tl"): items}
        tape += [parsed() for _ in items]
    elif rng.random() < 0.9:
        lexicon = {"e": 20}
        tape.append(ok({"e": 21}))
        for i in items:
            if rng.random() < 0.15:  # a pair that is scripted too
                tape += [{"ret": {"e": 22}}, ok({"e": 23}), ok(T("p")), ok(g_val(rng)), {"stop": None} if rng.random() < p else g_act(rng)]
            else:
                tape.append({"ret": i})
            tape.append(parsed())
        tape.append({"stop": g_val(rng)} if rng.random() < 0.8 else g_raise(rng))
    else:
        lexicon = g_val(rng)
    tape += [ok({"e": 30}), ok(None)]
    # a script that goes out of step must not give a parsed phrase that is no tuple
    c.update(lexicon=lexicon, flags=flags, tape=tape)


def gen_scan(rng, c):
    s = rng.choice(["", "a", "abcab", "aé\n"])
    p = 1 if rng.random() < 0.6 else 0.93
    ok = lambda v: {"ret": v} if rng.random() < p else g_raise(rng)
    tape = [ok({"e": 1}), ok({"e": 2}), ok({"e": 3}), ok({"e": 4})]
    i, n = 0, rng.randint(0, 4)
    for k in range(n):
        tape += [ok(rng.choice([{"e": 5}] * 9 + [True, I(3), T("m"), {"g": "m"}]))]
        tape += [ok(True), ok({"e": 6})]
        j = i + rng.choice([1, 1, 1, 2, 0]) if rng.random() < 0.9 else rng.choice([-1, 0, 2 ** 64])
        tape.append(ok(rng.choice([I(j)] * 12 + [{"e": 7}, None])))
        if j == i:
            break
        acts = [rng.choice([None, {"e": 200}, {"e": 8}, {"e": 101}, I(1), T("x"), {"g": "f"}]) for _ in range(rng.randint(1, 3))]
        lex = {rng.choice("tl"): [{rng.choice("tl"): [T("p"), a][:rng.choice([2] * 15 + [1])]} for a in acts]}
        tape += [ok(lex if rng.random() < 0.95 else {"e": 9})]
        last = rng.randint(1, len(acts))
        tape += [ok(rng.choice([I(last)] * 12 + [None, I(0), I(7), {"e": 7}]))]
        a = acts[last - 1]
        if type(a) is dict and (a.get("e", 200) < 200 or "g" in a):
            tape += [ok(None), ok({"e": 10}), ok(T("g")), ok(g_val(rng))]
        i = j
    tape += [{"ret": rng.choice([None, False, I(0)])}]
    c.update(s=T(s) if rng.random() < 0.9 else rng.choice([{"b": [97, 98]}, {"e": 11}, None, I(3)]), tape=tape)


def gen_error(rng, c):
    p = "".join(rng.choice("ab\n") for _ in range(rng.randint(0, 7)))
    pattern = rng.choice([T(p)] * 6 + [{"b": list(p.encode())}] * 3 + [{"e": 20}] * 2 + [None, I(3), {"f": 2}, True])
    r = rng.random()
    pos = I(rng.randint(-len(p) - 2, len(p) + 2)) if r < 0.7 else rng.choice([None, None, {"e": 1}, {"e": 101}, True, T("a"),
                                                                           I(rng.choice(X.HUGE)), I(10 ** 641)])
    msg = rng.choice([T("bad"), T(""), T("%d %s"), {"e": 5}, None, I(7)])
    q = 1 if rng.random() < 0.6 else 0.95
    ok = lambda v: {"ret": v} if rng.random() < q else g_raise(rng)
    tape = [ok(None)] * 3
    if msg == {"e": 5}:
        tape.append(ok(T("mm")))
    tape += [ok(rng.choice([None, I(rng.randint(0, 9)), True, {"e": 1}, T("b")])) for _ in range(rng.choice([0, 0, 25]))]
    tape = [ok(None) if a == {"ret": T("mm")} and msg != {"e": 5} else a for a in tape]
    if type(pattern) is dict and "s" in pattern and type(pos) is dict and "i" in pos and rng.random() < 0.8:
        tape += [ok(None), ok(None), ok(I(3)), ok(I(4))]
    c.update(msg=msg, pattern=pattern, pos=pos, tape=tape)


GEN = {"real": gen_real, "init": gen_init, "scan": gen_scan, "error": gen_error}


def gen_case(rng):
    fn = rng.choice(["real", "init", "scan", "scan", "error", "error"])
    c = {"mod": "textlibs", "fn": "reany." + fn, "lim": rng.choice([0, 640, 4300])}
    GEN[fn](rng, c)
    if fn == "init" and not in_step(c):
        return None
    return c


def in_step(c):
    """No `parse` meets a value that is no triple."""
    r = run_python(c)
    return r["ok"][0].get("exc") != "NotParsed"


class NotParsed(Exception):
    pass


def patched(c, thunk):
    old = P.parse, K.compile

    def parse(phrase, flags):
        v = step("parse", phrase, flags)
        if type(v) is not tuple or len(v) != 3 or not all(type(x) is int for x in v):
            raise NotParsed
        return Parsed(v)
    P.parse, K.compile = parse, s_compile
    try:
        return X.run(c, thunk)
    finally:
        P.parse, K.compile = old


def run_python(c):
    fn = c["fn"][6:]
    v = lambda k: dec(c[k])
    if fn == "error":
        return X.run(c, lambda: C.PatternError.__init__(Err(), v("msg"), v("pattern"), v("pos")))
    if fn == "init":
        return patched(c, lambda: re.Scanner.__init__(X.Ext(0), v("lexicon"), v("flags")))
    if fn == "scan":
        return X.run(c, lambda: re.Scanner.scan(X.Ext(0), v("s")))

    def real():
        lexicon = [("".join(map(chr, t)) if b else bytes(t), dec(a)) for b, t, a in c["phrases"]]
        s = re.Scanner(lexicon, re.RegexFlag(c["flags"]) if c["as_flag"] else c["flags"])
        assert s.lexicon is lexicon
        ENC2 = X.enc
        X.enc = lambda v: {"e": 0} if v is s else ENC2(v)
        try:
            return s.scan(v("s"))
        finally:
            X.enc = ENC2
    return X.run(c, real)


if __name__ == "__main__":
    common.main(gen_case, run_python)
