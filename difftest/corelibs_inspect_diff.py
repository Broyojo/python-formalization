"""Differential test of the signature objects of Lib/inspect.py against lean/PyLean/CoreLibs/InspectMod/.

Usage: python3 difftest/corelibs_inspect_diff.py [--cases N] [--seed S]

It also tests the laws directly: a real function made by `def` with the text of the signature takes the same calls as
`bind` and gets the same values, `BoundArguments` makes the same call again, and the text gives an equal signature.
"""

import functools
import inspect
import pickle

import common

P, S, B, E = inspect.Parameter, inspect.Signature, inspect.BoundArguments, inspect._empty
KINDS = list(inspect._ParameterKind)
LOG, FAILS = [], set()


class Own(Exception):
    pass


class O:
    """An object that writes down what it is asked."""

    def __init__(self, n):
        self.n = n

    def ask(self, name, more=""):
        LOG.append(f"{name} {self.n}{more}")
        if (name, self.n) in FAILS:
            raise Own(self.n)

    def __eq__(self, other):
        self.ask("eq", " empty" if other is E else f" {other.n}")
        n = self.n
        return True if n == 7 else self if n == 8 else NotImplemented if n == 6 else self is other

    def __bool__(self):
        self.ask("bool")
        return self.n != 8

    def __hash__(self):
        self.ask("hash")
        return self.n

    def __repr__(self):
        self.ask("repr")
        return f"<{self.n}>"


class BadHash:
    def __hash__(self):
        raise RuntimeError("h")


OBJS = {n: O(n) for n in range(1, 12)} | {1000 + i: i for i in range(6)} | {1006: [], 1007: BadHash()} | {2000 + i: f"s{2000 + i}" for i in range(4)}
IDS = {id(o): n for n, o in OBJS.items()}


def num(o):
    return None if o is E else IDS[id(o)] if id(o) in IDS else int(o[1:]) if type(o) is str else 1000 + o


class P1(P):
    pass


P1.__name__ = "P"


class S1(S):
    pass


S1.__name__ = "S"


class B1(B):
    pass


B1.__name__ = "B"


def obj(n):
    return E if n is None else OBJS[n]


def mk(p):
    q = P.__new__(P)
    q._name, q._kind, q._default, q._annotation = p["n"], KINDS[p["k"]], obj(p["d"]), obj(p["a"])
    return q


def mks(l, ids):
    """One object for one id."""
    return [ids.setdefault(p["id"], mk(p)) for p in l]


def sig(j, ids, cls=S):
    s = cls.__new__(cls)
    ps = mks(j["ps"], ids)
    s._parameters = inspect.types.MappingProxyType(inspect.OrderedDict((p.name, p) for p in ps))
    s._return_annotation = obj(j["ret"])
    return s


def slots(j, cls=P):
    q = cls.__new__(cls)
    if "n" in j:
        q._name = j["n"]
    if "k" in j:
        q._kind = KINDS[j["k"]]
    if "d" in j:
        q._default = obj(j["d"])
    if "a" in j:
        q._annotation = obj(j["a"])
    return q


def encslots(q):
    r = []
    for n, f in ("_name", str), ("_kind", int), ("_default", num), ("_annotation", num):
        r.append(f(getattr(q, n)) if hasattr(q, n) else "unset")
    return r


def exc(f, enc):
    try:
        v = f()
    except Own as e:
        return {"user": e.args[0]}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": e.args[0] if isinstance(e, KeyError) is False else repr(e.args[0])}
    return enc(v)


def logged(f, enc):
    LOG.clear()
    r = exc(f, enc)
    return {"r": r, "log": list(LOG)}


none = lambda v: None
same = lambda v: v


def encarg(v):
    return {"t": [num(x) for x in v]} if type(v) is tuple else {"d": enckw(v)} if type(v) is dict else num(v)


def enckw(d):
    return [[k, num(v)] for k, v in d.items()]


def encargs(d):
    return [[k, encarg(v)] for k, v in d.items()]


def decargs(l):
    return {k: tuple(obj(x) for x in v["t"]) if type(v) is dict and "t" in v else {n: obj(x) for n, x in v["d"]} if type(v) is dict else obj(v) for k, v in l}


def encps(l):
    return [[p.name, p.id] for p in l]


def res(v):
    return "NotImplemented" if v is NotImplemented else v if type(v) is bool else num(v)


def posok(part, ps, args, kw):
    left, seen = ps[len(args):], False
    for p in left:
        if p["k"] != 0:
            return True
        if p["n"] in kw:
            if seen or part and p["d"] is None:
                return False
        else:
            seen = True
    return True


def real(ps):
    """A function with these parameters, that returns its arguments."""
    parts, env, had = [], {}, False
    for i, p in enumerate(ps):
        if p["k"] == 3 and not any(q["k"] in (2, 3) for q in ps[:i]):
            parts.append("*")
        t = ["", "", "*", "", "**"][p["k"]] + p["n"]
        if p["d"] is not None:
            env[f"d{i}"] = obj(p["d"])
            t += f"=d{i}"
        parts.append(t)
        if p["k"] == 0 and (i + 1 == len(ps) or ps[i + 1]["k"] != 0):
            parts.append("/")
    exec(f"def f({', '.join(parts)}): return dict(locals())", env)
    return env["f"]


def run(c):
    return {"ok": RUN[c["fn"].split(".")[1]](c)}


def fails(c):
    FAILS.clear()
    FAILS.update(tuple(x) for x in c.get("fails", ()))


def r_pinit(c):
    fails(c)
    q = P.__new__(P)
    n, k = c["n"], c["k"]
    n = E if n is None else n if type(n) is str else OBJS[n]
    k = KINDS[int(k)] if type(k) is str else OBJS[k]
    LOG.clear()
    r = exc(lambda: q.__init__(n, k, default=obj(c["d"]), annotation=obj(c["a"])), none)
    return [r, encslots(q), list(LOG)]


def r_preplace(c):
    fails(c)
    kw = {}
    if "n" in c:
        kw["name"] = E if c["n"] is None else c["n"] if type(c["n"]) is str else OBJS[c["n"]]
    if "k" in c:
        kw["kind"] = KINDS[int(c["k"])] if type(c["k"]) is str else OBJS[c["k"]]
    if "a" in c:
        kw["annotation"] = obj(c["a"])
    if "d" in c:
        kw["default"] = obj(c["d"])
    p = slots(c["p"])
    old = encslots(p)
    r = logged(lambda: p.replace(**kw), encslots)
    assert encslots(p) == old
    return r


def r_pget(c):
    fails(c)
    p = slots(c["p"], P)

    def red(v):
        assert v[0] is P
        return [v[1][0], int(v[1][1]), [[k, num(x)] for k, x in v[2].items()]]
    return [logged(lambda: p.name, same), logged(lambda: p.default, num), logged(lambda: p.annotation, num), logged(lambda: p.kind, int), logged(p.__reduce__, red)]


def r_pset(c):
    p = slots(c["p"])
    r = exc(lambda: p.__setstate__({k: obj(v) for k, v in c["state"]}), none)
    return [r, encslots(p)]


def r_pfmt(c):
    fails(c)
    # The text of an AttributeError has the name of the class; repr is tested with a subclass where it cannot be raised.
    p = slots(c["p"], P1 if len(c["p"]) == 4 else P)
    r = [logged(p._format, same), logged(lambda: p._format(quote_annotation_strings=False), same), logged(lambda: str(p), same), logged(lambda: repr(p), same), logged(lambda: hash(p), none)]
    FAILS.clear()
    if len(c["p"]) == 4:
        assert hash(p) == hash((p.name, int(p.kind), p.annotation, p.default))
    return r


def other(j, f):
    return j if j == "self" else object() if j is None else f(j)


def r_peq(c):
    fails(c)
    p = slots(c["p"])
    q = other(c["q"], slots)
    return logged(lambda: p.__eq__(p if type(q) is str else q), res)


def withids(l, ids):
    back = {id(p): n for n, p in ids.items()}
    return [[p.name, back[id(p)]] for p in l]


def r_sinit(c):
    ids = {}
    s = S.__new__(S)
    if c["ps"] is None:
        it = None
    else:
        l = mks(c["ps"], ids)

        def gen():
            yield from l
            if c["stop"]:
                raise Own(5)
        it = gen()
    r = exc(lambda: s.__init__(it, return_annotation=obj(c["ret"]), __validate_parameters__=c["v"]), none)
    has = hasattr(s, "_parameters")
    if has:
        assert all(k == p.name for k, p in s.parameters.items())
    return [r, withids(s._parameters.values(), ids) if has else "unset", num(s._return_annotation) if hasattr(s, "_return_annotation") else "unset"]


def r_sreplace(c):
    ids = {}
    s = sig(c["s"], ids)
    kw = {}
    if "ps" in c:
        kw["parameters"] = None if c["ps"] is None else mks(c["ps"], ids)
    if "ret" in c:
        kw["return_annotation"] = obj(c["ret"])
    return exc(lambda: s.replace(**kw), lambda t: [withids(t.parameters.values(), ids), num(t.return_annotation)])


def r_seq(c):
    fails(c)
    ids = {}
    s = sig(c["s"], ids)
    t = other(c["t"], lambda j: sig(j, ids))
    return logged(lambda: s.__eq__(s if type(t) is str else t), res)


def r_sfmt(c):
    fails(c)
    ids = {}
    s = sig(c["s"], ids, S1)
    r = [logged(lambda: s.format(max_width=c["w"], quote_annotation_strings=c["q"]), same), logged(lambda: str(s), same), logged(lambda: repr(s), same), logged(lambda: hash(s), none)]
    FAILS.clear()
    kwo = {p.name: p for p in s.parameters.values() if p.kind == 3}
    assert hash(s) == hash((tuple(p for p in s.parameters.values() if p.kind != 3), frozenset(kwo.values()), s.return_annotation))
    # The text of a signature that `def` could have is that of an equal one.
    ps, k = c["s"]["ps"], [p["k"] for p in c["s"]["ps"]]
    try:
        S(s.parameters.values())
    except ValueError:
        return r
    if all(p["n"].isidentifier() for p in ps):
        text = s.format(max_width=c["w"], quote_annotation_strings=c["q"])
        env = {}
        for n, o in OBJS.items():
            if n < 1000:
                text = text.replace(f"<{n}>", f"o{n}")
                env[f"o{n}"] = o
            elif n >= 2000:
                env[f"s{n}"] = o
        exec(f"def f{text}: pass", env)
        g = inspect.signature(env["f"])
        assert len(g.parameters) == len(s.parameters) and num(g.return_annotation) == num(s.return_annotation), text
        for p, q in zip(g.parameters.values(), s.parameters.values()):
            assert encslots(p) == encslots(q), text
    return r


def r_bind(c):
    ps, kw = c["ps"], {k: obj(v) for k, v in c["kw"]}
    args = [obj(x) for x in c["args"]]
    s = S(mks(ps, {}))
    LOG.clear()
    m = s.bind_partial if c["part"] else s.bind
    f = real(ps)

    def call(*a, **k):
        try:
            return f(*a, **k)
        except TypeError as e:
            assert str(e).startswith("f() ")
            return None
    direct = call(*args, **kw)
    if direct is not None:
        direct = {p["n"]: direct[p["n"]] for p in ps}
    try:
        b = m(*args, **kw)
    except TypeError as e:
        r = [{"exc": "TypeError", "msg": e.args[0]}, None]
        b = None
    else:
        r = [encargs(b.arguments), None]
        assert b.signature is s
        a1, k1 = b.args, b.kwargs
        b.apply_defaults()
        r[1] = [[num(x) for x in a1], encargs(k1), encargs(b.arguments), [num(x) for x in b.args], encargs(b.kwargs)]
    # The laws.
    if posok(c["part"], ps, args, kw):
        if not c["part"]:
            assert (b is None) == (direct is None), (b, direct)
        elif direct is not None:
            assert b is not None
    if direct is not None and b is not None and posok(False, ps, args, kw):
        assert b.arguments == direct and list(b.arguments) == list(direct)
        assert call(*a1, **k1) == direct == call(*b.args, **b.kwargs)
    assert not LOG or b is not None
    return r + [None if direct is None else encargs(direct)]


def r_derive(c):
    ps = c["ps"]
    f = real(ps)
    f.__annotations__ = {p["n"]: obj(p["a"]) for p in ps if p["a"] is not None} | ({} if c["ret"] is None else {"return": obj(c["ret"])})
    enc = lambda s: [[encslots(p) for p in s.parameters.values()], num(s.return_annotation)]
    r = [exc(lambda: inspect.signature(f), enc)] * 2
    g = inspect.getfullargspec(f)
    assert (g.defaults is None or g.defaults) and (g.kwonlydefaults is None or g.kwonlydefaults) and type(g) is inspect.FullArgSpec
    r.append([g.args, g.varargs, g.varkw, [num(x) for x in g.defaults or ()], g.kwonlyargs, enckw(g.kwonlydefaults or {}), enckw(g.annotations)])
    r.append(exc(lambda: inspect.signature(inspect.types.MethodType(f, OBJS[1])), enc))

    class Part(functools.partial):
        def __repr__(self):
            return "P"
    ph = functools.Placeholder
    args, kw = [ph if x == 9 else obj(x) for x in c["args"]], {k: obj(v) for k, v in c["kw"]}
    r.append(exc(lambda: inspect.signature(Part(f, *args, **kw)), enc))
    r.append(exc(lambda: inspect._signature_get_partial(inspect.signature(f), Part(f, *args, **kw), (OBJS[11],)), enc))
    return r


def r_ba(c):
    fails(c)
    s = S(mks(c["ps"], {}))
    b = B1(s, decargs(c["ar"]))
    t = logged(lambda: repr(b), same)
    r = [[num(x) for x in b.args], encargs(b.kwargs)]
    b2 = B.__new__(B)
    st = b.__getstate__()
    assert list(st) == ["_signature", "arguments"] and st["_signature"] is s and st["arguments"] is b.arguments
    assert b2.__setstate__(st) is None and b2.signature is s and b2.arguments is b.arguments
    for bad, left in (({}, ()), ({"arguments": 1}, ()), ({"_signature": s}, ("_signature",))):
        b3 = B.__new__(B)
        try:
            b3.__setstate__(bad)
            assert False
        except KeyError as e:
            assert e.args == ("arguments" if left else "_signature",)
        assert hasattr(b3, "_signature") == bool(left) and not hasattr(b3, "arguments")
        for g in b3.__getstate__, lambda: b3.signature:
            try:
                g()
                assert left
            except AttributeError as e:
                n = "arguments" if left else "_signature"
                assert str(e) == f"'inspect.BoundArguments' object has no attribute '{n}'"
    b.apply_defaults()
    return r + [encargs(b.arguments), t]


def r_beq(c):
    fails(c)
    ids = {}
    b = B(sig(c["s"], ids), decargs(c["ar"]))
    t = other(c["t"], lambda j: B(sig(j, ids), decargs(c["br"])))
    return logged(lambda: b.__eq__(b if type(t) is str else t), res)


RUN = {k[2:]: v for k, v in list(globals().items()) if k.startswith("r_")}
NAMES = ["", "a", "b", ".0", ".1", ".12", ".", ".x", ".format", "format", "if", "None", "é", "a b", "1a", "..0", "_", "implicit0", ".٣", ".²", "match", "x\n", "'", "async"]


def gen(rng):
    fn = rng.choice(["pinit", "preplace", "pget", "pset", "pfmt", "peq", "sinit", "sinit", "sreplace", "seq", "sfmt", "sfmt", "bind", "bind", "bind", "bind", "bind", "ba", "beq", "derive", "derive"])
    c = {"mod": "corelibs", "fn": "inspect." + fn}
    o = lambda p=.5: rng.randint(1, 11) if rng.random() < p else None
    oa = lambda: rng.choice([None, None, rng.randint(1, 11), 2000 + rng.randrange(4)])
    f = lambda ops, p=.2: [[rng.choice(ops), rng.randint(1, 11)] for _ in range(6)] if rng.random() < p else []
    val = lambda: rng.randint(1, 11)
    ident = [0]

    def param(names, k=None):
        ident[0] += 1
        k = rng.randrange(5) if k is None else k
        return {"id": ident[0], "n": rng.choice(names), "k": k, "d": o(.4) if k not in (2, 4) else None, "a": oa()}

    def valid(names="abcdef", dflt=.4):
        """The parameters of a function."""
        names = rng.sample(names, len(names))
        ks = [0] * rng.choice([0, 0, 1, 2, 3]) + [1] * rng.randint(0, 2) + [2] * rng.randint(0, 1) + [3] * rng.randint(0, 2) + [4] * rng.randint(0, 1)
        l = [param([names.pop()], k) for k in ks[:len(names)]]
        seen = False
        for p in l:
            if p["k"] < 2:
                if seen and p["d"] is None:
                    p["d"] = val()
                if p["d"] is not None and not seen and rng.random() < .3:
                    p["d"] = None
                seen = p["d"] is not None
        return l

    def near(l):
        l = [dict(p) for p in l]
        for _ in range(rng.choice([0, 0, 1, 1, 2])):
            k = rng.randrange(5)
            if k == 0 and len(l) > 1:
                i = rng.randrange(len(l) - 1)
                l[i:i + 2] = l[i + 1], l[i]
            elif k == 1:
                l.insert(rng.randint(0, len(l)), param("abcd"))
            elif k == 2 and l:
                l.pop(rng.randrange(len(l)))
            elif k == 3 and l:
                p = rng.choice(l)
                p.update(param([p["n"]], p["k"]))
            elif l:
                rng.choice(l)["n"] = rng.choice("abc")
        for p in l:
            if rng.random() < .5:
                ident[0] += 1
                p["id"] = ident[0]
        for i, p in enumerate(l):
            if any(q["id"] == p["id"] and q != p for q in l[:i]):
                ident[0] += 1
                p["id"] = ident[0]
        return l

    def fresh(l, old):
        by = {p["id"]: p for p in old}
        for p in l:
            if p["id"] in by and by[p["id"]] != p:
                ident[0] += 1
                p["id"] = ident[0]
        return l
    uniq = lambda l: [p for i, p in enumerate(l) if p["n"] not in [q["n"] for q in l[:i]]]
    part = lambda: {k: v for k, v in {"n": rng.choice("ab"), "k": rng.randrange(5), "d": o(), "a": oa()}.items() if rng.random() < .95}
    name = lambda: rng.choice([None, val(), 1003, 1006] + NAMES * 2) if rng.random() < .8 else "a"
    kind = lambda: str(rng.randrange(5)) if rng.random() < .8 else rng.choice([1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007])
    args = lambda l, p=.6: [[q["n"], {"t": [val() for _ in range(rng.randint(0, 2))]} if q["k"] == 2 else {"d": [[n, val()] for n in rng.sample("xyz", rng.randint(0, 2))]} if q["k"] == 4 else val()]
                      for q in l if rng.random() < p]
    if fn == "pinit":
        c |= {"n": name(), "k": kind(), "d": o(.3), "a": oa(), "fails": f(["repr"])}
    elif fn == "preplace":
        c |= {"p": part(), "fails": []} | {k: v for k, v in {"n": name(), "k": kind(), "d": o(), "a": oa()}.items() if rng.random() < .5}
    elif fn == "pget":
        c |= {"p": part(), "fails": []}
    elif fn == "pset":
        c |= {"p": part(), "fails": [], "state": [x for x in [["_annotation", oa()], ["_default", o()], ["_name", 5]] if rng.random() < .8]}
    elif fn == "pfmt":
        c |= {"p": part(), "fails": f(["repr", "hash"], .4)}
    elif fn == "peq":
        p = part()
        w = part()
        q = {k: w[k] if k in w and rng.random() < .2 else v for k, v in p.items() if rng.random() < .97}
        for x in p, q:
            for k in "da":
                if (x.get(k) or 0) > 1000:
                    x[k] = None
        c |= {"p": p, "q": rng.choice(["self", None, q, q, q, q, q, q]), "fails": f(["eq", "bool"], .4)}
    elif fn == "sinit":
        l = near(valid())
        c |= {"ps": rng.choice([None] + [l] * 9), "stop": rng.random() < .1, "ret": oa(), "v": rng.random() < .8}
    elif fn == "sreplace":
        old = valid()
        c |= {"s": {"ps": old, "ret": oa()}}
        if rng.random() < .7:
            c["ps"] = rng.choice([None] + [fresh(near(old), old)] * 5)
        if rng.random() < .5:
            c["ret"] = oa()
    elif fn in ("seq", "beq"):
        noa = lambda l: [p | {"a": o(.2)} if (p["a"] or 0) > 1000 else p for p in l]
        old = noa(uniq(valid()))
        new = noa(near(old))
        if rng.random() < .3:
            k3 = [p for p in new if p["k"] == 3]
            new = [p for p in new if p["k"] != 3] + k3[::-1]
        new = uniq(fresh(new, old))
        r = o()
        c |= {"s": {"ps": old, "ret": r}, "t": rng.choice(["self", None] + [{"ps": new, "ret": rng.choice([r, r, o()])}] * 8), "fails": f(["eq", "bool"], .3)}
        if fn == "beq":
            c["ar"] = args(old, .9)
            c["br"] = [x if rng.random() < .8 else y for x, y in zip(c["ar"], [[n, v if type(v) is dict else val()] for n, v in c["ar"]])]
            if rng.random() < .3:
                c["br"] = c["br"][::-1]
            if rng.random() < .2:
                c["br"] = c["br"][1:]
            if rng.random() < .6:
                c["t"] = c["s"]
    elif fn == "sfmt":
        c |= {"s": {"ps": uniq(valid() if rng.random() < .8 else near(valid())), "ret": oa()}, "w": rng.choice([None, 0, 5, 20, 40, rng.randint(1, 60)]), "q": rng.random() < .7, "fails": f(["repr", "hash"], .2)}
    elif fn in ("bind", "derive"):
        l = valid()
        names = [p["n"] for p in l] + ["x", "y", "a"]
        npos = sum(p["k"] < 2 for p in l)
        n = max(0, npos + rng.choice([0, 0, 0, -1, -1, -2, -3, 1, 2]))
        kw = {}
        for p in l:
            if p["k"] == 3 and rng.random() < .8 or p["k"] == 1 and l.index(p) >= n and rng.random() < .8 or p["k"] == 0 and rng.random() < .15:
                kw[p["n"]] = val()
        if rng.random() < .3:
            for _ in range(rng.randint(1, 2)):
                kw[rng.choice(names)] = val()
        kw = list(map(list, kw.items()))
        rng.shuffle(kw)
        c |= {"ps": l, "args": [val() for _ in range(n)], "kw": kw, "part": rng.random() < .4}
        if fn == "derive":
            c["ret"] = oa()
            c["args"] = c["args"][:rng.randint(0, 3)]
            while c["args"] and c["args"][-1] == 9:
                c["args"].pop()
            c["kw"] = [[k, 10 if v == 9 else v] for k, v in kw[:rng.randint(0, 2)]]
    elif fn == "ba":
        l = valid()
        c |= {"ps": l, "ar": args(l), "fails": f(["repr"])}
        if rng.random() < .3:
            rng.shuffle(c["ar"])
    return c


if __name__ == "__main__":
    # A pickle gives equal objects.
    for f in (lambda: 0, lambda a, /, b=1, *c, d, e=2, **k: 0, pickle.dumps, print):
        for proto in range(pickle.HIGHEST_PROTOCOL + 1):
            s = inspect.signature(f)
            assert pickle.loads(pickle.dumps(s, proto)) == s
    assert [(int(k), k.name, k.description, str(k)) for k in KINDS] == [
        (0, "POSITIONAL_ONLY", "positional-only", "POSITIONAL_ONLY"), (1, "POSITIONAL_OR_KEYWORD", "positional or keyword", "POSITIONAL_OR_KEYWORD"),
        (2, "VAR_POSITIONAL", "variadic positional", "VAR_POSITIONAL"), (3, "KEYWORD_ONLY", "keyword-only", "KEYWORD_ONLY"), (4, "VAR_KEYWORD", "variadic keyword", "VAR_KEYWORD")]
    common.main(gen, run)
