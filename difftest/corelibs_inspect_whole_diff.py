"""Differential test of whole bodies of Lib/inspect.py, from the object of the caller on, against lean/PyLean/CoreLibs/InspectMod/Whole.lean: signature, Signature.from_callable, getfullargspec, getargvalues, getcallargs,
_signature_from_function.

Usage: python3 difftest/corelibs_inspect_whole_diff.py [--cases N] [--seed S]

The helpers write down each option they get.
"""

import functools
import inspect
import types

import common

LOG = []
E = inspect._empty
P = inspect.Parameter
KINDS = [P.POSITIONAL_ONLY, P.POSITIONAL_OR_KEYWORD, P.VAR_POSITIONAL, P.KEYWORD_ONLY, P.VAR_KEYWORD]
HELPERS = ("_signature_from_function", "_signature_bound_method", "_signature_fromstr", "get_annotations")
REAL = {n: getattr(inspect, n) for n in HELPERS}


class Own(BaseException):
    pass


class Sub(inspect.Signature):
    pass


CLS = {3: inspect.Signature, 8: Sub}
NUM = {v: k for k, v in CLS.items()}


def code(c):
    return (lambda: 0).__code__.replace(co_varnames=tuple(c["names"]), co_nlocals=len(c["names"]), co_argcount=c["nargs"], co_posonlyargcount=c["npos"], co_kwonlyargcount=c["nkw"],
                                        co_flags=3 | c["va"] * inspect.CO_VARARGS | c["vk"] * inspect.CO_VARKEYWORDS)


def function(c):
    f = types.FunctionType(code(c), {}, "f", tuple(c["d"]) if c["hasd"] else None)
    f.__kwdefaults__ = dict(c["kwd"]) if c["haskwd"] else None
    f.__annotations__ = dict(c["anns"])
    a = dict(c["attrs"])
    if "__text_signature__" in a:
        f.__text_signature__ = {28: "(x)", 0: ""}[a["__text_signature__"]]
    return f


def objects(c):
    """The objects by number."""
    f = function(c)
    objs = {10: f}
    if c["kind"] == "duck":
        a = {"__name__": "f", "__code__": f.__code__, "__defaults__": f.__defaults__, "__kwdefaults__": f.__kwdefaults__, "__text_signature__": getattr(f, "__text_signature__", None)}
        a = {n: 5 if v == 5 else a[n] for n, v in c["attrs"]}

        class Duck:
            def __call__(self):
                pass

            def __repr__(self):
                return "<10>"

            def __getattribute__(self, n):
                if n == "__class__":
                    return Duck
                LOG.append(f"get 10 {n}")
                if n in a:
                    return a[n]
                raise AttributeError(n)
        objs[10] = Duck()
    if c["kind"] == "wrapper":
        objs[20] = function(c)
        f.__wrapped__ = objs[20]
    objs |= {11: types.MethodType(objs[10], 77), 12: functools.partial(f), 5: 5}
    return objs


def sig(c):
    return inspect.Signature([P(n, KINDS[k], default=E if d is None else d, annotation=E if a is None else a) for n, k, d, a in c["params"]], return_annotation=E if c["ret"] is None else c["ret"], __validate_parameters__=False)


def slots(s):
    e = lambda v: None if v is E else v
    return [[[p.name, KINDS.index(p.kind), e(p.default), e(p.annotation)] for p in s.parameters.values()], e(s.return_annotation)]


def run(c):
    LOG.clear()
    objs = objects(c)
    num = lambda o: next(n for n, x in objs.items() if x is o)
    b = lambda v: str(v).lower()
    o = objs[c["obj"]]
    made, bound = sig(c), inspect.Signature()
    val = {0: None, 1: False}
    opts = {"globals": val.get(c["globals"], c["globals"]), "locals": val.get(c["locals"], c["locals"]), "eval_str": val.get(c["eval"], c["eval"])}
    fmt = {"annotation_format": c["fmt"]} if c["fmt"] != 2 else {}
    shown = lambda f: "2" if f is inspect.Format.VALUE else str(f)

    def from_function(cls, f, *, skip_bound_arg, globals, locals, eval_str, annotation_format):
        LOG.append(f"function {num(f)} {NUM[cls]} {b(skip_bound_arg)} {globals} {locals} {eval_str} {shown(annotation_format)}")
        if c["raise"]:
            raise Own(5) if c["raise"] == "own" else ValueError("x")
        return made

    def bound_(g):
        assert g is made
        LOG.append("bound 600")
        return bound

    def fromstr(cls, f, s, skip):
        LOG.append(f"fromstr {NUM[cls]} {num(f)} {dict([('(x)', 28)])[s]} {b(skip)}")
        return bound

    def annotations(f, *, globals, locals, eval_str, format):
        LOG.append(f"annotations {num(f)} {globals} {locals} {eval_str} {shown(format)}")
        return dict(c["anns"])

    class Frame:
        def __getattribute__(self, n):
            LOG.append(f"get 18 {n}")
            a = dict(c["frame"])
            if n not in a:
                raise AttributeError(n)
            return {19: function(c).__code__, 5: 5, 31: 31}[a[n]]
    # A partial object without arguments has an equal signature, in a new object.
    s = lambda g: 601 if g is bound else 600 if g is made or c["obj"] == 12 and g == made else None
    what = c["what"]
    if what in ("from", "signature", "full"):
        inspect._signature_from_function, inspect._signature_bound_method = from_function, bound_
    if what == "function":
        inspect._signature_fromstr, inspect.get_annotations = fromstr, annotations
    try:
        if what == "from":
            r = s(CLS[c["cls"]].from_callable(o, follow_wrapped=c["follow"], **opts, **fmt))
        elif what == "signature":
            r = s(inspect.signature(o, follow_wrapped=c["follow"], **opts, **fmt))
        elif what == "full":
            g = inspect.getfullargspec(o, **fmt)
            assert type(g) is inspect.FullArgSpec and g.defaults != () and g.kwonlydefaults != {}
            r = [g.args, g.varargs, g.varkw, list(g.defaults or ()), g.kwonlyargs, list(map(list, (g.kwonlydefaults or {}).items())), list(map(list, g.annotations.items()))]
        elif what == "call":
            r = inspect.getcallargs(o, *c["args"], **dict(c["kw"]))
            r = [[n, {"t": list(v)} if type(v) is tuple else {"d": list(map(list, v.items()))} if type(v) is dict else v] for n, v in r.items()]
        elif what == "values":
            g = inspect.getargvalues(Frame())
            assert type(g) is inspect.ArgInfo
            r = [g.args, g.varargs, g.keywords, g.locals]
        else:
            g = inspect._signature_from_function(CLS[c["cls"]], o, c["skip"], opts["globals"], opts["locals"], opts["eval_str"], **fmt)
            r = 602 if g is bound else [NUM[type(g)], slots(g)]
    except Own as e:
        r = {"user": e.args[0]}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": "" if type(e) is AttributeError else str(e)}
    finally:
        vars(inspect).update(REAL)
    return {"ok": {"r": r, "log": list(LOG)}}


def gen(rng):
    what = rng.choice(["from", "signature", "full", "call", "call", "values", "function", "function", "function"])
    free = what == "function"
    pool = ["a", "b", "c", "d", "e", "g", "h"] + (["class", "1x", ".0", "a", "return"] if free and rng.random() < .3 else [])
    rng.shuffle(pool)
    nargs, nkw, va, vk = rng.randint(0, 3), rng.randint(0, 2), rng.random() < .3, rng.random() < .3
    npos = rng.randint(0, nargs) if rng.random() < .4 else 0
    names = pool[:nargs + nkw + va + vk + rng.randint(0, 1)]
    used = nargs + nkw + va + vk
    val = lambda: rng.randint(2, 9)
    d = [val() for _ in range(rng.randint(0, nargs + (rng.choice([0, 0, 1, 2, 4]) if free else 0)))]
    kwn = names[nargs:nargs + nkw]
    kwd = [[n, val()] for n in dict.fromkeys(kwn + (["zz"] if free else [])) if rng.random() < .5]
    anns = [[n, val()] for n in dict.fromkeys(names[:used] + ["return"]) if rng.random() < .4]
    A, K = dict(anns), dict(kwd)
    cut = nargs - len(d)
    ps = [[n, 0 if i < npos else 1, d[i - cut] if i >= cut else None, A.get(n)] for i, n in enumerate(names[:nargs])] if not free else []
    if not free:
        i = nargs + nkw
        ps += [[names[i], 2, None, A.get(names[i])]] if va else []
        ps += [[n, 3, K.get(n), A.get(n)] for n in kwn]
        ps += [[names[i + va], 4, None, A.get(names[i + va])]] if vk else []
    kind = rng.choice(["function", "wrapper", "duck"] if free else ["function", "wrapper"])
    hasd, haskwd = bool(d) or rng.random() < .5, bool(kwd) or rng.random() < .5
    attrs = {"__name__": 28, "__code__": 19, "__defaults__": 29 if hasd else 0, "__kwdefaults__": 30 if haskwd else 0}
    if free and rng.random() < .3:
        attrs["__text_signature__"] = rng.choice([28, 0])
    if kind == "duck" and rng.random() < .3:
        n = rng.choice(["__name__", "__code__", "__defaults__", "__kwdefaults__"])
        if rng.random() < .5:
            del attrs[n]
        else:
            attrs[n] = 5
    frame = {"f_code": 19 if rng.random() < .8 else 5, "f_locals": 31}
    if rng.random() < .2:
        del frame[rng.choice(list(frame))]
    kwpool = names[npos:nargs] * 2 + kwn * 4 + ["x"] + (names[:npos] if rng.random() < .2 else [])
    o = lambda: rng.choice([0, 1, 4, 5, 6])
    return {"mod": "corelibs", "fn": "inspect.whole", "what": what, "kind": kind, "obj": rng.choice([10, 10, 10, 5] if free else [10, 11] if what == "call" and rng.random() < .8 else [10, 10, 11, 12, 5]), "attrs": list(map(list, (frame if what == "values" else attrs).items())), "frame": list(map(list, frame.items())),
            "names": names, "nargs": nargs, "npos": npos, "nkw": nkw, "va": va, "vk": vk, "d": d, "hasd": hasd, "kwd": kwd, "haskwd": haskwd, "anns": anns,
            "params": ps, "ps": [{"n": n, "k": k, "d": x, "a": a, "id": 0} for n, k, x, a in ps], "ret": A.get("return"), "raise": rng.choice(["", "", "", "ValueError", "own"]) if what in ("from", "signature", "full") else "",
            "fails": [], "follow": rng.random() < .6, "globals": o(), "locals": o(), "eval": o(), "fmt": rng.choice([2, 2, 3, 4]), "cls": rng.choice([3, 8]), "skip": rng.random() < .5,
            "args": [val() for _ in range(rng.randint(0, nargs + 1))], "kw": [[n, val()] for n in dict.fromkeys(rng.choice(kwpool) for _ in range(rng.randint(0, 3)))]}


if __name__ == "__main__":
    common.main(gen, run)
