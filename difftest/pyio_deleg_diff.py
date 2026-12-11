"""Differential test: the delegating members of _pyio._BufferedIOMixin and
_pyio.TextIOWrapper against the Lean model (lean/PyLean/PyIO/Deleg.lean).

Usage: python3 difftest/pyio_deleg_diff.py [--cases N] [--seed S]

The wrapped object and every value it hands out are scripted tokens (`Tok`): each
attribute lookup, call, truth test and repr consults the case's script, may change the
wrapper's attributes first (re-entry), and answers or raises. `codecs` in `_pyio` and
`import locale` are scripted the same way. The case compares the answer or exception,
every request made (object, attribute, arguments by identity) in order, and the
wrapper's attributes afterwards. Exits non-zero on any mismatch.
"""

import builtins
import types

import _pyio

import common

LOG = []
CASE = [None]
OBJ = [None]
TOKS = {}

EXC_SPECS = [
    ("AttributeError", ("attr",)), ("ValueError", ("bad",)), ("OSError", (5, "io")),
    ("ImportError", ("imp",)), ("ModuleNotFoundError", ("mnf",)), ("KeyError", ("k",)),
    ("TypeError", ("type",)),
]
NAMES = ["r1", "r2", "None", "v1", "v2", "f1", "f2"]


def mk_exc(spec):
    cls, args = spec
    return getattr(builtins, cls)(*args)


def exc_json(spec):
    e = mk_exc(spec)
    return {"cls": type(e).__name__, "msg": str(e), "mro": [c.__name__ for c in type(e).__mro__]}


class Tok:
    def __init__(self, name):
        object.__setattr__(self, "_n", name)

    def __getattr__(self, a):
        n = object.__getattribute__(self, "_n")
        LOG.append(["get", n, a])
        sc = CASE[0]["script"].get(f"get:{n}.{a}")
        if sc is None:
            raise AttributeError(f"'Tok' object has no attribute '{a}'")
        return run_script(sc, lambda v: tok(v))

    def __call__(self, *args):
        n = object.__getattribute__(self, "_n")
        LOG.append(["call", n, [name_of(x) for x in args]])
        sc = CASE[0]["script"].get(f"call:{n}", {"patch": {}, "ans": "None"})
        return run_script(sc, lambda v: tok(v))

    def __bool__(self):
        n = object.__getattribute__(self, "_n")
        LOG.append(["truth", n])
        sc = CASE[0]["script"].get(f"truth:{n}", {"patch": {}, "ans": True})
        return run_script(sc, lambda v: v)

    def __repr__(self):
        n = object.__getattribute__(self, "_n")
        LOG.append(["repr", n])
        sc = CASE[0]["script"].get(f"repr:{n}", {"patch": {}, "ans": "R" + n})
        return run_script(sc, lambda v: v)


def tok(name):
    if name == "None":
        return None
    if name not in TOKS:
        TOKS[name] = Tok(name)
    return TOKS[name]


def name_of(x):
    if x is None:
        return "None"
    if isinstance(x, Tok):
        return object.__getattribute__(x, "_n")
    if isinstance(x, str):
        return "str:" + x
    return "?" + repr(x)


def inner_attr():
    return "_raw" if CASE[0]["cls"] == "mix" else "_buffer"


FIELDS = {"seekable": "_seekable", "telling": "_telling", "encoding": "_encoding",
          "errors": "_errors", "encoder": "_encoder"}


def patch(p):
    o = OBJ[0]
    for k, v in p.items():
        if k == "inner":
            setattr(o, inner_attr(), tok(v))
        elif k == "mode":
            if v is None:
                o.__dict__.pop("mode", None)
            else:
                o.mode = tok(v)
        else:
            setattr(o, FIELDS[k], tok(v))


def run_script(sc, conv):
    patch(sc.get("patch", {}))
    if "raise" in sc:
        raise mk_exc(sc["raise"])
    return conv(sc["ans"])


def fake_getincenc(enc):
    LOG.append(["getenc", name_of(enc)])
    return run_script(CASE[0]["script"]["getenc"], tok)


FAKE_CODECS = types.SimpleNamespace(getincrementalencoder=fake_getincenc)
REAL_IMPORT = builtins.__import__


def fake_import(name, *a, **k):
    if name == "locale":
        LOG.append(["import"])
        return run_script(CASE[0]["script"]["import"], tok)
    return REAL_IMPORT(name, *a, **k)


def build(c):
    st = c["state"]
    cls = _pyio.BufferedReader if c["cls"] == "mix" else _pyio.TextIOWrapper
    o = cls.__new__(cls)
    OBJ[0] = o
    setattr(o, inner_attr(), tok(st["inner"]))
    for k, f in FIELDS.items():
        setattr(o, f, tok(st[k]))
    if st["mode"] is not None:
        o.mode = tok(st["mode"])
    return o


def enc_state(o):
    d = {"inner": name_of(getattr(o, inner_attr()))}
    for k, f in FIELDS.items():
        d[k] = name_of(getattr(o, f))
    d["mode"] = name_of(o.__dict__["mode"]) if "mode" in o.__dict__ else None
    return d


class _Closed:
    closed = True


def run_sio(c):
    op = c["op"]
    mod, qual, name = op["mod"], op["qual"], op["name"]
    # an absent __module__ is not reachable here: the ABCMeta.__new__ frame supplies one
    C = type(name, (_pyio.StringIO,), {"__module__": mod[1] if mod[0] == "str" else 5})
    C.__qualname__ = qual
    o = C()
    r = repr(o)
    # the model is run at address 0: put the address CPython printed back to 0x0
    r = r.replace("0x%x" % id(o), "0x0")
    return {"ok": {"r": ["ok", ["str", r]], "log": [], "state": None}}


def run_python(c):
    if c["cls"] == "sio":
        return run_sio(c)
    CASE[0] = c
    LOG.clear()
    TOKS.clear()
    o = build(c)
    op = c["op"]
    k = op["op"]
    saved_codecs = _pyio.codecs
    _pyio.codecs = FAKE_CODECS
    builtins.__import__ = fake_import
    try:
        try:
            if k == "init":
                v = _pyio._BufferedIOMixin.__init__(o, tok(op["raw"]))
            elif k == "closed":
                v = o.closed
            elif k == "name":
                v = o.name
            elif k == "mode":
                v = o.mode
            elif k == "fileno":
                v = o.fileno()
            elif k == "isatty":
                v = o.isatty()
            elif k == "getstate":
                sub = type("".join(map(chr, op["clsname"])), (type(o),), {})
                o.__class__ = sub
                try:
                    v = o.__getstate__()
                finally:
                    o.__class__ = sub.__bases__[0]
            elif k == "repr":
                v = repr(o)
            elif k == "deallocWarn":
                v = o._dealloc_warn(tok("src"))
            elif k == "close":
                v = o.close()
            elif k == "detach":
                v = o.detach()
            elif k == "getEncoder":
                v = o._get_encoder()
            elif k == "localeEncoding":
                v = o._get_locale_encoding()
            r = ["ok", ["str", v] if k == "repr" else ["tok", name_of(v)]]
        except Exception as e:
            r = ["exc", type(e).__name__, str(e)]
    finally:
        builtins.__import__ = REAL_IMPORT
        _pyio.codecs = saved_codecs
    state = enc_state(o)
    # keep IOBase.__del__ away from the tokens
    setattr(o, inner_attr(), _Closed())
    return {"ok": {"r": r, "log": list(LOG), "state": state}}


def gen_patch(rng, cls):
    p = {}
    if rng.random() < 0.3:
        p["inner"] = rng.choice(NAMES)
    if rng.random() < 0.2:
        p["seekable"] = rng.choice(NAMES)
    if cls == "tw" and rng.random() < 0.2:
        p["mode"] = rng.choice([None, "v2"])
    if rng.random() < 0.15:
        p["errors"] = rng.choice(NAMES)
    if rng.random() < 0.15:
        p["encoding"] = rng.choice(NAMES)
    return p


def gen_script(rng, kind, cls):
    sc = {"patch": gen_patch(rng, cls) if rng.random() < 0.3 else {}}
    if rng.random() < 0.25:
        sc["raise"] = rng.choice(EXC_SPECS)
        sc["json"] = exc_json(sc["raise"])
    elif kind == "truth":
        sc["ans"] = rng.random() < 0.5
    elif kind == "repr":
        sc["ans"] = rng.choice(["'a'", "x", "<o>", ""])
    else:
        sc["ans"] = rng.choice(NAMES)
    return sc


MIX_OPS = ["init", "closed", "name", "mode", "fileno", "isatty", "getstate", "repr", "deallocWarn"]
TW_OPS = ["closed", "name", "close", "close", "detach", "detach", "repr", "repr", "deallocWarn",
          "getEncoder", "localeEncoding"]
ATTRS = ["closed", "name", "mode", "fileno", "isatty", "_dealloc_warn", "flush", "close", "getencoding"]


def gen_case(rng):
    if rng.random() < 0.08:
        mod = rng.choice([["other"], ["str", "_pyio"], ["str", "builtins"], ["str", "m.n"],
                          ["str", ""], ["str", "a'b"]])
        return {"mod": "pyio", "fn": "deleg", "cls": "sio",
                "op": {"op": "sioRepr", "mod": mod, "qual": rng.choice(["StringIO", "A.B", "x y", "q'"]),
                       "name": rng.choice(["StringIO", "B", "n\u00e9"])}}
    cls = rng.choice(["mix", "tw"])
    st = {"inner": rng.choice(["r1", "r1", "r2", "None"])}
    for k in FIELDS:
        st[k] = rng.choice(NAMES)
    st["mode"] = rng.choice([None, "v1"]) if cls == "tw" else None
    script = {}
    objs = ["r1", "r2", "v1", "v2", "f1", "f2", "src"]
    for o in objs:
        for a in ATTRS:
            if rng.random() < 0.6:
                script[f"get:{o}.{a}"] = gen_script(rng, "get", cls)
        if rng.random() < 0.7:
            script[f"call:{o}"] = gen_script(rng, "call", cls)
        if rng.random() < 0.7:
            script[f"truth:{o}"] = gen_script(rng, "truth", cls)
        if rng.random() < 0.7:
            script[f"repr:{o}"] = gen_script(rng, "repr", cls)
    script["getenc"] = gen_script(rng, "get", cls)
    script["import"] = gen_script(rng, "get", cls)
    k = rng.choice(MIX_OPS if cls == "mix" else TW_OPS)
    op = {"op": k}
    if k == "init":
        op["raw"] = rng.choice(NAMES)
    elif k == "getstate":
        op["clsname"] = [ord(c) for c in rng.choice(["BufferedReader", "a'b", 'a"b', "a\\b", "é", "x\ny"])]
    return {"mod": "pyio", "fn": "deleg", "cls": cls, "state": st, "script": script, "op": op}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
