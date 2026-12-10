"""Difftest cases for importlib.util's lazy loading, importlib.abc's default methods and the
rest of importlib.util / importlib / importlib.machinery (lean/PyLean/ImportSys/Lazy*.lean,
UtilGen*.lean, Abc*.lean). Imported by importsys_diff.py.
"""

import importlib
import importlib.abc
import importlib.machinery
import importlib.util
import sys
import types

UTIL_FNS = {"lazy", "lzldr"}

LZ_NAME = "zq_lazy"
LZ_KEYS = ["a", "b", "c", "x"]


def run_lazy(case):
    objs = {}

    def obj(i):
        if i not in objs:
            objs[i] = object()
        return objs[i]

    def enc(v):
        for i, o in objs.items():
            if o is v:
                return i
        return "other"

    class L(importlib.abc.Loader):
        def create_module(self, spec):
            return None

        def exec_module(self, m):
            for op in case["script"]:
                k = op[0]
                if k == "set":
                    setattr(m, op[1], obj(op[2]))
                elif k == "get":
                    getattr(m, op[1])
                elif k == "del":
                    delattr(m, op[1])
                elif k == "raise":
                    raise ValueError("boom")
                elif k == "replace":
                    sys.modules[LZ_NAME] = types.ModuleType("other")
                elif k == "delmod":
                    sys.modules.pop(LZ_NAME, None)
                elif k == "setcls":
                    m.__class__ = types.ModuleType

    spec = importlib.util.spec_from_loader(LZ_NAME, importlib.util.LazyLoader(L()))
    m = importlib.util.module_from_spec(spec)
    for k, i in case["pre"]:
        setattr(m, k, obj(i))
    if case["insys"]:
        sys.modules[LZ_NAME] = m
    try:
        spec.loader.exec_module(m)
        out = []
        for op in case["ops"]:
            try:
                if op[0] == "get":
                    out.append({"ok": enc(getattr(m, op[1]))})
                elif op[0] == "del":
                    delattr(m, op[1])
                    out.append({"ok": None})
                elif op[0] == "set":
                    setattr(m, op[1], obj(op[2]))
                    out.append({"ok": None})
            except Exception as e:  # noqa: BLE001  (RecursionError included)
                out.append({"exc": type(e).__name__,
                            "msg": str(e) if type(e) is ValueError else ""})
        d = object.__getattribute__(m, "__dict__")
        st = {"keys": {k: enc(d[k]) if k in d else None for k in LZ_KEYS},
              "lazy": object.__getattribute__(m, "__class__") is importlib.util._LazyModule,
              "loading": d["__spec__"].loader_state["is_loading"]}
        return {"ok": {"ops": out, "st": st}}
    finally:
        sys.modules.pop(LZ_NAME, None)


def gen_lazy(rng):
    def g_set():
        return ["set", rng.choice(LZ_KEYS), rng.randint(1, 6)]
    pre = [[rng.choice(LZ_KEYS), rng.randint(1, 6)] for _ in range(rng.randint(0, 2))]
    script = []
    for _ in range(rng.randint(0, 4)):
        r = rng.random()
        if r < 0.4:
            script.append(g_set())
        elif r < 0.55:
            script.append(["get", rng.choice(LZ_KEYS)])
        elif r < 0.65:
            script.append(["del", rng.choice(LZ_KEYS)])
        else:
            script.append([rng.choice(["raise", "replace", "delmod", "setcls"])])
    ops = []
    for _ in range(rng.randint(1, 5)):
        r = rng.random()
        if r < 0.5:
            ops.append(["get", rng.choice(LZ_KEYS)])
        elif r < 0.75:
            ops.append(["del", rng.choice(LZ_KEYS)])
        else:
            ops.append(g_set())
    return {"mod": "importsys", "fn": "lazy", "pre": pre, "script": script, "ops": ops,
            "insys": rng.random() < 0.7}


# --- LazyLoader: __check_eager_loader, factory, __init__, create_module, exec_module ------

def _exc(e):
    return {"exc": type(e).__name__, "msg": str(e) if type(e) in (TypeError, ValueError) else ""}


def _eager(kind):
    """A loader object for __check_eager_loader: kind 'has', 'no', 'valerr', 'attrerr'."""
    ns = {}
    if kind == "has":
        ns["exec_module"] = lambda self, m: None
    elif kind == "valerr":
        ns["exec_module"] = property(lambda self: (_ for _ in ()).throw(ValueError("ga")))
    elif kind == "attrerr":
        ns["exec_module"] = property(lambda self: (_ for _ in ()).throw(AttributeError("ga")))
    return type("E", (), ns)()


class _LSpec(importlib.machinery.ModuleSpec):
    def __setattr__(self, k, v):
        if k == "loader_state" and getattr(self, "_ro", False):
            raise ValueError("lsro")
        super().__setattr__(k, v)


class _RoLoaderMod(types.ModuleType):
    def __setattr__(self, k, v):
        if k == "__loader__":
            raise ValueError("modro")
        super().__setattr__(k, v)


def run_lzldr(case):
    k = case["k"]
    LL = importlib.util.LazyLoader
    if k == "check":
        x = _eager(case["kind"])
        try:
            ll = LL(x)
            return {"ok": {"loader": ll.loader is x}}
        except Exception as e:  # noqa: BLE001
            return {"ok": _exc(e)}
    if k == "factory":
        cls = type(_eager(case["kind"]))
        mode = case["mode"]

        def new(c, *args, **kw):
            if mode == "lraise":
                raise ValueError("lraise")
            if mode == "other":
                return object()
            return object.__new__(c)
        cls.__new__ = new
        try:
            f = LL.factory(cls)
        except Exception as e:  # noqa: BLE001
            return {"ok": {"factory": _exc(e)}}
        try:
            ll = f(1, a=2)
            return {"ok": {"factory": "ok", "call": isinstance(ll, LL)}}
        except Exception as e:  # noqa: BLE001
            return {"ok": {"factory": "ok", "call": _exc(e)}}
    if k == "create":
        mode = case["mode"]
        spec = object()

        class W:
            def exec_module(self, m):
                pass
        if mode == "none":
            W.create_module = lambda self, s: None
        elif mode == "obj":
            W.create_module = lambda self, s: ("obj", s is spec)
        elif mode == "raise":
            W.create_module = lambda self, s: (_ for _ in ()).throw(ValueError("cm"))
        ll = LL(W())
        if mode == "noloader":
            W.create_module = lambda self, s: None
            del ll.loader
        try:
            r = ll.create_module(spec)
            return {"ok": {"ok": None if r is None else list(r)}}
        except Exception as e:  # noqa: BLE001
            return {"ok": _exc(e)}
    # exec_module
    mode = case["mode"]

    class W:
        def exec_module(self, m):
            pass
    w = W()
    ll = LL(w)
    spec = _LSpec("zq_m", None)
    if mode == "lsro":
        spec._ro = True
    if mode == "modro":
        m = _RoLoaderMod("zq_m")
    elif mode in ("nospec", "notmod"):
        m = types.SimpleNamespace()
    else:
        m = types.ModuleType("zq_m")
    if mode == "specnone":
        m.__spec__ = None
    elif mode != "nospec":
        m.__spec__ = spec
    if mode == "noloader":
        del ll.loader
    cls0 = type(m)
    d0 = dict(object.__getattribute__(m, "__dict__"))
    try:
        ll.exec_module(m)
        r = {"ok": None}
    except Exception as e:  # noqa: BLE001
        r = {"exc": type(e).__name__}
    md = object.__getattribute__(m, "__dict__")
    ls = vars(spec).get("loader_state")
    lsok = (isinstance(ls, dict) and ls.get("is_loading") is False and ls.get("__class__") is cls0
            and set(ls) == {"__dict__", "__class__", "lock", "is_loading"}
            and set(ls["__dict__"]) == set(d0) | {"__loader__"})
    return {"ok": {"r": r, "specLoader": vars(spec).get("loader") is w,
                   "modLoader": md.get("__loader__") is w, "ls": ls is not None, "lsok": lsok,
                   "lazy": type(m) is importlib.util._LazyModule}}


def gen_lzldr(rng):
    k = rng.choice(["check", "factory", "create", "exec", "exec"])
    kinds = ["has", "no", "valerr", "attrerr"]
    if k == "check":
        return {"mod": "importsys", "fn": "lzldr", "k": k, "kind": rng.choice(kinds)}
    if k == "factory":
        return {"mod": "importsys", "fn": "lzldr", "k": k, "kind": rng.choice(kinds),
                "mode": rng.choice(["ok", "lraise", "other"])}
    if k == "create":
        return {"mod": "importsys", "fn": "lzldr", "k": k,
                "mode": rng.choice(["none", "obj", "raise", "missing", "noloader"])}
    return {"mod": "importsys", "fn": "lzldr", "k": k,
            "mode": rng.choice(["ok", "specnone", "nospec", "modro", "lsro", "notmod",
                                "noloader"])}


def gen_util(rng):
    r = rng.random()
    if r < 0.6:
        return gen_lazy(rng)
    return gen_lzldr(rng)


def run_util(case):
    fn = case["fn"]
    if fn == "lazy":
        return run_lazy(case)
    if fn == "lzldr":
        return run_lzldr(case)
    raise ValueError(fn)
