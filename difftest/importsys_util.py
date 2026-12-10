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

UTIL_FNS = {"lazy", "lzldr", "agc", "pst", "areg", "inv", "iemr", "allsfx", "reload", "srchash",
             "ispkg"}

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


# --- abc get_code / source_to_code / get_source / get_filename defaults -----------------

def _raiser(kind):
    cls = {"imp": ImportError, "mnf": ModuleNotFoundError, "val": ValueError}[kind]

    def f(self, fullname):
        raise cls("x")
    return f


def run_agc(case):
    base = importlib.abc.ExecutionLoader if case["exec"] else importlib.abc.InspectLoader
    ns = {}
    gs = case["gs"]
    if gs == "none":
        ns["get_source"] = lambda self, fn: None
    elif gs in ("good", "bad"):
        ns["get_source"] = lambda self, fn: "x = 1\n" if gs == "good" else "x = (\n"
    elif gs == "default":
        ns["get_source"] = lambda self, fn: importlib.abc.InspectLoader.get_source(self, fn)
    else:
        ns["get_source"] = _raiser(gs)
    gf = case["gf"]
    if gf == "path":
        ns["get_filename"] = lambda self, fn: "/p/" + fn + ".py"
    elif gf == "default":
        ns["get_filename"] = lambda self, fn: importlib.abc.ExecutionLoader.get_filename(self, fn)
    else:
        ns["get_filename"] = _raiser(gf)
    if case["s2c"] == "rec":
        ns["source_to_code"] = lambda self, d, p, f: ("rec", d == "x = 1\n", p, f)
    ld = type("Ld", (base,), ns)()
    try:
        c = ld.get_code(case["name"])
    except Exception as e:  # noqa: BLE001
        return {"ok": {"exc": type(e).__name__}}
    if c is None:
        return {"ok": {"ok": None}}
    if isinstance(c, tuple):
        return {"ok": {"ok": list(c)}}
    return {"ok": {"ok": ["code", c.co_filename]}}


def gen_agc(rng):
    return {"mod": "importsys", "fn": "agc", "exec": rng.random() < 0.6,
            "gs": rng.choice(["none", "good", "bad", "default", "imp", "mnf", "val"]),
            "gf": rng.choice(["path", "default", "imp", "mnf", "val"]),
            "s2c": rng.choice(["default", "rec"]), "name": rng.choice(["m", "a.b", ""])}


# --- SourceLoader.path_mtime / path_stats ------------------------------------------------

def run_pst(case):
    import warnings
    ns = {"get_data": lambda self, p: b"", "get_filename": lambda self, fn: "/x.py"}
    ps = case["ps"]
    if ps == "float":
        ns["path_stats"] = lambda self, p: {"mtime": 5.7, "size": 1}
    elif ps == "nokey":
        ns["path_stats"] = lambda self, p: {"size": 1}
    elif ps == "str":
        ns["path_stats"] = lambda self, p: {"mtime": "x"}
    elif ps == "raise":
        ns["path_stats"] = _raiser("val")
    elif ps == "static":
        ns["path_stats"] = staticmethod(lambda p: {"mtime": 1})
    pm = case["pm"]
    if pm == "int":
        ns["path_mtime"] = lambda self, p: 3
    elif pm == "raise":
        ns["path_mtime"] = _raiser("val")
    elif pm == "static":
        ns["path_mtime"] = staticmethod(lambda p: 1)
    ld = type("SL", (importlib.abc.SourceLoader,), ns)()
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["werr"] else "ignore")
        try:
            r = ld.path_mtime("/x.py") if case["call"] == "mtime" else ld.path_stats("/x.py")
        except Exception as e:  # noqa: BLE001
            return {"ok": {"exc": type(e).__name__}}
    if isinstance(r, dict):
        r = {k: "flt" if isinstance(v, float) else v for k, v in r.items()}
    return {"ok": {"ok": r}}


def gen_pst(rng):
    return {"mod": "importsys", "fn": "pst", "call": rng.choice(["mtime", "stats"]),
            "ps": rng.choice(["default", "float", "nokey", "str", "raise", "static"]),
            "pm": rng.choice(["default", "int", "raise", "static"]), "werr": rng.random() < 0.3}


# --- abc._register ------------------------------------------------------------------------

REG_NAMES = ["A", "B", "C", "D"]


def run_areg(case):
    regs = []

    class Abs:
        @staticmethod
        def register(c):
            if c.__name__ in case["badreg"]:
                raise ValueError("reg")
            regs.append(c.__name__)

    def mk(n):
        return type(n, (), {})

    def nsmod(names):
        m = types.SimpleNamespace()
        for n in names:
            setattr(m, n, mk(n + "_f" if names is case["fz"] else n + "_e"))
        return m
    import importlib.abc as ab
    saved = (ab._frozen_importlib, ab._frozen_importlib_external)
    ab._frozen_importlib = None if case["fznone"] else nsmod(case["fz"])
    ab._frozen_importlib_external = nsmod(case["ext"])
    try:
        ab._register(Abs, *[mk(n) for n in case["classes"]])
        r = {"ok": None}
    except Exception as e:  # noqa: BLE001
        r = {"exc": type(e).__name__}
    finally:
        ab._frozen_importlib, ab._frozen_importlib_external = saved
    return {"ok": {"r": r, "regs": regs}}


def gen_areg(rng):
    def sub():
        return [n for n in REG_NAMES if rng.random() < 0.5]
    return {"mod": "importsys", "fn": "areg",
            "classes": [rng.choice(REG_NAMES) for _ in range(rng.randint(0, 3))],
            "fz": sub(), "ext": sub(), "fznone": rng.random() < 0.2,
            "badreg": [n + s for n in sub() for s in ("", "_f", "_e") if rng.random() < 0.3]}


# --- importlib.invalidate_caches -------------------------------------------------------------

def run_inv(case):
    calls = []

    def mk(i, kind):
        ns = {}
        if kind == "has":
            ns["invalidate_caches"] = lambda self: calls.append(i)
        elif kind == "raise":
            ns["invalidate_caches"] = lambda self: (_ for _ in ()).throw(ValueError("inv"))
        elif kind == "hasraise":
            ns["invalidate_caches"] = property(
                lambda self: (_ for _ in ()).throw(ValueError("ga")))
        elif kind == "hasattrerr":
            ns["invalidate_caches"] = property(
                lambda self: (_ for _ in ()).throw(AttributeError("ga")))
        return type("Fd", (), ns)()

    fs = [mk(i, k) for i, k in enumerate(case["finders"])]
    stop = case["stop"]

    class It:
        def __iter__(self):
            for i, f in enumerate(fs):
                if i == stop:
                    raise ValueError("iter")
                yield f
            if stop == len(fs):
                raise ValueError("iter")

    saved = sys.meta_path
    sys.meta_path = It()
    try:
        importlib.invalidate_caches()
        r = {"ok": None}
    except Exception as e:  # noqa: BLE001
        r = {"exc": type(e).__name__, "msg": str(e)}
    finally:
        sys.meta_path = saved
    return {"ok": {"r": r, "calls": calls}}


def gen_inv(rng):
    n = rng.randint(0, 4)
    return {"mod": "importsys", "fn": "inv",
            "finders": [rng.choice(["has", "no", "raise", "hasraise", "hasattrerr"])
                        for _ in range(n)],
            "stop": rng.choice([-1, -1, -1] + list(range(n + 1)))}


# --- _incompatible_extension_module_restrictions --------------------------------------------

def run_iemr(case):
    import importlib.util as iu
    st = {"ovr": case["ovr0"]}
    mode = case["interp"]

    def fake(override):
        if mode == "main":
            raise RuntimeError("_imp._override_multi_interp_extensions_check() "
                               "cannot be used in the main interpreter")
        if mode == "ft":
            raise RuntimeError("_imp._override_multi_interp_extensions_check() "
                               "cannot be used in the free-threaded build")
        old = st["ovr"]
        st["ovr"] = override
        return old
    saved = iu._imp
    if mode != "real":
        iu._imp = types.SimpleNamespace(_override_multi_interp_extensions_check=fake)
    out = []
    try:
        dc = case["dc"]

        class Bad:
            def __bool__(self):
                raise ValueError("bool")
        arg = {"t": True, "f": False, "zero": 0, "s": "x", "bad": Bad()}[dc]
        try:
            cm = iu._incompatible_extension_module_restrictions(disable_check=arg)
        except Exception as e:  # noqa: BLE001
            return {"ok": {"init": {"exc": type(e).__name__, "msg": str(e)}}}
        for op in case["ops"]:
            try:
                if op == "enter":
                    r = cm.__enter__()
                    out.append({"ok": r is cm})
                else:
                    out.append({"ok": cm.__exit__(None, None, None)})
            except Exception as e:  # noqa: BLE001
                out.append({"exc": type(e).__name__, "msg": str(e)})
            out.append({"old": vars(cm).get("old", "absent"), "ovr": st["ovr"]})
        return {"ok": {"init": {"dc": cm.disable_check, "override": cm.override}, "ops": out}}
    finally:
        iu._imp = saved


def gen_iemr(rng):
    return {"mod": "importsys", "fn": "iemr",
            "interp": rng.choice(["main", "ft", "sub", "sub", "real"]),
            "dc": rng.choice(["t", "f", "zero", "s", "bad"]),
            "ovr0": rng.choice([-1, 0, 1]),
            "ops": [rng.choice(["enter", "exit"]) for _ in range(rng.randint(1, 4))]}


def run_allsfx(case):
    m = importlib.machinery
    saved = (m.SOURCE_SUFFIXES, m.BYTECODE_SUFFIXES, m.EXTENSION_SUFFIXES)
    m.SOURCE_SUFFIXES, m.BYTECODE_SUFFIXES, m.EXTENSION_SUFFIXES = case["src"], case["bc"], case["ext"]
    try:
        return {"ok": m.all_suffixes()}
    finally:
        m.SOURCE_SUFFIXES, m.BYTECODE_SUFFIXES, m.EXTENSION_SUFFIXES = saved


def gen_allsfx(rng):
    def g():
        return [rng.choice([".py", ".pyc", ".so", ".pyw", ""]) for _ in range(rng.randint(0, 3))]
    return {"mod": "importsys", "fn": "allsfx", "src": g(), "bc": g(), "ext": g()}


# --- importlib.reload (ImportSys/Reload.lean) ----------------------------------------------

RL_KEYS = ["zq_r", "zq_p", "zq_p.c", "zq_p.q", "zq_p.q.c", "", ".zq", "zq_p.", 7, None]
RL_NAMES = ["zq_r", "zq_p.c", "zq_p.q.c", "", ".zq", "zq_p.", 7, None, {"ns0": True}]


def _rl_val(j):
    return types.SimpleNamespace() if isinstance(j, dict) else j


def _rl_enc(v):
    return {"ns0": True} if isinstance(v, types.SimpleNamespace) else v


def _rl_is_key(k):
    return any(type(k) is type(x) and k == x for x in RL_KEYS)


class _RSpec:
    def __init__(self, mode, v=None):
        object.__setattr__(self, "mode", mode)
        object.__setattr__(self, "v", v)

    def __getattribute__(self, a):
        if a == "name":
            mode = object.__getattribute__(self, "mode")
            if mode == "rattr":
                raise AttributeError("name")
            if mode == "rval":
                raise ValueError("name")
            return object.__getattribute__(self, "v")
        return object.__getattribute__(self, a)


class RMod:
    def __init__(self, st):
        object.__setattr__(self, "_st", st)

    def __getattribute__(self, a):
        st = object.__getattribute__(self, "_st")
        if a == "__spec__":
            sp = st["spec"]
            if sp in ("absent", "rattr"):
                raise AttributeError("__spec__")
            if sp == "rval":
                raise ValueError("spec")
            return None if sp == "none" else sp
        if a == "__name__":
            n = st["mname"]
            if n == "absent":
                raise AttributeError("__name__")
            if n == "rval":
                raise ValueError("mname")
            return n[0]
        return object.__getattribute__(self, a)

    def __setattr__(self, a, v):
        st = object.__getattribute__(self, "_st")
        if a == "__spec__":
            st["log"].append(["set", None if v is None else v.name])
            if st["setraise"]:
                raise ValueError("set")
            st["spec"] = "none" if v is None else v
        else:
            object.__setattr__(self, a, v)


class _PathRaise:
    @property
    def __path__(self):
        raise ValueError("path")


def _rl_exc(e):
    d = {"exc": type(e).__name__, "msg": str(e)}
    if isinstance(e, ImportError):
        d["name"] = _rl_enc(e.name)
    return d


def run_reload(case):
    log = []
    st = {"log": log, "setraise": case["setraise"], "mname": case["mname"]}
    sp = case["spec"]
    if isinstance(sp, str):
        st["spec"] = sp
    elif "name" in sp:
        st["spec"] = _RSpec("val", _rl_val(sp["name"]))
    else:
        st["spec"] = _RSpec(sp["nmode"])
    if isinstance(st["mname"], dict):
        st["mname"] = [_rl_val(st["mname"]["v"])]
    M = RMod(st)
    path_obj = ["/p"]
    objs = [M, object(), types.SimpleNamespace(__path__=path_obj), types.SimpleNamespace(),
            _PathRaise()]

    def ident(o):
        if o is None:
            return None
        for i, x in enumerate(objs):
            if o is x:
                return i
        return "?"
    calls = {"exec": 0}

    def find_spec(name, path, target):
        log.append(["fs", name, "P" if path is path_obj else (None if path is None else "?"),
                    target is M])
        f = case["fs"]
        if f == "raise":
            raise ValueError("fs")
        if f == "none":
            return None
        if f == "delmod":
            sys.modules.pop(name, None)
        return _RSpec("val", name)

    def exec_(spec, mod):
        calls["exec"] += 1
        n = spec.name
        log.append(["exec", n, mod is M])
        if calls["exec"] > 1:
            return
        for a in case["ex"]:
            if a == "raise":
                raise ValueError("exec")
            if a == "delmod":
                sys.modules.pop(n, None)
            elif a == "replace":
                sys.modules[n] = objs[1]
            elif a == "setnone":
                sys.modules[n] = None
            elif a == "delrel":
                importlib._RELOADING.pop(n, None)
            elif a == "nested":
                try:
                    log.append(["nested", {"ok": ident(importlib.reload(mod))}])
                except Exception as e:  # noqa: BLE001
                    log.append(["nested", _rl_exc(e)])
    saved_mods = {k: sys.modules[k] for k in list(sys.modules) if _rl_is_key(k)}
    saved_rel = dict(importlib._RELOADING)
    saved_bs = importlib._bootstrap
    for k in saved_mods:
        del sys.modules[k]
    try:
        for k, i in case["mods"]:
            sys.modules[_rl_val(k)] = None if i is None else objs[i]
        importlib._RELOADING.clear()
        for k, i in case["rel"]:
            importlib._RELOADING[_rl_val(k)] = objs[i]
        importlib._bootstrap = types.SimpleNamespace(_find_spec=find_spec, _exec=exec_)
        try:
            r = {"ok": ident(importlib.reload(M))}
        except Exception as e:  # noqa: BLE001
            r = _rl_exc(e)
        finally:
            importlib._bootstrap = saved_bs
        mods = [[_rl_enc(k), ident(v)] for k, v in sys.modules.items() if _rl_is_key(k)]
        rel = [[_rl_enc(k), ident(v)] for k, v in importlib._RELOADING.items()]
        fsp = st["spec"]
        if not isinstance(fsp, str):
            m = object.__getattribute__(fsp, "mode")
            fsp = ["obj", m, _rl_enc(object.__getattribute__(fsp, "v")) if m == "val" else None]
        return {"ok": {"r": r, "mods": mods, "rel": rel, "spec": fsp, "log": log}}
    finally:
        importlib._bootstrap = saved_bs
        for k in [k for k in sys.modules if _rl_is_key(k)]:
            del sys.modules[k]
        sys.modules.update(saved_mods)
        importlib._RELOADING.clear()
        importlib._RELOADING.update(saved_rel)


def gen_reload(rng):
    name = rng.choice(RL_NAMES)
    r = rng.random()
    if r < 0.45:
        spec = {"name": name}
    elif r < 0.55:
        spec = {"name": rng.choice(RL_NAMES)}
    elif r < 0.65:
        spec = {"nmode": rng.choice(["rattr", "rval"])}
    else:
        spec = rng.choice(["absent", "none", "rattr", "rval"])
    r = rng.random()
    mname = ({"v": name} if r < 0.6 else {"v": rng.choice(RL_NAMES)} if r < 0.75
             else rng.choice(["absent", "rval"]))
    mods = []
    for k in RL_KEYS:
        is_name = type(k) is type(name) and k == name
        parent = isinstance(name, str) and k == name.rpartition(".")[0]
        if is_name and rng.random() < 0.75:
            mods.append([k, 0])
        elif parent and rng.random() < 0.7:
            mods.append([k, 2 if rng.random() < 0.7 else rng.choice([None, 0, 1, 3, 4])])
        elif rng.random() < 0.15:
            mods.append([k, rng.choice([None, 0, 1, 2, 3, 4])])
    rng.shuffle(mods)
    rel = []
    for k in RL_KEYS:
        if rng.random() < (0.15 if type(k) is type(name) and k == name else 0.05):
            rel.append([k, rng.choice([0, 1])])
    return {"mod": "importsys", "fn": "reload", "spec": spec, "mname": mname, "mods": mods,
            "rel": rel, "setraise": rng.random() < 0.12,
            "fs": rng.choice(["spec", "spec", "spec", "none", "raise", "delmod"]),
            "ex": [rng.choice(["raise", "delmod", "replace", "setnone", "delrel", "nested",
                               "nested"]) for _ in range(rng.randint(0, 3))]}


# --- importlib.util.source_hash ----------------------------------------------------------------

def run_srchash(case):
    import array
    data = bytes(case["data"])
    k = case["kind"]
    arg = {"bytes": lambda: data, "bytearray": lambda: bytearray(data),
           "mv": lambda: memoryview(data), "array": lambda: array.array("B", data),
           "mvslice": lambda: memoryview(b"xy" + data)[2:],
           "nc": lambda: memoryview(data)[::2], "str": lambda: data.decode("latin-1"),
           "int": lambda: len(data), "none": lambda: None, "list": lambda: list(data)}[k]()
    try:
        return {"ok": {"ok": list(importlib.util.source_hash(arg))}}
    except Exception as e:  # noqa: BLE001
        return {"ok": {"exc": type(e).__name__, "msg": str(e)}}


def gen_srchash(rng):
    n = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, rng.randint(0, 200)])
    data = [rng.choice([0, 255, rng.randrange(256)]) for _ in range(n)]
    kind = rng.choice(["bytes", "bytes", "bytes", "bytearray", "mv", "array", "mvslice", "nc",
                       "str", "int", "none", "list"])
    if kind == "nc" and n < 4:
        kind = "bytes"
    return {"mod": "importsys", "fn": "srchash", "data": data, "kind": kind}


# --- InspectLoader.is_package default ------------------------------------------------------

def run_ispkg(case):
    class L(importlib.abc.InspectLoader):
        def get_source(self, fullname):
            return None
    name = case["name"]
    try:
        r = (importlib.abc.InspectLoader.is_package(L(), name) if case["direct"]
             else L().is_package(name))
        d = {"ok": r}
    except Exception as e:  # noqa: BLE001
        d = {"exc": type(e).__name__, "msg": str(e), "args": list(e.args),
             "name": getattr(e, "name", "-")}
    sp = importlib.util.spec_from_file_location(name, "/x/m.py", loader=L())
    return {"ok": {"r": d, "smsl": sp.submodule_search_locations, "spname": sp.name,
                   "origin": sp.origin}}


def gen_ispkg(rng):
    return {"mod": "importsys", "fn": "ispkg", "name": rng.choice(["m", "a.b", "", "zq_p.c"]),
            "direct": rng.random() < 0.5}


GENS = [gen_allsfx, gen_lazy, gen_lzldr, gen_agc, gen_pst, gen_areg, gen_inv, gen_iemr,
        gen_reload, gen_reload, gen_srchash, gen_ispkg]


def gen_util(rng):
    if rng.random() < 0.3:
        return gen_lazy(rng)
    return rng.choice(GENS)(rng)


def run_util(case):
    fn = case["fn"]
    if fn == "lazy":
        return run_lazy(case)
    if fn == "lzldr":
        return run_lzldr(case)
    if fn in ("agc", "pst", "areg", "inv", "iemr", "allsfx", "reload", "srchash",
              "ispkg"):
        return globals()["run_" + fn](case)
    raise ValueError(fn)
