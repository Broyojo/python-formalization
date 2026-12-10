"""Differential test: the import-system model (lean/PyLean/ImportSys) vs CPython's own import.

Each case puts synthetic entries in sys.modules, replaces sys.meta_path by synthetic finders
whose find_spec and loaders follow a small script (no files), and makes one call:
builtins.__import__ ("c"), importlib.__import__ ("py"), the C API PyImport_GetModule
("getmodule", through ctypes), importlib._bootstrap._find_and_load_lazy_submodule ("lazysub"),
_handle_fromlist on a module of sys.modules ("fromlist") or _find_spec ("findspec"). Some names
are first put in sys.lazy_modules ("lazy"). The outcome compared is the value or exception
(class, message, ImportError.name), the warnings, the new sys.modules entries in order, every
module they reach (numbered by first appearance) with its spec, __package__, __file__ and the
attributes bound to modules, and which of the "lazy" names are still in sys.lazy_modules.

Values (globals entries, fromlist items, module __name__): JSON string -> str, number -> int,
null -> None, {"ns": v} -> SimpleNamespace(parent=v), {"ns0": true} -> SimpleNamespace().
"""

import _imp
import builtins
import ctypes
import importlib
import importlib.machinery
import sys
import types
import warnings

from common import main

import importlib._bootstrap as _bs
from importlib._bootstrap_external import NamespaceLoader as _NSLOADER

_get_module = ctypes.pythonapi.PyImport_GetModule
_get_module.argtypes = [ctypes.py_object]
_get_module.restype = ctypes.py_object

# Names the generator uses. None of them is a real module.
TOPS = ["zq", "zr"]
POOL = ["zq", "zq.a", "zq.b", "zq.a.c", "zr", "zr.a", "zq.a.c.d"]
ATTRS = ["a", "b", "c", "x"]
EXCS = ["ValueError", "ImportError", "ModuleNotFoundError"]


def val(j):
    if isinstance(j, dict):
        if "ns" in j:
            return types.SimpleNamespace(parent=val(j["ns"]))
        return types.SimpleNamespace()
    return j


def enc_val(v):
    if isinstance(v, types.SimpleNamespace):
        return {"ns": enc_val(v.parent)} if hasattr(v, "parent") else {"ns0": True}
    return v


def mk_exc(a):
    cls, msg, name = a[1], a[2], a[3]
    if cls == "ValueError":
        return ValueError(msg)
    return getattr(builtins, cls)(msg, name=name)


def run_ops(ops, m):
    for op in ops:
        k = op[0]
        if k == "name":
            m.__name__ = val(op[1])
        elif k == "attr":
            setattr(m, op[1], 1)
        elif k == "all":
            m.__all__ = [val(x) for x in op[1]]
        elif k == "path":
            m.__path__ = []
        elif k == "del":
            del sys.modules[op[1]]
        elif k == "none":
            sys.modules[op[1]] = None
        elif k == "new":
            sys.modules[op[1]] = types.ModuleType(op[1])
        elif k == "newspec":
            n = types.ModuleType(op[1])
            n.__spec__ = importlib.machinery.ModuleSpec(op[1], None)
            sys.modules[op[1]] = n
        elif k == "self":
            sys.modules[op[1]] = m
        elif k == "raise":
            raise mk_exc(op)


def mk_loader(ld):
    if ld is None:
        return None
    ns = {}
    if ld["create"] == 1:
        ns["create_module"] = lambda self, spec: types.ModuleType(spec.name)
    elif ld["create"] == 2:
        ns["create_module"] = lambda self, spec: None
    if ld["exec"]:
        ns["exec_module"] = lambda self, m: run_ops(ld["ops"], m)
    return type("Ldr", (), ns)()


def mk_finder(fd):
    rules = fd["rules"]

    def find_spec(self, name, path, target=None):
        for rname, rule in rules:
            if rname == name:
                run_ops(rule["ops"], None)
                res = rule["res"]
                if res is None:
                    return None
                if res[0] == "raise":
                    raise mk_exc(res)
                sname, pkg, ld = res[1], res[2], res[3]
                origin = res[4] if len(res) > 4 else None
                sp = importlib.machinery.ModuleSpec(sname, mk_loader(ld), origin=origin,
                                                    is_package=pkg)
                if len(res) > 5:
                    sp.has_location = res[5]
                return sp
        return None

    ns = {"find_spec": find_spec} if fd["fs"] else {}
    return type("Fdr", (), ns)()


def add_init(d):
    if d is None:
        return None
    m = types.ModuleType("tmp")
    m.__name__ = val(d["name"])
    if d.get("path"):
        m.__path__ = []
    if d.get("all") is not None:
        m.__all__ = [val(x) for x in d["all"]]
    for a in d.get("attrs", []):
        setattr(m, a, 1)
    s = d.get("spec")
    if s is not None:
        sp = importlib.machinery.ModuleSpec(s["name"], None, is_package=s["pkg"])
        sp._initializing = s["init"]
        m.__spec__ = sp
    return m


STD = {"__name__", "__doc__", "__package__", "__loader__", "__spec__", "__path__", "__all__",
       "__file__"}


def enc_spec(m):
    if "__spec__" not in vars(m):
        return "absent"
    sp = m.__spec__
    if sp is None:
        return None
    ld = sp.loader
    kind = "none" if ld is None else "ns" if isinstance(ld, _NSLOADER) else "user"
    return enc_spec_obj(sp)


def enc_spec_obj(sp):
    ld = sp.loader
    kind = "none" if ld is None else "ns" if isinstance(ld, _NSLOADER) else "user"
    return {"name": sp.name, "pkg": sp.submodule_search_locations is not None,
            "init": bool(getattr(sp, "_initializing", False)),
            "uninit": list(sp._uninitialized_submodules), "loader": kind,
            "origin": sp.origin, "loc": sp.has_location}


def enc_mod(m, ref):
    d = vars(m)
    binds = sorted([k, ref(v)] for k, v in d.items()
                   if k not in STD and (v is None or isinstance(v, types.ModuleType)))
    return {"name": enc_val(d["__name__"]), "path": "__path__" in d, "spec": enc_spec(m),
            "all": [enc_val(x) for x in d["__all__"]] if "__all__" in d else None,
            "attrs": sorted(k for k in d if k not in STD),
            "loader": d.get("__loader__") is not None,
            "package": enc_val(d.get("__package__")),
            "file": enc_val(d["__file__"]) if "__file__" in d else "absent",
            "binds": binds}


def outcome(val_, res, warns, before, lazy, kind=None):
    entries = [(k, v) for k, v in sys.modules.items() if k not in before]
    order = []
    refs = ([res] if val_ == "ok" and isinstance(res, types.ModuleType) else []) + \
        [v for _, v in entries if v is not None]
    for r in refs:
        if not any(r is o for o in order):
            order.append(r)

    def ref(v):
        if v is None:
            return None
        return next((i for i, o in enumerate(order) if o is v), "other")

    if val_ == "ok" and kind == "spec":
        if res is None:
            v = {"ok": None}
        else:
            m = sys.modules.get(case_name[0])
            v = {"ok": {"spec": enc_spec_obj(res),
                        "modspec": res is vars(m).get("__spec__")
                        if isinstance(m, types.ModuleType) else False}}
    elif val_ == "ok":
        v = {"ok": "NULL" if res is _NULL else ref(res)}
    else:
        e = res
        v = {"exc": type(e).__name__, "msg": str(e),
             "name": e.name if isinstance(e, ImportError) else None}
    return {"val": v, "warns": [[w.category.__name__, str(w.message)] for w in warns],
            "modules": [[k, ref(m)] for k, m in entries], "objs": [enc_mod(o, ref) for o in order],
            "lazy": sorted(n for n in lazy if n in sys.lazy_modules)}


_NULL = object()
case_name = [None]


def run_deadlock(case):
    graph = {k: [types.SimpleNamespace(owner=o) for o in owners] for k, owners in case["graph"]}
    seen = set(case["seen"])
    try:
        res = _bs._has_deadlocked(case["target"], seen_ids=seen, candidate_ids=case["cands"],
                                  blocking_on=graph)
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": [res, sorted(seen)]}


SPEC_FNS = {"msinit", "mrfs", "modrepr", "builtin", "frozen", "speceq", "objname", "verbose",
            "sfl", "isinit", "newmod", "resolvefn", "frozmeth", "lockrepr", "initattrs", "exec"}


def run_python(case):
    if case["fn"] == "deadlock":
        return run_deadlock(case)
    if case["fn"] == "locks":
        return run_locks(case)
    if case["fn"] == "wvd":
        return run_wvd(case)
    if case["fn"] in SPEC_FNS:
        return run_spec(case)
    if case["fn"] in PYC_FNS:
        return run_pyc(case)
    if case["fn"] in CACHE_FNS:
        return run_cache(case)
    before = set(sys.modules)
    saved_meta = sys.meta_path
    try:
        for k, d in case["init"]:
            sys.modules[k] = add_init(d)
        lazy = case.get("lazy", [])
        for n in lazy:
            sys.lazy_modules.add(n)
        meta = None if case["meta"] is None else [mk_finder(f) for f in case["meta"]]
        name = val(case["name"])
        case_name[0] = name
        kind = None
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always")
            sys.meta_path = meta
            try:
                if case["fn"] == "getmodule":
                    try:
                        res = _get_module(name)
                    except ValueError:
                        res = _NULL
                elif case["fn"] == "lazysub":
                    res = _bs._find_and_load_lazy_submodule(name, _bs._gcd_import)
                elif case["fn"] == "findspec":
                    kind = "spec"
                    res = _bs._find_spec(name, None)
                elif case["fn"] == "fromlist":
                    res = _bs._handle_fromlist(
                        sys.modules[case["key"]], [val(x) for x in case["fromlist"]],
                        _bs._gcd_import, recursive=case["recursive"])
                else:
                    kw = {"fromlist": None if case["fromlist"] is None
                          else [val(x) for x in case["fromlist"]], "level": case["level"]}
                    g = case["globals"]
                    if g != "absent":
                        kw["globals"] = (None if g is None else
                                         {k: val(v) for k, v in g["dict"]} if "dict" in g
                                         else val(g["other"]))
                    if case["fn"] == "c":
                        res = builtins.__import__(name, **kw)
                    else:
                        res = importlib.__import__(name, **kw)
                okexc = "ok"
            except Exception as e:  # noqa: BLE001
                res, okexc = e, "exc"
            finally:
                sys.meta_path = saved_meta
        return {"ok": outcome(okexc, res, w, before, lazy, kind)}
    finally:
        sys.meta_path = saved_meta
        for n in case.get("lazy", []):
            sys.lazy_modules.discard(n)
        for k in list(sys.modules):
            if k not in before:
                del sys.modules[k]


# --- ModuleSpec, module reprs, BuiltinImporter (ImportSys/Spec.lean) ---------------------

class Boom:
    def __repr__(self):
        raise ValueError("boom-repr")

    def __str__(self):
        raise ValueError("boom-str")

    def __bool__(self):
        raise ValueError("boom-bool")


class WEq:
    def __init__(self, k):
        self.k = k

    def __repr__(self):
        return f"WEq({self.k!r})"

    def __eq__(self, other):
        k = self.k
        if k == "boom":
            return Boom()
        if k == "one":
            return 1
        if k == "zero":
            return 0
        if k == "attr":
            raise AttributeError("weq")
        if k == "val":
            raise ValueError("weq")
        return []


class RoMod(types.ModuleType):
    def __setattr__(self, k, v):
        mode = self.__dict__["_mode"]
        if mode == "attr" or (mode == "spec" and k == "__spec__"):
            raise AttributeError("ro")
        if mode == "val":
            raise ValueError("ro")
        super().__setattr__(k, v)


class MySpec(_bs.ModuleSpec):
    pass


def _ga(name):
    raise ValueError("ga")


def mk_t(j):
    if j is None or isinstance(j, (bool, int, str)):
        return j
    if "list" in j:
        return [mk_t(x) for x in j["list"]]
    if "boom" in j:
        return Boom()
    if "ns" in j:
        return types.SimpleNamespace(**{k: mk_t(v) for k, v in j["ns"]})
    if "nsl" in j:
        ld = _NSLOADER("n", [], None)
        ld._path = list(j["nsl"])
        return ld
    if "spec" in j:
        sp = j["spec"]
        cls = MySpec if sp["cls"] == "MySpec" else _bs.ModuleSpec
        s = cls(mk_t(sp["name"]), mk_t(sp["loader"]), origin=mk_t(sp["origin"]))
        s.submodule_search_locations = (None if sp["smsl"] is None
                                         else [mk_t(x) for x in sp["smsl"]])
        s.has_location = sp["fa"]
        return s
    if "mod" in j:
        m = types.ModuleType("m")
        m.__dict__.clear()
        for k, v in j["mod"]:
            m.__dict__[k] = mk_t(v)
        if j["ga"]:
            m.__dict__["__getattr__"] = _ga
        return m
    if "bi" in j:
        return _bs.BuiltinImporter
    if "weq" in j:
        return WEq(j["weq"])
    if "ldr" in j:
        return mk_ldr(j["ldr"])
    if "romod" in j:
        m = RoMod("m")
        m.__dict__.clear()
        for k, v in j["romod"]:
            m.__dict__[k] = mk_t(v)
        m.__dict__["_mode"] = j["mode"]
        return m
    raise ValueError(j)


def mk_ldr(d):
    ns = {}
    if d["has_origin"]:
        ns["_ORIGIN"] = mk_t(d["origin"])
    if d["gf"]:
        ns["get_filename"] = lambda self, n: None
    ip = d["ip"]
    if ip != "none":
        def is_package(self, n):
            if ip == "t":
                return True
            if ip == "f":
                return False
            if ip == "x":
                return "x"
            if ip == "boom":
                return Boom()
            if ip == "imp":
                raise ImportError("ip")
            if ip == "mnf":
                raise ModuleNotFoundError("ip")
            raise ValueError("ip")
        ns["is_package"] = is_package
    if d["ga"]:
        def __getattr__(self, k):
            raise ValueError("ldr-ga")
        ns["__getattr__"] = __getattr__
    return type("Ldr", (), ns)()


def run_resolvefn(case):
    fi = _bs.FrozenImporter
    saved_sys, saved_sep = _bs.sys, fi.__dict__.get("_SEP")
    fake = types.SimpleNamespace(platform="win32" if case["win32"] else "linux")
    if case["stdlib"] is not None or case["stdlib_none_attr"]:
        fake._stdlib_dir = case["stdlib"]
    _bs.sys = fake
    if case["sep"] is None:
        if "_SEP" in fi.__dict__:
            del fi._SEP
    else:
        fi._SEP = case["sep"]
    try:
        fn, pd = fi._resolve_filename(case["fullname"], case["alias"], case["ispkg"])
        return {"ok": [fn, pd, fi.__dict__.get("_SEP")]}
    finally:
        _bs.sys = saved_sys
        if saved_sep is None:
            if "_SEP" in fi.__dict__:
                del fi._SEP
        else:
            fi._SEP = saved_sep


def run_exec(case):
    name = mk_t(case["name"])
    mods = [types.ModuleType("zq_ex0"), types.ModuleType("zq_ex1")]
    key = name if isinstance(name, str) else None
    op = case["op"]

    def idx(v):
        return None if v is None else mods.index(v) if v in mods else "other"

    class Ldr:
        def exec_module(self, m):
            if op in ("del", "delraise"):
                sys.modules.pop(key, None)
            elif op in ("swap", "swapraise"):
                sys.modules[key] = mods[1]
            if op in ("raise", "delraise", "swapraise"):
                raise ValueError("boom-exec")

    spec = types.SimpleNamespace(name=name, loader=Ldr() if case["loader"] else None,
                                 submodule_search_locations=mk_t(case["smsl"]),
                                 has_location=False)
    if key is not None:
        sys.modules.pop(key, None)
        if case["cur"] is not None:
            sys.modules[key] = None if case["cur"] == "None" else mods[case["cur"]]
    try:
        r = py_res_n(lambda: idx(_bs._exec(spec, mods[0])))
        after = "absent" if key not in sys.modules else idx(sys.modules[key])
        last = list(sys.modules)[-1] == key
        return {"ok": {"r": r, "after": after, "last": last}}
    finally:
        if key is not None:
            sys.modules.pop(key, None)


def _fake_sffl(name, loader=None, **kw):
    if not kw:
        return "sffl:none"
    return "sffl:[]" if kw["submodule_search_locations"] == [] else "sffl:None"


def run_sfl(case):
    saved = _bs._bootstrap_external
    _bs._bootstrap_external = (types.SimpleNamespace(spec_from_file_location=_fake_sffl)
                               if case["boot"] else None)
    try:
        def go():
            r = _bs.spec_from_loader(mk_t(case["name"]), mk_t(case["loader"]),
                                     origin=mk_t(case["origin"]), is_package=mk_t(case["pkg"]))
            return enc_t(r) if isinstance(r, str) else enc_spec_b(r)
        return py_res_n(go)
    finally:
        _bs._bootstrap_external = saved


def enc_t(v):
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, types.SimpleNamespace):
        return {"other": "types.SimpleNamespace"}
    return {"other": type(v).__name__}


def py_res(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": str(e)}


def py_res_n(thunk):
    """py_res, but an ImportError is reported under "ok" with its name attribute, so that
    common.agree compares the name object too."""
    try:
        return {"ok": thunk()}
    except ImportError as e:
        return {"ok": {"raised": type(e).__name__, "msg": str(e), "name": enc_t(e.name)}}
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": str(e)}


def enc_spec_b(s):
    if s is None:
        return None
    return {"name": enc_t(s.name),
            "loader": "BI" if s.loader is _bs.BuiltinImporter else enc_t(s.loader),
            "origin": enc_t(s.origin), "ls": enc_t(s.loader_state),
            "smsl": None if s.submodule_search_locations is None
            else [enc_t(x) for x in s.submodule_search_locations],
            "fa": s.has_location}


def run_spec(case):
    fn = case["fn"]
    if fn == "msinit":
        cls = MySpec if case["cls"] == "MySpec" else _bs.ModuleSpec
        try:
            s = cls(mk_t(case["name"]), mk_t(case["loader"]), origin=mk_t(case["origin"]),
                    is_package=mk_t(case["pkg"]))
        except Exception as e:  # noqa: BLE001
            return {"exc": type(e).__name__, "msg": str(e)}
        r = py_res(lambda: repr(s))
        p = py_res(lambda: enc_t(s.parent))
        h = None
        if "hl" in case:
            def seth():
                s.has_location = mk_t(case["hl"])
                return enc_t(s.has_location)
            h = py_res(seth)
        return {"ok": [r, p, h]}
    if fn == "speceq":
        s = _bs.ModuleSpec(mk_t(case["name"]), mk_t(case["loader"]), origin=mk_t(case["origin"]))
        s.submodule_search_locations = mk_t(case["smsl"])
        s.cached = mk_t(case["cached"])
        s.has_location = case["fa"]
        other = mk_t(case["other"])
        return py_res(lambda: enc_t(_bs.ModuleSpec.__eq__(s, other)))
    if fn == "mrfs":
        return py_res(lambda: _bs._module_repr_from_spec(mk_t(case["spec"])))
    if fn == "modrepr":
        return py_res(lambda: repr(mk_t(case["m"])))
    if fn == "builtin":
        x = mk_t(case["x"])
        bi = _bs.BuiltinImporter
        op = case["op"]
        if op == "find_spec":
            return py_res_n(lambda: enc_spec_b(bi.find_spec(x)))
        if op == "create_module":
            return py_res_n(lambda: enc_t(bi.create_module(x)))
        return py_res_n(lambda: enc_t(getattr(bi, op)(x)))
    if fn == "sfl":
        return run_sfl(case)
    if fn == "isinit":
        return py_res(lambda: enc_t(_bs._is_initializing(mk_t(case["m"]))))
    if fn == "newmod":
        f = _bs.FrozenImporter.create_module if case["frozen"] else _bs._new_module
        return py_res(lambda: [[k, enc_t(v)] for k, v in f(mk_t(case["x"])).__dict__.items()])
    if fn == "resolvefn":
        return run_resolvefn(case)
    if fn == "frozmeth":
        fi = _bs.FrozenImporter
        return py_res_n(lambda: enc_t(getattr(fi, case["op"])(mk_t(case["x"]))))
    if fn == "exec":
        return run_exec(case)
    if fn == "initattrs":
        saved = _bs._bootstrap_external
        if not case["boot"]:
            _bs._bootstrap_external = None
        try:
            m, spec = mk_t(case["m"]), mk_t(case["spec"])

            def go():
                r = _bs._init_module_attrs(spec, m, override=case["override"])
                assert r is m
                return [[[k, enc_t(v)] for k, v in m.__dict__.items()
                         if k not in ("_mode", "__getattr__")],
                        enc_t(getattr(spec, "loader", "<missing>"))]
            return py_res(go)
        finally:
            _bs._bootstrap_external = saved
    if fn == "lockrepr":
        cls = _bs._ModuleLock if case["cls"] == "_ModuleLock" else _bs._DummyModuleLock

        def lr():
            lk = cls(mk_t(case["name"]))
            r = repr(lk)
            t = f" at {id(lk)}"
            assert r.endswith(t)
            return r[:-len(t)] + " at 0"
        return py_res(lr)
    if fn == "frozen":
        return py_res_n(lambda: enc_t(_bs.FrozenImporter.get_source(mk_t(case["x"]))))
    if fn == "objname":
        return py_res(lambda: enc_t(_bs._object_name(mk_t(case["x"]))))
    if fn == "verbose":
        return run_verbose(case)
    raise ValueError(fn)


class _FakeErr:
    def __init__(self, mode):
        self.mode, self.w = mode, []

    def write(self, t):
        if (self.mode == "t" and t != "\n") or (self.mode == "nl" and t == "\n"):
            raise ValueError("boom-write")
        self.w.append(t)


def run_verbose(case):
    err = _FakeErr(case["wmode"])
    fake = types.SimpleNamespace(flags=types.SimpleNamespace(verbose=case["verbose"]), stderr=err)
    saved = _bs.sys
    _bs.sys = fake
    try:
        _bs._verbose_message(case["message"], *case["args"], verbosity=case["verbosity"])
        return {"w": err.w, "ok": None}
    except Exception as e:  # noqa: BLE001
        return {"w": err.w, "exc": type(e).__name__, "msg": str(e)}
    finally:
        _bs.sys = saved


VERBOSE_MSGS = ["", "#", "# x", "#x {}", "import ", "import {}", "importx", "imports {}", "x",
                "{}", "{} {}", "a{}b{}c", " #x", "import", "Import x", "{}{}{}"]


def gen_misc(rng):
    if rng.random() < 0.5:
        r = rng.random()
        x = (g_t(rng) if r < 0.5 else {"weq": rng.choice(WEQ_KINDS)} if r < 0.6
             else {"ns": [["__qualname__", g_t(rng, 1)]] + ([["a", 1]] if rng.random() < 0.3 else [])})
        return {"mod": "importsys", "fn": "objname", "x": x}
    return {"mod": "importsys", "fn": "verbose", "verbose": rng.choice([0, 1, 2, 3, -1]),
            "verbosity": rng.choice([0, 1, 1, 2, 3, -1]), "message": rng.choice(VERBOSE_MSGS),
            "args": [rng.choice(["#a", "import y", "", "q", "{}"]) for _ in range(rng.randint(0, 3))],
            "wmode": rng.choice(["ok", "ok", "ok", "t", "nl"])}


SPEC_STRS = ["a", "a.b", "a.b.c", "", ".", "p.", "it's", 'q"x', "t\tb", "n\nl", "x\\y", "sys",
             "math", "_imp", "zq", "os", "zipimport", "__hello__", "abc", "built-in", "/o.py"]
ATTR_KEYS = ["name", "origin", "loader", "has_location"]


def g_t(rng, depth=0, strs=SPEC_STRS):
    r = rng.random()
    if r < 0.12:
        return None
    if r < 0.2:
        return rng.random() < 0.5
    if r < 0.3:
        return rng.choice([0, 1, -1, 7, 2**64])
    if r < 0.7 or depth > 1:
        return rng.choice(strs)
    if r < 0.8:
        return {"list": [g_t(rng, depth + 1) for _ in range(rng.randint(0, 2))]}
    if r < 0.9:
        return {"boom": 1}
    return {"ns": [[k, g_t(rng, depth + 1)] for k in ATTR_KEYS if rng.random() < 0.5]}


def g_spec_t(rng, nsl_ok):
    loader = g_t(rng, 1)
    if nsl_ok and rng.random() < 0.25:
        loader = {"nsl": [rng.choice(SPEC_STRS) for _ in range(rng.randint(0, 2))]}
    return {"spec": {"cls": rng.choice(["ModuleSpec", "MySpec"]), "name": g_t(rng, 1),
                     "loader": loader, "origin": None if rng.random() < 0.4 else g_t(rng, 1),
                     "smsl": None if rng.random() < 0.6 else [g_t(rng, 2)
                                                             for _ in range(rng.randint(0, 2))],
                     "fa": rng.random() < 0.5}}


def g_specish(rng):
    r = rng.random()
    if r < 0.6:
        return g_spec_t(rng, True)
    if r < 0.85:
        items = []
        for k in ATTR_KEYS:
            if rng.random() < 0.8:
                v = g_t(rng, 1)
                if k == "loader" and rng.random() < 0.2:
                    v = {"nsl": ["/p"]}
                if k == "origin" and rng.random() < 0.4:
                    v = None
                items.append([k, v])
        return {"ns": items}
    return g_t(rng, 1)


FROZEN_CANDS = ["os", "zipimport", "abc", "codecs", "__hello__", "__phello__", "math", "zq", "",
                "importlib._bootstrap", "_frozen_importlib"]


WEQ_KINDS = ["boom", "one", "zero", "attr", "val", "list"]
EQ_KEYS = ["name", "loader", "origin", "submodule_search_locations", "cached", "has_location"]


def g_eqv(rng):
    """A value for one side of a ModuleSpec.__eq__ comparison."""
    if rng.random() < 0.15:
        return {"weq": rng.choice(WEQ_KINDS)}
    return rng.choice([None, True, False, 0, 1, 2, "a", "b", "", {"list": []},
                       {"list": ["a"]}, {"list": ["a", 1]}, {"boom": 1}])


def gen_speceq(rng):
    # one pool per case so that both sides often agree
    pool = [g_eqv(rng) for _ in range(3)]
    pick = lambda: rng.choice(pool) if rng.random() < 0.7 else g_eqv(rng)  # noqa: E731
    origin = pick()
    cached = pick()
    fa = rng.random() < 0.5
    if cached is None and fa and isinstance(origin, str):
        origin = rng.choice([None, 1, {"list": []}])
    smsl = rng.choice([None, {"list": []}, {"list": ["a"]}, {"weq": rng.choice(WEQ_KINDS)}])
    r = rng.random()
    if r < 0.85:
        items = []
        for k in EQ_KEYS:
            if rng.random() < 0.92:
                if k == "has_location":
                    v = rng.choice([fa, not fa, 1, 0, {"weq": rng.choice(WEQ_KINDS)}])
                elif k == "submodule_search_locations" and rng.random() < 0.6:
                    v = smsl
                else:
                    v = pick()
                items.append([k, v])
        other = {"ns": items}
    else:
        other = rng.choice([None, 1, "a", {"list": []}])
    return {"mod": "importsys", "fn": "speceq", "name": pick(), "loader": pick(),
            "origin": origin, "smsl": smsl, "cached": cached, "fa": fa, "other": other}


def g_ldr(rng):
    return {"ldr": {"has_origin": rng.random() < 0.4,
                    "origin": rng.choice([None, "", "o", 0, 1, False, {"boom": 1}]),
                    "gf": rng.random() < 0.4,
                    "ip": rng.choice(["none", "t", "f", "x", "boom", "imp", "mnf", "val"]),
                    "ga": rng.random() < 0.2}}


def gen_sfl(rng):
    r = rng.random()
    loader = g_ldr(rng) if r < 0.6 else {"bi": 1} if r < 0.75 else g_t(rng)
    name = (rng.choice(list(sys.builtin_module_names)) if rng.random() < 0.2
            else {"weq": rng.choice(WEQ_KINDS)} if rng.random() < 0.1 else g_t(rng))
    return {"mod": "importsys", "fn": "sfl", "name": name, "loader": loader,
            "origin": None if rng.random() < 0.5 else rng.choice([None, "", "o", 0, 1, {"boom": 1}]),
            "pkg": None if rng.random() < 0.5 else rng.choice([None, True, False, 0, "x", {"boom": 1}]),
            "boot": rng.random() < 0.9, "builtins": list(sys.builtin_module_names)}


RF_NAMES = ["", "a", "a.b", "<a", "<a.b", "<", "x.y.z", "a\\b", "..", "<.", "os.path"]


def gen_more(rng):
    fn = rng.choice(["isinit", "newmod", "resolvefn", "frozmeth", "lockrepr", "initattrs",
                     "initattrs", "initattrs", "exec", "exec", "exec"])
    c = {"mod": "importsys", "fn": fn}
    if fn == "exec":
        c.update({"name": "zq_ex" if rng.random() < 0.85 else rng.choice([5, None, "zq.ex"]),
                  "cur": rng.choice([None, 0, 0, 0, 1, "None"]),
                  "loader": rng.random() < 0.7, "smsl": rng.choice([None, {"list": []}]),
                  "op": rng.choice(["ok", "del", "swap", "raise", "delraise", "swapraise"])})
        return c
    if fn == "initattrs":
        def iv():
            return rng.choice([None, None, "a", "", "p.q", 0, True, {"list": ["/x"]},
                               {"list": []}, {"boom": 1}])
        mattrs = [[k, iv()] for k in ["__name__", "__loader__", "__package__", "__path__",
                                      "__file__", "__spec__", "x"] if rng.random() < 0.4]
        r = rng.random()
        c["m"] = ({"mod": mattrs, "ga": rng.random() < 0.15} if r < 0.6
                  else {"romod": mattrs, "mode": rng.choice(["attr", "val", "spec", "ok"])})
        sattrs = []
        for k in ["name", "loader", "parent", "submodule_search_locations", "has_location",
                  "origin"]:
            if rng.random() < 0.85:
                v = (rng.choice([None, None, {"list": ["/p"]}, {"list": []}, "s"])
                     if k == "submodule_search_locations" else iv())
                sattrs.append([k, v])
        c["spec"] = {"ns": sattrs}
        c["override"] = rng.random() < 0.5
        c["boot"] = rng.random() < 0.85
    elif fn == "isinit":
        sp = rng.random()
        if sp < 0.5:
            spec = {"ns": ([["_initializing", g_t(rng, 1)]] if rng.random() < 0.7 else [])}
        elif sp < 0.6:
            spec = {"mod": ([["_initializing", g_t(rng, 1)]] if rng.random() < 0.5 else []),
                    "ga": rng.random() < 0.5}
        else:
            spec = g_t(rng)
        items = [["__spec__", spec]] if rng.random() < 0.8 else []
        c["m"] = {"mod": items, "ga": rng.random() < 0.2}
    elif fn == "newmod":
        c["frozen"] = rng.random() < 0.6
        if c["frozen"]:
            attrs = []
            if rng.random() < 0.9:
                attrs.append(["name", g_t(rng, 1)])
            if rng.random() < 0.7:
                r = rng.random()
                ls = ({"ns": [["filename", g_t(rng, 1)]] if rng.random() < 0.8 else []} if r < 0.7
                      else {"mod": [], "ga": True} if r < 0.8 else g_t(rng, 1))
                attrs.append(["loader_state", ls])
            c["x"] = {"ns": attrs} if rng.random() < 0.85 else {"mod": attrs, "ga": True}
        else:
            c["x"] = g_t(rng)
    elif fn == "resolvefn":
        fullname = rng.choice(RF_NAMES + [None])
        c.update({"stdlib": rng.choice([None, "", "/lib", "C:\\py"]),
                  "stdlib_none_attr": rng.random() < 0.5,
                  "sep": rng.choice([None, None, "/", "\\", "::"]),
                  "win32": rng.random() < 0.3, "fullname": fullname,
                  "alias": fullname if rng.random() < 0.5 else rng.choice(RF_NAMES + [None]),
                  "ispkg": rng.random() < 0.5})
    elif fn == "frozmeth":
        frozen = [n for n in FROZEN_CANDS if _imp.is_frozen(n)]
        c.update({"op": rng.choice(["get_code", "is_package"]),
                  "x": g_t(rng) if rng.random() < 0.4 else rng.choice(FROZEN_CANDS),
                  "frozen": frozen, "pkgs": [n for n in frozen if _imp.is_frozen_package(n)]})
    else:
        c.update({"cls": rng.choice(["_ModuleLock", "_DummyModuleLock"]), "name": g_t(rng)})
    return c


def gen_spec(rng):
    if rng.random() < 0.3:
        return gen_more(rng)
    if rng.random() < 0.15:
        return gen_sfl(rng)
    if rng.random() < 0.25:
        return gen_speceq(rng)
    if rng.random() < 0.2:
        return gen_misc(rng)
    fn = rng.choice(["msinit", "msinit", "mrfs", "modrepr", "modrepr", "builtin", "builtin",
                     "frozen"])
    if fn == "msinit":
        c = {"mod": "importsys", "fn": fn, "cls": rng.choice(["ModuleSpec", "MySpec"]),
             "name": g_t(rng), "loader": g_t(rng), "origin": None if rng.random() < 0.4
             else g_t(rng), "pkg": g_t(rng)}
        if rng.random() < 0.6:
            c["hl"] = g_t(rng)
        return c
    if fn == "mrfs":
        return {"mod": "importsys", "fn": fn, "spec": g_specish(rng)}
    if fn == "modrepr":
        items = []
        for k in ["__name__", "__file__", "__loader__", "__spec__"]:
            if rng.random() < 0.6:
                if k == "__spec__":
                    v = (rng.choice([None, False, 0, "", "x", 1]) if rng.random() < 0.4
                         else g_specish(rng))
                elif k == "__loader__":
                    v = g_t(rng)
                else:
                    v = g_t(rng)
                items.append([k, v])
        rng.shuffle(items)
        return {"mod": "importsys", "fn": fn, "m": {"mod": items, "ga": rng.random() < 0.2}}
    if fn == "builtin":
        names = list(sys.builtin_module_names)
        op = rng.choice(["find_spec", "get_code", "get_source", "is_package", "create_module"])
        if op == "create_module":
            r = rng.random()
            nm = g_t(rng)
            while isinstance(nm, str) and nm in names:
                nm = g_t(rng)
            if rng.random() < 0.2:
                # a non-str name whose reflected __eq__ decides `in` (or raises)
                nm = {"weq": rng.choice(WEQ_KINDS)}
            if r < 0.5:
                x = {"spec": {"cls": "ModuleSpec", "name": nm, "loader": None, "origin": None,
                              "smsl": None, "fa": False}}
            elif r < 0.8:
                x = {"ns": [["name", nm]] if rng.random() < 0.8 else []}
            else:
                x = g_t(rng)
                while isinstance(x, str) and x in names:
                    x = g_t(rng)
        else:
            r = rng.random()
            x = (g_t(rng) if r < 0.5 else {"weq": rng.choice(WEQ_KINDS)} if r < 0.7
                 else rng.choice(names))
        return {"mod": "importsys", "fn": fn, "op": op, "x": x, "builtins": names}
    frozen = [n for n in FROZEN_CANDS if _imp.is_frozen(n)]
    x = g_t(rng) if rng.random() < 0.5 else rng.choice(FROZEN_CANDS)
    return {"mod": "importsys", "fn": fn, "x": x, "frozen": frozen}


# --- pyc headers (ImportSys/Pyc.lean) -----------------------------------------------------

import marshal
import importlib._bootstrap_external as _be

_CODE = compile("x = 1", "<difftest>", "exec")
_BODY = list(marshal.dumps(_CODE))
MAGIC = list(_be.MAGIC_NUMBER)
PYC_NAMES = ["zq", "a.b", "it's", 'q"x', "", "t\tb"]
INT_EDGES = [0, 1, -1, 3, 4, 255, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**32 + 7, -2**32,
             2**63, -2**63, 2**64 + 1, 10**30, -10**30]


def py_arg(j):
    if isinstance(j, dict):
        return {"float": 2.5, "str": "x"}[j["tp"]]
    return j


def g_int(rng):
    r = rng.random()
    if r < 0.6:
        return rng.choice(INT_EDGES)
    if r < 0.7:
        return rng.random() < 0.5
    return rng.randrange(-2**40, 2**40)


def g_operand(rng):
    r = rng.random()
    if r < 0.85:
        return g_int(rng)
    if r < 0.9:
        return None
    return {"tp": rng.choice(["float", "str"])}


def g_pyc_data(rng):
    r = rng.random()
    if r < 0.3:
        d = list(_be._code_to_timestamp_pyc(_CODE, g_int(rng) if True else 0, g_int(rng)))
    elif r < 0.5:
        d = list(_be._code_to_hash_pyc(_CODE, bytes(rng.randrange(256) for _ in range(8)),
                                       rng.random() < 0.5))
    elif r < 0.6:
        d = MAGIC + [rng.choice([0, 1, 2, 3, 4, 255]) for _ in range(4)] + [
            rng.randrange(256) for _ in range(rng.randint(0, 12))]
    else:
        d = [rng.randrange(256) for _ in range(rng.randint(0, 20))]
        if rng.random() < 0.5:
            d = MAGIC[:rng.randint(0, 4)] + d
    r = rng.random()
    if r < 0.2:
        d = d[:rng.randint(0, 20)]
    elif r < 0.3 and d:
        i = rng.randrange(len(d))
        d[i] = rng.randrange(256)
    return d


def gen_pyc(rng):
    fn = rng.choice(["pack", "unpack", "classify", "classify", "vts", "vts", "vhash", "tspyc",
                     "hashpyc", "compile"])
    c = {"mod": "importsys", "fn": fn}
    name = rng.choice(PYC_NAMES)
    det = rng.choice([None, "zq"])
    if fn == "pack":
        c["x"] = g_int(rng) if rng.random() < 0.95 else None
    elif fn == "unpack":
        c["k"] = rng.choice([2, 4, 8])
        n = c["k"] if rng.random() < 0.8 else rng.randint(0, 10)
        c["data"] = [rng.choice([0, 1, 127, 128, 255, rng.randrange(256)]) for _ in range(n)]
    elif fn == "classify":
        c.update(data=g_pyc_data(rng), name=name, det=det)
    elif fn == "vts":
        m, sz = g_int(rng), g_int(rng)
        data = list(_be._code_to_timestamp_pyc(_CODE, m, sz)) if rng.random() < 0.7 \
            else g_pyc_data(rng)
        mm = m + rng.choice([0, 0, 2**32, -2**32, 2**64]) if rng.random() < 0.6 else g_operand(rng)
        if isinstance(mm, bool) is False and isinstance(m, bool) and mm == m:
            mm = int(m)
        r = rng.random()
        ss = None if r < 0.3 else (sz + rng.choice([0, 2**32]) if r < 0.7 else g_operand(rng))
        c.update(data=data, mtime=mm, size=ss, name=name, det=det)
    elif fn == "vhash":
        h = [rng.randrange(256) for _ in range(8)]
        data = (list(_be._code_to_hash_pyc(_CODE, bytes(h), True)) if rng.random() < 0.8
                else g_pyc_data(rng))
        r = rng.random()
        hh = h if r < 0.5 else ([rng.randrange(256) for _ in range(8)] if r < 0.8
                                else h[:rng.randint(0, 9)])
        c.update(data=data, hash=hh, name=name, det=det)
    elif fn == "tspyc":
        c.update(mtime=g_int(rng) if rng.random() < 0.95 else None,
                 size=g_int(rng) if rng.random() < 0.95 else None, body=_BODY)
    elif fn == "hashpyc":
        checked = g_operand(rng)
        if checked is None:
            checked = True
        c.update(checked=checked, hash=[rng.randrange(256) for _ in range(
            8 if rng.random() < 0.85 else rng.randint(0, 10))], body=_BODY)
    else:
        r = rng.random()
        if r < 0.5:
            data = marshal.dumps(compile("", rng.choice(["<s>", "/x/a.py", "a"]), "exec"))
        elif r < 0.8:
            data = marshal.dumps(rng.choice([5, "x", None, (1,)]))
        else:
            data = rng.choice([b"", b"\xff", b"i\x01"])
        try:
            o = marshal.loads(data)
            loads = ({"code": o.co_filename} if isinstance(o, type(_CODE))
                     else {"other": type(o).__name__})
        except Exception as e:  # noqa: BLE001
            loads = {"exc": [type(e).__name__, str(e)]}
        c.update(data=list(data), loads=loads, name=rng.choice([None, "zq"]),
                 bp=rng.choice([None, "/x/__pycache__/a.cpython-315.pyc", "it's"]),
                 sp=rng.choice([None, "/x/a.py"]))
    return c


def run_pyc(case):
    fn = case["fn"]
    det = {} if case.get("det") is None else {"name": case["det"]}
    if fn == "pack":
        return py_res(lambda: list(_be._pack_uint32(case["x"])))
    if fn == "unpack":
        f = {2: _be._unpack_uint16, 4: _be._unpack_uint32, 8: _be._unpack_uint64}[case["k"]]
        return py_res(lambda: f(bytes(case["data"])))
    if fn == "classify":
        return py_res(lambda: _be._classify_pyc(bytes(case["data"]), case["name"], det))
    if fn == "vts":
        return py_res(lambda: _be._validate_timestamp_pyc(
            bytes(case["data"]), py_arg(case["mtime"]), py_arg(case["size"]), case["name"], det))
    if fn == "vhash":
        return py_res(lambda: _be._validate_hash_pyc(bytes(case["data"]), bytes(case["hash"]),
                                                     case["name"], det))
    if fn == "tspyc":
        return py_res(lambda: list(_be._code_to_timestamp_pyc(_CODE, case["mtime"], case["size"])))
    if fn == "hashpyc":
        return py_res(lambda: list(_be._code_to_hash_pyc(_CODE, bytes(case["hash"]),
                                                         py_arg(case["checked"]))))
    if fn == "compile":
        return py_res(lambda: _be._compile_bytecode(bytes(case["data"]), case["name"], case["bp"],
                                                    case["sp"]).co_filename)
    raise ValueError(fn)


PYC_FNS = {"pack", "unpack", "classify", "vts", "vhash", "tspyc", "hashpyc", "compile"}


# --- PEP 3147 cache paths (ImportSys/CachePath.lean) ----------------------------------------

import posix as _posix

COMPS = ["a", "b.py", "a.b.py", ".py", "x.pyc", "__pycache__", "b.cpython-315.pyc",
         "b.cpython-315.opt-1.pyc", "b.cpython-315.opt-.pyc", "b.x.y.pyc", "b.x.opt-a b.pyc",
         "é.py", "١", "", ".", "..", "c:", "b", "B.PYC", "b.Py", "b.pYİ",
         "b.cpython-315.opt-١.pyc"]
TAGS = ["cpython-315", "cpython-315", "cpython-315", None, "x.y", "", "a/b"]
PFXS = [None, None, None, "/pfx", "/pfx/", "pfx", "/", "", "/a/__pycache__"]
CWDS = ["/home/u", "/home/u/", "/", "C:", "rel", {"err": 1}]
OPTS = [None, None, {"str": ""}, {"str": "1"}, {"str": "2"}, {"str": "a b"}, {"str": "x.y"},
        {"str": "١"}, {"str": "é"}, {"str": " "}, {"str": "True"}, {"str": "/"},
        {"boom": 1}]


def g_path(rng):
    n = rng.randint(0, 4)
    parts = [rng.choice(COMPS) for _ in range(n)]
    p = "/".join(parts)
    r = rng.random()
    if r < 0.3:
        p = "/" + p
    elif r < 0.35:
        p = "//" + p
    if rng.random() < 0.1:
        p = p.replace("/", "//", 1)
    if rng.random() < 0.05:
        p += "/"
    return p


def g_cache_path(rng, tag, pfx):
    d = g_path(rng) if rng.random() < 0.8 else rng.choice(["", "/"])
    stem = rng.choice(["b", "a.b", "", "é", "B"])
    opt = rng.choice(["", "", ".opt-1", ".opt-", ".opt-١", ".x"])
    name = stem + "." + (tag if isinstance(tag, str) else "cpython-315") + opt + ".pyc"
    if pfx and rng.random() < 0.5:
        return pfx.rstrip("/") + "/" + d.lstrip("/") + "/" + name
    return (d + "/" if d else "") + rng.choice(["__pycache__", "__pycache__", "x"]) + "/" + name


def gen_cache(rng):
    fn = rng.choice(["cfs", "cfs", "sfc", "sfc", "getsrc", "getcached", "speccached"])
    tag, pfx = rng.choice(TAGS), rng.choice(PFXS)
    c = {"mod": "importsys", "fn": fn, "tag": tag, "pfx": pfx, "cwd": rng.choice(CWDS),
         "optimize": sys.flags.optimize}
    if fn == "cfs":
        r = rng.random()
        c["path"] = (g_path(rng) if r < 0.85 else g_pathlike(rng, g_path(rng)) if r < 0.95
                     else rng.choice([{"bytes": 1}, {"tp": "int"}]))
        c["opt"] = rng.choice(OPTS)
    elif fn == "sfc":
        r = rng.random()
        c["path"] = (g_cache_path(rng, tag, pfx) if r < 0.6 else g_path(rng) if r < 0.85
                     else g_pathlike(rng, g_cache_path(rng, tag, pfx)) if r < 0.97
                     else rng.choice([{"bytes": 1}, {"tp": "int"}]))
    elif fn == "getsrc":
        p = g_cache_path(rng, tag, pfx) if rng.random() < 0.5 else g_path(rng)
        cands = [p[:-1], p.replace("__pycache__/", "").rsplit(".", 2)[0] + ".py", "/b.py", "b.py"]
        c["path"] = p
        c["files"] = [x for x in cands if rng.random() < 0.4]
    elif fn == "getcached":
        c["path"] = g_path(rng)
    else:
        r = rng.random()
        c["origin"] = (g_path(rng) if r < 0.55 else None if r < 0.65
                       else rng.choice([{"tp": "int"}, {"bytes": 1}]) if r < 0.75
                       else {"ends": rng.choice([".py", ".pyc", "x", "raise", "obj"]),
                             "fs": None if rng.random() < 0.4 else rng.choice(
                                 [g_path(rng), g_path(rng), {"bytes": 1}, {"tp": "int"},
                                  {"raise": 1}])})
        r = rng.random()
        # not 5: py_path's int origin is 5, and small ints are one object (enc's "self" test)
        c["cached"] = None if r < 0.65 else g_path(rng) if r < 0.9 else {"obj": rng.choice([0, 1, 2, 3, 4, 6, 7, 8, 9])}
        c["fa"] = rng.random() < 0.6
    return c


class _StrObj:
    def __init__(self, s):
        self.s = s

    def __str__(self):
        return self.s


class P:
    """An os.PathLike whose __fspath__ returns `ret`, or raises ValueError('boom-fspath')."""
    def __init__(self, ret):
        self.ret = ret

    def __fspath__(self):
        if isinstance(self.ret, dict) and "raise" in self.ret:
            raise ValueError("boom-fspath")
        return py_path(self.ret)


class EO:
    """An origin with `endswith`: True iff `mode` is one of the suffixes; `raise` raises
    ValueError('boom-ends'); `obj` returns Boom(), whose bool() raises."""
    def __init__(self, mode):
        self.mode = mode

    def endswith(self, sfx):
        if self.mode == "raise":
            raise ValueError("boom-ends")
        if self.mode == "obj":
            return Boom()
        return self.mode in sfx


class EP(P):
    """An os.PathLike origin with `endswith` (see EO)."""
    def __init__(self, ret, mode):
        super().__init__(ret)
        self.mode = mode

    endswith = EO.endswith


def py_origin(j):
    if j is None or isinstance(j, str):
        return j
    if "ends" in j:
        return EO(j["ends"]) if j["fs"] is None else EP(j["fs"], j["ends"])
    return py_path(j)


def py_path(j):
    if isinstance(j, str):
        return j
    if "bytes" in j:
        return b"a/b.py"
    if "fsret" in j:
        return P(j["fsret"])
    return 5


def g_pathlike(rng, p):
    return {"fsret": rng.choice([p, p, {"bytes": 1}, {"tp": "int"}, {"raise": 1}])}


def py_opt(j):
    if j is None:
        return None
    if "boom" in j:
        return Boom()
    return _StrObj(j["str"])


def run_cache(case):
    impl = sys.implementation
    saved = (impl.cache_tag, sys.pycache_prefix, _be._os, _be._path_isfile)
    cwd = case["cwd"]

    def getcwd():
        if isinstance(cwd, dict):
            raise FileNotFoundError(2, "No such file or directory")
        return cwd

    try:
        impl.cache_tag = case["tag"]
        sys.pycache_prefix = case["pfx"]
        _be._os = types.SimpleNamespace(fspath=_posix.fspath, getcwd=getcwd)
        fn = case["fn"]
        if fn == "cfs":
            return py_res(lambda: _be.cache_from_source(py_path(case["path"]),
                                                        optimization=py_opt(case.get("opt"))))
        if fn == "sfc":
            return py_res(lambda: _be.source_from_cache(py_path(case["path"])))
        if fn == "getsrc":
            files = set(case["files"])
            _be._path_isfile = lambda p: p in files
            return py_res(lambda: _be._get_sourcefile(case["path"]))
        if fn == "getcached":
            return py_res(lambda: _be._get_cached(case["path"]))
        o = py_origin(case["origin"])
        cj = case["cached"]

        def enc(v):
            if v is o and v is not None and not isinstance(v, str):
                return {"self": 1}
            if isinstance(v, int):
                return {"obj": v}
            return v

        def run():
            sp = _bs.ModuleSpec("m", None, origin=o)
            sp._set_fileattr = case["fa"]
            sp.cached = cj["obj"] if isinstance(cj, dict) else cj
            v = sp.cached
            return [enc(v), enc(sp._cached)]
        return py_res(run)
    finally:
        impl.cache_tag, sys.pycache_prefix, _be._os, _be._path_isfile = saved


CACHE_FNS = {"cfs", "sfc", "getsrc", "getcached", "speccached"}


# --- generation -------------------------------------------------------------------------

def g_name(rng):
    return rng.choice(POOL + ["", ".zq", "zq.", "zq..a", "a", "a.c", "b", "c", "zq.x"])


def g_val(rng, strs=None):
    r = rng.random()
    if r < 0.6:
        return rng.choice(strs or POOL + ["", "zq.a.c"])
    if r < 0.75:
        return None
    if r < 0.85:
        return rng.choice([0, 1, 5, -1])
    if r < 0.95:
        return {"ns": g_val(rng, strs) if rng.random() < 0.8 else rng.choice(POOL)}
    return {"ns0": True}


def g_op(rng, has_self):
    kinds = ["del", "none", "new", "newspec", "raise"] + (["name", "attr", "all", "path", "self"] * 2
                                               if has_self else [])
    k = rng.choice(kinds)
    if k == "name":
        return ["name", rng.choice(POOL + ["q.r.s.t", "", None, 5])]
    if k == "attr":
        return ["attr", rng.choice(ATTRS)]
    if k == "all":
        return ["all", [rng.choice(ATTRS + ["*", 7, None]) for _ in range(rng.randint(0, 3))]]
    if k in ("del", "none", "new", "newspec", "self"):
        return [k, rng.choice(POOL)]
    if k == "path":
        return ["path"]
    cls = rng.choice(EXCS)
    return ["raise", cls, rng.choice(["boom", "No module named 'zq.a'"]),
            None if cls == "ValueError" else rng.choice([None] + POOL + ["zq.x"])]


def g_ops(rng, has_self, p):
    out = []
    while rng.random() < p and len(out) < 4:
        out.append(g_op(rng, has_self))
    return out


def g_loader(rng):
    if rng.random() < 0.1:
        return None
    ops = g_ops(rng, True, 0.35)
    if rng.random() < 0.08:
        ops.append(["raise", "ImportError", "boom", rng.choice([None, "zq"])])
    return {"create": rng.choice([1, 1, 1, 2, 0]), "exec": rng.random() < 0.92, "ops": ops}


def g_rule(rng, name):
    ops = g_ops(rng, False, 0.2)
    r = rng.random()
    if r < 0.15:
        res = None
    elif r < 0.22:
        cls = rng.choice(EXCS)
        res = ["raise", cls, "finder", None if cls == "ValueError" else name]
    else:
        sname = name if rng.random() < 0.9 else rng.choice(POOL)
        res = ["spec", sname, rng.random() < 0.6, g_loader(rng)]
        if rng.random() < 0.3:
            res += [rng.choice([None, "/o.py", ""]), rng.random() < 0.6]
    return [name, {"ops": ops, "res": res}]


def g_init_mod(rng, key):
    if rng.random() < 0.15:
        return None
    d = {"name": key if rng.random() < 0.85 else g_val(rng),
         "path": rng.random() < 0.6, "attrs": [a for a in ATTRS if rng.random() < 0.2],
         "all": None, "spec": None}
    if rng.random() < 0.3:
        d["all"] = [rng.choice(ATTRS + ["*", 3, None]) for _ in range(rng.randint(0, 3))]
    if rng.random() < 0.6:
        d["spec"] = {"name": key, "pkg": d["path"], "init": rng.random() < 0.2}
    return d


def g_globals(rng):
    r = rng.random()
    if r < 0.1:
        return "absent"
    if r < 0.15:
        return None
    if r < 0.2:
        return {"other": rng.choice([5, "zq"])}
    items = []
    for key in ["__package__", "__spec__", "__name__", "__path__"]:
        if rng.random() < 0.5:
            items.append([key, g_val(rng)])
    rng.shuffle(items)
    return {"dict": items}


def gen_deadlock(rng):
    n = rng.randint(1, 6)
    owner = lambda: None if rng.random() < 0.1 else rng.randrange(n)
    graph = [[k, [owner() for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 3]))]]
             for k in range(n) if rng.random() < 0.8]
    return {"mod": "importsys", "fn": "deadlock", "graph": graph, "target": rng.randrange(n),
            "seen": [k for k in range(n) if rng.random() < 0.1],
            "cands": [owner() for _ in range(rng.choice([1, 1, 1, 2, 3]))]}


# --- module locks and _WeakValueDictionary (ImportSys/Locks.lean) -------------------------

import _thread
import weakref

LK_BIG = 10**12
LK_NAMES = ["zq", "zq.a", "zr"]


class Blocked(BaseException):
    pass


class LkCtx:
    def __init__(self):
        self.created = []   # weakrefs to every _ModuleLock made, in order
        self.held = []      # the test's references (None once dropped)
        self.keep = {}      # tid -> the _List the test made for it
        self.dummies = []
        self.blocked = None
        self.me = _thread.get_ident()

    def tid(self, k):
        return self.me if k == 0 else LK_BIG + k

    def enc_tid(self, t):
        if t is None:
            return None
        return 0 if t == self.me else t - LK_BIG

    def lidx(self, l):
        for i, r in enumerate(self.created):
            if r() is l:
                return i
        return -1

    def fix(self, msg):
        for i, r in enumerate(self.created):
            o = r()
            if o is not None:
                msg = msg.replace(str(id(o)), f"<id {i}>")
        for i, d in enumerate(self.dummies):
            msg = msg.replace(str(id(d)), f"<did {i}>")
        return msg

    def snapshot(self):
        held = []
        for l in self.held:
            held.append(None if l is None else
                        [self.lidx(l), l.name, self.enc_tid(l.owner), len(l.count),
                         len(l.waiters), l.wakeup.held])
        ml = [[k, None if r() is None else self.lidx(r())] for k, r in _bs._module_locks.items()]
        bo = _bs._blocking_on
        bl = [[self.enc_tid(k), None if r() is None else [self.lidx(x) for x in r()]]
              for k, r in bo.data.items()]
        return {"held": held, "ml": ml, "bo": bl,
                "pend": [self.enc_tid(k) for k in bo._pending_removals],
                "iter": bool(bo._iterating), "imp": _imp.lock_held(),
                "dummies": [d.count for d in self.dummies]}


_LK = [None]


class FakeWakeup:
    """A `_thread.allocate_lock()` that reports a blocking wait instead of hanging."""

    def __init__(self):
        self.held = False

    def acquire(self, blocking=True):
        if not self.held:
            self.held = True
            return True
        if not blocking:
            return False
        # Recorded here: an __exit__ on the way out may replace the Blocked exception.
        _LK[0].blocked = _LK[0].snapshot()
        raise Blocked()

    def release(self):
        if not self.held:
            raise RuntimeError("release unlocked lock")
        self.held = False


_REAL_MODULE_LOCK = _bs._ModuleLock


class _TLock(_REAL_MODULE_LOCK):
    def __init__(self, name):
        super().__init__(name)
        _LK[0].created.append(weakref.ref(self))


def lk_res(ctx, thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": ctx.fix(str(e))}


def lk_op(ctx, op):
    k = op[0]
    held = ctx.held
    # A slot whose `get` never ran (its `mgr` failed to enter) or that was dropped: skip.
    if k in ("acq", "rel", "locked", "repr", "hd", "own", "wake", "drop") and (
            op[1] >= len(held) or held[op[1]] is None):
        return {"ok": "skip"}
    if k in ("dacq", "drel", "drepr", "dset") and op[1] >= len(ctx.dummies):
        return {"ok": "skip"}
    if k == "blk":
        op = [k, op[1], [h for h in op[2] if h < len(held) and held[h] is not None]]
    if k == "new":
        held.append(_bs._ModuleLock(op[1]))
        return {"ok": None}
    if k == "get":
        def g():
            held.append(_bs._get_module_lock(op[1]))
            return ctx.lidx(held[-1])
        return lk_res(ctx, g)
    if k == "drop":
        held[op[1]] = None
        return {"ok": None}
    if k == "acq":
        return lk_res(ctx, lambda: held[op[1]].acquire())
    if k == "rel":
        return lk_res(ctx, lambda: held[op[1]].release())
    if k == "locked":
        return lk_res(ctx, lambda: held[op[1]].locked())
    if k == "repr":
        return lk_res(ctx, lambda: ctx.fix(repr(held[op[1]])))
    if k == "hd":
        return lk_res(ctx, lambda: held[op[1]].has_deadlock())
    if k == "own":
        l = held[op[1]]
        l.owner = ctx.tid(op[2])
        l.count = [True] * op[3]
        return {"ok": None}
    if k == "wake":
        l = held[op[1]]
        l.wakeup.held = op[2]
        l.waiters = [None] * op[3]
        return {"ok": None}
    if k == "blk":
        lst = _bs._List(held[h] for h in op[2])
        t = ctx.tid(op[1])
        _bs._blocking_on.data[t] = _bs._blocking_on._KeyedRef(lst, t)
        ctx.keep[op[1]] = lst
        lst = None
        return {"ok": None}
    if k == "dropl":
        del ctx.keep[op[1]]
        return {"ok": None}
    if k == "iter":
        _bs._blocking_on._iterating = {1} if op[1] else set()
        return {"ok": None}
    if k == "pend":
        _bs._blocking_on._pending_removals.append(ctx.tid(op[1]))
        return {"ok": None}
    if k == "llm":
        return lk_res(ctx, lambda: _bs._lock_unlock_module(op[1]))
    if k == "mgr":
        def m():
            with _bs._ModuleLockManager(op[1]):
                inner = [lk_op(ctx, o) for o in op[2]]
            return inner
        return lk_res(ctx, m)
    if k == "dnew":
        ctx.dummies.append(_bs._DummyModuleLock(op[1]))
        return {"ok": None}
    if k == "dacq":
        return lk_res(ctx, lambda: ctx.dummies[op[1]].acquire())
    if k == "drel":
        return lk_res(ctx, lambda: ctx.dummies[op[1]].release())
    if k == "drepr":
        return lk_res(ctx, lambda: ctx.fix(repr(ctx.dummies[op[1]])))
    if k == "dset":
        ctx.dummies[op[1]].count = op[2]
        return {"ok": None}
    if k == "ilce":
        return lk_res(ctx, lambda: _bs._ImportLockContext().__enter__())
    if k == "ilcx":
        return lk_res(ctx, lambda: _bs._ImportLockContext().__exit__(None, None, None))
    raise ValueError(op)


def run_locks(case):
    ctx = LkCtx()
    _LK[0] = ctx
    saved = (_bs._thread, _bs._ModuleLock, _bs._module_locks, _bs._blocking_on)
    _bs._thread = types.SimpleNamespace(RLock=_thread.RLock, allocate_lock=FakeWakeup,
                                        get_ident=_thread.get_ident)
    _bs._ModuleLock = _TLock
    _bs._module_locks = {}
    _bs._blocking_on = _bs._WeakValueDictionary()
    res = []
    try:
        try:
            for op in case["ops"]:
                r = lk_op(ctx, op)
                if ctx.blocked is not None:
                    break
                res.append(r)
        except Blocked:
            pass
        if ctx.blocked is not None:
            return {"ok": {"res": res, "blocked": ctx.blocked}}
        return {"ok": {"res": res, "end": ctx.snapshot()}}
    finally:
        while _imp.lock_held():
            _imp.release_lock()
        ctx.held.clear()
        ctx.keep.clear()
        (_bs._thread, _bs._ModuleLock, _bs._module_locks, _bs._blocking_on) = saved


class WObj:
    pass


_WDFLT = object()


def run_wvd(case):
    w = _bs._WeakValueDictionary()
    objs, made = [], []

    def idx(o):
        for i, r in enumerate(made):
            if r() is o:
                return i
        return -1
    res = []
    for op in case["ops"]:
        k = op[0]
        try:
            r = None
            if k == "mk":
                o = WObj()
                objs.append(o)
                made.append(weakref.ref(o))
                o = None
            elif k == "del":
                objs[op[1]] = None
            elif k == "sd":
                r = idx(w.setdefault(op[1], None if op[2] is None else objs[op[2]]))
            elif k == "get":
                o = w.get(op[1], _WDFLT)
                r = "dflt" if o is _WDFLT else idx(o)
                o = None
            elif k == "clear":
                w.clear()
            elif k == "commit":
                w._commit_removals()
            elif k == "iter":
                w._iterating = {1} if op[1] else set()
            elif k == "pend":
                w._pending_removals.append(op[1])
            res.append({"ok": r})
        except Exception as e:  # noqa: BLE001
            res.append({"exc": type(e).__name__, "msg": str(e)})
    data = [[k, None if r() is None else idx(r())] for k, r in w.data.items()]
    return {"ok": {"res": res, "data": data, "pend": list(w._pending_removals),
                   "iter": bool(w._iterating)}}


def gen_wvd(rng):
    # Scope (Locks.lean): a live object is the value of at most one key, as in _blocking_on.
    ops, live, val = [], [], {}
    for _ in range(rng.randint(1, 14)):
        alive = [i for i, a in enumerate(live) if a]
        r = rng.random()
        if 0.35 <= r < 0.6:
            k = rng.randrange(4)
            cur = val.get(k)
            if cur is not None and live[cur]:
                ops.append(["sd", k, rng.choice(alive + [None])])
                continue
            used = {v for kk, v in val.items() if kk != k and v is not None and live[v]}
            cands = [i for i in alive if i not in used]
            v = None if (rng.random() < 0.1 or not cands) else rng.choice(cands)
            ops.append(["sd", k, v])
            if v is not None:
                val[k] = v
            continue
        if 0.8 <= r < 0.84:
            val = {}
        if r < 0.2 or not live:
            ops.append(["mk"])
            live.append(True)
        elif r < 0.35:
            if alive:
                i = rng.choice(alive)
                ops.append(["del", i])
                live[i] = False
        elif r < 0.8:
            ops.append(["get", rng.randrange(4)])
        elif r < 0.84:
            ops.append(["clear"])
        elif r < 0.88:
            ops.append(["commit"])
        elif r < 0.94:
            ops.append(["iter", rng.random() < 0.5])
        else:
            ops.append(["pend", rng.randrange(4)])
    return {"mod": "importsys", "fn": "wvd", "ops": ops}


def gen_lk_ops(rng, st, depth):
    ops = []
    for _ in range(rng.randint(1, 7 if depth == 0 else 3)):
        live = [i for i, a in enumerate(st["held"]) if a]
        r = rng.random()
        if r < 0.12 or not live:
            ops.append(["get" if rng.random() < 0.8 else "new", rng.choice(LK_NAMES)])
            st["held"].append(True)
        elif r < 0.3:
            ops.append(["acq", rng.choice(live)])
        elif r < 0.42:
            ops.append(["rel", rng.choice(live)])
        elif r < 0.48:
            h = rng.choice(live)
            ops.append(["drop", h])
            st["held"][h] = False
        elif r < 0.57:
            ops.append(["own", rng.choice(live), rng.choice([0, 1, 1, 2, 3]),
                        rng.choice([0, 1, 1, 2])])
        elif r < 0.6:
            ops.append(["wake", rng.choice(live), rng.random() < 0.5, rng.choice([0, 0, 1, 2])])
        elif r < 0.67:
            free = [t for t in range(4) if t not in st["blk"]]
            if free:
                t = rng.choice(free)
                ops.append(["blk", t, [rng.choice(live) for _ in range(rng.choice([0, 1, 1, 2]))]])
                st["blk"].add(t)
        elif r < 0.69:
            if st["blk"]:
                t = rng.choice(sorted(st["blk"]))
                ops.append(["dropl", t])
                st["blk"].discard(t)
        elif r < 0.75:
            ops.append(["llm", rng.choice(LK_NAMES)])
        elif r < 0.8 and depth < 2:
            ops.append(["mgr", rng.choice(LK_NAMES), gen_lk_ops(rng, st, depth + 1)])
        elif r < 0.83:
            ops.append([rng.choice(["hd", "locked", "repr"]), rng.choice(live)])
        elif r < 0.85:
            ops.append(["iter", rng.random() < 0.5])
        elif r < 0.87:
            ops.append(["pend", rng.randrange(4)])
        elif r < 0.94:
            if st["dum"] == 0 or rng.random() < 0.3:
                ops.append(["dnew", rng.choice(LK_NAMES + ["it's"])])
                st["dum"] += 1
            else:
                d = rng.randrange(st["dum"])
                c = rng.random()
                if c < 0.35:
                    ops.append(["dacq", d])
                elif c < 0.75:
                    ops.append(["drel", d])
                elif c < 0.85:
                    ops.append(["drepr", d])
                else:
                    ops.append(["dset", d, rng.choice([-2, -1, 0, 1, 3])])
        else:
            ops.append([rng.choice(["ilce", "ilcx"])])
    return ops


def gen_locks(rng):
    st = {"held": [], "blk": set(), "dum": 0}
    pre = []
    if rng.random() < 0.35:
        # A wait chain: this thread owns lock 0; thread t_k owns lock k and waits for lock k-1
        # (or for nothing at the end), then this thread asks for the last lock.
        names = rng.sample(LK_NAMES, 3)
        n = rng.choice([1, 1, 2])
        pre += [["get", names[0]], ["acq", 0]]
        st["held"].append(True)
        for k in range(1, n + 1):
            pre += [["get", names[k]], ["own", k, k, rng.choice([1, 2])]]
            st["held"].append(True)
            if rng.random() < 0.85:
                pre.append(["blk", k, [k - 1] if rng.random() < 0.8 else [k - 1, 0]])
                st["blk"].add(k)
        last = rng.choice([["acq", n], ["llm", names[n]], ["hd", n],
                           ["mgr", names[n], [["acq", 0]]]])
        if rng.random() < 0.2:
            pre.append(["iter", True])
        if rng.random() < 0.2:
            pre.append(["pend", rng.randrange(4)])
        pre.append(last)
    return {"mod": "importsys", "fn": "locks", "ops": pre + gen_lk_ops(rng, st, 0)}


def gen_case(rng):
    r = rng.random()
    if r < 0.1:
        return gen_deadlock(rng)
    if r < 0.2:
        return gen_locks(rng) if rng.random() < 0.7 else gen_wvd(rng)
    if r < 0.3:
        return gen_spec(rng)
    if r < 0.45:
        return gen_pyc(rng)
    if r < 0.6:
        return gen_cache(rng)
    init = []
    for k in POOL:
        if rng.random() < 0.25:
            init.append([k, g_init_mod(rng, k)])
    rng.shuffle(init)
    if rng.random() < 0.03:
        meta = None
    else:
        meta = []
        for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):
            rules = [g_rule(rng, n) for n in POOL + ["zq.x", ""] if rng.random() < 0.6]
            meta.append({"fs": rng.random() < 0.9, "rules": rules})
    lazy = [n for n in POOL + ["zq.x"] if rng.random() < 0.15]
    fn = rng.choice(["c", "c", "py", "py", "getmodule", "lazysub", "fromlist", "findspec"])
    if fn in ("getmodule", "lazysub", "findspec"):
        return {"mod": "importsys", "fn": fn, "init": init, "meta": meta, "lazy": lazy,
                "name": rng.choice(POOL + ["zq.x"] + ([""] if fn == "getmodule" else []))}
    if fn == "fromlist":
        keys = [k for k, d in init if d is not None]
        if not keys:
            key = rng.choice(POOL)
            init = [[k, d] for k, d in init if k != key] + [[key, g_init_mod(rng, key) or
                                                             {"name": key, "path": True}]]
        else:
            key = rng.choice(keys)
        fromlist = [rng.choice(ATTRS + ["*", 3, None, "zz"]) for _ in range(rng.randint(0, 3))]
        return {"mod": "importsys", "fn": fn, "init": init, "meta": meta, "lazy": lazy,
                "name": key, "key": key, "fromlist": fromlist, "recursive": rng.random() < 0.3}
    r = rng.random()
    if r < 0.5:
        level = 0
    elif r < 0.85:
        level = rng.choice([1, 1, 2, 3])
    else:
        level = rng.choice([-1, 4, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**63, 2**64, -2**63])
    name = g_name(rng) if rng.random() < 0.93 else rng.choice([5, None])
    r = rng.random()
    if r < 0.45:
        fromlist = rng.choice([None, []])
    else:
        fromlist = [rng.choice(ATTRS + ["*", 3, "zz"]) for _ in range(rng.randint(1, 3))]
    return {"mod": "importsys", "fn": fn, "init": init, "meta": meta, "name": name, "lazy": lazy,
            "globals": g_globals(rng), "fromlist": fromlist, "level": level}


if __name__ == "__main__":
    main(gen_case, run_python)
