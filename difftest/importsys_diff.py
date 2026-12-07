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


def run_python(case):
    if case["fn"] == "deadlock":
        return run_deadlock(case)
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


def gen_case(rng):
    if rng.random() < 0.1:
        return gen_deadlock(rng)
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
