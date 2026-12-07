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


SPEC_FNS = {"msinit", "mrfs", "modrepr", "builtin", "frozen"}


def run_python(case):
    if case["fn"] == "deadlock":
        return run_deadlock(case)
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
    raise ValueError(j)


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
    if fn == "mrfs":
        return py_res(lambda: _bs._module_repr_from_spec(mk_t(case["spec"])))
    if fn == "modrepr":
        return py_res(lambda: repr(mk_t(case["m"])))
    if fn == "builtin":
        x = mk_t(case["x"])
        bi = _bs.BuiltinImporter
        op = case["op"]
        if op == "find_spec":
            return py_res(lambda: enc_spec_b(bi.find_spec(x)))
        if op == "create_module":
            return py_res(lambda: enc_t(bi.create_module(x)))
        return py_res(lambda: enc_t(getattr(bi, op)(x)))
    if fn == "frozen":
        return py_res(lambda: enc_t(_bs.FrozenImporter.get_source(mk_t(case["x"]))))
    raise ValueError(fn)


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


def gen_spec(rng):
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
            x = g_t(rng) if rng.random() < 0.6 else rng.choice(names)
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
        c["origin"] = (g_path(rng) if r < 0.7 else None if r < 0.85 else {"tp": "int"})
        c["cached"] = None if rng.random() < 0.7 else g_path(rng)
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
        o = case["origin"]

        def run():
            sp = _bs.ModuleSpec("m", None, origin=o if not isinstance(o, dict) else 5)
            sp._set_fileattr = case["fa"]
            sp.cached = case["cached"]
            v = sp.cached
            return [v, sp._cached]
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


def gen_case(rng):
    r = rng.random()
    if r < 0.1:
        return gen_deadlock(rng)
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
