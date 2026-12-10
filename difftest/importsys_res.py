"""Difftest cases for zipimporter.__repr__ over arbitrary attribute values
(lean/PyLean/ImportSys/ZipReprObj.lean) and for the importlib.resources models
(lean/PyLean/ImportSys/Resources*.lean). Imported by importsys_diff.py.

Every case logs the Python-level callbacks it runs, in order; the outcome is
{"ok": {"log": [...], "val": v}} or {"ok": {"log": [...], "exc": cls, "msg": m}}.
"""
import pathlib
import zipimport

RES_FNS = {"zrepr", "rf"}

LOG = []


def out(thunk):
    LOG.clear()
    try:
        v = thunk()
        return {"ok": {"log": list(LOG), "val": v}}
    except Exception as e:
        return {"ok": {"log": list(LOG), "exc": type(e).__name__, "msg": str(e)}}


# --- zipimporter.__repr__ ------------------------------------------------------------------

def _fmt_res(tag, res, spec):
    LOG.append(f"fmt:{tag}:{spec}")
    if "str" in res:
        return res["str"]
    if "raise" in res:
        raise ValueError(res["raise"])
    return 5


class F:
    def __init__(self, tag, res):
        self.tag, self.res = tag, res

    def __format__(self, spec):
        return _fmt_res(self.tag, self.res, spec)


class SS(str):
    def __format__(self, spec):
        return _fmt_res(self.tag, self.res, spec)


def mk_fval(j):
    if "s" in j:
        return j["s"]
    if "int" in j:
        return j["int"]
    if "path" in j:
        return pathlib.PurePosixPath(j["path"])
    if "obj" in j:
        return F(j["obj"], j["res"])
    s = SS(j["sub"])
    s.tag, s.res = j["tag"], j["res"]
    return s


def run_zrepr(case):
    z = zipimport.zipimporter.__new__(zipimport.zipimporter)
    a, sep, p = case["vals"]
    if "absent" not in a:
        z.archive = mk_fval(a)
    if "absent" not in p:
        z.prefix = mk_fval(p)
    saved = zipimport.path_sep
    if "absent" in sep:
        del zipimport.path_sep
    else:
        zipimport.path_sep = mk_fval(sep)
    try:
        return out(lambda: repr(z))
    finally:
        zipimport.path_sep = saved


TEXTS = ["", "a.zip", "/t/a.zip", "pkg/", "é", "x\"y", "/", "\\", "sub/p/"]


def g_res(rng):
    r = rng.random()
    if r < 0.6:
        return {"str": rng.choice(TEXTS)}
    if r < 0.8:
        return {"raise": rng.choice(["boom", "bad fmt"])}
    return {"bad": True}


def g_fval(rng, tag, sep=False):
    r = rng.random()
    if r < 0.08:
        return {"absent": True}
    if r < 0.45:
        return {"s": "/" if sep and rng.random() < 0.5 else rng.choice(TEXTS)}
    if r < 0.55:
        return {"int": rng.choice([0, -1, 7, 2**64])}
    if r < 0.65:
        return {"path": rng.choice(["a.zip", "/t/a.zip", "x/y"])}
    if r < 0.85:
        return {"obj": tag, "res": g_res(rng)}
    return {"sub": rng.choice(TEXTS), "tag": tag, "res": g_res(rng)}


def gen_zrepr(rng):
    return {"mod": "importsys", "fn": "zrepr",
            "vals": [g_fval(rng, "a"), g_fval(rng, "sep", True), g_fval(rng, "p")]}


# --- importlib.resources over scripted objects (fn "rf") ----------------------------------

import types
import importlib.resources._functional as _rfun
import importlib.resources._adapters as _rad
import importlib.resources._common as _rcom
from importlib.resources.abc import TraversalError

EXC = {"ValueError": ValueError, "AttributeError": AttributeError, "KeyError": KeyError,
       "TraversalError": TraversalError, "StopIteration": StopIteration,
       "FileNotFoundError": FileNotFoundError, "RuntimeError": RuntimeError}

OBJS = []


def enc(v):
    if v is None:
        return "N"
    if v is True:
        return "T"
    if v is False:
        return "F"
    if type(v) is str:
        return "s:" + v
    if isinstance(v, Obj):
        return f"o{object.__getattribute__(v, 'i')}"
    if isinstance(v, (tuple, list)):
        return "[" + ",".join(enc(x) for x in v) + "]"
    CF = _rad.CompatibilityFiles
    if type(v) is CF.OrphanPath:
        return "orphan(" + ",".join(enc(x) for x in v._path) + ")"
    if type(v) is CF.ChildPath:
        return f"child({enc(v._reader)},{enc(v._name)})"
    if type(v) is CF.SpecPath:
        return f"specpath({enc(v._spec)},{enc(v._reader)})"
    if type(v) is CF:
        return f"compat({enc(v.spec)})"
    if type(v) is _rad.TraversableResourcesLoader:
        return f"trl({enc(v.spec)})"
    if type(v) is _rad.SpecLoaderAdapter:
        return f"sla({enc(v.spec)},{enc(v.loader)})"
    return type(v).__name__


def val(j):
    if j is None or isinstance(j, bool):
        return j
    if "s" in j:
        return j["s"]
    return OBJS[j["o"]]


def run_out(out, dflt):
    if out is None:
        return dflt()
    if "r" in out:
        cls, msg = out["r"]
        if cls == "EG":
            leaves = [AttributeError("a")] + ([ValueError("v")] if msg == "mixed" else [])
            raise ExceptionGroup("g", leaves)
        raise EXC[cls](msg)
    return val(out["v"])


class Obj:
    def __init__(self, i, script):
        object.__setattr__(self, "i", i)
        object.__setattr__(self, "s", script)
        object.__setattr__(self, "p", 0)

    def __getattribute__(self, a):
        s = object.__getattribute__(self, "s")
        i = object.__getattribute__(self, "i")
        if a == "__class__" and "cls" in s:
            LOG.append(f"get:o{i}:{a}")
            return run_out(s["cls"], lambda: None)
        if a.startswith("__") and a.endswith("__") and a not in ("__spec__", "__name__", "__truediv__"):
            return object.__getattribute__(self, a)
        LOG.append(f"get:o{i}:{a}")

        def missing():
            raise AttributeError(f"'Obj' object has no attribute '{a}'")
        return run_out(s.get("a", {}).get(a), missing)

    def __call__(self, *args, **kw):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"call:o{i}:{','.join(enc(x) for x in args)}:"
                   f"{','.join(k + '=' + enc(v) for k, v in kw.items())}")
        return run_out(s.get("call"), lambda: None)

    def __bool__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"bool:o{i}")
        v = run_out(s.get("bool"), lambda: True)
        return v if type(v) is bool else True

    def __iter__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"iter:o{i}")
        if "items" not in s:
            raise TypeError("'Obj' object is not iterable")
        return self

    def __next__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"next:o{i}")
        p = object.__getattribute__(self, "p")
        items = s.get("items", [])
        if p >= len(items):
            raise StopIteration
        object.__setattr__(self, "p", p + 1)
        return run_out(items[p], lambda: None)

    def __format__(self, spec):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"fmt:o{i}")
        return s.get("fmt", f"obj{i}")

    def __eq__(self, other):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"eq:o{i}:{enc(other)}")
        return run_out(s.get("eq"), lambda: False)

    __hash__ = object.__hash__

    def __enter__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"enter:o{i}")
        return run_out(s.get("enter"), lambda: self)

    def __exit__(self, t, e, tb):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"exit:o{i}:{'N' if t is None else t.__name__}")
        return run_out(s.get("exit"), lambda: None)


def fake_textio(f, *args, **kw):
    LOG.append(f"textio:{enc(f)}:{','.join(enc(x) for x in args)}:"
               f"{','.join(k + '=' + enc(v) for k, v in kw.items())}")
    return "TEXT"


def fake_warn(msg, cat, stacklevel=1):
    LOG.append(f"warn:{cat.__name__}:{msg}:{stacklevel}")


_rad.TextIOWrapper = fake_textio
_rfun.warnings = types.SimpleNamespace(warn=fake_warn)

_MISSING = _rfun._MISSING
OPS = {"open_binary", "open_text", "read_binary", "read_text", "is_resource", "contents",
       "files", "get_resource_reader"}


def run_rf(case):
    OBJS.clear()
    for i, s in enumerate(case["objs"]):
        OBJS.append(Obj(i, s))
    anchor = val(case.get("anchor"))
    names = [val(x) for x in case["names"]]
    kw = {}
    if "encoding" in case:
        kw["encoding"] = val(case["encoding"])
    if "errors" in case:
        kw["errors"] = val(case["errors"])
    op = case["op"]
    LOG.clear()

    def thunk():
        if op in ("open_text", "read_text"):
            v = getattr(_rfun, op)(anchor, *names, **kw)
        elif op == "files":
            v = _rcom.files(anchor)
        elif op == "get_resource_reader":
            v = _rcom.get_resource_reader(anchor)
        else:
            v = getattr(_rfun, op)(anchor, *names)
        t = case.get("then")
        if t is not None and not (v is None or type(v) in (bool, str)):
            m, args = t
            v = v.name if m == "name" else getattr(v, m)(*[val(x) for x in args])
        if type(v) is types.GeneratorType or type(v).__name__ == "tuple_iterator":
            xs = []
            for x in v:
                xs.append(enc(x))
            return ["gen", xs]
        return enc(v)
    try:
        res = {"val": thunk()}
    except Exception as e:
        res = {"exc": type(e).__name__, "args": [enc(a) for a in e.args]}
    return {"ok": {"log": list(LOG), "res": res}}


RF_EXC = [["ValueError", "boom"], ["AttributeError", "nope"], ["KeyError", "k"],
          ["TraversalError", "tr"], ["StopIteration", "st"], ["FileNotFoundError", "fnf"],
          ["EG", "attr"], ["EG", "mixed"]]
RF_STRS = ["", "a", "r", "rb", "x.txt", "sub", "utf-8", "w"]


def g_out(rng, n, p_raise=0.12):
    if rng.random() < p_raise:
        return {"r": rng.choice(RF_EXC)}
    r = rng.random()
    if r < 0.45:
        return {"v": {"o": rng.randrange(n)}}
    if r < 0.75:
        return {"v": {"s": rng.choice(RF_STRS)}}
    if r < 0.88:
        return {"v": None}
    return {"v": rng.random() < 0.5}


ATTRS = ["__spec__", "__name__", "loader", "name", "get_resource_reader", "files", "contents",
         "is_resource", "open_resource", "joinpath", "open", "read_bytes", "read_text",
         "iterdir", "is_file", "read", "f_globals"]


def g_obj(rng, n):
    s = {"a": {a: g_out(rng, n) for a in ATTRS if rng.random() < 0.45}}
    if rng.random() < 0.7:
        s["call"] = g_out(rng, n)
        if s["call"].get("v") and isinstance(s["call"]["v"], dict) and s["call"]["v"].get("s"):
            s["call"] = {"v": {"o": rng.randrange(n)}}  # iterating a non-empty str is not in the knot
    if rng.random() < 0.3:
        s["bool"] = g_out(rng, n, 0.1) if rng.random() < 0.3 else {"v": rng.random() < 0.6}
    if rng.random() < 0.35:
        s["items"] = [g_out(rng, n, 0.08) for _ in range(rng.randint(0, 3))]
    if rng.random() < 0.2:
        s["eq"] = {"v": rng.random() < 0.5} if rng.random() < 0.8 else g_out(rng, n)
    if rng.random() < 0.2:
        s["enter"] = g_out(rng, n)
    if rng.random() < 0.2:
        s["exit"] = g_out(rng, n)
    if rng.random() < 0.3:
        s["fmt"] = rng.choice(RF_STRS)
    if rng.random() < 0.06:
        s["cls"] = {"r": rng.choice(RF_EXC)}
    return s


def wire(rng, objs):
    """Bias object 0 towards a module whose spec/loader/reader chain resolves."""
    n = len(objs)
    if rng.random() < 0.8:
        objs[0]["a"]["__spec__"] = {"v": None} if rng.random() < 0.1 else {"v": {"o": 1}}
        objs[0]["a"].setdefault("__name__", {"v": {"s": "pkg"}})
        objs[1]["a"]["loader"] = {"v": {"o": 2}}
        objs[1]["a"]["name"] = {"v": {"s": "pkg"}}
        if rng.random() < 0.85:
            objs[2]["a"]["get_resource_reader"] = {"v": {"o": 3}}
        objs[3]["call"] = {"v": {"o": 4}} if rng.random() < 0.85 else g_out(rng, n)
        if rng.random() < 0.5:
            objs[4]["a"]["files"] = {"v": {"o": 5}}
            objs[5]["call"] = {"v": {"o": 6}}
        else:
            objs[4]["a"].pop("files", None)
            objs[4]["a"]["contents"] = {"v": {"o": 7}}
            objs[7]["call"] = {"v": {"o": 8}}
            objs[8]["items"] = [{"v": {"s": rng.choice(RF_STRS)}} for _ in range(rng.randint(0, 3))]
            objs[4]["a"]["is_resource"] = {"v": {"o": 9}}
            objs[4]["a"]["open_resource"] = {"v": {"o": 9}}
            objs[9]["call"] = g_out(rng, n)


THENS = [["iterdir", []], ["joinpath", [{"s": "x.txt"}]], ["open", []], ["open", [{"s": "rb"}]],
         ["open", [{"s": "w"}]], ["read_bytes", []], ["read_text", []], ["name", []],
         ["is_file", []], ["is_dir", []], ["__truediv__", [{"s": "a"}]]]


def gen_rf(rng):
    n = 10
    objs = [g_obj(rng, n) for _ in range(n)]
    wire(rng, objs)
    op = rng.choice(sorted(OPS))
    case = {"mod": "importsys", "fn": "rf", "objs": objs, "op": op,
            "anchor": {"o": 0} if rng.random() < 0.9 else rng.choice([None, {"s": "zz_nores"}]),
            "names": [rng.choice([{"s": t} for t in RF_STRS] + [{"o": 6}])
                      for _ in range(rng.choice([0, 1, 1, 2, 3]))]}
    if op in ("open_text", "read_text"):
        if rng.random() < 0.5:
            case["encoding"] = rng.choice([{"s": "utf-8"}, {"s": "latin-1"}, None, {"o": 3}])
        if rng.random() < 0.5:
            case["errors"] = rng.choice([{"s": "strict"}, {"s": "ignore"}, None])
    if op == "files" and case["anchor"] is None:
        case["anchor"] = {"o": 0}
    if op in ("files", "get_resource_reader") and rng.random() < 0.7:
        case["then"] = rng.choice(THENS)
    if op == "files" and rng.random() < 0.3:
        case["then"] = None
    return case


def gen_res(rng):
    if rng.random() < 0.25:
        return gen_zrepr(rng)
    return gen_rf(rng)


def run_res(case):
    if case["fn"] == "zrepr":
        return run_zrepr(case)
    if case["fn"] == "rf":
        return run_rf(case)
    raise ValueError(case["fn"])

