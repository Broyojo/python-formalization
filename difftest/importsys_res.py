"""Difftest cases for zipimporter.__repr__ over arbitrary attribute values
(lean/PyLean/ImportSys/ZipReprObj.lean) and for the importlib.resources models
(lean/PyLean/ImportSys/Resources*.lean). Imported by importsys_diff.py.

Every case logs the Python-level callbacks it runs, in order; the outcome is
{"ok": {"log": [...], "val": v}} or {"ok": {"log": [...], "exc": cls, "msg": m}}.
"""
import os
import pathlib
import zipimport

RES_FNS = {"zrepr", "rf", "rd"}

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
import importlib.resources.readers as _rrd
import importlib.resources.simple as _rsim
import importlib.resources._itertools as _rit
from importlib.resources.abc import TraversalError

EXC = {"TypeError": TypeError, "ValueError": ValueError, "AttributeError": AttributeError, "KeyError": KeyError,
       "TraversalError": TraversalError, "StopIteration": StopIteration,
       "FileNotFoundError": FileNotFoundError, "RuntimeError": RuntimeError,
       "IsADirectoryError": IsADirectoryError, "NotADirectoryError": NotADirectoryError,
       "PermissionError": PermissionError}


class SSub(str):
    pass

OBJS = []


def enc(v):
    for i, o in enumerate(OBJS):
        if v is o and not isinstance(v, Obj):
            return f"o{i}"
    if v is None:
        return "N"
    if v is True:
        return "T"
    if v is False:
        return "F"
    if type(v) is str:
        return "s:" + v
    if type(v) is int:
        return f"i:{v}"
    if type(v) is _rrd.FileReader:
        return f"filereader({enc(v.path)})"
    if type(v) is _rrd.ZipReader:
        return f"zipreader({enc(v.prefix)},{enc(v.archive)})"
    if issubclass(type(v), _rsim.ResourceHandle):
        return f"rh({enc(v.parent)},{enc(v.name)})"
    if issubclass(type(v), _rrd.MultiplexedPath):
        return "mplex(" + ",".join(enc(x) for x in v._paths) + ")"
    if type(v) is _rrd.NamespaceReader:
        return f"nsreader({enc(v.path)})"
    if type(v) is _rsim.ResourceContainer:
        return f"rc({enc(v.reader)})"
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
    if "t" in j:
        return tuple(val(x) for x in j["t"])
    if "c" in j:
        return SSub if j["c"] == "strsub" else EXC[j["c"]]
    if "i" in j:
        return j["i"]
    return OBJS[j["o"]]


def run_out(out, dflt):
    if out is None:
        return dflt()
    if "r" in out:
        cls, msg = out["r"]
        if cls == "EG":
            leaves = [FileNotFoundError("f")] if msg == "fnf" else \
                [AttributeError("a")] + ([ValueError("v")] if msg == "mixed" else [])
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

    def __call__(*args, **kw):
        self, args = args[0], args[1:]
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
        f = s.get("fmt", f"obj{i}")
        return run_out(f, None) if isinstance(f, dict) else f

    def __str__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"str:o{i}")
        return run_out(s.get("str"), lambda: f"obj{i}")

    def __add__(self, b):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"binop:+:o{i}:{enc(b)}")
        return run_out(s.get("add"), lambda: None)

    def __iadd__(self, b):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"binop:+=:o{i}:{enc(b)}")
        return run_out(s.get("add"), lambda: None)

    def __eq__(self, other):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        LOG.append(f"eq:o{i}:{enc(other)}")
        return run_out(s.get("eq"), lambda: False)

    def __hash__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        if "hash" not in s:
            return 1000000 + i
        LOG.append(f"hash:o{i}")
        return run_out(s["hash"], None)

    def __repr__(self):
        s, i = object.__getattribute__(self, "s"), object.__getattribute__(self, "i")
        if "repr" not in s:
            return object.__repr__(self)
        LOG.append(f"repr:o{i}")
        return run_out(s["repr"], None)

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


def enc_attr(x, a, v):
    """`getattr(x, a)` encoded: the class for `__class__`, `clsattr:a` when normal lookup
    (`object.__getattribute__`) finds the same object (the class attribute), else the value."""
    if a == "__class__":
        return v.__name__
    if a in ("spec", "loader", "_reader", "files", "_native"):
        return enc(v)
    saved = list(LOG)
    try:
        w = object.__getattribute__(x, a)
        same = w is v or (type(w) is type(v) and w == v)
    except Exception:
        same = False
    LOG[:] = saved
    return "clsattr:" + a if same else enc(v)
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
    ckw = {k: val(v) for k, v in case.get("kw", [])}
    LOG.clear()

    def thunk():
        if op == "adapter_get":
            x = _rad.wrap_spec(OBJS[0]) if case["which"] == "sla" else _rad.CompatibilityFiles(OBJS[1])
            a = case["attr"]
            return enc_attr(x, a, getattr(x, a))
        if op == "trl_grr":
            return enc(_rad.TraversableResourcesLoader(OBJS[1]).get_resource_reader(*names, **ckw))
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
            m, args = t[0], t[1]
            tkw = {k: val(x) for k, x in (t[2] if len(t) > 2 else [])}
            v = v.name if m == "name" else getattr(v, m)(*[val(x) for x in args], **tkw)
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
         ["is_file", []], ["is_dir", []], ["__truediv__", [{"s": "a"}]],
         ["open", [], [["mode", {"s": "rb"}]]], ["open", [{"s": "r"}], [["mode", {"s": "rb"}]]],
         ["open", [], [["self", None]]], ["open", [{"s": "r"}], [["file", None]]],
         ["open", [{"s": "rb"}, {"s": "x"}], [["encoding", {"s": "utf-8"}]]],
         ["open", [], [["mode", {"s": "r"}], ["errors", None]]]]

ADAPTER_ATTRS = ["spec", "loader", "__class__", "__dict__", "__doc__", "__module__", "__init__",
                 "__getattr__", "__weakref__", "__repr__", "__eq__", "__hash__", "__reduce__",
                 "__static_attributes__", "__firstlineno__", "__name__", "name", "zz", "files",
                 "_native", "_reader", "SpecPath", "OrphanPath", "open_resource",
                 "get_resource_reader", "__spec__"]
GRR_KW = [[], [], [["name", {"s": "a"}]], [["x", None]], [["nme", None]], [["self", None]],
          [["nam", {"s": "b"}]]]


def gen_rf(rng):
    n = 10
    objs = [g_obj(rng, n) for _ in range(n)]
    wire(rng, objs)
    op = rng.choice(sorted(OPS) + ["adapter_get", "adapter_get", "trl_grr"])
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
    if op == "adapter_get":
        case["which"] = rng.choice(["sla", "compat"])
        case["attr"] = rng.choice(ADAPTER_ATTRS)
    if op == "trl_grr":
        case["names"] = case["names"][:rng.choice([0, 1, 1, 1, 2])]
        case["kw"] = rng.choice(GRR_KW)
    return case


# --- rd: readers.py, simple.py and the _common.py context managers, called directly ---------

ENV = {}


def env_out(k, dflt):
    return run_out(ENV.get(k), dflt)


def fake_path(x):
    LOG.append(f"pathof:{enc(x)}")
    return env_out("P", lambda: x)


def fake_zip(root, at):
    LOG.append(f"zippath:{enc(root)}:{enc(at)}")
    return env_out("Z", lambda: None)


def fake_mkstemp(suffix=None):
    LOG.append(f"mkstemp:{enc(suffix)}")
    return env_out("MK", lambda: ("fd", "raw"))


def fake_write(fd, data):
    LOG.append(f"write:{enc(fd)}:{enc(data)}")
    env_out("W", lambda: None)


def fake_close(fd):
    LOG.append(f"close:{enc(fd)}")
    env_out("CL", lambda: None)


def fake_tmpdir():
    LOG.append("tempdir")
    return env_out("TD", lambda: None)


_rrd.pathlib = types.SimpleNamespace(Path=fake_path)
_rrd.zipfile = types.SimpleNamespace(Path=fake_zip)
_rrd.warnings = types.SimpleNamespace(warn=fake_warn)
_rsim.io = types.SimpleNamespace(TextIOWrapper=fake_textio)
_rcom.pathlib = types.SimpleNamespace(Path=fake_path)
_rcom.tempfile = types.SimpleNamespace(mkstemp=fake_mkstemp, TemporaryDirectory=fake_tmpdir)
_rcom.os = types.SimpleNamespace(write=fake_write, close=fake_close)


class FZ(_rrd.ZipReader):
    """A ZipReader whose files() is OBJS[k].files() (the model's `callm self "files"`)."""

    def __init__(self, k):
        self.k = k

    def files(self):
        return OBJS[self.k].files()


class RH(_rsim.ResourceHandle):
    """The concrete subclass `ResourceHandle.open` needs (the class itself is abstract)."""
    name = None

    def iterdir(self):
        return iter(())


class RHd(_rsim.ResourceHandle):
    """`name` a plain class attribute: `self.name = name` stores in the instance dict."""
    name = None

    def iterdir(self):
        return iter(())


class RHp(_rsim.ResourceHandle):
    """`name` a property without a setter."""
    @property
    def name(self):
        return "p"

    def iterdir(self):
        return iter(())


class RHs(_rsim.ResourceHandle):
    """`name` a property with a setter (user code that may raise)."""
    @property
    def name(self):
        return self._n

    @name.setter
    def name(self, v):
        LOG.append(f"set:name:{enc(v)}")
        run_out(ENV.get("SET"), lambda: None)
        self._n = v

    def iterdir(self):
        return iter(())


class RHn(_rsim.ResourceHandle):
    """`name` a logging property (`open` reads it after looking up `open_binary`)."""
    @property
    def parent(self):
        return object.__getattribute__(self, "_p")

    @property
    def name(self):
        LOG.append("get:name")
        return run_out(ENV.get("NAME"), lambda: object.__getattribute__(self, "_n"))

    def iterdir(self):
        return iter(())


class RHnp(RHn):
    """`parent` and `name` both logging properties."""
    @property
    def parent(self):
        LOG.append("get:parent")
        return run_out(ENV.get("PAR"), lambda: object.__getattribute__(self, "_p"))


class MPx(_rrd.MultiplexedPath):
    """`iterdir()` is `OBJS[K].iterdir()` (the model's `mpxD`)."""
    K = 0

    def iterdir(self):
        return OBJS[MPx.K].iterdir()


class Plain:
    pass


RD_OPS = ["fr_init", "fr_rp", "ns_rp", "zr_init", "zr_files", "zr_open", "zr_isres", "mp_repr",
          "mp_nf", "mp_name", "ns_resolve", "ensure", "simple_name", "rc_list", "tr_files", "rh_open",
          "tempfile", "temp_file", "is_present_dir", "temp_path", "temp_dir", "as_file", "fpath",
          "rh_init", "io_wrapper", "sp_new", "cp_new", "zr_init", "tempfile", "ns_resolve",
          "temp_dir", "temp_path"]


def run_rd(case):
    OBJS.clear()
    for i, sc in enumerate(case["objs"]):
        kind = sc.get("kind")
        if kind == "plain":
            OBJS.append(Plain())
        elif kind == "list":
            OBJS.append([val(x["v"]) for x in sc["items"]])
        elif kind == "dict":
            OBJS.append({val(x["v"]): None for x in sc["items"]})
        else:
            OBJS.append(pathlib.Path("/nonexistent/p") if sc.get("ispath") else Obj(i, sc))
    ENV.clear()
    ENV.update(case.get("env", {}))
    _rcom._tempfile.__wrapped__.__kwdefaults__["_os_remove"] = OBJS[case.get("rm", 0)]
    op = case["op"]
    a = [val(x) for x in case.get("args", [])]
    ckw = {k: val(v) for k, v in case.get("kw", [])}
    body = case.get("body")
    LOG.clear()

    def run_with(cm):
        with cm as p:
            LOG.append(f"body:{enc(p)}")
            return run_out(body, lambda: None)

    def thunk():
        if op == "fr_init":
            return _rrd.FileReader(a[0])
        if op in ("fr_rp", "ns_rp"):
            r = object.__new__(_rrd.FileReader if op == "fr_rp" else _rrd.NamespaceReader)
            r.path = a[0]
            return r.resource_path(a[1])
        if op == "zr_init":
            return _rrd.ZipReader(a[0], a[1])
        if op == "zr_files":
            r = object.__new__(_rrd.ZipReader)
            r.prefix, r.archive = a[0], a[1]
            return r.files()
        if op == "zr_open":
            return _rrd.ZipReader.open_resource(FZ(case["k"]), a[0])
        if op == "zr_isres":
            return _rrd.ZipReader.is_resource(FZ(case["k"]), a[0])
        if op in ("mp_repr", "mp_nf", "mp_name"):
            m = object.__new__(_rrd.MultiplexedPath)
            m._paths = list(a)
            if op == "mp_repr":
                return repr(m)
            if op == "mp_name":
                return m.name
            k = case["k"] % 3
            return m.read_bytes() if k == 0 else m.read_text() if k == 1 else m.open()
        if op == "ns_resolve":
            return _rrd.NamespaceReader._resolve(a[0])
        if op == "ensure":
            return _rrd._ensure_traversable(a[0])
        if op == "simple_name":
            return _rsim.SimpleReader.name.fget(a[0])
        if op == "rc_list":
            # ResourceContainer cannot be instantiated (abstract `name`); run its iterdir body
            return list(_rsim.ResourceContainer.iterdir(types.SimpleNamespace(reader=a[0])))
        if op == "tr_files":
            return _rsim.TraversableReader.files(a[0])
        if op == "rh_open":
            k = case.get("k", 0) % 3
            if k == 0:
                h = RH(a[0], a[1])
            else:
                h = object.__new__(RHn if k == 1 else RHnp)
                object.__setattr__(h, "_p", a[0])
                object.__setattr__(h, "_n", a[1])
            return h.open(*a[2:], **ckw)
        if op == "rm_dups":
            return list(_rrd.remove_duplicates(a[0]))
        if op == "mp_init":
            return _rrd.MultiplexedPath(*a)
        if op == "mp_iterdir":
            m = object.__new__(_rrd.MultiplexedPath)
            m._paths = list(a)
            return list(m.iterdir())
        if op == "mp_join":
            MPx.K = case["k"]
            m = object.__new__(MPx)
            m._paths = list(a)
            return m.joinpath(*[val(x) for x in case.get("desc", [])])
        if op == "ns_init":
            return _rrd.NamespaceReader(a[0])
        if op == "only":
            return _rit.only(*a, **ckw)
        if op == "rh_init":
            return [RHd, RHp, RHs][case["k"] % 3](*a, **ckw)
        if op == "io_wrapper":
            return _rad._io_wrapper(*a, **ckw)
        if op == "sp_new":
            return _rad.CompatibilityFiles.SpecPath(*a, **ckw)
        if op == "cp_new":
            return _rad.CompatibilityFiles.ChildPath(*a, **ckw)
        if op == "tempfile":
            return run_with(_rcom._tempfile(*a, **ckw))
        if op == "temp_file":
            return run_with(_rcom._temp_file(a[0]))
        if op == "is_present_dir":
            return _rcom._is_present_dir(a[0])
        if op == "temp_path":
            return run_with(_rcom._temp_path(a[0]))
        if op == "temp_dir":
            return run_with(_rcom._temp_dir(a[0]))
        if op == "as_file":
            return run_with(_rcom.as_file(a[0]))
        if op == "fpath":
            return run_with(_rfun.path(a[0], *a[1:]))
        raise ValueError(op)
    try:
        res = {"val": enc(thunk())}
    except Exception as e:
        args = e.args
        if isinstance(e, TypeError) and str(e).startswith("'<' not supported"):
            args = ("~sort",)
        res = {"exc": type(e).__name__, "args": [enc(x) for x in args]}
    return {"ok": {"log": list(LOG), "res": res}}


RD_EXC = RF_EXC + [["IsADirectoryError", "isd"], ["NotADirectoryError", "nd"],
                   ["PermissionError", "perm"], ["EG", "fnf"]]
RD_STRS = ["", "a", "a.b", "pkg.sub", "r", "rb", "b", "x/y", "/foo/baz.zip/inner_dir",
           "foo\\baz.zip\\in\\sub", "z.zip/", "/", "\\"]


def rd_out(rng, n, p_raise=0.12, strs=True):
    if rng.random() < p_raise:
        return {"r": rng.choice(RD_EXC)}
    r = rng.random()
    if not strs:
        return {"v": {"o": rng.randrange(n)}} if r < 0.7 else {"v": None} if r < 0.85 else \
            {"v": rng.random() < 0.5}
    if r < 0.5:
        return {"v": {"o": rng.randrange(n)}}
    if r < 0.8:
        return {"v": {"s": rng.choice(RD_STRS)}}
    if r < 0.9:
        return {"v": None}
    return {"v": rng.random() < 0.5}


RD_ATTRS = ["path", "parent", "joinpath", "prefix", "replace", "is_package", "rpartition",
            "archive", "files", "open", "is_file", "exists", "name", "is_dir", "package", "split",
            "resources", "children", "reader", "open_binary", "read_bytes", "mkdir", "iterdir",
            "write_bytes"]


def rd_obj(rng, n):
    """A scripted object; attribute values are strings only for `name`/`archive`, since every
    other attribute's value has a method called on it or is iterated."""
    sc = {"a": {}}
    for a in RD_ATTRS:
        if rng.random() < 0.5:
            sc["a"][a] = rd_out(rng, n, strs=a in ("name", "archive"))
    if rng.random() < 0.8:
        # no str results: they get iterated (the knot iterates only the empty str)
        sc["call"] = rd_out(rng, n, strs=False)
    if rng.random() < 0.4:
        sc["bool"] = {"v": rng.random() < 0.5} if rng.random() < 0.85 else {"r": rng.choice(RD_EXC)}
    if rng.random() < 0.4:
        sc["items"] = [rd_out(rng, n, 0.08) for _ in range(rng.randint(0, 3))]
    if rng.random() < 0.25:
        sc["enter"] = rd_out(rng, n)
    if rng.random() < 0.25:
        sc["exit"] = rd_out(rng, n) if rng.random() < 0.3 else {"v": rng.random() < 0.5}
    if rng.random() < 0.3:
        sc["fmt"] = rng.choice(RD_STRS) if rng.random() < 0.8 else {"r": rng.choice(RD_EXC)}
    if rng.random() < 0.3:
        sc["str"] = {"v": {"s": rng.choice(RD_STRS)}} if rng.random() < 0.8 else {"r": rng.choice(RD_EXC)}
    if rng.random() < 0.3:
        sc["add"] = rd_out(rng, n)
    if rng.random() < 0.05:
        sc["cls"] = {"r": rng.choice(RD_EXC)} if rng.random() < 0.5 else {"v": {"c": "strsub"}}
    return sc


def gen_rd(rng):
    n = 9
    objs = [rd_obj(rng, n) for _ in range(n)]
    op = rng.choice(RD_OPS)

    def o():
        return {"o": rng.randrange(n)}

    def rs():
        return {"s": rng.choice(RD_STRS)}

    def anyv():
        return rng.choice([o(), o(), rs(), None, True])
    case = {"mod": "importsys", "fn": "rd", "objs": objs, "op": op, "rm": rng.randrange(n),
            "env": {}}
    env = case["env"]
    for k in ("P", "Z", "W", "CL", "TD"):
        if rng.random() < 0.7:
            env[k] = rd_out(rng, n, 0.15, strs=False)
    if rng.random() < 0.85:
        env["MK"] = {"v": {"t": [rng.choice([{"s": "fd"}, o()]), rng.choice([{"s": "/t/raw"}, o()])]}}
    else:
        env["MK"] = {"r": rng.choice(RD_EXC)}
    if op == "fr_init":
        case["args"] = [{"o": 0}]
    elif op in ("fr_rp", "ns_rp"):
        case["args"] = [o(), anyv()]
    elif op == "zr_init":
        if rng.random() < 0.9:
            objs[0]["a"]["is_package"] = {"v": {"o": 1}}
            objs[1]["call"] = {"v": rng.random() < 0.6} if rng.random() < 0.85 else rd_out(rng, n)
        objs[2]["a"]["replace"] = {"v": {"o": 3}}
        objs[3]["call"] = rd_out(rng, n, 0.1)
        # the callable returning a tuple is object 9, which no random reference reaches
        objs[4]["a"]["rpartition"] = {"v": {"o": 9}}
        r = rng.random()
        if r < 0.45:
            objs.append({"call": {"v": {"t": [anyv() for _ in range(rng.choice([3, 3, 3, 2, 4, 5, 0, 1]))]}}})
        elif r < 0.6:
            objs.append({"call": {"v": rs()}})
        elif r < 0.8:
            # rpartition returns object 10: not iterable, an exact list or an exact dict
            objs.append({"call": {"v": {"o": 10}}})
            kind = rng.choice(["plain", "list", "dict"])
            if kind == "plain":
                objs.append({"kind": "plain"})
            elif kind == "list":
                objs.append({"kind": "list", "items": [{"v": rng.choice([{"s": "a"}, None, {"i": 7}])}
                                                       for _ in range(rng.choice([2, 3, 3, 4, 5]))]})
            else:
                objs.append({"kind": "dict", "items": [{"v": {"i": j}}
                                                       for j in range(rng.choice([2, 3, 3, 4, 6]))]})
        else:
            objs.append({"call": rd_out(rng, n)})
        objs[0]["a"]["prefix"] = {"v": {"o": 2}} if rng.random() < 0.8 else rd_out(rng, n, 0.1, False)
        case["args"] = [{"o": 0}, {"o": 4} if rng.random() < 0.9 else o()]
    elif op == "zr_files":
        case["args"] = [anyv(), anyv()]
    elif op in ("zr_open", "zr_isres"):
        case["k"] = rng.randrange(n)
        case["args"] = [anyv()]
    elif op in ("mp_repr", "mp_nf", "mp_name"):
        case["k"] = rng.randrange(3)
        case["args"] = [rng.choice([o(), o(), rs()]) for _ in range(rng.randint(0, 3))]
    elif op == "ns_resolve":
        case["args"] = [rs()]
    elif op == "ensure":
        case["args"] = [rng.choice([o(), o(), rs(), None])]
    elif op == "simple_name":
        objs[0]["a"]["package"] = {"v": {"o": 1}}
        objs[1]["a"]["split"] = {"v": {"o": 9}}
        objs.append({"call": rng.choice([{"v": {"t": [anyv() for _ in range(rng.randint(0, 3))]}},
                                         {"v": rs()}, rd_out(rng, n)])})
        case["args"] = [{"o": 0} if rng.random() < 0.9 else o()]
    elif op in ("rc_list", "tr_files"):
        case["args"] = [o()]
    elif op == "rh_open":
        case["k"] = rng.randrange(3)
        env["NAME"] = rd_out(rng, n, 0.3)
        env["PAR"] = rd_out(rng, n, 0.2, strs=False)
        case["args"] = [o(), anyv()]
        if rng.random() < 0.7:
            case["args"].append(rng.choice([{"s": "r"}, {"s": "rb"}, {"s": "b"}, {"s": ""}, None]))
            if rng.random() < 0.4:
                case["args"].append(anyv())
        case["kw"] = rng.choice([[], [], [["encoding", rng.choice([{"s": "utf-8"}, None])]],
                                 [["mode", rng.choice([{"s": "rb"}, {"s": "r"}])]],
                                 [["encoding", None], ["mode", {"s": "b"}]], [["self", None]]])
    elif op == "rh_init":
        case["k"] = rng.randrange(3)
        env["SET"] = rd_out(rng, n, 0.3)
        nargs = rng.choice([0, 1, 2, 2, 2, 3])
        case["args"] = [anyv() for _ in range(nargs)]
        case["kw"] = rng.choice([[], [], [["name", anyv()]], [["parent", anyv()], ["name", anyv()]],
                                 [["name", anyv()], ["parent", anyv()]], [["nme", None]],
                                 [["parent", None]], [["x", None]]])
    elif op in ("io_wrapper", "sp_new", "cp_new"):
        nargs = rng.choice([0, 1, 1, 2, 2, 3])
        case["args"] = [anyv() if op != "io_wrapper" else o() for _ in range(nargs)]
        if op == "io_wrapper" and nargs >= 2 and rng.random() < 0.6:
            case["args"][1] = rng.choice([{"s": "r"}, {"s": "rb"}, {"s": "w"}])
        names = {"io_wrapper": ["file", "mode", "encoding", "x"], "sp_new": ["spec", "reader", "spc", "x"],
                 "cp_new": ["reader", "name", "nam", "x"]}[op]
        case["kw"] = [[k, rng.choice([{"s": "rb"}, {"s": "r"}, None, o()])]
                      for k in rng.sample(names, rng.choice([0, 0, 1, 1, 2]))]
    elif op == "tempfile":
        case["args"] = [o(), rng.choice([rs(), None, o()]), o()][:rng.choice([0, 1, 2, 2, 2, 3])]
        case["kw"] = [[k, rng.choice([rs(), o()])]
                      for k in rng.sample(["suffix", "_os_remove", "reader", "sufix", "x"],
                                          rng.choice([0, 0, 0, 1, 1, 2]))]
    elif op in ("temp_file", "is_present_dir", "temp_path", "temp_dir"):
        case["args"] = [o()]
    elif op == "as_file":
        if rng.random() < 0.15:
            objs[1] = {"ispath": True}
            case["args"] = [{"o": 1}]
        else:
            case["args"] = [o()]
    elif op == "fpath":
        objs[0].pop("cls", None)  # a str-subclass anchor goes to import_module (rf's scope)
        objs[0]["a"]["__spec__"] = {"v": {"o": 1}}
        objs[0]["a"]["__name__"] = {"v": {"s": "pkg"}}
        objs[1]["a"]["loader"] = {"v": {"o": 2}}
        objs[1]["a"]["name"] = {"v": {"s": "pkg"}}
        objs[2]["a"]["get_resource_reader"] = {"v": {"o": 3}}
        objs[3]["call"] = {"v": {"o": 4}}
        objs[4]["a"]["files"] = {"v": {"o": 5}}
        objs[5]["call"] = {"v": {"o": 6}}
        objs[6]["a"]["joinpath"] = {"v": {"o": 7}}
        objs[7]["call"] = rd_out(rng, n, 0.1, strs=False)
        case["args"] = [{"o": 0}] + [rs() for _ in range(rng.choice([0, 1, 1, 2]))]
    if op in ("tempfile", "temp_file", "temp_path", "temp_dir", "as_file", "fpath"):
        case["body"] = rd_out(rng, n, 0.35)
    return case


MX_OPS = ["rm_dups", "mp_init", "mp_iterdir", "mp_iterdir", "mp_join", "ns_init", "only"]
MX_NAMES = ["a", "b", "c"]


def mx_obj(rng, n):
    """A scripted object that may also hash (colliding small values), compare and repr."""
    sc = rd_obj(rng, n)
    if rng.random() < 0.5:
        sc["hash"] = {"v": {"i": rng.choice([0, 0, 1, -1, -2, 5])}} if rng.random() < 0.9 \
            else {"r": rng.choice(RD_EXC)}
    if rng.random() < 0.6:
        r = rng.random()
        sc["eq"] = {"v": rng.random() < 0.4} if r < 0.8 else \
            {"r": rng.choice(RD_EXC)} if r < 0.9 else {"v": {"o": rng.randrange(n)}}
    if rng.random() < 0.5:
        sc["repr"] = {"v": {"s": "R" + str(rng.randrange(3))}} if rng.random() < 0.85 \
            else {"r": rng.choice(RD_EXC)}
    return sc


def gen_mx(rng):
    n = 9
    objs = [mx_obj(rng, n) for _ in range(n)]
    objs.append({"call": {"v": True}})    # 9: is_dir() true
    objs.append({"call": {"v": False}})   # 10: is_dir() false
    op = rng.choice(MX_OPS)
    case = {"mod": "importsys", "fn": "rd", "objs": objs, "op": op, "rm": 0, "env": {},
            "shash": [[t, hash(t)] for t in sorted(set(MX_NAMES + RD_STRS))]}
    env = case["env"]

    def ref():
        r = rng.random()
        return {"o": rng.randrange(1, n)} if r < 0.8 else {"s": rng.choice(MX_NAMES)}

    def dirattr(o):
        r = rng.random()
        objs[o]["a"]["is_dir"] = {"v": {"o": 9}} if r < 0.75 else {"v": {"o": 10}} if r < 0.9 \
            else rd_out(rng, n, 0.5, strs=False)
    for o in range(1, n):
        if rng.random() < 0.85:
            dirattr(o)
    env["P"] = {"v": {"o": rng.randrange(1, n)}} if rng.random() < 0.9 else rd_out(rng, n, 0.5, False)
    env["Z"] = {"v": {"o": rng.randrange(1, n)}} if rng.random() < 0.5 else rd_out(rng, n, 0.5, False)
    if op == "rm_dups":
        objs[0]["items"] = [{"v": ref()} if rng.random() < 0.93 else {"r": rng.choice(RD_EXC)}
                            for _ in range(rng.randint(0, 9))]
        if rng.random() < 0.05:
            objs[0].pop("items")
        case["args"] = [{"o": 0}]
    elif op == "mp_init":
        case["args"] = [ref() for _ in range(rng.choice([0, 1, 2, 3, 4, 6, 7, 8]))]
    elif op in ("mp_iterdir", "mp_join"):
        k = rng.choice([0, 1, 1, 2, 2, 3]) if op == "mp_iterdir" else rng.choice([0, 1, 1, 2])
        for j in range(3):
            objs.append({"call": {"v": {"o": 14 + j}}} if rng.random() < 0.93 else {"call": rd_out(rng, n, 1.0)})
        for j in range(3):
            items = [{"v": {"o": rng.randrange(3, n)}} if rng.random() < 0.95 else {"r": rng.choice(RD_EXC)}
                     for _ in range(rng.choice([0, 1, 2, 2, 3, 4]))]
            objs.append({"items": items})
        for c in range(3, n):
            r = rng.random()
            objs[c]["a"]["name"] = {"v": {"s": rng.choice(MX_NAMES)}} if r < 0.9 else \
                {"v": None} if r < 0.93 else {"r": rng.choice(RD_EXC)}
        if op == "mp_iterdir":
            for j in range(k):
                objs[j]["a"]["iterdir"] = {"v": {"o": 11 + j}}
            case["args"] = [{"o": j} for j in range(k)]
        else:
            objs[2]["a"]["iterdir"] = {"v": {"o": 11}}
            case["k"] = 2
            case["args"] = [{"o": j} for j in range(k)]
            case["desc"] = [{"s": rng.choice(["a", "b", "a/b", "c", "x"])}
                            for _ in range(rng.choice([0, 1, 1, 2]))]
    elif op == "ns_init":
        r = rng.random()
        objs[0]["str"] = {"v": {"s": rng.choice(["_NamespacePath(['/x'])", "NamespacePath", "x", ""])}} \
            if r < 0.93 else {"r": rng.choice(RD_EXC)}
        objs[0]["items"] = [{"v": {"s": rng.choice(RD_STRS)}} if rng.random() < 0.93
                            else {"r": rng.choice(RD_EXC)} for _ in range(rng.randint(0, 3))]
        objs[0].pop("cls", None)
        case["args"] = [{"o": 0}]
    elif op == "only":
        objs[0]["items"] = [{"v": rng.choice([{"o": rng.randrange(1, n)}, {"o": rng.randrange(1, n)}, None, True])}
                            if rng.random() < 0.93 else {"r": rng.choice(RD_EXC)}
                            for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))]
        for o in range(1, n):
            objs[o]["repr"] = {"v": {"s": f"R{o}"}} if rng.random() < 0.9 else {"r": rng.choice(RD_EXC)}
        tl = [None, {"c": "TypeError"}, {"c": "KeyError"}, {"o": rng.randrange(1, n)}]
        args = [{"o": 0}]
        kw = []
        r = rng.random()
        if r < 0.3:
            args.append(rng.choice([None, {"s": "dflt"}, {"o": rng.randrange(1, n)}]))
            if rng.random() < 0.5:
                args.append(rng.choice(tl))
        elif r < 0.6:
            kw = [[k, rng.choice(tl) if k == "too_long" else {"s": "dflt"}]
                  for k in rng.sample(["default", "too_long"], rng.choice([1, 2]))]
        elif r < 0.65:
            kw = [["iterable", None]]
        case["args"] = args
        case["kw"] = kw
    return case


def gen_res(rng):
    if os.environ.get("RES_ONLY") == "mx":
        return gen_mx(rng)
    r = rng.random()
    if r < 0.15:
        return gen_zrepr(rng)
    if r < 0.45:
        return gen_rd(rng)
    if r < 0.75:
        return gen_mx(rng)
    return gen_rf(rng)


def run_res(case):
    if case["fn"] == "zrepr":
        return run_zrepr(case)
    if case["fn"] == "rf":
        return run_rf(case)
    if case["fn"] == "rd":
        return run_rd(case)
    raise ValueError(case["fn"])

