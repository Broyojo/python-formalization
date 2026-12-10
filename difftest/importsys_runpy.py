"""Difftest cases for runpy, pkgutil and py_compile (lean/PyLean/ImportSys/Runpy.lean,
Pkgutil.lean, ResolveName.lean, PyCompile.lean). Imported by importsys_diff.py.

A case is a scripted world and one call of the real function. Everything the function reaches
outside its own file is replaced, in that module's globals, by fakes that follow the world's
tables and log each call: importlib.util.find_spec, __import__, importlib.import_module, exec,
compile, io.open_code, marshal.load, os.path.*, os.listdir, open, the py_compile loader and
writer. Opaque objects (`FO`) answer attribute lookups, calls, bool() and iteration from the
tables and log them; FileFinder and zipimporter instances are real (subclass) objects. The Lean
side (ImportSys/RunpyDiff.lean) implements the same tables as its `Ops`. The outcome is the
result or exception, the log, and the final sys.modules / sys.argv / sys.path /
sys.path_importer_cache entries, warnings and stderr text.
"""

import importlib
import importlib.machinery
import importlib.util
import inspect
import io
import marshal
import os
import posixpath
import py_compile
import runpy
import pkgutil
import sys
import traceback
import types
import warnings
import zipimport

RUNPY_FNS = {"rgmd", "rrunmod", "rasmain", "rmainmd", "rruncode", "rrmc", "rtemp", "rargv",
             "rpath", "rcode", "pimp", "piters", "pimods", "pwalk", "pdata", "pext", "pres",
             "pread", "ccomp", "cmain", "cmode"}

POOL = ["a", "a.b", "a.b.c", "__main__", "a.__main__", "a.b.__main__", "q", "q.r", "<run_path>",
        "x", "x.__main__", "p", "pre.p", "pre.q", "pre.a", "p.p", "pre.p.p", "rn", "m"]


class MyErr(Exception):
    pass


EXC = {c.__name__: c for c in [ImportError, ModuleNotFoundError, AttributeError, TypeError,
                                 ValueError, KeyError, RuntimeError, OSError, FileNotFoundError,
                                 KeyboardInterrupt, ZeroDivisionError, SyntaxError,
                                 FileExistsError, IndexError, PermissionError,
                                 NotADirectoryError]}
EXC["MyErr"] = MyErr

W = {}
LOG = []
OBJ = {}
HMOD = {}
CNT = {}
STREAMS = {}


def mk_exc(r):
    cls, arg, name = (r + [None, None])[:3]
    if cls in ("ImportError", "ModuleNotFoundError"):
        return EXC[cls](arg, name=name)
    return EXC[cls](arg)


def val(j):
    if isinstance(j, dict):
        if "o" in j:
            return fo(j["o"])
        if "md" in j:
            return HMOD[j["md"]]
        if "t" in j:
            return tuple(val(x) for x in j["t"])
        if "r" in j:
            raise mk_exc(j["r"])
        raise ValueError(j)
    return j


def res(j):
    """A scripted result: a value, or {"r": [cls, arg, name]} raised."""
    return val(j)


def enc(v):
    if v is None or type(v) in (bool, int, str):
        return v
    for i, o in OBJ.items():
        if o is v:
            return {"o": i}
    for k, m in HMOD.items():
        if m is v:
            return {"md": k}
    if isinstance(v, types.ModuleType):
        return {"nm": enc(v.__dict__.get("__name__"))}
    if isinstance(v, dict):
        return {"d": [[k, enc(x)] for k, x in v.items()]}
    if isinstance(v, tuple):
        return {"t": [enc(x) for x in v]}
    if isinstance(v, list):
        return {"l": [enc(x) for x in v]}
    return "?"


def enc_exc(e):
    name = e.name if isinstance(e, ImportError) else None
    cause = type(e.__cause__).__name__ if e.__cause__ is not None else None
    return {"exc": [type(e).__name__, str(e), name, cause]}


def table(k):
    return {tuple(x[0]) if isinstance(x[0], list) else x[0]: x[1] for x in reversed(W.get(k, []))}


def next_result(key, results):
    n = CNT.get(key, 0)
    CNT[key] = n + 1
    return results[min(n, len(results) - 1)]


class FO:
    def __init__(self, i):
        object.__setattr__(self, "_i", i)

    @property
    def __dict__(self):
        # opaque: the Lean side has no dict for these objects (sys.modules['__main__'].__dict__)
        raise AttributeError("'FO' object has no attribute '__dict__'")

    def __getattr__(self, name):
        i = object.__getattribute__(self, "_i")
        LOG.append(["getattr", i, name])
        if (i, name) not in W["_attrs"]:
            raise AttributeError(f"'FO' object has no attribute '{name}'")
        return res(W["_attrs"][(i, name)])

    def __setattr__(self, name, v):
        raise TypeError("read-only")

    def __call__(self, *args):
        i = object.__getattribute__(self, "_i")
        LOG.append(["call", i, [enc(a) for a in args]])
        rs = W["_calls"].get(i)
        if rs is None:
            raise TypeError("'FO' object is not callable")
        return res(next_result(("call", i), rs))

    def __bool__(self):
        i = object.__getattribute__(self, "_i")
        LOG.append(["bool", i])
        t = W["_truthy"].get(i, True)
        return res(t)

    def __iter__(self):
        i = object.__getattribute__(self, "_i")
        items = W["_iters"].get(i)
        if items is None:
            raise TypeError("'FO' object is not iterable")
        return FIter(i, items)


class FIter:
    def __init__(self, i, items):
        self.i, self.items, self.n = i, items, 0

    def __iter__(self):
        return self

    def __next__(self):
        LOG.append(["next", self.i, self.n])
        n = self.n
        self.n += 1
        if n >= len(self.items):
            raise StopIteration
        return res(self.items[n])


class FF(importlib.machinery.FileFinder):
    def __init__(self):
        pass

    def __repr__(self):
        return "FF"


class Z(zipimport.zipimporter):
    def __init__(self):
        pass

    def __repr__(self):
        return "Z"


def fo(i):
    if i in W["_tuples"]:
        return tuple(val(x) for x in W["_tuples"][i])
    if i not in OBJ:
        kind = W["_kinds"].get(i)
        if kind == "ff":
            o = FF()
            o.path = val(W["_attrs"].get((i, "path"), "/nowhere"))
        elif kind == "zip":
            o = Z()
            o.archive = val(W["_attrs"].get((i, "archive"), "/z.zip"))
            o.prefix = val(W["_attrs"].get((i, "prefix"), ""))
        else:
            o = FO(i)
        OBJ[i] = o
    return OBJ[i]


def setup_world(w):
    global W
    W = dict(w)
    W["_attrs"] = {(a[0], a[1]): a[2] for a in reversed(w.get("attrs", []))}
    W["_calls"] = {a[0]: a[1] for a in reversed(w.get("calls", []))}
    W["_truthy"] = {a[0]: a[1] for a in reversed(w.get("truthy", []))}
    W["_iters"] = {a[0]: a[1] for a in reversed(w.get("iters", []))}
    W["_kinds"] = {a[0]: a[1] for a in reversed(w.get("kinds", []))}
    W["_code"] = {a[0]: a[1] for a in reversed(w.get("code", []))}
    W["_tuples"] = {a[0]: a[1] for a in reversed(w.get("tuples", []))}
    LOG.clear()
    OBJ.clear()
    HMOD.clear()
    CNT.clear()
    STREAMS.clear()
    for k, name, items in w.get("hmods", []):
        m = types.ModuleType(name)
        for key, v in items:
            m.__dict__[key] = val(v)
        HMOD[k] = m


def fake_exec(code, g):
    i = object.__getattribute__(code, "_i")
    LOG.append(["exec", i, enc(g)])
    for a in W["_code"].get(i, []):
        op = a[0]
        if op == "set":
            g[a[1]] = val(a[2])
        elif op == "raise":
            raise mk_exc(a[1])
        elif op == "argv0":
            sys.argv[0] = val(a[1])
        elif op == "argvclear":
            sys.argv.clear()
        elif op == "getargv0":
            g[a[1]] = sys.argv[0]
        elif op == "moddel":
            sys.modules.pop(a[1], None)
        elif op == "modset":
            sys.modules[a[1]] = val(a[2])
        elif op == "getmod":
            g[a[1]] = sys.modules.get(a[2], "absent")
        elif op == "pathclear":
            sys.path.clear()


def fake_find_spec(name):
    LOG.append(["find_spec", name])
    return res(table("fs").get(name, None))


def fake_import(name, *rest):
    LOG.append(["import", name])
    t = table("imp").get(name, {"r": ["ModuleNotFoundError", f"No module named {name!r}", name]})
    if isinstance(t, dict) and "set" in t:
        for k, v in t["set"]:
            sys.modules[k] = val(v)
        t = t.get("then")
    if isinstance(t, dict):
        res(t)
    return None


def fake_import_module(name):
    LOG.append(["import_module", name])
    t = table("impmod").get(name, {"r": ["ModuleNotFoundError", f"No module named {name!r}", name]})
    if isinstance(t, dict) and "set" in t:
        for k, v in t["set"]:
            sys.modules[k] = val(v)
        t = t.get("then")
    return res(t)


def fake_load(spec):
    LOG.append(["load", enc(spec)])
    return res(W.get("load", None))


def fake_abspath(p):
    LOG.append(["abspath", p])
    return "/abs/" + p


class Stream:
    def __init__(self, sid, data):
        self.sid, self.data, self.pos = sid, bytes(data), 0

    def read(self, n=None):
        LOG.append(["read", self.sid, n])
        if n is None:
            n = len(self.data) - self.pos
        b = self.data[self.pos:self.pos + n]
        self.pos += len(b)
        return b

    def close(self):
        LOG.append(["close", self.sid])

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()


def fake_open_code(p):
    LOG.append(["open_code", p])
    t = table("files").get(p)
    if t is None:
        raise FileNotFoundError(f"no file {p}")
    sid = len(STREAMS)
    s = Stream(sid, t)
    STREAMS[sid] = s
    return s


def fake_mload(stream):
    LOG.append(["mload", stream.sid])
    return res(W.get("mload", None))


def fake_compile(src, fname, mode, module=None):
    LOG.append(["compile", list(src), fname, mode, module])
    return res(W.get("compile", None))


# --- file system of pkgutil / py_compile ---------------------------------------------------

def fs_entry(p):
    return table("tree").get(p)


def fake_isdir(p):
    LOG.append(["isdir", p])
    return fs_entry(p) is not None and fs_entry(p) != "file" and fs_entry(p) != "link"


def fake_isfile(p):
    LOG.append(["isfile", p])
    return fs_entry(p) == "file"


def fake_islink(p):
    LOG.append(["islink", p])
    return fs_entry(p) == "link"


def fake_exists(p):
    LOG.append(["exists", p])
    return fs_entry(p) is not None


def fake_listdir(p):
    LOG.append(["listdir", p])
    e = fs_entry(p)
    if e is None:
        raise FileNotFoundError(f"no dir {p}")
    if e == "unreadable":
        raise PermissionError(f"denied {p}")
    if e in ("file", "link"):
        raise NotADirectoryError(f"not a dir {p}")
    return list(e)


def fake_open(p, *a):
    LOG.append(["open", p])
    t = table("files").get(p)
    if t is None or (isinstance(t, dict)):
        raise OSError(f"cannot open {p}") if t is None else mk_exc(t["r"])
    return TextFile(p, t)


class TextFile:
    def __init__(self, p, lines):
        self.p, self.lines = p, lines

    def __iter__(self):
        return FIter(0, self.lines)

    def __enter__(self):
        return self

    def __exit__(self, *a):
        LOG.append(["fclose"])


SAVED = {}


def save_sys():
    SAVED["modules"] = {k: sys.modules[k] for k in POOL if k in sys.modules}
    SAVED["argv"] = list(sys.argv)
    SAVED["path"] = list(sys.path)
    SAVED["hooks"] = list(sys.path_hooks)
    SAVED["pic"] = dict(sys.path_importer_cache)
    SAVED["stderr"] = sys.stderr
    SAVED["stdin"] = sys.stdin
    SAVED["tag"] = sys.implementation.cache_tag
    SAVED["meta"] = list(sys.meta_path)
    SAVED["zc"] = dict(zipimport._zip_directory_cache)


def restore_sys():
    for k in POOL:
        sys.modules.pop(k, None)
    sys.modules.update(SAVED["modules"])
    sys.argv[:] = SAVED["argv"]
    sys.path[:] = SAVED["path"]
    sys.path_hooks[:] = SAVED["hooks"]
    sys.path_importer_cache.clear()
    sys.path_importer_cache.update(SAVED["pic"])
    sys.stderr = SAVED["stderr"]
    sys.stdin = SAVED["stdin"]
    sys.implementation.cache_tag = SAVED["tag"]
    sys.meta_path[:] = SAVED["meta"]
    zipimport._zip_directory_cache.clear()
    zipimport._zip_directory_cache.update(SAVED["zc"])


MODS_PATCH = [
    (runpy, "importlib", lambda: types.SimpleNamespace(
        util=types.SimpleNamespace(find_spec=fake_find_spec))),
    (runpy, "__import__", lambda: fake_import),
    (runpy, "exec", lambda: fake_exec),
    (runpy, "compile", lambda: fake_compile),
    (runpy, "io", lambda: types.SimpleNamespace(open_code=fake_open_code)),
    (runpy, "os", lambda: types.SimpleNamespace(
        path=types.SimpleNamespace(abspath=fake_abspath), fsdecode=os.fsdecode)),
    (pkgutil, "importlib", lambda: types.SimpleNamespace(
        util=importlib.util if False else types.SimpleNamespace(
            find_spec=fake_find_spec, MAGIC_NUMBER=importlib.util.MAGIC_NUMBER),
        import_module=fake_import_module, machinery=importlib.machinery,
        _bootstrap=types.SimpleNamespace(_load=fake_load))),
    (pkgutil, "__import__", lambda: fake_import),
    (pkgutil, "open", lambda: fake_open),
    (pkgutil, "os", lambda: types.SimpleNamespace(
        path=types.SimpleNamespace(isdir=fake_isdir, isfile=fake_isfile, join=posixpath.join,
                                   dirname=posixpath.dirname),
        listdir=fake_listdir, fsdecode=os.fsdecode, sep="/")),
]


def run_world(case, thunk):
    w = case["w"]
    save_sys()
    patched = []
    for mod, name, mk in MODS_PATCH:
        patched.append((mod, name, mod.__dict__.get(name, KeyError)))
        setattr(mod, name, mk())
    real_mload = marshal.load
    marshal.load = fake_mload
    err = io.StringIO()
    out = {}
    try:
        setup_world(w)
        for k in POOL:
            sys.modules.pop(k, None)
        for k, v in w.get("mods", []):
            sys.modules[k] = val(v)
        sys.argv[:] = [val(x) for x in w.get("argv", [])]
        sys.path[:] = [val(x) for x in w.get("path", [])]
        sys.path_hooks[:] = [val(x) for x in w.get("hooks", [])]
        sys.path_importer_cache.clear()
        for k, v in w.get("pic", []):
            sys.path_importer_cache[k] = val(v)
        sys.meta_path[:] = [val(x) for x in w.get("meta", [])]
        for arch, keys in w.get("zc", []):
            zipimport._zip_directory_cache[arch] = dict.fromkeys(keys)
        sys.stderr = err
        with warnings.catch_warnings(record=True) as ws:
            warnings.simplefilter("always")
            try:
                out["res"] = {"ok": thunk()}
            except BaseException as e:
                out["res"] = enc_exc(e)
        out["warns"] = [str(x.message) for x in ws if x.category is RuntimeWarning]
        out["mods"] = [[k, enc(sys.modules[k]) if k in sys.modules else "absent"] for k in POOL]
        out["argv"] = [enc(x) for x in sys.argv]
        out["path"] = [enc(x) for x in sys.path]
        out["pic"] = [[k, enc(v)] for k, v in sys.path_importer_cache.items()]
        out["log"] = list(LOG)
        out["err"] = err.getvalue()
    finally:
        marshal.load = real_mload
        for mod, name, old in patched:
            if old is KeyError:
                delattr(mod, name)
            else:
                setattr(mod, name, old)
        restore_sys()
    return {"ok": out}


def run_runpy(case):
    fn = case["fn"]
    a = case.get("a", {})

    def thunk():
        if fn == "rgmd":
            r = runpy._get_module_details(a["name"], runpy._Error if a["err"] else ImportError)
            return [r[0], enc(r[1]), enc(r[2])]
        if fn == "rmainmd":
            r = runpy._get_main_module_details(runpy._Error if a["err"] else ImportError)
            return [r[0], enc(r[1]), enc(r[2])]
        if fn == "rrunmod":
            return enc(runpy.run_module(a["name"], init_globals=ig(a), run_name=val(a["rn"]),
                                        alter_sys=a["alter"]))
        if fn == "rasmain":
            return enc(runpy._run_module_as_main(a["name"], a["alter"]))
        if fn == "rruncode":
            g = HMOD[0].__dict__
            r = runpy._run_code(val(a["code"]), g, ig(a), val(a["mn"]), val(a["spec"]),
                                val(a["pkg"]), val(a["script"]))
            return [r is g, enc(r)]
        if fn == "rrmc":
            return enc(runpy._run_module_code(val(a["code"]), ig(a), val(a["mn"]), val(a["spec"]),
                                              val(a["pkg"]), val(a["script"])))
        if fn == "rtemp":
            t = runpy._TempModule(val(a["mn"]))
            out = [enc(t.module)]
            for op in a["ops"]:
                if op == "enter":
                    t.__enter__()
                elif op == "exit":
                    t.__exit__(None, None, None)
                elif op == "del":
                    sys.modules.pop(t.mod_name, None)
                out.append([enc(x) for x in t._saved_module])
            return out
        if fn == "rargv":
            m = runpy._ModifiedArgv0(val(a["v"]))
            out = []
            for op in a["ops"]:
                if op == "enter":
                    m.__enter__()
                elif op == "exit":
                    m.__exit__(None, None, None)
                elif op == "clear":
                    sys.argv.clear()
                out.append([enc(m.value), m._saved_value is m._sentinel])
            return out
        if fn == "rpath":
            return enc(runpy.run_path(val(a["path"]), init_globals=ig(a), run_name=a["rn"]))
        if fn == "rcode":
            return enc(runpy._get_code_from_file(a["fname"], a["module"]))
        if fn == "pread":
            return enc(pkgutil.read_code(fake_open_code(a["fname"])))
        if fn == "pimp":
            return enc(pkgutil.get_importer(val(a["item"])))
        if fn == "piters":
            return [enc(x) for x in pkgutil.iter_importers(a["name"])]
        if fn == "pimods":
            return [[enc(i.module_finder), i.name, enc(i.ispkg)]
                    for i in pkgutil.iter_modules(path_arg(a["path"]), a["prefix"])]
        if fn == "pwalk":
            out = []
            for i in pkgutil.walk_packages(path_arg(a["path"]), a["prefix"], val(a["onerror"])):
                out.append([enc(i.module_finder), i.name, enc(i.ispkg)])
                if len(out) >= 40:
                    break
            return out
        if fn == "pdata":
            return enc(pkgutil.get_data(a["pkg"], a["res"]))
        if fn == "pext":
            p = path_arg(a["path"])
            r = pkgutil.extend_path(p, a["name"])
            return ["same" if r is p else "new", enc(r)]
        if fn == "pres":
            return enc(pkgutil.resolve_name(a["name"], strict=a["strict"]))
        raise ValueError(fn)

    return run_world(case, thunk)


def ig(a):
    g = a.get("ig")
    return None if g is None else {k: val(v) for k, v in g}


def path_arg(p):
    if isinstance(p, dict) and "l" in p:
        return [val(x) for x in p["l"]]
    return val(p)


# --- generators ----------------------------------------------------------------------------

NAMES = ["a", "a.b", "a.b.c", ".a", "__main__", "a.__main__", "a.py", "a.b.py", "{}.py",
         "a.{x}.py", "{0}.py", "q.{}", "a..b", "x", "é.py", "a.b{{}}.py"]
RAISES = [["ImportError", "imp failed", None], ["ImportError", "imp a", "a"],
          ["ModuleNotFoundError", "No module named 'a'", "a"],
          ["ModuleNotFoundError", "mnf a.b", "a.b"], ["ImportError", "imp q", "q"],
          ["AttributeError", "attr"], ["TypeError", "type"], ["ValueError", "val"],
          ["KeyError", "key"], ["RuntimeError", "rt"], ["MyErr", "mine"],
          ["KeyboardInterrupt", "kb"], ["OSError", "os"]]


def g_raise(rng):
    return {"r": rng.choice(RAISES)}


class Gen:
    """Builds a world: object ids, attribute and call tables."""

    def __init__(self, rng):
        self.rng = rng
        self.n = 1
        self.w = {"attrs": [], "calls": [], "truthy": [], "iters": [], "kinds": [], "code": [],
                  "tuples": [], "sfx": SFX, "executable": sys.executable}

    def obj(self):
        self.n += 1
        return self.n

    def attr(self, i, name, v):
        self.w["attrs"].append([i, name, v])

    def code(self):
        rng = self.rng
        c = self.obj()
        acts = []
        for _ in range(rng.choice([0, 1, 1, 2, 3])):
            k = rng.choice(["set", "set", "raise", "argv0", "argvclear", "getargv0", "moddel",
                            "modset", "getmod", "pathclear"])
            if k == "set":
                acts.append(["set", rng.choice(["v", "__name__", "w"]), rng.choice([1, "s", None])])
            elif k == "raise":
                acts.append(["raise", rng.choice(RAISES)])
            elif k == "argv0":
                acts.append(["argv0", rng.choice(["new0", 7])])
            elif k in ("argvclear", "pathclear"):
                acts.append([k])
            elif k == "getargv0":
                acts.append(["getargv0", "a0"])
            elif k == "moddel":
                acts.append(["moddel", rng.choice(POOL)])
            elif k == "modset":
                acts.append(["modset", rng.choice(POOL), rng.choice([None, "m"])])
            else:
                acts.append(["getmod", "gm", rng.choice(POOL)])
        self.w["code"].append([c, acts])
        return {"o": c}

    def spec(self, name):
        rng = self.rng
        r = rng.random()
        if r < 0.04:
            return None
        if r < 0.08:
            return g_raise(rng)
        s = self.obj()
        if rng.random() < 0.98:
            self.attr(s, "submodule_search_locations",
                      None if rng.random() < 0.75 else rng.choice([{"o": self.obj()}, g_raise(rng)]))
        if rng.random() < 0.98:
            lr = rng.random()
            if lr < 0.05:
                self.attr(s, "loader", None)
            elif lr < 0.08:
                self.attr(s, "loader", g_raise(rng))
            else:
                ld = self.obj()
                self.attr(s, "loader", {"o": ld})
                gc = self.obj()
                if rng.random() < 0.98:
                    self.attr(ld, "get_code", {"o": gc})
                cr = rng.random()
                self.w["calls"].append([gc, [None if cr < 0.07 else g_raise(rng) if cr < 0.15
                                             else self.code()]])
        for k in ["origin", "cached", "parent"]:
            if rng.random() < 0.97:
                self.attr(s, k, rng.choice([name + ".py", None, "p", "o"]) if rng.random() < 0.98
                          else g_raise(rng))
        return {"o": s}

    def module(self, with_path=None):
        m = self.obj()
        if with_path is None:
            with_path = self.rng.random() < 0.5
        if with_path:
            self.attr(m, "__path__", self.rng.choice([None, {"o": self.obj()}, g_raise(self.rng)])
                      if self.rng.random() < 0.2 else {"o": self.obj()})
        return {"o": m}


def g_world_runpy(rng, names):
    g = Gen(rng)
    w = g.w
    fs = []
    for n in set(names):
        for nm in [n, n + ".__main__", "__main__", "a", "a.b", "a.__main__", "x", "x.__main__"]:
            if rng.random() < 0.8 and nm not in [f[0] for f in fs]:
                fs.append([nm, g_raise(rng) if nm.endswith(".py") and rng.random() < 0.4
                           else g.spec(nm)])
    w["fs"] = fs
    imp = []
    for p in ["a", "a.b", "q", "a.", "", "a.{x}", "{0}", "{}", "x", "é", "a.b{{}}"]:
        r = rng.random()
        if r < 0.55:
            imp.append([p, None])
        elif r < 0.75:
            imp.append([p, g_raise(rng)])
        elif r < 0.85:
            imp.append([p, {"set": [[rng.choice(POOL), g.module()]], "then": None}])
    w["imp"] = imp
    mods = []
    for k in POOL:
        if k == "__main__":
            continue
        r = rng.random()
        if r < 0.15:
            mods.append([k, None])
        elif r < 0.4:
            mods.append([k, g.module()])
    w["hmods"] = [[0, "__main__", [["pre", 1]]]]
    r = rng.random()
    if r < 0.9:
        mods.append(["__main__", {"md": 0}])
    elif r < 0.95:
        mods.append(["__main__", None])
    w["mods"] = mods
    w["argv"] = [] if rng.random() < 0.08 else ["prog"] + ["x"] * rng.randint(0, 1)
    w["path"] = [] if rng.random() < 0.1 else [rng.choice(["/p0", "", "/p1"]), "/p2"]
    return g


def gen_runpy(rng):
    fn = rng.choice(["rgmd", "rgmd", "rrunmod", "rrunmod", "rasmain", "rmainmd", "rruncode",
                     "rrmc", "rtemp", "rargv", "rpath", "rpath", "rcode", "pread"])
    name = rng.choice(NAMES + ["a", "a.b", "x"] * 4)
    g = g_world_runpy(rng, [name])
    w = g.w
    a = {"name": name}
    if fn in ("rgmd", "rmainmd"):
        a["err"] = rng.random() < 0.5
    elif fn == "rrunmod":
        a["rn"] = rng.choice([None, None, "rn", "a.b", 5, "__main__"])
        a["alter"] = rng.random() < 0.5
        a["ig"] = None if rng.random() < 0.5 else [["v", 9], ["__name__", "pre"]]
    elif fn == "rasmain":
        a["name"] = rng.choice(NAMES + ["__main__"] * 3)
        a["alter"] = rng.random() < 0.6
    elif fn in ("rruncode", "rrmc"):
        a["code"] = g.code()
        a["mn"] = rng.choice(["m", "__main__", "a.b", None, 5])
        a["spec"] = None if rng.random() < 0.4 else g.spec("m")
        if isinstance(a["spec"], dict) and "r" in a["spec"]:
            a["spec"] = None
        a["pkg"] = rng.choice([None, "p", ""])
        a["script"] = rng.choice([None, "s.py"])
        a["ig"] = None if rng.random() < 0.5 else [["v", 9], ["__file__", "f"]]
    elif fn == "rtemp":
        a["mn"] = rng.choice(["a", "__main__", "x", 5, None])
        a["ops"] = [rng.choice(["enter", "exit", "del"]) for _ in range(rng.randint(1, 4))]
    elif fn == "rargv":
        a["v"] = rng.choice(["v0", None, 3])
        a["ops"] = [rng.choice(["enter", "exit", "clear"]) for _ in range(rng.randint(1, 4))]
    elif fn in ("rpath", "rcode", "pread"):
        a["path"] = rng.choice(["s.py", "d", "z.zip", "", 5, None])
        a["rn"] = rng.choice([None, "rn", "a.b.c", "", "x"])
        a["ig"] = None if rng.random() < 0.6 else [["v", 9]]
        a["fname"] = rng.choice(["s.py", "/abs/s.py", "t.py"])
        a["module"] = rng.choice(["m", "<run_path>"])
        hooks = []
        for _ in range(rng.randint(0, 3)):
            h = g.obj()
            r = rng.random()
            g.w["calls"].append([h, [g_raise(rng) if r < 0.5 else {"o": g.obj()}]])
            hooks.append({"o": h})
        w["hooks"] = hooks
        w["pic"] = [[k, rng.choice([None, {"o": g.obj()}])] for k in ["d", "z.zip", "s.py"]
                    if rng.random() < 0.3]
        files = []
        for p in ["/abs/s.py", "/abs/t.py", "/abs/d", "/abs/"]:
            if rng.random() < 0.8:
                if rng.random() < 0.5:
                    b = list(importlib.util.MAGIC_NUMBER) + [0] * rng.choice([12, 3, 20])
                else:
                    b = list(rng.choice([b"x = 1\n", b"", b"\x00\x01", b"R\r\r\n"]))
                files.append([p, b])
        w["files"] = files
        w["mload"] = rng.choice([None, g_raise(rng), g.code()])
        w["compile"] = rng.choice([g_raise(rng), {"r": ["SyntaxError", "bad"]}, g.code()])
    case = {"mod": "importsys", "fn": fn, "w": w, "a": a}
    return case


# --- pkgutil --------------------------------------------------------------------------------

SFX = importlib.machinery.all_suffixes()
DIRFILES = ["m.py", "n.pyc", "__init__.py", "p", "q", "x.txt", ".py", "a.b.py", "m",
            "z" + SFX[-1], "é.py", "r.cpython-315-x86_64-linux-gnu.so" if len(SFX) > 3 else "r.so"]


def g_tree(rng, g):
    tree = []
    for d in ["/d1", "/d2", "/d1/p", "/d2/p", "/d1/q"]:
        r = rng.random()
        if r < 0.1:
            tree.append([d, "unreadable"])
        elif r < 0.15:
            tree.append([d, "file"])
        elif r < 0.85:
            ents = rng.sample(DIRFILES, rng.randint(0, 6))
            tree.append([d, ents])
    for f in ["/d1/a.pkg", "/d2/a.pkg", "/d1/a.b.pkg", "/d2/q.pkg"]:
        if rng.random() < 0.4:
            tree.append([f, "file"])
    return tree


def g_importer(rng, g, w, generic=False):
    r = 1.0 if generic else rng.random()
    i = g.obj()
    if r < 0.3:
        w["kinds"].append([i, "ff"])
        g.attr(i, "path", rng.choice(["/d1", "/d2", "/d1/p", None, "/nope"]))
    elif r < 0.5:
        w["kinds"].append([i, "zip"])
        arch = rng.choice(["/z.zip", "/y.zip"])
        g.attr(i, "archive", arch)
        g.attr(i, "prefix", rng.choice(["", "sub/", "p/"]))
    else:
        if rng.random() < 0.85:
            im = g.obj()
            g.attr(i, "iter_modules", {"o": im})
            it = g.obj()
            g.w["calls"].append([im, [g_raise(rng) if rng.random() < 0.1 else {"o": it}]])
            items = []
            for _ in range(rng.randint(0, 4)):
                rr = rng.random()
                t = g.obj()
                if rr < 0.8:
                    g.w["tuples"].append([t, [rng.choice(["m", "p", "a", "q", "a.b", "p.p"]),
                                              rng.choice([True, True, False, 0, 1])]])
                    items.append({"o": t})
                elif rr < 0.9:
                    g.w["tuples"].append([t, rng.choice([["m", True, 1], ["m"]])])
                    items.append({"o": t})
                else:
                    items.append(g_raise(rng))
            g.w["iters"].append([it, items])
        if rng.random() < 0.6:
            g.attr(i, "find_spec", {"o": g.obj()})
    return {"o": i}


def g_world_pkg(rng, generic=False):
    g = Gen(rng)
    w = g.w
    w["tree"] = g_tree(rng, g)
    w["zc"] = [[a, rng.sample(["m.py", "p/__init__.py", "p/s.py", "sub/m.pyc", "sub/x/__init__.pyc",
                               "q/__init__.pyx", "__init__.py", "a.b.py", "sub/__init__.py",
                               "n/", "p/__init__.pyc"], rng.randint(0, 6))]
               for a in ["/z.zip"] if rng.random() < 0.8]
    imps = [g_importer(rng, g, w, generic) for _ in range(4)]
    hooks = []
    for _ in range(rng.randint(0, 2)):
        h = g.obj()
        g.w["calls"].append([h, [rng.choice(imps) if rng.random() < 0.6 else g_raise(rng)]])
        hooks.append({"o": h})
    w["hooks"] = hooks
    w["pic"] = [[k, rng.choice(imps + [None])] for k in ["/d1", "/d2", "/z.zip", "/d1/p", "/x"]
                if rng.random() < 0.6]
    w["path"] = rng.sample(["/d1", "/d2", "/z.zip", "/x", 5, "/d1/p"], rng.randint(0, 4))
    w["meta"] = [{"o": g.obj()} for _ in range(rng.randint(0, 2))]
    return g, imps


def gen_pkg(rng):
    fn = rng.choice(["pimp", "piters", "pimods", "pimods", "pwalk", "pwalk", "pdata", "pext",
                     "pres", "pres", "pres"])
    g, imps = g_world_pkg(rng, fn == "pext")
    w = g.w
    a = {}
    if fn == "pimp":
        a["item"] = rng.choice(["/d1", "/d2", "/z.zip", "/x", 5, None])
    elif fn == "piters":
        a["name"] = rng.choice(["", "a", "a.b", ".a", "a.b.c", "q.x"])
        w["impmod"] = [[n, g.module(True) if rng.random() < 0.7 else g_raise(rng)]
                       for n in ["a", "a.b", "q"] if rng.random() < 0.8]
        for m in w["impmod"]:
            if isinstance(m[1], dict) and "o" in m[1]:
                pi = g.obj()
                g.attr(m[1]["o"], "__path__", rng.choice([None, {"o": pi}, g_raise(rng)]))
                g.w["iters"].append([pi, rng.sample(["/d1", "/d2", "/x", 5], rng.randint(0, 3))])
    elif fn in ("pimods", "pwalk"):
        a["path"] = (rng.choice([None, "s"]) if rng.random() < 0.25 else
                     {"l": rng.sample(["/d1", "/d2", "/z.zip", "/x", "/d1/p"], rng.randint(0, 3))})
        a["prefix"] = rng.choice(["", "pre."])
        a["onerror"] = None
        if fn == "pwalk":
            if rng.random() < 0.5:
                oe = g.obj()
                g.w["calls"].append([oe, [None if rng.random() < 0.8 else g_raise(rng)]])
                a["onerror"] = {"o": oe}
            imp = []
            for n in ["p", "pre.p", "q", "pre.q", "a", "pre.a", "p.p", "pre.p.p"]:
                r = rng.random()
                if r < 0.5:
                    m = g.module(True)
                    if rng.random() < 0.7:
                        pi = g.obj()
                        g.w["attrs"] = [x for x in g.w["attrs"]
                                        if not (x[0] == m["o"] and x[1] == "__path__")]
                        g.attr(m["o"], "__path__", {"o": pi})
                        g.w["truthy"].append([pi, rng.random() < 0.9])
                        g.w["iters"].append([pi, rng.sample(["/d1", "/d2", "/d1/p", "/d1"],
                                                            rng.randint(0, 3))])
                    imp.append([n, {"set": [[n, m]], "then": None}])
                elif r < 0.8:
                    imp.append([n, g_raise(rng)])
            w["imp"] = imp
    elif fn == "pdata":
        a["pkg"] = rng.choice(["a", "a.b", "q"])
        a["res"] = rng.choice(["d.txt", "sub/d.txt", "/abs.txt", "../x", "", "a//b"])
        w["fs"] = [[a["pkg"], g.spec(a["pkg"])]] if rng.random() < 0.9 else []
        for x in w["attrs"]:
            if x[1] == "loader" and isinstance(x[2], dict) and "o" in x[2] and rng.random() < 0.8:
                gd = g.obj()
                g.attr(x[2]["o"], "get_data", {"o": gd})
                g.w["calls"].append([gd, [rng.choice(["bin", g_raise(rng), "data"])]])
        mods = []
        r = rng.random()
        mo = g.obj()
        if rng.random() < 0.8:
            g.attr(mo, "__file__", rng.choice(["/pk/__init__.py", "x.py", "/", "//a//b/", None, ""]))
        g.w["truthy"].append([mo, rng.random() < 0.9])
        if r < 0.5:
            mods.append([a["pkg"], {"o": mo}])
        elif r < 0.6:
            mods.append([a["pkg"], None])
        w["mods"] = mods
        w["load"] = rng.choice([{"o": mo}, None, g_raise(rng)])
    elif fn == "pext":
        a["path"] = rng.choice([{"l": ["/d1/a"]}, {"l": []}, "s", None, {"o": g.obj()}])
        a["name"] = rng.choice(["a", "a.b", "q", "a.b.c"])
        mods = []
        if rng.random() < 0.6:
            m = g.obj()
            pi = g.obj()
            r = rng.random()
            if r < 0.7:
                g.attr(m, "__path__", {"o": pi})
            elif r < 0.85:
                # .__path__ raising: KeyError and AttributeError are caught (:310-316).
                g.attr(m, "__path__", {"r": ["KeyError", "key"]} if rng.random() < 0.5
                       else g_raise(rng))
            g.w["iters"].append([pi, rng.sample(["/d1", "/d2", 5, "/x"], rng.randint(0, 3))])
            mods.append(["a", {"o": m}])
        w["mods"] = mods
        for x in list(w["attrs"]):
            if x[1] == "find_spec":
                g.w["calls"].append([x[2]["o"], [rng.choice([None, g_raise(rng), g.spec("a")])]])
        for x in list(w["attrs"]):
            if x[1] == "submodule_search_locations" and isinstance(x[2], dict) and "o" in x[2]:
                g.w["iters"].append([x[2]["o"], rng.sample(["/d1/a", "/d2/a", "/x/a"],
                                                           rng.randint(0, 2))])
        w["files"] = [[p, rng.choice([["l1\n", "#c\n", "\n", "/e\n\n", "l2"], {"r": ["OSError", "no"]},
                                       ["/d1/a"]])]
                      for p in ["/d1/a.pkg", "/d2/a.pkg", "/d1/a.b.pkg", "/d2/q.pkg"] if rng.random() < 0.7]
    elif fn == "pres":
        a["strict"] = rng.random() < 0.4
        a["name"] = rng.choice(["a", "a.b", "a.b.c", "a:", "a:b", "a:b.c", "a.b:c", "a\n", "a:b\n",
                                "a.b\n", "1a", "a.1", "a..b", ":b", "a:b:c", "a:\n", "²", "a²",
                                "é.x", "_a:_b", "a.", "a:b.", "", "a b", "a\n\n", "a:1"])
        w["impmod"] = [[n, g.module() if rng.random() < 0.75 else g_raise(rng)]
                       for n in ["a", "a.b", "a.b.c", "é", "_a", "a²", "é.x", "a\n", "a.b\n"]
                       if rng.random() < 0.8]
        for m in w["impmod"]:
            if isinstance(m[1], dict) and "o" in m[1]:
                for at in ["b", "c", "_b", "x", "b\n"]:
                    if rng.random() < 0.5:
                        g.attr(m[1]["o"], at, rng.choice([g.module(), g_raise(rng), "v"]))
    return {"mod": "importsys", "fn": fn, "w": w, "a": a}


def run_pkg_ext(case):
    return run_runpy(case)


# --- py_compile ------------------------------------------------------------------------------

CODES = {"c1": b"x = 1\n", "c2": b"def f():\n    return 2\n"}
CODE_OBJ = {k: compile(v, "<x>", "exec") for k, v in CODES.items()}


def syntax_err(fname):
    try:
        compile(b"def(:\n", fname, "exec")
    except SyntaxError as e:
        return e


def gen_pyc(rng):
    fn = rng.choice(["ccomp", "ccomp", "ccomp", "cmain", "cmode"])
    w = {}
    file = rng.choice(["/s/m.py", "m.py", "/s/p.x.py", "/s/m"])
    tree = []
    for p in ["/c/m.pyc", "/s/__pycache__/m.cpython-315.pyc", "m.pyc", "/s/m.pyc", "/c",
              "/s/__pycache__", "/s/p.x.pyc"]:
        r = rng.random()
        if r < 0.15:
            tree.append([p, "link"])
        elif r < 0.3:
            tree.append([p, ["d"]])
        elif r < 0.5:
            tree.append([p, "file"])
    w["tree"] = tree
    w["env"] = rng.choice([None, "", "1700000000"])
    w["data"] = rng.choice([list(b"x"), {"r": ["FileNotFoundError", "nofile"]}, list(b"y\n")])
    sc = rng.random()
    w["stc"] = ("c1" if sc < 0.5 else "c2" if sc < 0.6 else
                rng.choice([{"r": ["SyntaxError", "bad"]}, {"r": ["SyntaxError", "str"]},
                            {"r": ["ValueError", "nul"]},
                            {"r": ["KeyboardInterrupt", "kb"]}, {"r": ["MyErr", "m"]}]))
    w["stats"] = [rng.choice([1700000000.75, -3.5, 2**33 + 0.5, 0.0]), rng.choice([5, 2**32 + 1])]
    w["hash"] = rng.choice([list(range(8)), list(range(3))])
    w["mode"] = rng.choice([0o644, 0o600])
    w["makedirs"] = rng.choice([None, {"r": ["FileExistsError", "exists"]},
                                {"r": ["PermissionError", "perm"]}])
    w["write"] = rng.choice([None, None, {"r": ["OSError", "disk"]}])
    a = {}
    if fn == "ccomp":
        a["file"] = file
        a["cfile"] = rng.choice([None, None, "/c/m.pyc", "m.pyc", "/s/m.pyc"])
        a["dfile"] = rng.choice([None, "", "shown.py"])
        a["doraise"] = rng.random() < 0.5
        a["optimize"] = rng.choice([-1, 0, 1, 2, -5])
        a["imode"] = rng.choice([None, 1, 2, 3, "other"])
        a["quiet"] = rng.choice([0, 1, 2, 3, -1])
    elif fn == "cmain":
        a["quiet"] = rng.random() < 0.4
        a["names"] = (["-"] if rng.random() < 0.3 else
                      rng.sample(["/s/m.py", "m.py", "/s/p.x.py", "/s/m"], rng.randint(1, 3)))
        a["stdin"] = "".join(rng.sample(["/s/m.py\n", "m.py\n", "/s/m\n\n", "/s/p.x.py"],
                                        rng.randint(0, 3)))
        a["tag"] = rng.choice(["cpython-315", None, ""])
    return {"mod": "importsys", "fn": fn, "w": w, "a": a}


class PL:
    """The SourceFileLoader py_compile makes."""

    def __init__(self, name, path):
        pass

    def get_data(self, path):
        LOG.append(["get_data", path])
        return bytes(res(W["data"]))

    def source_to_code(self, data, path, *, _optimize=-1):
        LOG.append(["source_to_code", list(data), path, _optimize])
        r = W["stc"]
        if isinstance(r, dict) and r["r"][0] == "SyntaxError":
            raise syntax_err(path if r["r"][1] == "bad" else "<string>")
        return CODE_OBJ[r] if isinstance(r, str) else res(r)

    def path_stats(self, path):
        LOG.append(["path_stats", path])
        return {"mtime": W["stats"][0], "size": W["stats"][1]}


def fake_cfs(path, optimization=KeyError):
    LOG.append(["cfs", path, "absent" if optimization is KeyError else optimization])
    d, _, b = path.rpartition("/")
    stem = b.rpartition(".")[0] or b
    tag = "" if optimization is KeyError or optimization == "" else f".opt-{optimization}"
    return (d + "/" if d else "") + "__pycache__/" + stem + ".cpython-315" + tag + ".pyc"


def run_pyc(case):
    w, a, fn = case["w"], case["a"], case["fn"]
    setup_world(w)
    err = io.StringIO()
    saved = {k: py_compile.__dict__[k] for k in ["os", "importlib"]}
    s_stderr, s_stdin, s_argv = sys.stderr, sys.stdin, list(sys.argv)
    s_tag = sys.implementation.cache_tag
    fake_os = types.SimpleNamespace(
        path=types.SimpleNamespace(islink=fake_islink, exists=fake_exists, isfile=fake_isfile,
                                   dirname=posixpath.dirname),
        makedirs=lambda d: (LOG.append(["makedirs", d]), res(w["makedirs"]))[0],
        environ={} if w["env"] is None else {"SOURCE_DATE_EPOCH": w["env"]})
    import importlib._bootstrap_external as be

    def sh(data):
        LOG.append(["source_hash", list(data)])
        return bytes(w["hash"])

    def wa(path, data, mode):
        LOG.append(["write", path, list(data), mode])
        res(w["write"])

    def cm(path):
        LOG.append(["calc_mode", path])
        return w["mode"]

    def dumps_tag(code):
        return code

    fake_il = types.SimpleNamespace(
        util=types.SimpleNamespace(cache_from_source=fake_cfs, source_hash=sh),
        machinery=types.SimpleNamespace(SourceFileLoader=PL),
        _bootstrap_external=types.SimpleNamespace(
            _code_to_timestamp_pyc=be._code_to_timestamp_pyc,
            _code_to_hash_pyc=be._code_to_hash_pyc, _calc_mode=cm, _write_atomic=wa))
    out = {}
    try:
        py_compile.os = fake_os
        py_compile.importlib = fake_il
        sys.stderr = err
        try:
            if fn == "ccomp":
                im = a["imode"]
                mode = (None if im is None else
                        py_compile.PycInvalidationMode(im) if isinstance(im, int) else im)
                out["res"] = {"ok": py_compile.compile(a["file"], a["cfile"], a["dfile"], a["doraise"],
                                                       a["optimize"], mode, a["quiet"])}
            elif fn == "cmode":
                out["res"] = {"ok": py_compile._get_default_invalidation_mode().value}
            else:
                sys.argv[:] = ["py_compile"] + (["-q"] if a["quiet"] else []) + a["names"]
                sys.stdin = io.StringIO(a["stdin"])
                sys.implementation.cache_tag = a["tag"]
                out["res"] = {"ok": py_compile.main()}
        except BaseException as e:
            out["res"] = enc_exc(e)
        out["log"] = list(LOG)
        out["err"] = err.getvalue()
    finally:
        py_compile.__dict__.update(saved)
        sys.stderr, sys.stdin = s_stderr, s_stdin
        sys.argv[:] = s_argv
        sys.implementation.cache_tag = s_tag
    return {"ok": out}


def gen_runpy_all(rng):
    r = rng.random()
    if r < 0.4:
        return gen_runpy(rng)
    if r < 0.8:
        return gen_pkg(rng)
    c = gen_pyc(rng)
    c["w"]["sxfmt"] = {f: "".join(traceback.format_exception_only(SyntaxError, syntax_err(f)))
                       for f in ["/s/m.py", "m.py", "/s/p.x.py", "/s/m", "shown.py", "<string>"]
                       + list(c["a"].get("names", [])) + c["a"].get("stdin", "").split("\n")}
    c["w"]["dumps"] = {k: list(marshal.dumps(v)) for k, v in CODE_OBJ.items()}
    return c


def run_runpy_all(case):
    if case["fn"] in ("ccomp", "cmain", "cmode"):
        return run_pyc(case)
    return run_runpy(case)
