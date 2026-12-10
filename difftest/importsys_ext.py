"""Differential-test cases for Lib/importlib/_bootstrap_external.py beyond the pyc and cache-path
functions (lean/PyLean/ImportSys/Ext*.lean), used by importsys_diff.py.

Every case replaces the module globals `_os`, `_io` and `sys` of importlib._bootstrap_external
by fakes that follow the case's script (no real file is touched), makes one call, and restores
them. Exceptions the fakes raise are `CLS('boom')`.
"""

import builtins
import types

import importlib._bootstrap_external as _be

EXCS = ["FileNotFoundError", "PermissionError", "NotADirectoryError", "FileExistsError",
        "OSError", "ValueError", "TypeError"]


def res(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": str(e)}


def boom(cls):
    return getattr(builtins, cls)("boom")


class Patch:
    """Temporarily replace attributes of importlib._bootstrap_external."""

    def __init__(self, **kw):
        self.kw = kw

    def __enter__(self):
        self.saved = {k: getattr(_be, k) for k in self.kw}
        for k, v in self.kw.items():
            setattr(_be, k, v)

    def __exit__(self, *a):
        for k, v in self.saved.items():
            setattr(_be, k, v)


def outcome(j):
    """A scripted outcome: a JSON value is returned; {"raise": CLS} raises CLS('boom')."""
    if isinstance(j, dict) and "raise" in j:
        raise boom(j["raise"])
    return j


# --- file-system helpers ---------------------------------------------------------------

PLATS = ["linux", "darwin", "win32", "cygwin", "ios", "tvos", "watchos", "emscripten", "wasi",
         "winx", "dar", "", "Win32", "freebsd14", "android", "cygwinx"]
PATHS = ["", "a", "/a", "a/b", "./a", ".//a", "./", ".", "/", "//a", "a/", "../a", ".a",
         "/a/b/", "é/b"]
MODES = [0o100644, 0o040755, 0o120777, 0o010000, 0, 0o170000, 0o107777, 2**40 + 0o100000,
         0o040000, 0o100000, 0o444, 0o200]


def g_outcome(rng, ok):
    return ok if rng.random() < 0.6 else {"raise": rng.choice(EXCS)}


def fake_os(case):
    """`stat` from the case's table (missing: FileNotFoundError), `getcwd` from `cwd`."""
    table = dict(case.get("stat", []))

    def stat(p):
        o = outcome(table.get(p, {"raise": "FileNotFoundError"}))
        return types.SimpleNamespace(st_mode=o, st_mtime=0)

    def getcwd():
        return outcome(case["cwd"])
    return types.SimpleNamespace(stat=stat, getcwd=getcwd)


def run_fs(case):
    fn = case["fn"]
    if fn == "relax":
        env = {(k.encode() if t == "b" else k): b"1" for t, k in case["env"]}
        fsys = types.SimpleNamespace(platform=case["plat"],
                                     flags=types.SimpleNamespace(ignore_environment=case["ig"]))
        with Patch(sys=fsys, _os=types.SimpleNamespace(environ=env)):
            return res(lambda: _be._make_relax_case()())
    if fn == "watomic":
        return run_watomic(case)
    with Patch(_os=fake_os(case)):
        p = case["path"]
        if fn == "isfile":
            return res(lambda: _be._path_isfile(p))
        if fn == "isdir":
            return res(lambda: _be._path_isdir(p))
        if fn == "ismode":
            return res(lambda: _be._path_is_mode_type(p, case["mode"]))
        if fn == "calcmode":
            return res(lambda: _be._calc_mode(p))
        if fn == "abspath":
            return res(lambda: _be._path_abspath(p))
    raise ValueError(fn)


def run_watomic(case):
    log = []
    path = case["path"]
    tmp = f"{path}.{id(path)}"

    def nm(p):
        return "<T>" if p == tmp else p

    def open_(p, flags, mode):
        log.append(["open", nm(p), flags, mode])
        outcome(case["open"])
        return 99

    class F:
        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

        def write(self, data):
            log.append(["write"])
            outcome(case["write"])

    def io_open(fd, m):
        assert fd == 99 and m == "wb"
        return F()

    def replace(a, b):
        log.append(["replace", nm(a), nm(b)])
        outcome(case["replace"])

    def unlink(a):
        log.append(["unlink", nm(a)])
        outcome(case["unlink"])

    fos = types.SimpleNamespace(open=open_, replace=replace, unlink=unlink,
                                O_EXCL=1, O_CREAT=2, O_WRONLY=4)
    with Patch(_os=fos, _io=types.SimpleNamespace(open=io_open)):
        if case["mode"] is None:
            r = res(lambda: _be._write_atomic(path, b"data"))
        else:
            r = res(lambda: _be._write_atomic(path, b"data", case["mode"]))
    return {"ok": [log, r]}


def gen_fs(rng):
    fn = rng.choice(["relax", "isfile", "isdir", "ismode", "calcmode", "abspath", "watomic"])
    c = {"mod": "importsys", "fn": fn}
    if fn == "relax":
        c["plat"] = rng.choice(PLATS)
        c["ig"] = rng.random() < 0.3
        c["env"] = [[rng.choice("sb"), rng.choice(["PYTHONCASEOK", "PYTHONCASEOKX", "X"])]
                    for _ in range(rng.randint(0, 2))]
        return c
    if fn == "watomic":
        c["path"] = rng.choice(PATHS[1:])
        c["mode"] = rng.choice([None, 0o644, 0o777, 0o7777, 0, 0o100755, 2**33 + 5])
        for k in ["open", "write", "replace", "unlink"]:
            c[k] = None if rng.random() < 0.65 else {"raise": rng.choice(EXCS)}
        return c
    c["path"] = rng.choice(PATHS)
    c["cwd"] = rng.choice(PATHS[1:]) if rng.random() < 0.8 else {"raise": rng.choice(EXCS)}
    keys = list({c["path"], c["cwd"] if isinstance(c["cwd"], str) else "a", rng.choice(PATHS)})
    c["stat"] = [[k, g_outcome(rng, rng.choice(MODES))] for k in keys if rng.random() < 0.8]
    if fn == "ismode":
        c["mode"] = rng.choice([0o100000, 0o040000, 0o120000, 0, 0o170000, 0o100644])
    return c


FS_FNS = {"relax", "isfile", "isdir", "ismode", "calcmode", "abspath", "watomic"}


# --- loaders -----------------------------------------------------------------------------

MAGIC = list(_be.MAGIC_NUMBER)


def res_n(thunk):
    """res, but an ImportError is reported under "ok" with its name, so the name is compared."""
    try:
        return {"ok": thunk()}
    except ImportError as e:
        return {"ok": {"raised": type(e).__name__, "msg": str(e), "name": e.name}}
    except Exception as e:  # noqa: BLE001
        return {"exc": type(e).__name__, "msg": str(e)}


def pyval(j):
    if isinstance(j, dict):
        if "ns" in j:
            return types.SimpleNamespace(parent=pyval(j["ns"]))
        return types.SimpleNamespace()
    return j


def attr_prop(key):
    def get(self):
        # the second read of `name` follows the script's "name2" (the _check_name message read)
        n = self._reads.get(key, 0)
        self._reads[key] = n + 1
        k = key + "2" if n >= 1 and key + "2" in self._s else key
        return pyval(outcome(self._s[k]))
    return property(get)


def mk_obj(base, script, **methods):
    """An instance of a fresh subclass of `base` whose `name`/`path` reads follow `script` and
    with the given methods."""
    ns = {k: attr_prop(k) for k in ("name", "path") if k in script}
    ns.update(methods)
    cls = type("L", (base,), ns)
    o = object.__new__(cls)
    o._s = script
    o._reads = {}
    return o


def run_load(case):
    fn = case["fn"]
    s = case
    if fn == "checkname":
        base = _be.FileLoader if s["ext"] is False else _be.ExtensionFileLoader
        o = mk_obj(base, {"name": s["name"], "name2": s["name2"], "path": s["path"]})
        if s["arg"] is None and s["omit"]:
            return res_n(lambda: o.get_filename())
        return res_n(lambda: o.get_filename(s["arg"]))
    if fn == "lbispkg":
        o = mk_obj(object, {}, get_filename=lambda self, n: outcome(s["fn_ret"]))
        return res(lambda: _be._LoaderBasics.is_package(o, s["fullname"]))
    if fn == "extispkg":
        o = mk_obj(object, {"path": s["path"]})
        with Patch(EXTENSION_SUFFIXES=s["sfx"]):
            return res(lambda: _be.ExtensionFileLoader.is_package(o, s["fullname"]))
    if fn == "lbexec":
        def get_code(self, n):
            r = outcome(s["code"])
            if r is None:
                return None
            return compile("x = 1" if r == "ok" else "raise ValueError('boom')", "<c>", "exec")
        o = mk_obj(object, {}, get_code=get_code)
        mcls = type("M", (), {"__name__": property(lambda self: pyval(outcome(s["mname"]))),
                              "__dict__": property(lambda self: (outcome(s["mdict"]), {})[1])})
        return res(lambda: _be._LoaderBasics.exec_module(o, mcls()))
    if fn == "pathstats":
        meths = {} if s["pm"] == "default" else {
            "path_mtime": lambda self, p: outcome(s["pm"])}
        o = mk_obj(_be.SourceLoader, {}, **meths)
        return res(lambda: _be.SourceLoader.path_stats(o, "p"))
    if fn == "sflpathstats":
        table = dict(s["stat"])

        def stat(p):
            m = outcome(table.get(p, {"raise": "FileNotFoundError"}))
            return types.SimpleNamespace(st_mode=0, st_mtime=m, st_size=7)
        with Patch(_os=types.SimpleNamespace(stat=stat)):
            return res(lambda: _be.SourceFileLoader.path_stats(object(), s["path"]))
    if fn == "cachebc":
        calls = []

        def set_data(self, path, data, **kw):
            calls.append([path, list(data), kw.get("_mode")])
            return outcome(s["sd"])
        o = mk_obj(object, {}, set_data=set_data)
        with Patch(_os=fake_os(s)):
            if s["sfl"]:
                r = res(lambda: _be.SourceFileLoader._cache_bytecode(o, s["sp"], s["bp"], b"d"))
            else:
                r = res(lambda: _be.SourceLoader._cache_bytecode(o, s["sp"], s["bp"], b"d"))
        return {"ok": [calls, r]}
    if fn == "setdata":
        return run_setdata(case)
    if fn == "getsource":
        o = mk_obj(object, {}, get_filename=lambda self, n: outcome(s["fn_ret"]),
                   get_data=lambda self, p: bytes(outcome(s["data"])))

        def decode(b):
            if b == b"bad":
                raise ValueError("boom-decode")
            return "decoded:" + b.hex()
        with Patch(decode_source=decode):
            return res_n(lambda: _be.SourceLoader.get_source(o, s["fullname"]))
    if fn == "slessgc":
        data = s["data"]

        def loads(b):
            if bytes(b) != bytes(data[16:]):
                raise AssertionError("loads-arg")
            r = outcome(s["loads"])
            return compile("", "orig", "exec") if r == "code" else 5
        o = mk_obj(object, {}, get_filename=lambda self, n: outcome(s["fn_ret"]),
                   get_data=lambda self, p: bytes(outcome(s["dret"])))
        with Patch(marshal=types.SimpleNamespace(loads=loads)):
            return res_n(lambda: _be.SourcelessFileLoader.get_code(o, s["fullname"]).co_filename)
    if fn == "fleq":
        classes = [_be.FileLoader, _be.ExtensionFileLoader, _be.SourceFileLoader,
                   _be.SourcelessFileLoader]
        a = classes[s["c1"]](pyval(s["n1"]), pyval(s["p1"]))
        for k, v in s["x1"]:
            setattr(a, k, pyval(v))
        if s["re"] is not None:
            type(a).__init__(a, pyval(s["re"][0]), pyval(s["re"][1]))
        b = classes[s["c2"]](pyval(s["n2"]), pyval(s["p2"]))
        for k, v in s["x2"]:
            setattr(b, k, pyval(v))
        return {"ok": [a == b, [[k, repr(v)] for k, v in vars(a).items()]]}
    if fn == "getdata":
        class CM:
            def __init__(self, tag):
                self.tag = tag

            def __enter__(self):
                return self

            def __exit__(self, *a):
                return False

            def read(self):
                return self.tag + b"|" + bytes(outcome(s["read"]))

        def open_code(p):
            return CM(b"O" + p.encode())

        def file_io(p, m):
            return CM(b"F" + repr(p).encode() + m.encode())
        sub = type("Sub", (_be.FileLoader,), {})
        cls = [_be.FileLoader, _be.SourceFileLoader, _be.SourcelessFileLoader,
               _be.ExtensionFileLoader, sub][s["cls"]]
        o = object.__new__(cls)
        path = {"s": "a/b", "b": b"a/b", "i": 3, "bad": BadStr()}[s["path"]]
        with Patch(_io=types.SimpleNamespace(open_code=open_code, FileIO=file_io)):
            return res(lambda: list(cls.get_data(o, path)))
    if fn == "flhash":
        o = mk_obj(_be.FileLoader if s["ext"] is False else _be.ExtensionFileLoader,
                   {"name": s["name"], "path": s["path"]})
        return res(lambda: type(o).__hash__(o))
    raise ValueError(fn)


class BadStr:
    def __str__(self):
        raise ValueError("boom-str")

    def __repr__(self):
        return "<Bad>"


def run_setdata(case):
    log = []
    path = case["path"]
    tmp = f"{path}.{id(path)}"
    table = dict(case["stat"])
    mk = dict(case["mkdir"])

    def nm(p):
        return "<T>" if p == tmp else p

    def stat(p):
        o = outcome(table.get(p, {"raise": "FileNotFoundError"}))
        return types.SimpleNamespace(st_mode=o)

    def mkdir(p):
        log.append(["mkdir", p])
        outcome(mk.get(p))

    def open_(p, flags, mode):
        log.append(["open", nm(p), flags, mode])
        outcome(case["open"])
        return 99

    class F:
        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

        def write(self, data):
            log.append(["write"])
            outcome(case["write"])

    def replace(a, b):
        log.append(["replace", nm(a), nm(b)])
        outcome(case["replace"])

    def unlink(a):
        log.append(["unlink", nm(a)])
        outcome(case["unlink"])

    fos = types.SimpleNamespace(stat=stat, getcwd=lambda: outcome(case["cwd"]), mkdir=mkdir,
                                open=open_, replace=replace, unlink=unlink,
                                O_EXCL=1, O_CREAT=2, O_WRONLY=4)
    with Patch(_os=fos, _io=types.SimpleNamespace(open=lambda fd, m: F())):
        r = res(lambda: _be.SourceFileLoader.set_data(object(), path, b"data",
                                                      _mode=case["mode"]))
    return {"ok": [log, r]}


VALS = ["m", "a.b", "", 0, 1, -1, 5, None, {"ns0": 1}, {"ns": "m"}, {"ns": 1}]
DIRS = ["", "a", "a/b", "a/b/c", "/a", "/a/b", "/a/b/c", "/", "//a", "a//b"]


def g_out(rng, ok, p=0.75, excs=None):
    return ok if rng.random() < p else {"raise": rng.choice(excs or EXCS)}


def gen_load(rng):
    fn = rng.choice(["checkname", "lbispkg", "extispkg", "lbexec", "pathstats", "sflpathstats",
                     "cachebc", "setdata", "setdata", "getsource", "slessgc", "slessgc", "fleq", "getdata",
                     "flhash"])
    c = {"mod": "importsys", "fn": fn}
    if fn == "checkname":
        c["ext"] = rng.random() < 0.5
        c["name"] = g_out(rng, rng.choice(VALS), 0.9, ["AttributeError", "ValueError"])
        c["name2"] = (c["name"] if rng.random() < 0.5 else
                      g_out(rng, rng.choice(VALS), 0.7, ["AttributeError", "ValueError"]))
        c["path"] = g_out(rng, rng.choice(["/a/b.py", "x", ""]), 0.9, ["AttributeError"])
        c["arg"] = rng.choice([None, None, "m", "a.b", "", "x", "0"])
        c["omit"] = rng.random() < 0.5
    elif fn == "lbispkg":
        fns = ["__init__.py", "__init__", "__init__.so", "__init__.a.b", "x/__init__.py",
               "/a/__init__.cpython-315.pyc", "a/__init__", "init.py", "__init__py", "a.py",
               "__init__.", ".__init__", "__init__/x.py", "a.__init__.py", "__INIT__.py", ""]
        c["fn_ret"] = g_out(rng, rng.choice(fns), 0.9, ["ImportError", "ValueError"])
        c["fullname"] = rng.choice(["a", "a.b", "__init__", "a.__init__", "__init__.a", "",
                                    ".__init__", "a.__init__x", "a.", "__init__."])
    elif fn == "extispkg":
        c["path"] = g_out(rng, rng.choice(["/a/__init__.so", "__init__.abi3.so", "a/__init__",
                                            "/a/b.so", "__init__.cpython-315-x86_64-linux-gnu.so",
                                            "/__init__.so/x", ""]), 0.9, ["AttributeError"])
        c["sfx"] = rng.choice([[".so"], [".cpython-315-x86_64-linux-gnu.so", ".abi3.so", ".so"],
                               [], [""], [".abi3.so"]])
        c["fullname"] = rng.choice(["a", "a.__init__", ""])
    elif fn == "lbexec":
        c["mname"] = g_out(rng, rng.choice(VALS), 0.85, ["AttributeError"])
        c["code"] = g_out(rng, rng.choice([None, "ok", "raise"]), 0.85, ["ImportError", "OSError"])
        c["mdict"] = g_out(rng, 0, 0.8, ["AttributeError", "TypeError"])
    elif fn == "pathstats":
        c["pm"] = rng.choice(["default", 5, -1, 2**70, {"raise": "OSError"},
                              {"raise": "ValueError"}])
    elif fn == "sflpathstats":
        c["path"] = rng.choice(DIRS)
        c["stat"] = ([[c["path"], g_out(rng, rng.choice([0, 5, -3, 2**40]))]]
                     if rng.random() < 0.8 else [])
    elif fn == "cachebc":
        c["sfl"] = rng.random() < 0.6
        c["sp"] = rng.choice(["a.py", "/x/a.py"])
        c["bp"] = rng.choice(["__pycache__/a.pyc", "/x/b.pyc"])
        c["sd"] = g_out(rng, rng.choice([None, 1, "r"]), 0.8)
        c["cwd"] = "/"
        c["stat"] = [[c["sp"], g_out(rng, rng.choice(MODES))]] if rng.random() < 0.8 else []
    elif fn == "setdata":
        d = rng.choice(DIRS)
        c["path"] = (d + "/" if d else "") + rng.choice(["f.pyc", "g"])
        c["mode"] = rng.choice([0o644, 0o666, 0o7777, 0o100755])
        c["cwd"] = "/"
        prefixes = sorted({c["path"][:i] for i in range(len(c["path"]) + 1)} | set(DIRS))
        c["stat"] = [[p, g_out(rng, rng.choice([0o040755, 0o100644, 0o040000]), 0.85)]
                     for p in prefixes if rng.random() < 0.35]
        c["mkdir"] = [[p, {"raise": rng.choice(EXCS)}] for p in prefixes if rng.random() < 0.2]
        for k in ["open", "write", "replace", "unlink"]:
            c[k] = None if rng.random() < 0.75 else {"raise": rng.choice(EXCS)}
    elif fn == "getsource":
        c["fn_ret"] = g_out(rng, rng.choice(["a.py", "/x/b.py"]), 0.9, ["ImportError"])
        c["data"] = g_out(rng, rng.choice([[], [104, 105], list(b"bad"), [255]]), 0.7)
        c["fullname"] = rng.choice(["m", "a.b"])
    elif fn == "slessgc":
        c["fn_ret"] = g_out(rng, rng.choice(["a.pyc", "/x/b.pyc"]), 0.9, ["ImportError"])
        r = rng.random()
        if r < 0.5:
            d = MAGIC + [rng.choice([0, 1, 2, 3, 4, 255]), 0, 0, 0] + [
                rng.randrange(256) for _ in range(rng.randint(0, 14))]
        elif r < 0.7:
            d = MAGIC[:rng.randint(0, 4)] + [rng.randrange(256) for _ in range(rng.randint(0, 18))]
        else:
            d = MAGIC + [0] * rng.randint(0, 20)
        c["data"] = d
        c["dret"] = g_out(rng, d, 0.9, ["OSError", "ValueError"])
        c["loads"] = g_out(rng, rng.choice(["code", "other"]), 0.8, ["ValueError", "EOFError"])
        c["fullname"] = rng.choice(["m", "a.b"])
    elif fn == "fleq":
        c["c1"], c["c2"] = rng.randrange(4), rng.randrange(4)
        if rng.random() < 0.5:
            c["c2"] = c["c1"]
        c["n1"], c["p1"] = rng.choice(VALS), rng.choice(VALS)
        c["n2"] = c["n1"] if rng.random() < 0.5 else rng.choice(VALS)
        c["p2"] = c["p1"] if rng.random() < 0.5 else rng.choice(VALS)
        keys = ["x", "name", "path", "y"]
        c["x1"] = [[rng.choice(keys), rng.choice(VALS)] for _ in range(rng.choice([0, 0, 1, 2]))]
        c["x2"] = [[rng.choice(keys), rng.choice(VALS)] for _ in range(rng.choice([0, 0, 1, 2]))]
        c["re"] = None if rng.random() < 0.7 else [rng.choice(VALS), rng.choice(VALS)]
    elif fn == "getdata":
        c["cls"] = rng.randrange(5)
        c["path"] = rng.choice(["s", "b", "i", "bad"])
        c["read"] = g_out(rng, [1, 2], 0.8, ["OSError", "ValueError"])
    else:
        c["ext"] = rng.random() < 0.5
        hv = [0, 1, -1, 5, -7, 2**40, {"ns0": 1}]
        c["name"] = g_out(rng, rng.choice(hv), 0.9, ["AttributeError"])
        c["path"] = g_out(rng, rng.choice(hv), 0.9, ["AttributeError"])
    return c


LOAD_FNS = {"checkname", "lbispkg", "extispkg", "lbexec", "pathstats", "sflpathstats",
            "cachebc", "setdata", "getsource", "slessgc", "fleq", "flhash", "getdata"}

# --- PathFinder, NamespacePath -------------------------------------------------------------

import importlib.metadata as _md
import warnings

import importlib._bootstrap as _bs


class Ld:
    def __init__(self, i):
        self.i = i


class Finder:
    def __init__(self, i, script):
        self.i = i
        self.script = script
        inval = script.get("inval")
        if inval is not None:
            def invalidate_caches():
                if inval == "pop":
                    _be.sys.path_importer_cache.pop("/a", None)
                else:
                    outcome(inval)
            self.invalidate_caches = invalidate_caches

        disc = script.get("disc")
        if disc == "falsy":
            self.discover = 0
        elif isinstance(disc, dict) and "raise" in disc:
            raise_cls = disc["raise"]
            self._disc_raise = raise_cls
        elif isinstance(disc, dict):
            def discover(parent):
                for it in disc["items"]:
                    yield it + 1000 * (0 if parent is None else parent.pid)
                if disc["end"] is not None:
                    outcome(disc["end"])
            self.discover = discover

    def __getattribute__(self, k):
        if k == "discover" and "_disc_raise" in object.__getattribute__(self, "__dict__"):
            raise boom(object.__getattribute__(self, "_disc_raise"))
        return object.__getattribute__(self, k)

    def find_spec(self, fullname, target=None):
        return mk_spec(fullname, outcome(self.script.get("spec")))


def mk_spec(fullname, j):
    if j is None:
        return None
    sp = _bs.ModuleSpec(fullname, None if j["loader"] is None else Ld(j["loader"]), origin="o")
    sp.submodule_search_locations = None if j["ssl"] is None else list(j["ssl"])
    return sp


def enc_spec(sp):
    if sp is None:
        return None
    ssl = sp.submodule_search_locations
    if isinstance(ssl, _be.NamespacePath):
        return {"ns": sp.name, "origin": sp.origin, "np": enc_np(ssl)}
    return {"found": {"name": sp.name, "loader": None if sp.loader is None else sp.loader.i,
                      "ssl": None if ssl is None else list(ssl), "origin": sp.origin}}


def enc_np(np):
    return {"name": np._name, "path": list(np._path), "last": list(np._last_parent_path),
            "le": np._last_epoch}


_CTX = {}


def py_patharg(case, p):
    if isinstance(p, dict):
        return _CTX["heap"][p["nsid"]]
    return p


def run_pf(case):
    fsys = types.ModuleType("sys")
    finders = {}

    def finder(i):
        if i is None:
            return None
        if i not in finders:
            finders[i] = Finder(i, case["finders"].get(str(i), {}))
        return finders[i]

    def mk_hook(h):
        script = case["hooks_s"].get(str(h), {})

        def hook(path):
            if script.get("poke"):
                fsys.path_importer_cache["/poke"] = None
            return finder(outcome(script.get("paths", {}).get(path, {"raise": "ImportError"})))
        hook.h = h
        return hook
    fsys.path_hooks = None if case["hooks"] is None else [mk_hook(h) for h in case["hooks"]]
    fsys.path_importer_cache = {k: finder(v) for k, v in case["cache"]}
    fsys.path = list(case["syspath"])

    def script_pf(script):
        def pf(name, parent_path):
            o = script[len(parent_path) % len(script)]
            if isinstance(o, dict) and o.get("bump"):
                _be.NamespacePath._epoch += 1
            return mk_spec(name, outcome(o["r"] if isinstance(o, dict) and "r" in o else o))
        return pf
    # heap NamespacePath objects (namespace packages' __path__), built field by field
    heap = {}
    for k, d in case["nps"]:
        np = object.__new__(_be.NamespacePath)
        np._name = d["name"]
        np._path = list(d["path"])
        np._last_parent_path = tuple(d["last"])
        np._last_epoch = d["le"]
        np._path_finder = (_be.PathFinder._get_spec if d["finder"] is None
                           else script_pf(case["upf"][str(d["finder"])]))
        heap[k] = np

    def mk_mod(k, v):
        m = types.ModuleType(k)
        if "nsid" in v:
            m.__path__ = heap[v["nsid"]]
        elif v["path"] is not None:
            m.__path__ = list(v["path"])
        return m
    _CTX["mk_mod"] = mk_mod
    _CTX["heap"] = heap
    mods = {"sys": fsys}
    for k, v in case["mods"]:
        mods[k] = None if v is None else mk_mod(k, v)
    fsys.modules = mods
    saved_epoch = _be.NamespacePath._epoch
    saved_inval = _md.MetadataPathFinder.__dict__["invalidate_caches"]
    _be.NamespacePath._epoch = case["epoch"]
    _md.MetadataPathFinder.invalidate_caches = classmethod(lambda cls: outcome(case["meta"]))
    fos = types.SimpleNamespace(getcwd=lambda: outcome(case["cwd"]))
    try:
        with Patch(sys=fsys, _os=fos), warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always")
            if case.get("warnerr"):
                warnings.simplefilter("error", ImportWarning)
            r = run_pf_call(case, fsys)
            warns = [str(x.message) for x in w if x.category is ImportWarning]
        cache = [[k, None if v is None else v.i] for k, v in fsys.path_importer_cache.items()]
        hp = [[k, enc_np(np)] for k, np in heap.items()]
        return {"ok": [r, cache, warns, _be.NamespacePath._epoch, hp]}
    finally:
        _be.NamespacePath._epoch = saved_epoch
        _md.MetadataPathFinder.invalidate_caches = saved_inval


def fid(f):
    return None if f is None else f.i


def run_pf_call(case, fsys):
    fn = case["fn"]
    PF = _be.PathFinder
    if fn == "pfind":
        return res_n(lambda: enc_spec(PF.find_spec(case["fullname"], py_patharg(case, case["path"]))))
    if fn == "phooks":
        return res_n(lambda: fid(PF._path_hooks(case["arg"])))
    if fn == "pcache":
        return res_n(lambda: fid(PF._path_importer_cache(case["arg"])))
    if fn == "pinval":
        return res_n(lambda: PF.invalidate_caches())
    if fn == "np":
        script = case["pf"]

        def pf(name, parent_path):
            o = script[len(parent_path) % len(script)]
            if isinstance(o, dict) and o.get("bump"):
                _be.NamespacePath._epoch += 1
            return mk_spec(name, outcome(o["r"] if isinstance(o, dict) and "r" in o else o))
        holder = []
        r0 = res_n(lambda: holder.append(_be.NamespacePath(case["name"], list(case["path"]), pf)))
        if not holder:
            return r0
        np = holder[0]
        out = []
        for op in case["ops"]:
            k = op[0]
            if k == "iter":
                # one __iter__ call: list(np) would also call __len__ (a second recalculation)
                out.append(res_n(lambda: list(iter(np))))
            elif k == "len":
                out.append(res_n(lambda: len(np)))
            elif k == "get":
                out.append(res_n(lambda: np[op[1]]))
            elif k == "contains":
                out.append(res_n(lambda: op[1] in np))
            elif k == "set":
                def st():
                    np[op[1]] = op[2]
                out.append(res_n(st))
            elif k == "append":
                np.append(op[1])
                out.append({"ok": None})
            elif k == "repr":
                out.append({"ok": repr(np)})
            elif k == "bump":
                _be.NamespacePath._epoch += 1
                out.append({"ok": None})
            elif k == "mod":
                if op[2] == "del":
                    fsys.modules.pop(op[1], None)
                elif op[2] is None:
                    fsys.modules[op[1]] = None
                elif isinstance(op[2], dict):
                    fsys.modules[op[1]] = _CTX["mk_mod"](op[1], op[2])
                else:
                    m = types.ModuleType(op[1])
                    m.__path__ = list(op[2])
                    fsys.modules[op[1]] = m
                out.append({"ok": None})
            elif k == "syspath":
                fsys.path = list(op[1])
                out.append({"ok": None})
        return {"ok": [out, enc_np(np)]}
    if fn == "nsl":
        script = case["pf"]

        def pf(name, parent_path):
            return mk_spec(name, outcome(script[len(parent_path) % len(script)]))
        import importlib.readers as _rd
        saved = _rd.NamespaceReader
        holder = []

        def reader(p):
            outcome(case["rd"])
            return {"np": enc_np(p), "same": p is holder[0]._path, "cls": type(p).__name__}
        _rd.NamespaceReader = reader
        try:
            r0 = res_n(lambda: holder.append(_be.NamespaceLoader(case["name"], list(case["path"]),
                                                                 pf)))
            if not holder:
                return r0
            return res_n(lambda: holder[0].get_resource_reader(case["module"]))
        finally:
            _rd.NamespaceReader = saved
    if fn == "pdisc":
        pj = case["parent"]
        parent = None
        if pj is not None:
            reads = []

            class Parent:
                pid = 1

                @property
                def submodule_search_locations(self):
                    v = outcome(pj["ssl"][len(reads)])
                    reads.append(1)
                    return v

                def __str__(self):
                    return outcome(pj["str"])
            parent = Parent()
        out = []

        def run():
            for x in _be.PathFinder.discover(parent):
                out.append(x)
        r = res_n(run)
        return [out, r]
    raise ValueError(fn)


PENTS = ["/a", "/b", "rel", "", "/a/b", 3, "/c"]
NAMES = ["m", "p.m", "p.q.m", "sys.m", "q.m"]


def g_plist(rng, n=3):
    return [rng.choice(PENTS) for _ in range(rng.randint(0, n))]


def g_specj(rng):
    r = rng.random()
    if r < 0.25:
        return None
    if r < 0.35:
        return {"raise": rng.choice(["ValueError", "ImportError", "AttributeError"])}
    return {"loader": rng.choice([None, None, 1, 2]),
            "ssl": None if rng.random() < 0.2 else [rng.choice(["/n1", "/n2", "/a"])
                                                     for _ in range(rng.randint(0, 2))]}


def gen_pf(rng):
    fn = rng.choice(["pfind", "pfind", "pfind", "phooks", "pcache", "pcache", "pinval", "np",
                     "np", "np", "nsl", "nsl", "pdisc", "pdisc", "pdisc"])
    c = {"mod": "importsys", "fn": fn}
    r = rng.random()
    c["hooks"] = None if r < 0.08 else [] if r < 0.15 else [rng.randrange(3)
                                                            for _ in range(rng.randint(1, 3))]
    c["hooks_s"] = {str(h): {"poke": rng.random() < 0.15,
                             "paths": {p: rng.choice([None, 10, 11, {"raise": "ImportError"},
                                                      {"raise": "ModuleNotFoundError"},
                                                      {"raise": "ValueError"}])
                                       for p in ["/a", "/b", "rel", "/cwd", "/a/b", "/c"]
                                       if rng.random() < 0.6}}
                    for h in range(3)}
    keys = [k for k in ["/a", "/b", "rel", "/cwd", "", "/c"] if rng.random() < 0.3]
    c["cache"] = [[k, rng.choice([None, 10, 11, 12])] for k in keys]
    c["finders"] = {str(f): {"spec": g_specj(rng),
                             "inval": rng.choice([None, None, "ok", "pop", {"raise": "ValueError"}]),
                             "disc": rng.choice([None, "falsy", {"raise": "ValueError"},
                                                 {"raise": "AttributeError"},
                                                 {"items": [], "end": None},
                                                 {"items": [f, f + 1], "end": None},
                                                 {"items": [f], "end": {"raise": "OSError"}}])}
                    for f in (10, 11, 12)}
    c["syspath"] = g_plist(rng, 4)
    # heap NamespacePaths: 0 'p' and 2 'q' are top-level, 1 'p.q' has parent 'p'; 'p' only ever
    # refers to 0 or 2, so parent chains are acyclic
    c["upf"] = {str(f): [g_specj(rng) for _ in range(rng.randint(1, 2))] for f in (0, 1)}
    c["nps"] = [[k, {"name": nm, "path": g_plist(rng, 2),
                     "last": g_plist(rng, 2) if rng.random() < 0.5 else [],
                     "le": rng.randrange(3), "finder": rng.choice([None, None, 0, 1])}]
                for k, nm in [(0, "p"), (1, "p.q"), (2, "q")]]

    def g_mod(k):
        r = rng.random()
        if r < 0.3:
            return {"nsid": rng.choice([0, 2] if k == "p" else [0, 1, 2])}
        return rng.choice([None, {"path": None}, {"path": g_plist(rng)}])
    c["mods"] = [[k, g_mod(k)] for k in ["p", "p.q", "q"] if rng.random() < 0.7]
    c["warnerr"] = rng.random() < 0.3
    c["epoch"] = rng.randrange(3)
    c["cwd"] = "/cwd" if rng.random() < 0.8 else {"raise": rng.choice(
        ["FileNotFoundError", "PermissionError", "OSError", "ValueError"])}
    c["meta"] = None if rng.random() < 0.85 else {"raise": "ValueError"}
    if fn == "pfind":
        c["fullname"] = rng.choice(NAMES)
        r = rng.random()
        c["path"] = (None if r < 0.4 else {"nsid": rng.randrange(3)} if r < 0.6
                     else g_plist(rng, 4))
    elif fn in ("phooks", "pcache"):
        c["arg"] = rng.choice(["/a", "/b", "rel", "", "/c", "/cwd"])
    elif fn == "np":
        c["name"] = rng.choice(NAMES)
        c["path"] = g_plist(rng)
        c["pf"] = []
        for _ in range(rng.randint(1, 3)):
            o = g_specj(rng)
            if rng.random() < 0.2:
                o = {"r": o, "bump": True}
            c["pf"].append(o)
        ops = []
        for _ in range(rng.randint(0, 6)):
            k = rng.choice(["iter", "len", "get", "contains", "set", "append", "repr", "bump",
                            "mod", "syspath"])
            if k == "get":
                ops.append([k, rng.choice([0, 1, -1, 2, -3])])
            elif k == "contains":
                ops.append([k, rng.choice(PENTS + ["/n1"])])
            elif k == "set":
                ops.append([k, rng.choice([0, 1, -1, 3]), rng.choice(PENTS)])
            elif k == "append":
                ops.append([k, rng.choice(PENTS)])
            elif k == "mod":
                mk = rng.choice(["p", "p.q", "q"])
                ops.append([k, mk, rng.choice([None, "del", g_plist(rng),
                                               {"nsid": rng.choice([0, 2] if mk == "p"
                                                                   else [0, 1, 2])}])])
            elif k == "syspath":
                ops.append([k, g_plist(rng)])
            else:
                ops.append([k])
        c["ops"] = ops
    elif fn == "nsl":
        c["name"] = rng.choice(NAMES)
        c["path"] = g_plist(rng)
        c["pf"] = [g_specj(rng) for _ in range(rng.randint(1, 2))]
        c["rd"] = None if rng.random() < 0.8 else {"raise": "ValueError"}
        c["module"] = rng.choice([None, "m", 5])
    elif fn == "pdisc":
        r = rng.random()
        if r < 0.5:
            c["parent"] = None
            vals = c["syspath"]
        else:
            l1 = g_plist(rng, 4)
            c["parent"] = {"ssl": [rng.choice([None, g_plist(rng), g_plist(rng),
                                               {"raise": "ValueError"}]),
                                   rng.choice([l1, l1, l1, None, {"raise": "LookupError"}])],
                           "str": "P" if rng.random() < 0.8 else {"raise": "RuntimeError"}}
            vals = l1
        c["order"] = list(set(vals))
    return c


PF_FNS = {"pfind", "phooks", "pcache", "pinval", "np", "nsl", "pdisc"}

# --- _bless_my_loader ---------------------------------------------------------------------


class BadBool:
    def __init__(self, cls):
        self.cls = cls

    def __bool__(self):
        raise boom(self.cls)


def truth(j):
    """A scripted == / != result: a bool, {"raise": C} raises, {"badbool": C} returns an object
    whose __bool__ raises."""
    if isinstance(j, dict) and "badbool" in j:
        return BadBool(j["badbool"])
    return outcome(j)


class BObj:
    def __init__(self, i, script, table):
        self.i, self.s, self.t = i, script, table

    @property
    def loader(self):
        r = outcome(self.s["loader"])
        return None if r is None else self.t[r]

    def __eq__(self, other):
        if other is None:
            return truth(self.s["eqn"])
        if isinstance(other, str):
            return truth(self.s["eqmain"])
        if type(other) is object:
            return truth(self.s["eqm"])
        raise AssertionError("unexpected ==")

    def __ne__(self, other):
        return truth(self.s["ne"].get(str(other.i), True))

    __hash__ = object.__hash__


def run_bless(case):
    table = {}
    for k, sc in case["objs"].items():
        table[int(k)] = BObj(int(k), sc, table)

    def ent(v):
        return None if v is None else table[v]
    if case["isdict"]:
        g = {}
        if case["loader"] != "absent":
            g["__loader__"] = ent(case["loader"])
        if case["spec"] != "absent":
            g["__spec__"] = ent(case["spec"])
        n = case["name"]
        if n != "absent":
            g["__name__"] = n if isinstance(n, str) else BObj(99, {"eqmain": n["obj"]}, table)
    else:
        g = types.SimpleNamespace()
    import warnings
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        if case["warnerr"]:
            warnings.simplefilter("error", DeprecationWarning)

        def go():
            r = _be._bless_my_loader(g)
            return None if r is None else "missing" if type(r) is object else r.i
        r = res(go)
        ws = [str(x.message) for x in w if x.category is DeprecationWarning]
    return {"ok": [ws, r]}


def gen_bless(rng):
    def tv():
        r = rng.random()
        if r < 0.8:
            return rng.random() < 0.3
        return {"raise": "ValueError"} if r < 0.9 else {"badbool": "TypeError"}
    ids = [0, 1, 2]
    objs = {}
    for i in ids:
        r = rng.random()
        ld = (rng.choice([None, 0, 1, 2]) if r < 0.75 else
              {"raise": rng.choice(["AttributeError", "ValueError"])})
        objs[str(i)] = {"loader": ld, "eqm": tv(), "eqn": tv(),
                        "ne": {str(j): tv() if rng.random() < 0.7 else rng.random() < 0.5
                               for j in ids}}
    ent = lambda: rng.choice(["absent", None, 0, 1, 2])
    r = rng.random()
    name = ("absent" if r < 0.3 else rng.choice(["__main__", "m", ""]) if r < 0.8
            else {"obj": tv()})
    return {"mod": "importsys", "fn": "bless", "isdict": rng.random() < 0.93,
            "loader": ent(), "spec": ent(), "name": name, "objs": objs,
            "warnerr": rng.random() < 0.25}


# --- FileFinder -----------------------------------------------------------------------------


class SpecTag:
    def __init__(self, v):
        self.v = v


def run_ff(case):
    state = {"stat": case["stat"], "ls": case["ls"]}

    def look(tbl, p):
        for k, v in tbl:
            if k == p:
                return outcome(v)
        raise FileNotFoundError("boom")

    def stat(p):
        v = look(state["stat"], p)
        return types.SimpleNamespace(st_mode=v["mode"], st_mtime=v["mtime"])

    def getcwd():
        return outcome(state["ls"]["__cwd"])

    def listdir(p):
        return list(look(state["ls"]["t"], p))
    gst = case["gs"]

    cur = {"name": None}

    def get_spec(cls, fullname, path, smsl, target):
        v = look(gst, path)
        if v is None:
            return None
        if fullname != cur["name"]:
            return SpecTag(999)
        if smsl is not None and smsl != [path.rpartition("/")[0]]:
            return SpecTag(-999)
        return SpecTag(cls * 2 + (0 if smsl is None else 1) + 100 * (target or 0))

    def enc_ff(f):
        return {"path": f.path, "mtime": f._path_mtime, "cache": sorted(set(f._path_cache)),
                "relaxed": sorted(set(f._relaxed_path_cache)),
                "loaders": [[sf, c] for sf, c in f._loaders], "repr": repr(f)}

    def enc_res(r):
        if r is None:
            return None
        if isinstance(r, SpecTag):
            return {"spec": r.v}
        if r is None or r.__class__.__name__ == "ModuleSpec" and r.loader is None:
            return {"ns": r.submodule_search_locations[0]}
        raise AssertionError(r)
    FF = _be.FileFinder
    ff = None
    out = []
    with Patch(_os=types.SimpleNamespace(stat=stat, getcwd=getcwd, listdir=listdir),
               sys=types.SimpleNamespace(platform=case["plat"]),
               _relax_case=lambda: case["relax"]):
        for op in case["ops"]:
            k = op[0]
            if k == "init":
                try:
                    f = FF(op[1], *[tuple(d) for d in op[2]])
                    f._get_spec = get_spec
                    ff = f
                    out.append({"ok": enc_ff(f)})
                except Exception as e:  # noqa: BLE001
                    out.append(res_n(lambda: (_ for _ in ()).throw(e)))
            elif k == "hook":
                try:
                    f = FF.path_hook(*[tuple(d) for d in op[2]])(op[1])
                    f._get_spec = get_spec
                    ff = f
                    out.append({"ok": enc_ff(f)})
                except Exception as e:  # noqa: BLE001
                    out.append({"ok": {"raised": type(e).__name__, "msg": str(e),
                                       "path": getattr(e, "path", None)}})
            elif k == "find" and ff is not None:
                cur["name"] = op[1]
                r = res_n(lambda: enc_res(ff.find_spec(op[1]) if len(op) < 3 else
                                          ff.find_spec(op[1], op[2])))
                out.append([r, enc_ff(ff)])
            elif k == "inval" and ff is not None:
                ff.invalidate_caches()
                out.append({"ok": enc_ff(ff)})
            elif k == "setls":
                state["ls"] = op[1]
                out.append({"ok": None})
            elif k == "setstat":
                state["stat"] = op[1]
                out.append({"ok": None})
            else:
                out.append(None)
    return {"ok": out}


FF_NAMES = ["m.py", "p", "M.PY", "q.so", "p.Py", "x.pyc", "__init__.py", "r", "a.b.py"]
FF_PATHS = ["/d/m.py", "/d/p", "/d/p/__init__.py", "/d/q.so", "/d/x.pyc", "/d/r", "/d/M.PY",
            "/d/p/__init__.so", "/cwd", "/cwd/m.py", "/d", "/d/r/__init__.py", "/d/a.b.py"]


def gen_ff(rng):
    def g_stat():
        t = [[p, {"mode": rng.choice([0o100644, 0o040755, 0o100644, 0o120777]),
                  "mtime": rng.choice([0, 1, 5, -1])} if rng.random() < 0.9 else
              {"raise": rng.choice(["PermissionError", "ValueError"])}]
             for p in FF_PATHS if rng.random() < 0.6]
        return t

    def g_ls():
        t = [[p, sorted(rng.sample(FF_NAMES, rng.randint(0, 5))) if rng.random() < 0.8 else
              {"raise": rng.choice(["FileNotFoundError", "PermissionError", "NotADirectoryError",
                                    "OSError", "ValueError"])}]
             for p in ["/d", "/cwd", "/d/p"] if rng.random() < 0.8]
        r = rng.random()
        cwd = ("/cwd" if r < 0.75 else "" if r < 0.85 else
               {"raise": rng.choice(["FileNotFoundError", "PermissionError", "NotADirectoryError",
                                     "OSError", "ValueError"])})
        return {"t": t, "__cwd": cwd}

    def g_details():
        pool = [[1, [".py"]], [2, [".so", ".pyc"]], [3, []], [4, [".PY"]], [1, [".pyc"]]]
        return [rng.choice(pool) for _ in range(rng.randint(0, 3))]
    ops = [[rng.choice(["init", "hook"]), rng.choice(["/d", "", ".", "d", "/d/m.py", "/cwd"]),
            g_details()]]
    for _ in range(rng.randint(1, 6)):
        k = rng.choice(["find", "find", "find", "inval", "setls", "setstat", "init"])
        if k == "find":
            fop = [k, rng.choice(["m", "a.m", "p", "M", "q", "x.p", "r", "x", "a.b"])]
            if rng.random() < 0.5:
                fop.append(rng.choice([None, 3, 7]))
            ops.append(fop)
        elif k == "setls":
            ops.append([k, g_ls()])
        elif k == "setstat":
            ops.append([k, g_stat()])
        elif k == "init":
            ops.append([rng.choice(["init", "hook"]), rng.choice(["/d", "", "/cwd"]), g_details()])
        else:
            ops.append([k])
    gs = [[p, None if rng.random() < 0.2 else {"raise": "ValueError"} if rng.random() < 0.1 else 1]
          for p in FF_PATHS]
    return {"mod": "importsys", "fn": "ff", "plat": rng.choice(["linux", "darwin", "win32",
                                                                  "cygwin", "freebsd"]),
            "relax": rng.random() < 0.3, "stat": g_stat(), "ls": g_ls(), "gs": gs, "ops": ops}


BLESS_FNS = {"bless", "ff"}

EXT_FNS = FS_FNS | LOAD_FNS | PF_FNS | BLESS_FNS


def run_ext(case):
    if case["fn"] in FS_FNS:
        return run_fs(case)
    if case["fn"] in LOAD_FNS:
        return run_load(case)
    if case["fn"] in PF_FNS:
        return run_pf(case)
    if case["fn"] == "ff":
        return run_ff(case)
    if case["fn"] in BLESS_FNS:
        return run_bless(case)
    raise ValueError(case["fn"])


def gen_ext(rng):
    r = rng.random()
    if r < 0.2:
        return gen_fs(rng)
    if r < 0.5:
        return gen_load(rng)
    if r < 0.6:
        return gen_bless(rng) if rng.random() < 0.5 else gen_ff(rng)
    return gen_pf(rng)
