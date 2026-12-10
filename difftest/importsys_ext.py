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
    return property(lambda self: pyval(outcome(self._s[key])))


def mk_obj(base, script, **methods):
    """An instance of a fresh subclass of `base` whose `name`/`path` reads follow `script` and
    with the given methods."""
    ns = {k: attr_prop(k) for k in ("name", "path") if k in script}
    ns.update(methods)
    cls = type("L", (base,), ns)
    o = object.__new__(cls)
    o._s = script
    return o


def run_load(case):
    fn = case["fn"]
    s = case
    if fn == "checkname":
        base = _be.FileLoader if s["ext"] is False else _be.ExtensionFileLoader
        o = mk_obj(base, {"name": s["name"], "path": s["path"]})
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
        b = classes[s["c2"]](pyval(s["n2"]), pyval(s["p2"]))
        return res(lambda: a == b)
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

EXT_FNS = FS_FNS | LOAD_FNS


def run_ext(case):
    if case["fn"] in FS_FNS:
        return run_fs(case)
    if case["fn"] in LOAD_FNS:
        return run_load(case)
    raise ValueError(case["fn"])


def gen_ext(rng):
    if rng.random() < 0.3:
        return gen_fs(rng)
    return gen_load(rng)
