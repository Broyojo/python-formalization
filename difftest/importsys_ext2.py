"""Differential-test cases for SourceLoader.get_code/source_to_code and the other
Lib/importlib/_bootstrap_external.py rows of lean/PyLean/ImportSys/ExtGetCode*.lean and
ExtMisc*.lean, used by importsys_diff.py.

Every case replaces module globals of importlib._bootstrap_external (or the methods of a fresh
loader object) by fakes that follow the case's script, makes one call, and restores them.
Exceptions the fakes raise are `CLS('boom')`.
"""

import types

import _imp
import importlib._bootstrap_external as _be

from importsys_ext import MAGIC, Patch, outcome, res, res_n


def g_out(rng, ok, p, excs):
    return ok if rng.random() < p else {"raise": rng.choice(excs)}


# --- SourceLoader.get_code ---------------------------------------------------------------

SP = "/x/m.py"
BP = "/x/__pycache__/m.pyc"


def run_slgc(c):
    calls = []

    class St:
        def __getitem__(self, k):
            return outcome(c["st_" + k])

    def get_data(self, p):
        return bytes(outcome(c["dpyc"] if p == BP else c["dsrc"]))

    def cache_bytecode(self, sp, bp, data):
        calls.append([sp, bp, list(data)])
        return outcome(c["cb"])

    def path_stats(self, p):
        outcome(c["ps"])
        return St()

    def loads(b):
        r = outcome(c["loads"])
        return compile("", "orig", "exec") if r == "code" else 5

    def dumps(code):
        return bytes(outcome(c["dumps"]))

    def s2c(self, data, path, fullname):
        return outcome(c["s2c"])

    def get_filename(self, n):
        if n != c["fullname"]:
            raise AssertionError("arg")
        return outcome(c["fn_ret"])

    cls = type("L", (_be.SourceLoader,), {
        "get_filename": get_filename,
        "get_data": get_data, "path_stats": path_stats, "source_to_code": s2c,
        "_cache_bytecode": cache_bytecode})
    o = cls()
    imp = types.SimpleNamespace(check_hash_based_pycs=c["mode"],
                                source_hash=lambda key, b: bytes(outcome(c["hash"])),
                                pyc_magic_number_token=_imp.pyc_magic_number_token,
                                _fix_co_filename=_imp._fix_co_filename)

    def enc(x):
        return {"pyc": x.co_filename} if isinstance(x, types.CodeType) else {"src": x}
    with Patch(marshal=types.SimpleNamespace(loads=loads, dumps=dumps), _imp=imp,
               sys=types.SimpleNamespace(dont_write_bytecode=c["dw"]),
               cache_from_source=lambda p: outcome(c["cfs"])):
        r = res_n(lambda: enc(o.get_code(c["fullname"])))
    return {"ok": [calls[0] if calls else None, r]}


def gen_slgc(rng):
    c = {"mod": "importsys", "fn": "slgc", "fullname": rng.choice(["m", "m", "a.b", ""])}
    c["fn_ret"] = g_out(rng, SP, 0.95, ["ImportError", "ValueError"])
    c["cfs"] = g_out(rng, BP, 0.85, ["NotImplementedError", "ValueError"])
    c["ps"] = g_out(rng, None, 0.85, ["OSError", "FileNotFoundError", "ValueError"])
    mt = rng.choice([0, 1, 7, 2**32 + 7, -1, 2**40])
    size = rng.choice([0, 3, 2**32 + 3])
    c["st_mtime"] = g_out(rng, mt, 0.92, ["LookupError", "ValueError"])
    c["st_size"] = rng.choice([size, size, size, "x", {"raise": "LookupError"}])
    src = [rng.randrange(256) for _ in range(rng.choice([0, 3, 5]))]
    h = [rng.randrange(256) for _ in range(8)]
    c["hash"] = rng.choice([h, h, h, h, h[:7], {"raise": "ValueError"}])
    flags = rng.choice([0, 0, 1, 3, 3, 2, 4, 255])
    if rng.random() < 0.5 and isinstance(c["hash"], list) and flags & 1:
        mid = list(c["hash"])
    elif rng.random() < 0.5 and not flags & 1:
        mid = list((mt & 0xFFFFFFFF).to_bytes(4, "little")) + list(
            (size & 0xFFFFFFFF).to_bytes(4, "little"))
    else:
        mid = [rng.randrange(256) for _ in range(8)]
    data = MAGIC + list(flags.to_bytes(4, "little")) + mid + [rng.randrange(256)
                                                              for _ in range(rng.randint(0, 3))]
    r = rng.random()
    if r < 0.1:
        data = data[:rng.randint(0, 15)]
    elif r < 0.15:
        data = [0] + data[1:]
    c["dpyc"] = g_out(rng, data, 0.85, ["OSError", "FileNotFoundError", "ValueError",
                                        "ImportError", "EOFError"])
    c["dsrc"] = g_out(rng, src, 0.85, ["OSError", "ImportError", "EOFError", "ValueError"])
    c["mode"] = rng.choice(["default", "always", "never"])
    c["loads"] = g_out(rng, rng.choice(["code", "other"]), 0.85, ["ValueError", "EOFError"])
    c["s2c"] = g_out(rng, rng.randrange(1, 100), 0.85, ["SyntaxError", "ValueError"])
    c["dumps"] = g_out(rng, [rng.randrange(256) for _ in range(rng.randint(0, 3))], 0.9,
                       ["ValueError"])
    c["dw"] = rng.random() < 0.15
    c["cb"] = g_out(rng, None, 0.7, ["NotImplementedError", "OSError", "ValueError"])
    return c


# --- SourceLoader.source_to_code -----------------------------------------------------------

def run_s2c(c):
    seen = []

    def fake_compile(source, filename, mode, dont_inherit=False, optimize=-2, module="<unset>",
                     **kw):
        seen.append([list(source) if isinstance(source, bytes) else source, filename, mode,
                     dont_inherit, optimize, module, sorted(kw)])
        return outcome(c["ret"])
    data = bytes(c["data"]) if isinstance(c["data"], list) else c["data"]
    args = [data, c["path"]]
    kw = {}
    if c["fullname"] != "<omit>":
        args.append(c["fullname"])
    if c["opt"] is not None:
        kw["_optimize"] = c["opt"]
    _be.__dict__["compile"] = fake_compile
    try:
        r = res(lambda: _be.SourceLoader.source_to_code(None, *args, **kw))
    finally:
        del _be.__dict__["compile"]
    return {"ok": [seen[0] if seen else None, r]}


def gen_s2c(rng):
    return {"mod": "importsys", "fn": "s2c",
            "data": rng.choice(["x = 1", "", [120, 61, 49], []]),
            "path": rng.choice(["/a/m.py", "<string>", ""]),
            "fullname": rng.choice(["<omit>", None, "m", "a.b"]),
            "opt": rng.choice([None, -1, 0, 1, 2]),
            "ret": g_out(rng, rng.randrange(100), 0.8, ["SyntaxError", "ValueError"])}


# --- spec_from_file_location, FileFinder._get_spec -----------------------------------------

class _P:
    def __init__(self, j):
        self.j = j

    def __fspath__(self):
        return _fs_val(outcome(self.j))


def _fs_val(j):
    if "str" in j:
        return j["str"]
    if "bytes" in j:
        return j["bytes"].encode()
    return 5


def mk_loc(j):
    if j is None:
        return None
    if "pl" in j:
        return type("P", (_P,), {})(j["pl"])
    return _fs_val(j)


class _BoolRaise:
    def __bool__(self):
        raise ValueError("boom")


def _raiser(self):
    raise ValueError("boom")


def mk_loader_cls(c):
    ns = {}
    def chk(n):
        if n != c["name"]:
            raise AssertionError("arg")
    if c["hg"] == "present":
        def get_filename(self, n):
            chk(n)
            return outcome(c["gf"])
        ns["get_filename"] = get_filename
    elif c["hg"] == "raise":
        ns["get_filename"] = property(_raiser)
    if c["hi"] == "present":
        def is_package(self, n):
            chk(n)
            r = outcome(c["ip"])
            return _BoolRaise() if r == "boolraise" else [0] * r
        ns["is_package"] = is_package
    elif c["hi"] == "raise":
        ns["is_package"] = property(_raiser)
    return type("Ld", (), ns)


def enc_sp(sp):
    if sp is None:
        return None
    return {"name": sp.name, "loader": getattr(sp.loader, "_id", "?"), "origin": sp.origin,
            "smsl": sp.submodule_search_locations, "fa": sp._set_fileattr}


def run_sffl(c):
    Ld = mk_loader_cls(c)

    def mk_cls(i):
        def make(name, location):
            if name != c["name"]:
                raise AssertionError("arg")
            outcome(c["mk"][i])
            o = Ld()
            o._id = i + 10 + 100 * len(location)
            return o
        return make

    def getcwd():
        return outcome(c["cwd"])
    fake_os = types.SimpleNamespace(getcwd=getcwd, fspath=_be._os.fspath)
    kw = {}
    if c["loader"]:
        o = Ld()
        o._id = 1
        kw["loader"] = o
    if c["smsl"] != "<populate>":
        kw["submodule_search_locations"] = (None if c["smsl"] is None else list(c["smsl"]))
    sfl = [(mk_cls(i), sfx) for i, sfx in enumerate(c["sfl"])]
    with Patch(_os=fake_os, _get_supported_file_loaders=lambda: sfl):
        if c["fn"] == "ffgs":
            ff = object.__new__(_be.FileFinder)
            return res(lambda: enc_sp(ff._get_spec(mk_cls(c["cls"]), c["name"], c["path"], kw.get(
                "submodule_search_locations"), None)))
        loc = mk_loc(c["loc"])
        args = [c["name"]] if c["loc"] is None and c["omit"] else [c["name"], loc]
        return res(lambda: enc_sp(_be.spec_from_file_location(*args, **kw)))


SPATHS = ["/a/m.py", "/a/b/__init__.py", "rel/m.pyc", "./x.so", "", "m", "/a/m.txt", "/",
          "/a/m.py/", "a/b.abi3.so"]
SFXS = [".py", ".pyc", ".so", ".abi3.so", "", "m", ".txt"]


def gen_sffl(rng):
    c = {"mod": "importsys", "fn": rng.choice(["sffl", "sffl", "sffl", "ffgs"]),
         "name": rng.choice(["m", "m", "a.b", ""])}
    r = rng.random()
    if r < 0.2:
        c["loc"] = None
    elif r < 0.75:
        c["loc"] = {"str": rng.choice(SPATHS)}
    elif r < 0.82:
        c["loc"] = {"bytes": rng.choice(SPATHS)}
    elif r < 0.86:
        c["loc"] = {"other": "int"}
    else:
        c["loc"] = {"pl": g_out(rng, rng.choice([{"str": rng.choice(SPATHS)}, {"bytes": "/a"},
                                                  {"other": "int"}]), 0.85, ["ValueError"])}
    c["omit"] = rng.random() < 0.5
    c["loader"] = rng.random() < 0.5
    c["hg"] = rng.choice(["absent", "present", "present", "raise"])
    c["gf"] = g_out(rng, rng.choice(SPATHS), 0.7, ["ImportError", "ModuleNotFoundError",
                                                    "ValueError"])
    c["hi"] = rng.choice(["absent", "present", "present", "raise"])
    c["ip"] = g_out(rng, rng.choice([0, 1, 2, "boolraise"]), 0.75, ["ImportError", "ValueError"])
    c["smsl"] = rng.choice(["<populate>", "<populate>", None, [], ["/z"]])
    c["sfl"] = [[rng.choice(SFXS) for _ in range(rng.randint(0, 2))]
                for _ in range(rng.randint(0, 3))]
    c["mk"] = [g_out(rng, None, 0.85, ["ValueError"]) for _ in range(4)]
    c["cwd"] = g_out(rng, rng.choice(["/cwd", "/", "/c/d"]), 0.8, ["OSError", "ValueError"])
    c["cls"] = rng.randrange(4)
    c["path"] = rng.choice(SPATHS)
    return c


# --- ExtensionFileLoader.create_module/exec_module, NamespaceLoader.get_code ---------------

def run_extmod(c):
    from importsys_ext import mk_obj
    o = mk_obj(_be.ExtensionFileLoader, {"name": c["name"], "path": c["path"]})
    imp = types.SimpleNamespace(create_dynamic=lambda spec: outcome(c["dyn"]),
                                exec_dynamic=lambda m: outcome(c["dyn"]))
    with Patch(_imp=imp):
        if c["fn"] == "extcm":
            spec = type("S", (), {"name": property(lambda self: outcome(c["sname"]))})()
            return res(lambda: o.create_module(spec))
        return res(lambda: o.exec_module(object()))


def gen_extmod(rng):
    return {"mod": "importsys", "fn": rng.choice(["extcm", "extem"]),
            "dyn": g_out(rng, rng.randrange(100), 0.75, ["ImportError", "ValueError"]),
            "sname": g_out(rng, "m", 0.8, ["AttributeError", "ValueError"]),
            "name": g_out(rng, "m", 0.8, ["AttributeError", "ValueError"]),
            "path": g_out(rng, "/a/m.so", 0.8, ["AttributeError", "ValueError"])}


def run_nsgc(c):
    seen = []

    def fake_compile(source, filename, mode, dont_inherit=False, optimize=-1, module="<unset>",
                     **kw):
        seen.append([source, filename, mode, dont_inherit, optimize, module, sorted(kw)])
        return outcome(c["ret"])
    ld = object.__new__(_be.NamespaceLoader)
    _be.__dict__["compile"] = fake_compile
    try:
        r = res(lambda: ld.get_code(c["fullname"]))
    finally:
        del _be.__dict__["compile"]
    real = res(lambda: ld.get_code(c["fullname"]).co_filename)
    return {"ok": [seen[0] if seen else None, r, real]}


def gen_nsgc(rng):
    return {"mod": "importsys", "fn": "nsgc", "fullname": rng.choice(["m", "a.b", "", None]),
            "ret": g_out(rng, rng.randrange(100), 0.8, ["SyntaxError", "ValueError"])}


EXT2_FNS = {"slgc", "s2c", "sffl", "ffgs", "extcm", "extem", "nsgc"}


def run_ext2(case):
    fn = case["fn"]
    if fn == "slgc":
        return run_slgc(case)
    if fn == "s2c":
        return run_s2c(case)
    if fn in ("sffl", "ffgs"):
        return run_sffl(case)
    if fn in ("extcm", "extem"):
        return run_extmod(case)
    if fn == "nsgc":
        return run_nsgc(case)
    raise ValueError(fn)


def gen_ext2(rng):
    fn = rng.choice(["slgc", "slgc", "slgc", "s2c", "sffl", "sffl", "sffl", "extmod", "nsgc"])
    if fn == "slgc":
        return gen_slgc(rng)
    if fn == "sffl":
        return gen_sffl(rng)
    if fn == "extmod":
        return gen_extmod(rng)
    if fn == "nsgc":
        return gen_nsgc(rng)
    return gen_s2c(rng)
