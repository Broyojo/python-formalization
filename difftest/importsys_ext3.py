"""Differential-test cases for the rows of lean/PyLean/ImportSys/ExtRest.lean
(_get_supported_file_loaders, decode_source, FileLoader.get_resource_reader,
PathFinder.find_distributions, FileFinder._find_children/discover, _fix_up_module), used by
importsys_diff.py. NamespaceLoader and PathFinder.discover are in importsys_ext.py (nsl, pdisc).

Fakes raise `CLS('boom')`. Set iteration orders are computed by the generator in the same
process (the same strings give the same order) and passed to the model.
"""

import io
import tokenize
import types

import importlib._bootstrap_external as _be
import importlib.metadata as _md
import importlib.readers as _rd

from importsys_ext import Patch, outcome, res, res_n

EX = ["ValueError", "OSError", "FileNotFoundError", "PermissionError", "LookupError"]


def g_out(rng, ok, p, excs):
    return ok if rng.random() < p else {"raise": rng.choice(excs)}


# --- _get_supported_file_loaders ---------------------------------------------------------

def run_gsl(c):
    calls = []

    def ext_sfx():
        k = len(calls)
        calls.append(1)
        return list(outcome(c["ext"][min(k, 1)]))
    ns = {"extension_suffixes": ext_sfx}
    if c["cd"]:
        ns["create_dynamic"] = lambda spec: None
    names = {_be.AppleFrameworkLoader: "apple", _be.ExtensionFileLoader: "ext",
             _be.SourceFileLoader: "source", _be.SourcelessFileLoader: "sourceless"}
    with Patch(_imp=types.SimpleNamespace(**ns), sys=types.SimpleNamespace(platform=c["plat"]),
               SOURCE_SUFFIXES=list(c["src"]), BYTECODE_SUFFIXES=list(c["bc"])):
        return res(lambda: [[names[k], list(v)] for k, v in _be._get_supported_file_loaders()])


SFX = [".so", ".abi3.so", ".cpython-315-iphoneos.so", "", ".so.so", ".sox", ".x", "so", ".s.so"]


def gen_gsl(rng):
    return {"mod": "importsys", "fn": "gsl", "cd": rng.random() < 0.8,
            "plat": rng.choice(["linux", "ios", "tvos", "watchos", "darwin", "iOS", "ios2"]),
            "ext": [g_out(rng, rng.sample(SFX, rng.randint(0, 3)), 0.85, ["ValueError"])
                    for _ in range(2)],
            "src": rng.choice([[".py"], [".py", ".pyw"], []]), "bc": rng.choice([[".pyc"], []])}


# --- decode_source -----------------------------------------------------------------------

def run_dsrc(c):
    return res(lambda: [ord(ch) for ch in _be.decode_source(bytes(c["b"]))])


LINES = [b"x = 1", b"# -*- coding: latin-1 -*-", b"# coding: utf-8", b"# coding: bogus",
         b"# coding: rot13", b"\xef\xbb\xbf", b"\xe9", b"\xc3\xa9", b"\r", b"\n", b"\r\n",
         b"\n\r", b"\xff\xfe", b"# vim: set fileencoding=ascii :", b"\x80", b"\r\r\n"]


def gen_dsrc(rng):
    b = b"".join(rng.choice(LINES) for _ in range(rng.randint(0, 6)))
    try:
        enc = tokenize.detect_encoding(io.BytesIO(b).readline)[0]
        det = enc
    except Exception as e:  # noqa: BLE001
        enc = None
        det = {"raise": type(e).__name__, "msg": str(e)}
    raw = None
    if enc is not None:
        try:
            raw = [ord(ch) for ch in io.TextIOWrapper(io.BytesIO(b), encoding=enc,
                                                      newline="").read()]
        except Exception as e:  # noqa: BLE001
            raw = {"raise": type(e).__name__, "msg": str(e)}
    return {"mod": "importsys", "fn": "dsrc", "b": list(b), "det": det, "raw": raw}


# --- FileLoader.get_resource_reader ------------------------------------------------------

def run_flgrr(c):
    reads = []

    class L(_be.SourceFileLoader):
        @property
        def name(self):
            v = outcome(c["names"][min(len(reads), 1)])
            reads.append(1)
            return v
    ld = object.__new__(L)
    saved = _rd.FileReader

    def reader(x):
        outcome(c["rd"])
        return {"self": x is ld}
    _rd.FileReader = reader
    try:
        args = [] if c["module"] == "<omit>" else [c["module"]]
        return res_n(lambda: ld.get_resource_reader(*args))
    finally:
        _rd.FileReader = saved


def gen_flgrr(rng):
    return {"mod": "importsys", "fn": "flgrr", "module": rng.choice(["<omit>", None, "m", "x"]),
            "names": [g_out(rng, rng.choice(["m", "m", "x", 3]), 0.85, ["ValueError"])
                      for _ in range(2)],
            "rd": None if rng.random() < 0.85 else {"raise": "ValueError"}}


# --- PathFinder.find_distributions -------------------------------------------------------

def run_fdist(c):
    saved = _md.MetadataPathFinder.__dict__["find_distributions"]

    def fd(*args, **kwargs):
        outcome(c["ret"])
        return [list(args), [list(kv) for kv in sorted(kwargs.items())]]
    _md.MetadataPathFinder.find_distributions = staticmethod(fd)
    try:
        return res(lambda: _be.PathFinder.find_distributions(*c["args"], **dict(c["kw"])))
    finally:
        _md.MetadataPathFinder.find_distributions = saved


def gen_fdist(rng):
    return {"mod": "importsys", "fn": "fdist", "args": rng.sample([1, "a", None, 2], rng.randint(0, 2)),
            "kw": rng.sample([["name", "x"], ["path", 3], ["context", None]], rng.randint(0, 2)),
            "ret": None if rng.random() < 0.85 else {"raise": "ValueError"}}


# --- FileFinder._find_children / discover ------------------------------------------------

class _Ent:
    def __init__(self, j):
        self.name = j["name"]
        self.j = j

    def is_dir(self):
        return outcome(self.j["d"])

    def is_file(self):
        return outcome(self.j["f"])


class _Scan:
    def __init__(self, steps):
        self.it = iter(steps)

    def __enter__(self):
        return self

    def __exit__(self, *a):
        return None

    def __next__(self):
        st = next(self.it)
        if "err" in st:
            outcome({"raise": st["err"]})
        return _Ent(st)


class _Spec:
    def __init__(self, i, b):
        self.i = i
        self.b = b

    def __bool__(self):
        return outcome(self.b)


def run_ffch(c):
    ff = object.__new__(_be.FileFinder)
    ff.path = "/d"
    ff._loaders = [(s, i) for s, i in c["loaders"]]
    seen = []

    def find_spec(name, target=None):
        seen.append(name)
        v = outcome(c["fs"].get(name, None))
        return None if v is None else _Spec(v[0], v[1])
    ff.find_spec = find_spec

    def scandir(p):
        if p != "/d":
            raise AssertionError("path")
        outcome(c["scan"])
        return _Scan(c["steps"])
    pj = c["parent"]
    parent = None
    if pj is not None:
        calls = []

        class Parent:
            def __bool__(self):
                v = outcome(pj["truthy"][min(len(calls), 1)])
                calls.append(1)
                return v

            @property
            def submodule_search_locations(self):
                return None if outcome(pj["ssl"]) else ["/x"]

            def __str__(self):
                return outcome(pj["str"])

            @property
            def name(self):
                return outcome(pj["name"])
        parent = Parent()

    def drain(gen):
        out = []

        def run():
            for x in gen():
                out.append(x.i if isinstance(x, _Spec) else x)
        return [out, res_n(run)]
    with Patch(_os=types.SimpleNamespace(scandir=scandir)):
        kids = drain(ff._find_children)
        if c["which"] == "kids":
            return {"ok": kids}
        return {"ok": drain(lambda: ff.discover(parent))}


def gen_ffch(rng):
    loaders = [[s, i] for i, s in enumerate(rng.sample([".py", ".pyc", ".so", ".abi3.so", "",
                                                         "m.py"], rng.randint(0, 4)))]
    names = ["m.py", "m.pyc", "a.b.py", "x.abi3.so", "pkg", "__pycache__", "a.b", "m", "M.PY",
             "b.py"]
    steps = []
    for _ in range(rng.randint(0, 5)):
        if rng.random() < 0.1:
            steps.append({"err": rng.choice(["OSError", "PermissionError", "ValueError"])})
        else:
            steps.append({"name": rng.choice(names),
                          "d": g_out(rng, rng.random() < 0.4, 0.9, ["OSError", "ValueError"]),
                          "f": g_out(rng, rng.random() < 0.7, 0.9, ["OSError", "LookupError"])})
    orders = []
    for st in steps:
        if "name" in st:
            key = [st["name"].removesuffix(s) for s, _ in loaders if st["name"].endswith(s)]
            orders.append([key, list({st["name"].removesuffix(s) for s, _ in loaders
                                      if st["name"].endswith(s)})])
    kids = {"m", "a.b", "x.abi3", "x", "pkg", "m.pyc", "M.PY", "b", "M", "a", "a.b.py", "m.py"}
    r = rng.random()
    if r < 0.5:
        parent = None
    else:
        parent = {"truthy": [g_out(rng, rng.random() < 0.8, 0.9, ["ValueError"]) for _ in range(2)],
                  "ssl": g_out(rng, rng.random() < 0.3, 0.9, ["AttributeError"]),
                  "str": g_out(rng, "P", 0.9, ["RuntimeError"]),
                  "name": g_out(rng, rng.choice(["p", "q.r"]), 0.9, ["AttributeError"])}
    fs = {}
    ids = iter(range(1, 10000))
    for k in sorted(kids):
        for pfx in ["", "p.", "q.r."]:
            fs[pfx + k] = g_out(rng, rng.choice([None, [next(ids), True], [next(ids), False],
                                                 [next(ids), {"raise": "ValueError"}]]),
                                0.9, ["ImportError", "ValueError"])
    truth = {str(v[0]): v[1] for v in fs.values() if isinstance(v, list)}
    return {"mod": "importsys", "fn": "ffch", "which": rng.choice(["kids", "disc"]),
            "truth": truth,
            "loaders": loaders, "steps": steps, "orders": orders,
            "scan": None if rng.random() < 0.9 else {"raise": rng.choice(["FileNotFoundError",
                                                                          "ValueError"])},
            "parent": parent, "fs": fs}


# --- _fix_up_module ----------------------------------------------------------------------

def run_fixum(c):
    lj, sj = c["loader"], c["spec"]

    def mk_loader(j):
        ns = {"i": j["id"], "__bool__": lambda self: outcome(j["true"])}
        if j["hi"] == "present":
            ns["is_package"] = lambda self, n: (outcome(j["ip"]) if n == c["name"]
                                                else outcome({"raise": "AssertionError"}))
        return type("UL", (), ns)()
    spec_calls = []

    class Spec:
        i = 50

        def __bool__(self):
            v = outcome(sj["true"][len(spec_calls)])
            spec_calls.append(1)
            return v

        @property
        def loader(self):
            v = outcome(sj["loader"])
            return None if v is None else mk_loader(v)
    ns = {}
    if lj is not None:
        ns["__loader__"] = mk_loader(lj)
    if sj is not None:
        ns["__spec__"] = Spec()
    args = [ns, c["name"], c["path"]] + ([] if c["cp"] == "<omit>" else [c["cp"]])
    sfl = [(_be.SourceFileLoader, [".py"]), (_be.SourcelessFileLoader, [".pyc"])]
    with Patch(_os=types.SimpleNamespace(getcwd=lambda: outcome(c["cwd"]), fspath=_be._os.fspath),
               _get_supported_file_loaders=lambda: sfl):
        r = res(lambda: _be._fix_up_module(*args))

    def enc_ldr(x):
        if x is None:
            return None
        if hasattr(x, "i"):
            return x.i
        return [type(x).__name__, x.name, x.path]

    def enc_spec(x):
        if x is None:
            return None
        if isinstance(x, Spec):
            return 50
        return {"name": x.name, "loader": enc_ldr(x.loader), "origin": x.origin,
                "smsl": x.submodule_search_locations, "cached": x._cached}
    if "exc" in r:
        return r
    return {"ok": [enc_spec(ns.get("__spec__")), enc_ldr(ns.get("__loader__")),
                   ns.get("__file__"), sorted(ns)]}


def gen_fixum(rng):
    def g_ldr(i):
        return {"id": i, "true": g_out(rng, rng.random() < 0.6, 0.9, ["ValueError"]),
                "hi": rng.choice(["absent", "present"]),
                "ip": g_out(rng, rng.random() < 0.5, 0.85, ["ImportError", "ValueError"])}
    path = rng.choice(["/a/m.py", "/a/__init__.py", "m.py", "/a/m.pyc", "/a/m.txt", "rel/x.pyc"])
    cp = rng.choice(["<omit>", None, "", path, "/a/__pycache__/m.pyc", "c.pyc"])
    return {"mod": "importsys", "fn": "fixum", "name": rng.choice(["m", "a.b"]), "path": path,
            "cp": cp,
            "loader": None if rng.random() < 0.4 else g_ldr(10),
            "spec": None if rng.random() < 0.4 else {
                "true": [g_out(rng, rng.random() < 0.5, 0.9, ["ValueError"]) for _ in range(2)],
                "loader": g_out(rng, rng.choice([None, g_ldr(20)]), 0.9, ["AttributeError"])},
            "cwd": g_out(rng, "/cwd", 0.85, ["FileNotFoundError", "ValueError"])}


EXT3_FNS = {"gsl", "dsrc", "flgrr", "fdist", "ffch", "fixum"}
_RUN = {"gsl": run_gsl, "dsrc": run_dsrc, "flgrr": run_flgrr, "fdist": run_fdist,
        "ffch": run_ffch, "fixum": run_fixum}
_GEN = [gen_gsl, gen_dsrc, gen_dsrc, gen_flgrr, gen_fdist, gen_ffch, gen_ffch, gen_ffch,
        gen_fixum, gen_fixum, gen_fixum]


def run_ext3(case):
    return _RUN[case["fn"]](case)


def gen_ext3(rng):
    return rng.choice(_GEN)(rng)
