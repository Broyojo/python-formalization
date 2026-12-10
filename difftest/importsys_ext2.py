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

    cls = type("L", (_be.SourceLoader,), {
        "get_filename": lambda self, n: outcome(c["fn_ret"]),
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
        r = res_n(lambda: enc(o.get_code("m")))
    return {"ok": [calls[0] if calls else None, r]}


def gen_slgc(rng):
    c = {"mod": "importsys", "fn": "slgc"}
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


EXT2_FNS = {"slgc", "s2c"}


def run_ext2(case):
    fn = case["fn"]
    if fn == "slgc":
        return run_slgc(case)
    if fn == "s2c":
        return run_s2c(case)
    raise ValueError(fn)


def gen_ext2(rng):
    fn = rng.choice(["slgc", "slgc", "slgc", "s2c"])
    if fn == "slgc":
        return gen_slgc(rng)
    return gen_s2c(rng)
