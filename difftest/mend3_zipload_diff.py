"""Differential test of lean/PyLean/ImportSys/ZipLoad.lean: zipimport._get_zlib_decompress_func and _get_zstd_decompressor_class with
the objects that they return and store.

Usage: python3 difftest/mend3_zipload_diff.py [--cases N] [--seed S]

`builtins.__import__` is replaced while the loader runs, so the import and each attribute lookup can give any object, true or false, change the
globals, raise, or call the loader again as a zlib.py in the archive would.
"""

import builtins
import zipimport

import common

G = vars(zipimport)
NAMES = ["_zlib_decompress", "_importing_zlib", "_zstd_decompressor_class", "_zstd_get_frame_size", "_importing_zstd"]


class Obj:
    def __init__(self, name):
        self.name = name


POOL = {n: Obj(n) for n in ["d1", "d2", "c1", "c2", "f1", "f2"]} | {"None": None, "0": 0, "": "", "True": True, "False": False}


def label(v):
    return next(k for k, x in POOL.items() if x is v)


def value(rng):
    return rng.choice(["d1", "d2", "c1", "c2", "f1", "f2", "None", "0", ""])


def glob(rng):
    k = rng.choice(NAMES)
    return [k, rng.choice(["True", "False"]) if "importing" in k else value(rng)]


def step(rng):
    return {"set": [glob(rng) for _ in range(rng.choice([0, 0, 0, 1, 2]))], "re": rng.random() < .15,
            "exc": rng.choice([None] * 7 + ["ValueError", "ImportError", "KeyboardInterrupt", "SystemExit", "MemoryError"]), "val": value(rng)}


def gen(rng):
    g = [[n, "False" if "importing" in n else "None"] for n in NAMES]
    for _ in range(rng.choice([0, 0, 1, 2, 3])):
        k, v = glob(rng)
        g[NAMES.index(k)][1] = v
    return {"mod": "importsys", "fn": "zl_load", "zstd": rng.random() < .5, "globals": g, "import": step(rng), "first": step(rng),
            "second": step(rng)}


def run_python(c):
    load = zipimport._get_zstd_decompressor_class if c["zstd"] else zipimport._get_zlib_decompress_func
    saved, real, verbose = {n: G[n] for n in NAMES}, builtins.__import__, zipimport._bootstrap._verbose_message
    said, inside = [], []

    def run(s):
        for k, v in s["set"]:
            G[k] = POOL[v]
        if s["re"]:
            inside.append(1)
            try:
                load()
            except Exception:
                pass
            inside.pop()
        if s["exc"]:
            raise getattr(builtins, s["exc"])("x")
        return POOL[s["val"]]

    class Module:
        def __getattr__(self, name):
            return run(c["second" if name == "get_frame_size" else "first"])

    def fake(name, globals=None, locals=None, fromlist=(), level=0):
        assert (name, fromlist) == (("_zstd", ("ZstdDecompressor", "get_frame_size")) if c["zstd"] else ("zlib", ("decompress",)))
        if inside:
            raise ValueError("inner")
        run(c["import"])
        return Module()

    zipimport._bootstrap._verbose_message = said.append
    builtins.__import__ = fake
    try:
        G.update({k: POOL[v] for k, v in c["globals"]})
        try:
            r = ["ok", label(load())]
        except BaseException as e:
            r = [type(e).__name__, str(e)]
        return {"ok": [label(G[n]) for n in NAMES] + r + said}
    finally:
        builtins.__import__ = real
        zipimport._bootstrap._verbose_message = verbose
        G.update(saved)


if __name__ == "__main__":
    common.main(gen, run_python)
