"""Difftest cases for zipimporter.__repr__ over arbitrary attribute values
(lean/PyLean/ImportSys/ZipReprObj.lean) and for the importlib.resources models
(lean/PyLean/ImportSys/Resources*.lean). Imported by importsys_diff.py.

Every case logs the Python-level callbacks it runs, in order; the outcome is
{"ok": {"log": [...], "val": v}} or {"ok": {"log": [...], "exc": cls, "msg": m}}.
"""
import pathlib
import zipimport

RES_FNS = {"zrepr"}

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


def gen_res(rng):
    return gen_zrepr(rng)


def run_res(case):
    if case["fn"] == "zrepr":
        return run_zrepr(case)
    raise ValueError(case["fn"])
