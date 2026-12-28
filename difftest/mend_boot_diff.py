"""Difftest of small functions of Lib/importlib/_bootstrap_external.py and _bootstrap.py, each called by
itself: _path_join, _path_split, _sanity_check, and cache_from_source under sys.pycache_prefix with
working directories that begin like a drive (lean/PyLean/ImportSys/BootMend.lean)."""

import importlib._bootstrap as B
import importlib._bootstrap_external as E
import types

import common
import importsys_diff as I

PARTS = ["", "/", "//", "a", "b.c", "a/", "a//", "/a", "a/b", "/a/b/", "é", "x:", "x:/y", " ", "."]
CWDS = ["/w", "/", "x:", "x:/w", "x:w/", "/:a", "xy:z", "é:q", ":", "::a", "x", "x:/", "x:///w//"]


def text(r):
    if r.random() < 0.6:
        return r.choice(PARTS)
    return "".join(r.choice("ab/:.é") for _ in range(r.randint(0, 7)))


def gen(r):
    k = r.random()
    if k < 0.3:
        return {"mod": "importsys", "fn": "mb_join", "parts": [text(r) for _ in range(r.randint(0, 4))]}
    if k < 0.5:
        return {"mod": "importsys", "fn": "mb_split", "path": text(r) + text(r)}
    if k < 0.75:
        any_ = lambda: r.choice(["", "", "m", "a.b", "é", None, 0, 7, {}])
        return {"mod": "importsys", "fn": "mb_sanity", "name": any_(), "package": any_(),
                "level": r.choice([-2**70, -2, -1, 0, 0, 0, 1, 1, 2, 2**70])}
    path = r.choice([lambda: "m.py", lambda: "m" + text(r), lambda: "/" + text(r) + "/m.py", lambda: text(r) + "/n.x"])()
    return {"mod": "importsys", "fn": "cfs", "path": path, "tag": r.choice(["t", "cpython-315"]),
            "optimize": 0, "pfx": r.choice(["/p", "p/", "/", "p", None]), "cwd": r.choice(CWDS)}


def run_python(c):
    fn = c["fn"]
    if fn == "cfs":
        return I.run_cache(c)
    if fn == "mb_join":
        return {"ok": E._path_join(*c["parts"])}
    if fn == "mb_split":
        return {"ok": list(E._path_split(c["path"]))}
    obj = lambda v: types.SimpleNamespace() if v == {} else v
    try:
        return {"ok": B._sanity_check(obj(c["name"]), obj(c["package"]), c["level"])}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


if __name__ == "__main__":
    common.main(gen, run_python)
