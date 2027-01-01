"""Modules by their index, PyState_FindModule() and its relatives of Python/import.c: lean/PyLean/CoreLibs/Imx against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_imx_shim.c with lists, definitions and a last index that are made for the case. At its start the test calls PyState_FindModule(), PyState_AddModule() and PyState_RemoveModule() of this python3 itself, with a definition that PyModuleDef_Init() gave an index, and sees in processes of their own how they end one."""

import ctypes
import os
import re
import subprocess
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["_PyImport_GetNextModuleIndex", "_get_module_index_from_def", "_set_module_index", "_modules_by_index_check", "_modules_by_index_get", "_modules_by_index_set", "_modules_by_index_clear_one", "PyState_FindModule", "_PyState_AddModule", "PyState_AddModule", "PyState_RemoveModule", "_PyImport_ClearModulesByIndex"]
FNS = ["next", "getIndex", "setIndex", "check", "get", "set", "clearOne", "find", "addOld", "add", "remove", "clear"]


def made():
    """The shim, with the text of the functions"""
    text = (SRC / "Python/import.c").read_text()
    macros = ["#define MODULES_BY_INDEX(interp) \\\n    (interp)->imports.modules_by_index\n", "#define LAST_MODULE_INDEX _PyRuntime.imports.last_module_index\n"]
    assert all(m in text for m in macros)
    parts = [re.search(r"^[^\n;]*\n%s\([^;]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S)[0] for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "imx_source.h").write_text("\n".join(macros + parts))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_imx_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
COUNT, RESULT = {}, {}


def gen_case(rng):
    fn = rng.choice(FNS)
    n = rng.randrange(1, 5)
    size = rng.choice([0, 1, 2, 3, 5, 5, 8, 8])
    # half of the indexes are those of an item that can be there
    near = lambda: rng.randrange(1, size) if size > 1 and rng.random() < 0.55 else rng.choice([size - 1, size, size + 1, size // 2, 1, 2, 0]) if rng.random() < 0.95 else rng.choice([-1, -5, 2**63 - 1, -2**63] if fn in ("check", "get", "clearOne", "setIndex", "remove", "find") else [0, 1])
    modules = None if rng.random() < 0.12 else [rng.choice([0, rng.randrange(1, 10), rng.randrange(1, 10), rng.randrange(1, 10)]) for _ in range(size)]
    index = [near() if fn in ("find", "remove", "getIndex", "setIndex") else max(0, near()) for _ in range(n)]
    slots = [int(rng.random() < 0.15) for _ in range(n)]
    defs = [-2] + [rng.choice([-2, -1] + list(range(n)) * 2) for _ in range(9)]
    d = rng.randrange(n)
    m = rng.randrange(1, 10)
    if fn == "add" and modules and 0 <= index[d] < size and rng.random() < 0.3:
        modules[index[d]] = m
    if fn in ("add", "addOld") and rng.random() < 0.05:
        d = None
    fails = [int(rng.random() < 0.15), rng.randrange(0, 10) if rng.random() < 0.2 else -1, int(rng.random() < 0.3)]
    i = near()
    if fn == "set" and rng.random() < 0.05:
        i = -rng.randrange(1, 4)
    last = rng.choice([0, 1, 40, 2**62])
    case = {"mod": "corelibs", "fn": "imx." + fn, "slots": slots, "index": index, "defs": defs, "fails": fails, "modules": modules, "last": last, "i": i, "m": m, "d": d}
    obj = lambda x: None if x == 0 else x
    num = lambda x: 0 if x is None else x
    text = lambda e: "-" if e is None else "%s: %s" % (type(e).__name__, e)
    r, e, l, last2, a, b, u = shim.run(FNS.index(fn), slots, index, defs, tuple(fails), None if modules is None else [obj(x) for x in modules], last, i, obj(m), -1 if d is None else d)
    if isinstance(r, str):
        # the functions have another name in the shim
        r = r.replace("tested_addold", "_PyState_AddModule").replace("tested_add", "PyState_AddModule")
    RESULT[id(case)] = {"ok": [r, text(e), None if l is None else [num(x) for x in l], last2, a, b, ["%s; %s" % (text(x), t) for x, t in u]]}
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += e is None and not isinstance(r, str) and r != -1 and not (fn in ("find", "get") and r is None)
    return case


def run_python(c):
    return RESULT.pop(id(c))


class Def(ctypes.Structure):
    _fields_ = [("ob_refcnt", ctypes.c_ssize_t), ("ob_type", ctypes.c_void_p), ("m_init", ctypes.c_void_p), ("m_index", ctypes.c_ssize_t), ("m_copy", ctypes.c_void_p), ("m_name", ctypes.c_char_p), ("m_doc", ctypes.c_char_p), ("m_size", ctypes.c_ssize_t), ("m_methods", ctypes.c_void_p), ("m_slots", ctypes.c_void_p), ("m_traverse", ctypes.c_void_p), ("m_clear", ctypes.c_void_p), ("m_free", ctypes.c_void_p)]


def functions():
    api = ctypes.pythonapi
    api.PyModuleDef_Init.argtypes, api.PyModuleDef_Init.restype = [ctypes.c_void_p], ctypes.c_void_p
    api.PyState_FindModule.argtypes, api.PyState_FindModule.restype = [ctypes.c_void_p], ctypes.c_void_p
    api.PyState_AddModule.argtypes = [ctypes.py_object, ctypes.c_void_p]
    api.PyState_RemoveModule.argtypes = [ctypes.c_void_p]
    return api.PyModuleDef_Init, api.PyState_FindModule, api.PyState_AddModule, api.PyState_RemoveModule


def check():
    init, find, add, remove = functions()
    d, d2 = Def(m_name=b"corelibs_imx"), Def(m_name=b"corelibs_imx2")
    p, p2 = ctypes.addressof(d), ctypes.addressof(d2)
    assert d.m_index == 0 and find(p) is None
    init(p), init(p2)
    assert 0 < d.m_index and d2.m_index == d.m_index + 1 and find(p) is None
    m, m2 = types.ModuleType("a"), types.ModuleType("b")
    assert add(m, p2) == 0 and find(p2) == id(m) and find(p) is None
    assert add(m2, p2) == 0 and find(p2) == id(m2) and add(m, p) == 0 and find(p) == id(m)
    assert remove(p) == 0 and find(p) is None and remove(p) == 0 and find(p2) == id(m2) and remove(p2) == 0
    d.m_slots = p2
    for f, a in ((add, (m, p)), (remove, (p,))):
        try:
            f(*a)
        except SystemError as e:
            assert str(e) == "PyState_%sModule called on module with slots" % ("Add" if f is add else "Remove")
        else:
            raise AssertionError
    assert find(p) is None
    head = "import sys; sys.path.insert(0, %r); import ctypes, corelibs_imx as x; init, find, add, remove = x.functions(); d = x.Def(m_name=b'd'); p = ctypes.addressof(d); " % os.path.dirname(os.path.abspath(__file__))
    for code, text in (("remove(p)", "_modules_by_index_clear_one: invalid module index"), ("d.m_index = 10**9; remove(p)", "_modules_by_index_clear_one: Module index out of bounds."), ("add(x, None)", "PyState_AddModule: module definition is NULL"), ("init(p); add(x, p); add(x, p)", "PyState_AddModule: module 0x")):
        r = subprocess.run([sys.executable, "-c", head + code], capture_output=True, text=True)
        line = next(l for l in r.stderr.splitlines() if l.startswith("Fatal"))
        assert r.returncode < 0 and (line == "Fatal Python error: " + text or "0x" in text and line.startswith("Fatal Python error: " + text)), r.stderr
        assert "0x" not in text or line.endswith(" already added")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an error, for find and get those that give a module
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
