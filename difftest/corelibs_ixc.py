"""The cache of extension modules in the runtime, Python/import.c: lean/PyLean/CoreLibs/Ixc against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_ixc_shim.c with a runtime, an interpreter and definitions of its own, since the cache of python3 has to stay. Before the cases, check() sees what the cache of python3 does for _testsinglephase, if this python3 has it."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import common
from corelibs_cln import SRC, build

STRUCTS = [r"^typedef struct cached_m_dict \{.*?^\} \*cached_m_dict_t;\n", r"^struct extensions_cache_value \{.*?^\};\n", r"^static PyObject \* get_core_module_dict\([^;]*;\n", r"^struct hashtable_next_match_def_data \{.*?^\};\n", r"^#define HTSEP ':'\n"]
NAMES = ["_set_module_index", "extensions_lock_acquire", "extensions_lock_release", "alloc_extensions_cache_value", "free_extensions_cache_value", "_get_cached_module_index", "fixup_cached_def", "restore_old_cached_def", "cleanup_old_cached_def", "del_cached_def", "init_cached_m_dict", "del_cached_m_dict", "get_cached_m_dict", "del_extensions_cache_value",
         "hashtable_key_from_2_strings", "hashtable_hash_str", "hashtable_compare_str", "hashtable_destroy_str", "hashtable_next_match_def", "_find_cached_def", "_extensions_cache_init", "_extensions_cache_find_unlocked", "_extensions_cache_get", "_extensions_cache_set", "_extensions_cache_delete", "_extensions_cache_clear_all",
         "get_core_module_dict", "is_core_module", "_get_extension_kind"]
MEMORY = {"alloc_extensions_cache_value": "here_value", "hashtable_key_from_2_strings": "here_key", "_extensions_cache_init": "here_table"}


def made():
    """The shim, with the text of the structures and the functions"""
    text = (SRC / "Python/import.c").read_text()
    found = [re.search(s, text, re.M | re.S) for s in STRUCTS]
    parts = [(m.start(), m[0]) for m in found]
    for n in NAMES:
        m = re.search(r"^[^\n;]*\n%s\([^;]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S)
        x = "#undef PyMem_RawMalloc\n#define PyMem_RawMalloc %s\n" % MEMORY[n] if n in MEMORY else ""
        parts.append((m.start(), x + m[0]))
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "ixc_source.h").write_text("\n".join(p for _, p in sorted(parts)))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_ixc_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
COUNT, RESULT = {}, {}
FNS = ["acquire", "release", "alloc", "index", "fixup", "restore", "delDef", "initDict", "delDict", "core", "isCore", "getDict", "delValue", "kind", "key", "hash", "compare", "nextMatch", "findDef", "init", "find", "get", "set", "delete", "clearAll"]
WEIGHT = [1, 1, 1, 1, 3, 2, 2, 2, 1, 2, 2, 3, 2, 3, 4, 2, 2, 2, 3, 1, 5, 6, 16, 6, 2]
DICTS = {"d%d" % i: {"x": i} for i in range(1, 9)}
WORDS = ["sys", "builtins", "m", "m", "n", "p.m", "/lib/m.so", "/lib/n.so", "ä", "", "a:b", "a", "b", "x" * 300, "m\0", "\udc80"]


def label(o, copies=()):
    if o is NULL:
        return None
    for k, d in DICTS.items():
        if d is o:
            return k
    for i, c in enumerate(copies):
        if c is o:
            return "copy %d of d%d" % (i, c["x"])
    raise AssertionError(o)


def gen_case(rng):
    fn = rng.choices(FNS, WEIGHT)[0]
    d = lambda p=0.5: DICTS[rng.choice(sorted(DICTS))] if rng.random() < p else NULL
    number = lambda: rng.choice([0, 0, 1000, 1001, 1002])
    value = lambda: (rng.randrange(1, 5), number(), rng.choice([1, 2, 3, 7, 2**40]), d(), rng.choice([0, 0, 1, 5]), rng.randrange(1, 4))
    words = [w for w in WORDS if rng.random() < 0.5] or ["m"]
    bad = lambda w: "\0" in w or "\udc80" in w
    usual = [w for w in words if not bad(w)] or ["m"]
    pick = lambda: rng.choice(words if rng.random() < 0.3 else usual)
    name = pick()
    path = name if rng.random() < 0.35 else "".join(pick())
    table = None
    # _find_cached_def() reads from a table that is NULL
    if rng.random() < 0.88 or fn == "findDef":
        keys = {(rng.choice(usual) + ":" + rng.choice(usual)).encode() for _ in range(rng.choice([0, 1, 2, 4, 9]))}
        if rng.random() < 0.55 and not bad(path + name):
            keys.add((path + ":" + name).encode())
        elif not bad(path + name):
            keys.discard((path + ":" + name).encode())
        table = [(k, None if rng.random() < 0.25 else value()) for k in sorted(keys)]
    if fn == "findDef" and table:
        # a value without a definition, the only one that _find_cached_def() finds
        table = [(k, x and (0, *x[1:]) if rng.random() < 0.4 else x) for k, x in table]
    bases = [(number(), rng.choice([0, 1, 2, 9]), d(), rng.choice([-1, -1, 0, 8]), rng.random() < 0.3) for _ in range(4)]
    held = fn == "release" or fn in ("find", "init", "delDef", "delValue") and rng.random() < 0.5
    here = rng.choice([0, 0, 1, 7, 2**62])
    exc = KeyError("before") if rng.random() < 0.1 else None
    refused = [k for k, p in (("value", 0.06), ("table", 0.06), ("entry", 0.06), ("copy", 0.1)) if rng.random() < p * (4 if fn in ("alloc", "init", "initDict") else 1)]
    limit = rng.choice([0, 3, 4, 5, 8]) if rng.random() < 0.1 else 10000
    v, w = value(), rng.choice([None, value()])
    if fn in ("delValue", "nextMatch") and rng.random() < 0.25:
        v = None
    if fn == "initDict":
        v = v[:3] + (NULL, 0) + v[5:]
    dict_ = d(0.6)
    n, flag = rng.randrange(0 if fn == "kind" else 1, 5), rng.random() < 0.5
    init, index, origin = number(), rng.choice([1, 2, 3, 58, 46]), rng.randrange(1, 4)
    k1 = rng.choice(usual).encode()
    k2 = k1 if rng.random() < 0.4 else rng.choice([k1 + b"a", k1[:-1], rng.choice(usual).encode()])
    if fn in ("core", "isCore", "getDict") and rng.random() < 0.6:
        name = rng.choice(["sys", "builtins"])
        path = name if rng.random() < 0.7 else "".join(rng.choice(["sys", "x"]))
    if path is not name:
        # another object, also when the characters are the same
        path = (path + "?")[:-1] if len(path) > 1 else path
    same = path is name
    order = shim.set(table, bases, held, DICTS["d7"], DICTS["d8"], here)
    tell = lambda x, c=(): None if x is None else [x[0], x[1], x[2], label(x[3], c), x[4], x[5]]
    chars = lambda s: [ord(c) for c in s]
    errors = []
    for s in (path, name):
        try:
            s.encode()
            errors.append("ValueError: embedded null character" if "\0" in s else None)
        except UnicodeEncodeError as e:
            errors.append("UnicodeEncodeError: %s" % e)
    case = {"mod": "corelibs", "fn": "ixc." + fn, "table": None if table is None else [[list(k), tell(x)] for k, x in order], "bases": [[b[0], b[1], label(b[2]), b[3], b[4]] for b in bases], "held": held, "here": here, "exc": exc and "KeyError: before", "refused": refused, "limit": limit,
            "v": tell(v), "w": tell(w), "path": chars(path), "name": chars(name), "same": same, "errors": errors, "dict": label(dict_), "n": n, "flag": flag, "init": init, "index": index, "origin": origin, "k1": list(k1), "k2": list(k2), "hash": hash(k1) % 2**64}
    bits = sum({"value": 1, "table": 2, "entry": 4, "copy": 16}[r] for r in refused)
    r = shim.run(FNS.index(fn), bits, limit, exc, v, w, path, name, dict_, n, flag, init, index, origin, k1, k2) if fn not in ("core", "isCore", "getDict") else shim.run(FNS.index(fn), bits, limit, exc, v, w, name, path, dict_, n, flag, init, index, origin, k1, k2)
    c = COUNT.setdefault(fn, [0, 0])
    c[0] += 1
    if r == "crash":
        RESULT[id(case)] = {"ok": ["crash"]}
        return case
    out, e, after, bases2, locked, copies = r
    if fn in ("alloc", "delDict", "findDef", "get", "set"):
        answer = str(tell(out, copies))
    elif fn in ("initDict", "nextMatch"):
        answer = "%d %s" % (out[0], tell(out[1], copies))
    elif fn in ("core", "getDict"):
        answer = str(label(out))
    elif fn == "find":
        answer = "%s %s" % (["no entry", tell(out[1])][out[0]], out[2] and list(out[2]))
    elif fn == "key":
        answer = str(out and list(out))
    else:
        answer = str(out)
    text = "-" if e is None else "%s: %s" % (type(e).__name__, e.args[0] if isinstance(e, KeyError) else e)
    RESULT[id(case)] = {"ok": [answer, text, str(bool(locked)), "no table" if after is None else "table"] + sorted("%s %s" % (list(k), tell(x, copies)) for k, x in after or []) + [str([b[0], b[1], label(b[2], copies)]) for b in bases2]}
    c[1] += answer not in ("None", "no entry None") if fn in ("alloc", "core", "getDict", "key", "findDef", "get", "find", "set") else e is None
    return case


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """What the cache of python3 does for a module with m_size -1: it is made once, and then from a copy of its dict"""
    code = '''if 1:
        import importlib.util, sys, _imp
        s = importlib.util.find_spec("_testsinglephase")
        if s and s.origin and s.origin.endswith(".so"):
            m = _imp.create_dynamic(s)
            m.later, sys.modules[s.name] = 1, m
            assert _imp.create_dynamic(s) is m
            del sys.modules[s.name]
            n = _imp.create_dynamic(s)
            assert n is not m and not hasattr(n, "later") and n.error is m.error and n.__dict__.keys() - m.__dict__.keys() == set()
            try:
                import _testinternalcapi
                _testinternalcapi.clear_extension(s.name, s.origin)
                del sys.modules[s.name]
                assert _imp.create_dynamic(s).error is not m.error
                print("the cache has been cleared")
            except ImportError:
                pass
            print("the extension module has run")
    '''
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    print(r.stdout.strip(), r.stderr.strip()[-600:])
    assert r.returncode == 0


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (v[1], v[0]) for k, v in sorted(COUNT.items())})
