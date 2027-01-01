"""The import state from the start to the end, Python/import.c: lean/PyLean/CoreLibs/Itl against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_itl_shim.c with stand-ins for what they call, so that each call can fail; the C preprocessor sees other names for the functions, which are names of libpython too. Before the cases, check() looks at what python3 itself has done after its start, and at what `python3 -v` writes at the start and at the end."""

import os
import re
import sys
import tempfile
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import SRC, build

NAMES = ["bootstrap_imp", "init_importlib", "init_importlib_external", "_PyImport_Init", "_PyImport_Fini", "_PyImport_Fini2", "_PyImport_InitCore", "_PyImport_IsInitialized", "_PyImport_ClearCore", "_PyImport_FiniCore", "init_zipimport", "_PyImport_InitExternal", "_PyImport_FiniExternal"]


def made():
    text = (SRC / "Python/import.c").read_text()
    parts = [re.search(r"^#define %s\(interp\) \\\n.*\n" % n, text, re.M) for n in ("MODULES", "MODULES_BY_INDEX", "IMPORTLIB", "IMPORT_FUNC", "LAZY_IMPORT_FUNC")]
    parts += [re.search(r"^[^\n;/#]*\n%s\([^;{]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S) for n in NAMES]
    out = ['#line %d "Python/import.c"\n%s' % (text.count("\n", 0, m.start()) + 1, m[0]) for m in sorted(parts, key=lambda m: m.start())]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "itl_source.h").write_text("\n".join(out))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_itl_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
FNS = ["boot", "initlib", "initlibexternal", "init", "fini", "fini2", "initcore", "isinit", "clearcore", "finicore", "initzip", "initexternal", "finiexternal"]
OBJECTS, COUNT, WAYS, RESULT, LOG, NOW = {"NULL": shim.NULL}, {}, {}, {}, [], {}


def obj(t):
    """The one str with this text; None is NULL"""
    t = "NULL" if t is None else t
    if t not in OBJECTS:
        o = "".join(list(t))
        shim.immortal(o)
        OBJECTS[t] = o
    return OBJECTS[t]


def told(name, args, state):
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append("%s(%s) %s" % (name, ", ".join("[%s]" % ", ".join(a) if isinstance(a, list) else str(a) for a in args), " ".join(map(str, state))))
    l = NOW["answers"][name]
    o, k, touch = l[min(n, len(l) - 1)]
    state = list(state)
    for i, v in touch:
        state[i] = v if 1 <= i <= 3 else obj(v)
    return obj(o), k, tuple(state)


OBJS = ["text", "attrs", "namespace", "createbuiltin", "addmodule", "method", "sysattr", "importattr"]
NUMS = ["inittable", "importfrozen", "exec", "setmodule", "insert", "clearattr"]
EFFS = ["stderr", "print", "unraisable", "drop", "cacheclear", "finitable", "free"]
USES = {"boot": ["text", "attrs", "namespace", "createbuiltin", "exec"], "initlibexternal": ["method"], "init": ["inittable"], "finicore": ["clearattr"], "finiexternal": ["clearattr"], "initzip": ["sysattr", "importattr", "insert"]}
USES["initlib"] = USES["initcore"] = ["importfrozen", "addmodule", "setmodule", "method"] + USES["boot"]
USES["initexternal"] = ["method"] + USES["initzip"]
ERRORS = ["ValueError: new", "MemoryError: new", "ImportError: new"]


def gen_case(rng):
    fn = rng.choices(FNS, [3, 6, 2, 2, 1, 2, 5, 1, 3, 4, 4, 5, 3])[0]
    some = rng.choice

    def touch():
        """What a call changes beside its work, seldom"""
        if rng.random() > 0.12:
            return []
        i = rng.randrange(20)
        return [[i, some([0, 500, 600, 700]) if 1 <= i <= 3 else some([None, "other"]) if i else some([None, "ValueError: side"])]]

    answers = {}
    for k in OBJS:
        answers[k] = [[k + " 1", 0, touch()], [k + " 2", 0, touch()]]
    for k in NUMS:
        answers[k] = [[None, 1 if k == "importfrozen" else some([0, 0, 0, 1]) if k != "inittable" else 0, touch()] for _ in range(2)]
    for k in EFFS:
        answers[k] = [[None, 0, touch()] for _ in range(4)]
    answers["inittable"][0][2].append([1, 500])
    answers["finitable"][0][2].append([1, 0])
    for k in ("print", "unraisable"):
        for a in answers[k]:
            a[2].append([0, None])
    if fn in USES and rng.random() < 0.45:
        for _ in range(some([1, 1, 2])):
            k = some(USES[fn])
            e = [[0, some(ERRORS)]] if rng.random() < 0.9 else []
            i = rng.randrange(2) if k == "clearattr" else 0
            answers[k][i] = [None, 0 if k in OBJS else some([0, 0, -1]) if k == "importfrozen" else some([-1, 1]) if k == "inittable" else -1, touch() + e]
    state = [None, some([0, 0, 0, 500]), some([1000, 700]), some([0, 700])] + [some(["f%d" % i] * 3 + [None]) for i in range(16)]
    if rng.random() < 0.03:
        state[0] = "ValueError: old"
    verbose = [some([0, 1, 2, -1]) for _ in range(2)]
    thread = some([1, 1, 2])
    lib = some([1, 1, 1, 0, 2, -1]) if fn == "initcore" else some([0, 1, 2])
    case = {"mod": "corelibs", "fn": "itl." + fn, "t": thread, "lib": lib, "verbose": verbose, "state": state, "answers": [[k, l] for k, l in answers.items()]}
    LOG.clear()
    NOW.update(seen={}, answers=answers)
    first, left = shim.run(FNS.index(fn), thread, obj("sys module"), lib, tuple(verbose), tuple(v if 1 <= i <= 3 else obj(v) for i, v in enumerate(state)), told)
    # the name of the function in a PyStatus is the one that the preprocessor put there
    for a, b in (("tested_initcore", "_PyImport_InitCore"), ("tested_initexternal", "_PyImport_InitExternal"), ("tested_init:", "_PyImport_Init:")):
        first = first.replace(a, b)
    RESULT[id(case)] = {"ok": [first, " ".join(map(str, left))] + list(LOG)}
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += first in ("ok", "0", "1", "None") or fn == "boot" and first != "NULL"
    last = LOG[-1].split("(")[0] if LOG else "nothing"
    WAYS[fn, first[:40], last] = WAYS.get((fn, first[:40], last), 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


CHECK = '''if 1:
    import sys, _imp, _frozen_importlib as F, zipimport
    assert F._imp is _imp and F.sys is sys and _imp.__spec__.name == "_imp" and sys.modules["_imp"] is _imp
    assert sys.path_hooks[0] is zipimport.zipimporter and len(sys.path_hooks) == 2
    assert [getattr(m, "__name__", m) for m in sys.meta_path] == ["BuiltinImporter", "FrozenImporter", "PathFinder"]
    print("the import state is there")
'''
LINES = ["import _frozen_importlib # frozen", "import _imp # builtin", "# installing zipimport hook", "# can't import zipimport.zipimporter", "# installed zipimport hook", "# clear sys.path_importer_cache", "# clear sys.path_hooks", "# clear sys.meta_path", "# clear sys.modules"]


def check():
    """python3 itself"""
    last = "the import state is there"
    child(["-I", "-S", "-c", CHECK], last)
    # sys.meta_path is cleared once more, by _PyImport_FiniCore(); before that finalize_modules() clears it with other attributes of sys
    want = ["import _frozen_importlib # frozen", "import _imp # builtin", "# installing zipimport hook", "# installed zipimport hook", "# clear sys.path_importer_cache", "# clear sys.path_hooks", "# clear sys.meta_path", "# clear sys.meta_path", "# clear sys.modules"]
    child(["-I", "-S", "-v", "-c", CHECK], last, lambda x: x in LINES, want)


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases and those with a result that is no failure; then how often each result comes with its last call
        print({k: tuple(v) for k, v in sorted(COUNT.items())})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1]) if v < 100})
