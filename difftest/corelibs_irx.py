"""Extension modules with single-phase initialisation, Python/import.c: lean/PyLean/CoreLibs/Irx against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_irx_shim.c with stand-ins for what they call, so that each call can fail and a thread state of another interpreter can be given. Before the cases, check() uses python3 itself: _testsinglephase in the main interpreter and in others, _testinternalcapi.clear_extension(), modules of _testmultiphase with PyModExport_*(), and, by the lines of -v, that sys and builtins are in the cache."""

import importlib.util
import os
import re
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import SRC, build

STRUCTS = [r"^typedef struct cached_m_dict \{.*?^\} \*cached_m_dict_t;\n", r"^struct extensions_cache_value \{.*?^\};\n", r"^struct singlephase_global_update \{.*?^\};\n", r"^static int clear_singlephase_extension\([^;]*;\n"]
NAMES = ["_modules_by_index_check", "_PyImport_ClearExtension", "_get_cached_module_index", "switch_to_main_interpreter", "switch_back_from_main_interpreter", "update_global_state_for_extension", "finish_singlephase_extension", "reload_singlephase_extension", "import_find_extension", "import_run_modexport",
         "import_run_extension", "clear_singlephase_extension", "_PyImport_FixupBuiltin"]


def made():
    """The shim, with the text of the structures and the functions, and their lines; what Py_XDECREF(tempobj) gives back is told too"""
    text = (SRC / "Python/import.c").read_text()
    parts = [re.search(s, text, re.M | re.S) for s in STRUCTS]
    for n in NAMES:
        parts.append(re.search(r"^[^\n;/#]*\n%s\([^;{]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S))
    out = []
    for m in sorted(parts, key=lambda m: m.start()):
        t = '#line %d "Python/import.c"\n%s' % (text.count("\n", 0, m.start()) + 1, m[0])
        if "\nswitch_back_from_main_interpreter(" in t:
            t = "#undef Py_XDECREF\n#define Py_XDECREF here_drop\n" + t + "#undef Py_XDECREF\n"
        out.append(t)
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "irx_source.h").write_text("\n".join(out))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_irx_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
FNS = ["switchto", "switchback", "update", "finish", "reload", "find", "modexport", "run", "clearsingle", "clearextension", "fixup"]
OBJECTS, LABELS, COUNT, WAYS, RESULT, LOG, NOW = {}, {}, {}, {}, {}, [], {}


class Obj:
    pass


class Sub(MemoryError):
    pass


def obj(t):
    """The object with this label: a module, an exception, or a plain object"""
    if t is None:
        return NULL
    if t not in OBJECTS:
        if t.startswith("mod") and not t.startswith("modules"):
            o = types.ModuleType(t)
        elif t.startswith("MemoryError"):
            o = (Sub if t.endswith("sub") else MemoryError)(t)
        elif ":" in t:
            o = RuntimeError(t)
        else:
            o = Obj()
        shim.immortal(o)
        OBJECTS[t] = o
        LABELS[id(o)] = t
    return OBJECTS[t]


def label(o):
    return "NULL" if o is NULL else o.__name__ if isinstance(o, type) else str(list(o)) if isinstance(o, bytes) else LABELS[id(o)] if id(o) in LABELS else str(o)


def told(name, args, now, pending):
    if name == "bytes":
        return None, 77 if label(args[0]) == "enc" else 78, None, None
    if name == "modules":
        return obj("modules%d" % args[0]), 0, None, None
    if name == "cdict":
        return obj(None if NOW["cdict"] is None else "%s %d %s %s" % (NOW["cdict"], args[0], label(args[1]), label(args[2]))), 0, None, None
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    words = [label(a) for a in args]
    if name == "runinit":
        words[7] = "true" if args[7] else "false"
    if name == "cacheset":
        words[7] = "true" if args[7] else "false"
    LOG.append("%s(%s) @%d %s" % (name, ", ".join(words), now, label(pending)))
    l = NOW["answers"][name]
    o, k, e, touch, more = l[min(n, len(l) - 1)]
    if touch:
        d, f, i, c, z = touch
        shim.setdef(d, f, i, obj(c), z)
    if name in ("cacheget", "cacheset") and more:
        more = (*more[:3], obj(more[3]), more[4])
    return obj(o), k, None if e is None else NULL if e == "-" else obj(e), more


GIVES = {"addmodule": ["mod5", "mod6"], "moduledict": ["dict1"], "fromdef": ["mod7", "other7"], "fromslots": ["mod8", "mod8", "other8"], "copy": ["file copy"], "intern": ["file interned"], "interntext": ["sys"]}
NUMBERS = ["indexset", "indexclear", "setitem", "delitem", "update", "addobject", "allowed"]
EFFECTS = {"format": "SystemError: format", "error": "ImportError: error", "badcall": "SystemError: bad call", "print": "-", "unraisable": "-", "applyerror": "SystemError: init", "stderr": None, "threadclear": None, "swap": None, "threaddelete": None, "drop": None, "cachedelete": None}
ERRORS = ["ValueError: new", "MemoryError: new", "MemoryError: sub", "KeyError: new"]
USES = {"switchto": ["newthread", "swap"], "switchback": ["threadclear", "swap", "threaddelete", "print", "drop"], "update": ["cacheset"], "finish": ["indexset", "setitem"], "reload": ["utf8", "allowed", "addmodule", "moduledict", "update", "runinit", "addobject", "setitem", "indexset", "delitem"],
        "modexport": ["export", "fromslots"], "clearsingle": ["cacheget", "indexclear", "newthread"], "fixup": ["interntext", "cacheget", "cacheset", "indexset", "setitem"]}
USES["find"] = ["cacheget"] + USES["reload"]
USES["run"] = ["newthread", "runinit", "copy", "intern", "addobject", "moduledict", "cacheset", "allowed", "fromdef", "indexset", "setitem"] + USES["reload"]
USES["clearextension"] = USES["clearsingle"]


def gen_case(rng):
    fn = rng.choices(FNS, [1, 2, 3, 2, 6, 5, 3, 12, 3, 2, 4])[0]
    thread = rng.choice([1, 1, 2, 3])
    some = lambda l: rng.choice(l)
    definition = lambda: [some([0, 31, 31, 32]), some([0, 1, 2, 5]), some([None, "copy1"]), some([-1, -1, 0, 8])]
    bases = [[0, 0, None, 0]] + [definition() for _ in range(3)]
    value = lambda: (some([1, 2, 3]), some([0, 31]), some([1, 2, 5, 9]), some([None, "copy1"]), some([2, 3, 3]))
    touch = lambda: [some([1, 2, 3]), *definition()] if rng.random() < 0.15 else None
    answers = {}
    for k, l in GIVES.items():
        answers[k] = [[some(l), 0, None, touch(), None] for _ in range(2)]
    for k in NUMBERS:
        answers[k] = [[None, some([0, 0, 1]), None, touch(), None] for _ in range(3)]
    for k, e in EFFECTS.items():
        answers[k] = [[None, 0, e, touch(), None] for _ in range(2)]
    answers["newthread"] = [[None, 9, None, touch(), None]]
    answers["utf8"] = [[None, some([55, 56]), None, touch(), None]]
    answers["export"] = [[None, some([61, 62]), None, touch(), None]]
    answers["cacheget"] = [[None, 0, None, touch(), value() if rng.random() < (0.5 if fn == "fixup" else 0.9) else None]]
    answers["cacheset"] = [[None, 0, None, touch(), value()]]
    answers["runinit"] = [["mod1", 1, None, touch(), some([1, 2, 3])] if rng.random() < 0.75 else [None, 2, None, touch(), some([1, 2, 3])] for _ in range(2)]
    if fn == "reload" or fn == "find":
        answers["runinit"] = [["mod1", 1, None, touch(), some([1, 2, 3])] if rng.random() < 0.93 else [None, 2, None, None, 1]]
    if rng.random() < 0.45:
        # one or two steps fail, with an exception or, seldom, without one
        for _ in range(some([1, 1, 2])):
            k = some(USES[fn])
            e = some(ERRORS) if rng.random() < 0.9 else None
            l = answers[k]
            i = rng.randrange(len(l))
            if k in ("newthread", "utf8", "export"):
                l[i] = [None, 0, e, touch(), None]
            elif k in NUMBERS:
                l[i] = [None, some([-1, -1, -1, -2]), e, touch(), None]
            elif k == "runinit":
                l[i] = [some([None, "ValueError: init"]), -1, None, touch(), rng.randrange(7)]
            elif k == "intern":
                pass
            elif k in GIVES:
                l[i] = [None, 0, e, touch(), None]
            elif k in ("cacheget", "cacheset"):
                l[i] = [None, 0, e, touch(), None]
            else:
                l[i][2] = e
    elif fn == "modexport" and rng.random() < 0.5:
        # the hook gives slots and an exception, or NULL alone
        answers["export"] = [[None, some([0, 61]), some([None, "ValueError: new"]), None, None]]
    excs = [None] * 4
    now = thread
    if fn == "switchback":
        now = 1
        excs[1] = some([None, None, "ValueError: old", "MemoryError: old", "MemoryError: sub"])
    if fn == "modexport" and rng.random() < 0.1 or rng.random() < 0.02:
        excs[now] = "ValueError: old"
    if rng.random() < 0.05:
        now = rng.choice([1, 2, 3])
    core = fn == "fixup" and rng.random() < 0.3
    filename = some(["file", "file", "file", None])
    info = [filename, None if filename is None else "fenc", "name", some(["enc", "enc2"]), "name" if filename is None else some(["file", "file", "path"]), some([2, 3]), rng.random() < 0.3, some([0, 51])]
    v = value()
    mod = some(["mod1", "mod2"])
    modules = some(["modules5", "modules5", "modules5", None]) if fn != "switchback" else some([None, "temp1"])
    single = None if rng.random() < 0.1 else [some([0, 31]), some([1, 2, 9]), some([None, "dict1"]), some([1, 2, 3]), rng.random() < 0.5]
    lengths = [some([-1, 0, 2, 6, 20]) for _ in range(3)]
    if fn in ("clearsingle", "clearextension") and rng.random() < 0.7:
        lengths = [20] * 3
    verbose = [some([0, 0, 1, 2, -1]) for _ in range(3)]
    f = some([1, 9]) if fn == "switchback" else some([71, 72])
    d = some([0, 1, 2]) if fn == "clearsingle" else some([1, 2, 3])
    cdict = some(["cdict1"] * 9 + [None])
    token = rng.random() < 0.4
    defof = some([1, 1, 2, 3, 1, 2, 3, 0]) if fn == "fixup" else 0
    case = {"mod": "corelibs", "fn": "irx." + fn, "t": thread, "now": now, "excs": excs, "bases": bases, "answers": [[k, l] for k, l in answers.items()], "info": info, "v": list(v), "m": mod, "modules": modules, "single": single, "lengths": lengths, "verbose": verbose, "f": f, "d": d, "cdict": cdict, "token": token, "defof": defof}
    LOG.clear()
    NOW.update(seen={}, answers=answers, cdict=cdict)
    for i in (1, 2, 3):
        b = bases[i]
        shim.setdef(i, b[0], b[1], obj(b[2]), b[3])
    for m in ("mod1", "mod2", "mod8"):
        shim.settoken(obj(m), 5 if token else 0, defof)
    out, cur, left = shim.run(FNS.index(fn), thread, now, (*map(obj, excs), obj("spec"), obj("modules9")), tuple(verbose), tuple(lengths), (obj(info[0]), obj(info[1]), *map(obj, info[2:5]), info[5], info[6], info[7]), (*v[:3], obj(v[3]), v[4]), obj(mod), obj(modules), f,
                              single and (single[0], single[1], obj(single[2]), single[3], single[4]), d, "sys", told)
    first = " ".join(map(label, out)) if isinstance(out, tuple) else label(out)
    if first == "crash":
        r = ["crash"]
    else:
        tail = []
        if fn == "modexport" and first == "mod8" and not token and shim.gettoken(obj("mod8")):
            tail = ["token(mod8, %d)" % shim.gettoken(obj("mod8"))]
        r = [first, "@%d" % cur] + [label(e) for e in left] + ["[%d, %d, %s]" % (*shim.getdef(i)[:2], label(shim.getdef(i)[2])) for i in (1, 2, 3)] + list(LOG) + tail
    RESULT[id(case)] = {"ok": r}
    k = COUNT.setdefault(fn, [0, 0, 0])
    k[0] += 1
    k[1] += first not in ("crash", "-1", "0") + (("NULL",) if fn not in ("find",) else ()) and not first.startswith("NULL") or first == "0" and fn in ("finish", "clearsingle", "clearextension", "fixup") or first == "None" and fn == "switchback"
    k[2] += first == "crash"
    for l in {(x.split("(")[0]) for x in LOG}:
        WAYS[fn, l] = WAYS.get((fn, l), 0) + 1
    last = LOG[-1].split("(")[0] if LOG else "nothing"
    WAYS[fn, "ends", first.split(" ")[0][:5], last] = WAYS.get((fn, "ends", first.split(" ")[0][:5], last), 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


CHECK = '''if 1:
    import importlib.util, importlib.machinery, sys, _imp, os
    import _testinternalcapi as T
    spec = importlib.util.find_spec("_testsinglephase")
    assert spec and spec.origin.endswith(".so")
    def make(name, origin=spec.origin):
        loader = importlib.machinery.ExtensionFileLoader(name, origin)
        return _imp.create_dynamic(importlib.util.spec_from_file_location(name, origin, loader=loader))
    # m_size -1: the second module is made from the copy of the dict, without the init function, and has no definition
    a = make("_testsinglephase")
    assert a.__file__ == spec.origin and sys.modules["_testsinglephase"] is a and a.initialized_count() == 1
    a.added = 5
    del sys.modules["_testsinglephase"]
    b = make("_testsinglephase")
    assert b is not a and b.initialized_count() == 1 and not hasattr(b, "added") and b.sum is a.sum and b.look_up_self() is b
    assert make("_testsinglephase") is b
    # a cleared extension runs its init function once more
    a._clear_globals()
    assert T.clear_extension("_testsinglephase", spec.origin) is None and T.clear_extension("no", "such") is None
    del sys.modules["_testsinglephase"]
    c = make("_testsinglephase")
    assert c.initialized_count() == 1 and c.sum is not a.sum
    # m_size 0 or more: the init function runs each time
    d = make("_testsinglephase_with_reinit")
    assert make("_testsinglephase_with_reinit") is not d and sys.modules["_testsinglephase_with_reinit"] is not d
    e = make("_testsinglephase_with_state")
    assert e.sum(1, 2) == 3 and e.__file__ == spec.origin
    # an interpreter that refuses such modules, and one that allows them
    import _interpreters
    i = _interpreters.create("isolated")
    x = _interpreters.exec(i, "import _testsinglephase")
    assert x.type.__name__ == "ImportError" and x.msg == "module _testsinglephase does not support loading in subinterpreters", x
    j = _interpreters.create("legacy")
    x = _interpreters.exec(j, "import _testsinglephase as m, sys; assert m.__file__ == %r and sys.modules['_testsinglephase'] is m and m.initialized_count() == 1" % spec.origin)
    assert x is None, x
    # an init function that raises: the exception of another interpreter is printed, and an ImportError comes in its place
    i = _interpreters.create("legacy")
    x = _interpreters.exec(i, "import importlib.util as u, importlib.machinery as m, _imp\\nL = m.ExtensionFileLoader('_testsinglephase_raise_exception', %r)\\n_imp.create_dynamic(u.spec_from_file_location('_testsinglephase_raise_exception', %r, loader=L))" % (spec.origin, spec.origin))
    assert x.type.__name__ == "ImportError" and x.msg == "failed to import from subinterpreter due to exception", x
    try:
        make("_testsinglephase_raise_exception")
    except RuntimeError as q:
        assert str(q) == "evil"
    else:
        raise AssertionError
    # a function PyModExport_*(): slots; NULL with an exception and without one
    multi = importlib.util.find_spec("_testmultiphase").origin
    m = make("_test_from_modexport", multi)
    assert type(m) is type(sys) and m.__name__ == "_test_from_modexport" and make("_test_from_modexport", multi) is not m
    for name, kind, text in (("_test_from_modexport_null", SystemError, "module export hook for module '_test_from_modexport_null' failed without setting an exception"), ("_test_from_modexport_exception", ValueError, "failed as requested")):
        try:
            make(name, multi)
        except Exception as q:
            assert type(q) is kind and str(q) == text, q
        else:
            raise AssertionError
    # sys and builtins are in the cache: python3 -v says so
    import builtins
    assert _imp.create_builtin(importlib.machinery.ModuleSpec("builtins", None)) is builtins and _imp.create_builtin(importlib.machinery.ModuleSpec("sys", None)) is sys
    print("the single-phase modules have run")
'''


def check():
    """python3 itself, which has the modules for tests"""
    last = "the single-phase modules have run"
    child(["-c", CHECK], last)
    so = importlib.util.find_spec("_testsinglephase").origin
    want = [("_testsinglephase", so)] * 2 + [("_testsinglephase_with_reinit", so), ("_testsinglephase", so), ("builtins", "builtins"), ("sys", "sys")]
    child(["-v", "-c", CHECK], last, lambda x: "previously loaded" in x, ["import %s # previously loaded (%r)" % x for x in want])


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases, those with a result that is no failure, and those that read from NULL; then how often each call is reached, and the last call before each result
        print({k: tuple(v) for k, v in sorted(COUNT.items())})
        print({" ".join(map(str, k)): v for k, v in sorted(WAYS.items(), key=lambda x: x[1]) if v < 60})
