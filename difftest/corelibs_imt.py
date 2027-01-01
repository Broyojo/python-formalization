"""The table of built-in modules, PyImport_ExtendInittab() and its relatives of Python/import.c: lean/PyLean/CoreLibs/Imt against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_imt_shim.c with tables that are made for the case. The names stand in buffers, some of which get another text before the call, and the test compares which buffer each entry points to. At its start the test sees in processes of their own how PyImport_ExtendInittab() and PyImport_AppendInittab() of this python3 end one, and what they do before Py_Initialize() in a program in C, if one can be linked."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["lookup_inittab_entry", "PyImport_ExtendInittab", "PyImport_AppendInittab", "init_builtin_modules_table", "fini_builtin_modules_table", "_PyImport_GetBuiltinModuleNames"]
FNS = ["lookup", "extend", "append", "init", "fini", "names"]


def made():
    """The shim, with the text of the functions"""
    text = (SRC / "Python/import.c").read_text()
    macro = "#define INITTAB _PyRuntime.imports.inittab\n"
    assert macro in text
    parts = [re.search(r"^[^\n;]*\n%s\([^;]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S)[0] for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "imt_source.h").write_text("\n".join([macro] + parts))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_imt_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
COUNT, RESULT = {}, {}
POOL = [b"sys", b"builtins", b"_imp", b"_io", b"a", b"b", b"", b"A", b"sys2", b"a.b", b"x" * 60]


def gen_case(rng):
    fn = rng.choice(FNS)
    first = [rng.choice(POOL) for _ in range(rng.randint(1, 12))]
    # the program writes other texts into some of its buffers, after the first extension
    later = [rng.choice(POOL) if rng.random() < 0.3 else x for x in first] if rng.random() < 0.5 else first
    at = lambda: rng.randrange(len(first))
    table = lambda most: [(at(), rng.choice([0, 1, 2, 3, 12345])) for _ in range(rng.randrange(most))]
    base, new = table(6), table(5)
    more = table(5) or None if rng.random() < 0.5 else None
    internal = table(7) if fn in ("lookup", "fini", "names") or rng.random() < 0.15 else None
    if fn == "fini" and rng.random() < 0.1:
        internal = None
    name = None if rng.random() < 0.05 else at()
    look = rng.choice(POOL + ["ä".encode(), "\udc80".encode("utf-8", "surrogatepass")])
    if fn == "lookup" and internal and rng.random() < 0.6:
        look = later[rng.choice(internal)[0]]
    init = rng.choice([0, 1, 2, 999])
    fails = [int(rng.random() < 0.15), int(rng.random() < 0.05), rng.randrange(6) if rng.random() < 0.15 else -1, rng.randrange(6) if rng.random() < 0.15 else -1]
    lists = lambda t: None if t is None else [list(x) for x in t]
    chars = [ord(c) for c in look.decode("utf-8", "surrogatepass")]
    case = {"mod": "corelibs", "fn": "imt." + fn, "base": lists(base), "more": lists(more), "internal": lists(internal), "new": lists(new), "name": name, "look": chars, "texts": [list(x) for x in later], "init": init, "fails": fails}
    r, e, t, same, i, calls = shim.run(FNS.index(fn), base, more, internal, new, -1 if name is None else name, look, init, tuple(fails), first, later)
    if isinstance(r, list):
        r = [list(x.encode()) for x in r]
    RESULT[id(case)] = {"ok": [r, "-" if e is None else "%s: %s" % (type(e).__name__, e), lists(t), same, lists(i), calls]}
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += e is None and not isinstance(r, str) and r != -1 and (r is not None or fn == "fini")
    return case


def run_python(c):
    return RESULT.pop(id(c))


PROGRAM = """
#include <Python.h>
static PyObject *one(void) { static PyModuleDef d = {PyModuleDef_HEAD_INIT, "corelibs_one"}; return PyModule_Create(&d); }
int main(int argc, char **argv)
{
    char name[] = "corelibs_four";
    struct _inittab more[] = {{"corelibs_two", one}, {"corelibs_three", one}, {NULL, NULL}}, no[] = {{NULL, NULL}};
    if (PyImport_ExtendInittab(no) || PyImport_AppendInittab("corelibs_one", one) || PyImport_ExtendInittab(more) || PyImport_AppendInittab(NULL, one) || PyImport_AppendInittab(name, one)) return 1;
    strcpy(name, "corelibs_five");
    if (PyImport_AppendInittab(name, one)) return 1;
    PyStatus s; PyConfig c; PyConfig_InitPythonConfig(&c);
    s = PyConfig_SetBytesString(&c, &c.program_name, argv[1]);
    if (!PyStatus_Exception(s)) s = Py_InitializeFromConfig(&c);
    PyConfig_Clear(&c);
    if (PyStatus_Exception(s)) Py_ExitStatusException(s);
    int r = PyRun_SimpleString("import sys, corelibs_one, corelibs_three; assert {'corelibs_one', 'corelibs_two', 'corelibs_three', 'sys', '_io'} <= set(sys.builtin_module_names); assert sys.builtin_module_names.count('corelibs_five') == 2 and 'corelibs_four' not in sys.builtin_module_names");
    return Py_FinalizeEx() || r;
}
"""


def check():
    for call in ("PyImport_AppendInittab(b'a', None)", "PyImport_ExtendInittab(None)"):
        r = subprocess.run([sys.executable, "-c", "import ctypes; ctypes.pythonapi." + call], capture_output=True, text=True)
        f = call.split("(")[0]
        assert r.returncode < 0 and r.stderr.startswith("Fatal Python error: %s: %s() may not be called after Py_Initialize()\n" % (f, f)), r.stderr
    import sysconfig
    lib = sysconfig.get_config_var("LIBDIR")
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "p.c").write_text(PROGRAM)
        v = sysconfig.get_config_var("LDVERSION")
        r = subprocess.run(["gcc", "-w", "-I" + sysconfig.get_paths()["include"], tmp + "/p.c", "-o", tmp + "/p", "-L" + lib, "-Wl,-rpath," + lib, "-lpython" + v, "-lm", "-ldl", "-lpthread"] + (sysconfig.get_config_var("LIBS") or "").split(), capture_output=True, text=True)
        if r.returncode:
            print("no program in C can be linked:", r.stderr.strip().splitlines()[-1][:150])
        else:
            subprocess.run([tmp + "/p", sys.executable], check=True)
            print("the program in C has run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an error, for lookup those that find an entry
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
