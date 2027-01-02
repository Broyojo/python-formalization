"""What the entries pathconfig-* say, on python3 itself: the functions of the stable ABI by ctypes, in a process of its own, and sys.path[0] of scripts."""

import ctypes
import os
import subprocess
import sys
import tempfile


def same(a, b):
    assert a == b, (a, b)


api = ctypes.pythonapi
names = "Py_GetPath", "Py_GetPrefix", "Py_GetExecPrefix", "Py_GetProgramFullPath", "Py_GetPythonHome", "Py_GetProgramName", "_Py_GetStdlibDir"


def get():
    out = {}
    for n in names:
        try:
            f = getattr(api, n)
        except AttributeError:
            continue
        f.restype, f.argtypes = ctypes.c_wchar_p, []
        out[n] = f()
    return out


def put(f, t):
    f = getattr(api, f)
    f.restype, f.argtypes = None, [ctypes.c_wchar_p]
    f(t)


if sys.argv[1:] == ["abi"]:
    g = get()
    same((g["Py_GetPrefix"], g["Py_GetExecPrefix"], g["Py_GetProgramFullPath"]), (sys.base_prefix, sys.base_exec_prefix, sys.executable))
    same(g["Py_GetPythonHome"], None)
    same(g["Py_GetPath"], ":".join(sys.path[1:]) if sys.flags.safe_path is False else g["Py_GetPath"])
    put("Py_SetPythonHome", "/h")
    same(get()["Py_GetPythonHome"], "/h")
    put("Py_SetPath", "a:b:")
    n = get()
    same((n["Py_GetPath"], n["Py_GetPrefix"], n["Py_GetExecPrefix"], n["Py_GetPythonHome"]), ("a:b:", "", "", "/h"))
    same((n["Py_GetProgramFullPath"], n["Py_GetProgramName"]), (g["Py_GetProgramFullPath"], g["Py_GetProgramName"]))
    if "_Py_GetStdlibDir" in n:
        same(n["_Py_GetStdlibDir"], "/h")
    for t in "", None:
        put("Py_SetPythonHome", "/h")
        put("Py_SetPythonHome", t)
        put("Py_SetProgramName", "x")
        same(get()["Py_GetProgramName"], "x")
        put("Py_SetProgramName", t)
        same((get()["Py_GetPythonHome"], get()["Py_GetProgramName"]), (None, None))
    put("Py_SetPath", "z")
    if "_Py_GetStdlibDir" in n:
        same(get()["_Py_GetStdlibDir"], None)
    put("Py_SetPythonHome", "/h")
    put("Py_SetPath", None)
    same(set(get().values()), {None})
    print("abi")
    sys.stdout.flush()
    os._exit(0)

same(subprocess.run([sys.executable, "-S", "-E", __file__, "abi"], capture_output=True, text=True).stdout, "abi\n")


def first(*a, cwd, code="import sys; print(repr(sys.path[0]))"):
    r = subprocess.run([sys.executable, "-E", "-S", *a], cwd=cwd, capture_output=True, text=True)
    same(r.stderr, "")
    return eval(r.stdout.splitlines()[0])


with tempfile.TemporaryDirectory() as t:
    t = os.path.realpath(t)
    for d in "a/b", "c", "gone":
        os.makedirs(t + "/" + d)
    for p in "a/b/x.py", "x.py":
        open(t + "/" + p, "w").write("import sys; print(repr(sys.path[0]))")
    show = "import sys; print(repr(sys.path[0]))"
    same(first("-c", show, cwd=t), "")
    same(first("-m", "x", cwd=t), t)
    same((first("x.py", cwd=t), first("./x.py", cwd=t), first("a/b/x.py", cwd=t), first("../a/b/x.py", cwd=t + "/a")), (t, t, t + "/a/b", t + "/a/b"))
    os.symlink("../a/b/x.py", t + "/c/rel")
    os.symlink(t + "/a/b/x.py", t + "/c/abs")
    os.symlink("rel", t + "/c/plain")
    same((first("c/rel", cwd=t), first("rel", cwd=t + "/c"), first("c/abs", cwd=t), first("c/plain", cwd=t)), (t + "/a/b",) * 4)
    # -c does not ask for the current directory, which is gone here
    r = subprocess.run(["bash", "-c", "cd gone; rmdir ../gone; exec %s -E -S -c 'import sys; print(sys.path)'" % sys.executable], cwd=t, capture_output=True, text=True)
    same(eval(r.stdout)[0], "")
print("the path configuration is checked")
