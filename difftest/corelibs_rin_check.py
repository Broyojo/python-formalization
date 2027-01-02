"""Programs of their own, for difftest/corelibs_rin.py: `python3 -i` that reads from a pipe, and the loop and the functions for one statement on files, all by python3 itself. It ends with the line that the difftest waits for."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path


def same(a, b):
    assert a == b, (a, b)


def run(*args, text=""):
    r = subprocess.run([sys.executable, "-I", "-S", *args], input=text, capture_output=True, text=True, timeout=60)
    return r.returncode, r.stdout, r.stderr


def pipe():
    """-i makes stdin interactive"""
    loop = lambda text: run("-q", "-i", text=text)
    same(loop("x = 1\nx + 1\nif x:\n  print(5)\n\n"), (0, "2\n5\n", ">>> >>> >>> ... ... >>> \n"))
    # the traceback module writes <stdin> for each of the names
    r = loop("import sys; n = lambda: sys._getframe(1).f_code.co_filename\nn()\n1 / 0\nprint(__name__, n())\n")
    same((r[0], r[1], [t for t in r[2].split("\n") if "File" in t]), (0, "'<stdin-1>'\n__main__ <stdin-3>\n", ['  File "<stdin>", line 1, in <module>']))
    # a SyntaxError of the compiler gets its line from the source of the statement, also where the file cannot be read again
    hook = "import sys\nsys.excepthook = lambda t, v, b: print(t.__name__, getattr(v, 'lineno', None), repr(getattr(v, 'text', None)))\n"
    same(loop(hook + "return 1\nif 1:\n  x = 1\n  return 2\n\n1 +\n")[1], "SyntaxError 1 'return 1\\n'\nSyntaxError 3 '  return 2\\n'\nSyntaxError 1 '1 +'\n")
    same(loop(hook + "e = SyntaxError('made')\nraise e\ne.lineno = 7\nraise e\ne.lineno = 1\nraise e\ne.lineno = 'a'\ne.text = 5\nraise e\n")[1], "SyntaxError None None\nSyntaxError 7 None\nSyntaxError 1 'raise e\\n'\nSyntaxError a 5\n")
    # a MemoryError seventeen times in a row ends the loop, and the last one ends the process
    bad = "raise MemoryError\n"
    r = loop(bad * 17 + "print('not here')\n")
    same((r[0], r[1], r[2].count("Traceback")), (1, "", 17))
    r = loop(bad * 16 + "1\n" + bad * 16 + "print('here')\n")
    same((r[0], r[1], r[2].count("Traceback")), (0, "1\nhere\n", 32))
    r = loop(bad * 16 + "1 / 0\n" + bad + "print('here')\n")
    same((r[0], r[1]), (0, "here\n"))
    # python3 takes inspect back before the loop
    same(loop("raise SystemExit(3)\nprint('not here')\n"), (3, "", ">>> "))
    # the prompts: str() of what is in sys, and nothing for one that fails or is not there
    same(loop("import sys\nsys.ps1 = None\nsys.ps1 = 5\nsys.ps1 = '\\udc80'\ndel sys.ps1\nsys.ps1 = type('P', (), {'__str__': lambda s: 1 / 0})()\nsys.ps1 = 'a\\0b'\n")[2], ">>> >>> None5a\n")
    # the other input is a file, and runs as one
    same(run("-", text="1\nprint(__file__)\n"), (0, "<stdin>\n", ""))


START = """import ctypes, sys
api, libc = ctypes.pythonapi, ctypes.CDLL(None)
libc.fopen.restype, libc.fopen.argtypes, libc.fclose.argtypes, libc.ftell.argtypes = ctypes.c_void_p, [ctypes.c_char_p] * 2, [ctypes.c_void_p], [ctypes.c_void_p]
open_ = lambda: libc.fopen(sys.argv[1].encode(), b"r")
def of(name, *more):
    f = api[name]
    f.argtypes = [ctypes.c_void_p, ctypes.c_char_p, *more]
    return f
class Flags(ctypes.Structure):
    _fields_ = [("flags", ctypes.c_int), ("version", ctypes.c_int)]
has = Flags(0, 15)
at = ctypes.byref(has)
loop, one, loopf, onef = of("PyRun_InteractiveLoop"), of("PyRun_InteractiveOne"), of("PyRun_InteractiveLoopFlags", ctypes.c_void_p), of("PyRun_InteractiveOneFlags", ctypes.c_void_p)
"""


def files(where):
    path = str(Path(where, "x.txt"))

    def on(text, program, *args):
        Path(path).write_text(text)
        return run(*args, "-c", START + program, path)
    # one statement for each call: 0, -1 for an exception, which is printed, and 11 at the end
    r = on("x = 5\nraise KeyError\nx\n", "fp = open_()\nprint(one(fp, b'f'), one(fp, b'f'), x, one(fp, b'f'), one(fp, b'f'), hasattr(sys, 'ps1'))\n")
    same((r[0], r[1].split("\n")[-2:], r[2].count("KeyError")), (0, ["0 -1 5 0 11 False", ""], 1))
    # the loop puts the prompts into sys, and keeps the flags of an import from __future__, its own or those of the caller
    text = "from __future__ import annotations\ndef f(a: undefined): pass\n\nprint(f.__annotations__)\n"
    r = on(text, "print(loop(open_(), b'<f>'), repr(sys.ps1), repr(sys.ps2))\nprint(loopf(open_(), b'<f>', at), has.flags & 0x1000000 != 0)\nsys.ps2 = 'p'\nprint(loop(open_(), b'<f>'), sys.ps2)\n")
    same((r[0], r[1]), (0, "{'a': 'undefined'}\n0 '>>> ' '... '\n{'a': 'undefined'}\n0 True\n{'a': 'undefined'}\n0 p\n"))
    r = on(text, "fp = open_()\nprint(one(fp, b'f'), one(fp, b'f'))\none(fp, b'f')\n")
    assert r[0] == 0 and "NameError" in r[2], r
    # without inspect, SystemExit ends the loop, and PyErr_Print() the process
    same(on("raise SystemExit(4)\nprint('not here')\n", "loop(open_(), b'f')\nprint('not here')\n")[:2], (4, ""))
    # with it, this is an exception like others
    r = on("raise SystemExit(4)\nprint('here')\n", "print(loop(open_(), b'f'))\nsys.stdout.flush()\nimport os\nos._exit(0)\n", "-i")
    same((r[0], r[1], "SystemExit: 4" in r[2]), (0, "here\n0\n", True))
    # a name that is no str; files: the name, closeit
    r = on("x = 1\n", "api.PyRun_InteractiveOneObject.argtypes = [ctypes.c_void_p, ctypes.py_object, ctypes.c_void_p]\nprint(api.PyRun_InteractiveOneObject(open_(), 5, None))\n")
    same((r[0], r[1], r[2]), (0, "-1\n", "TypeError: expect str for filename, got int\n"))
    r = on("import sys\nprint(__file__, sys.modules['__main__'].__file__)\n", "print(of('PyRun_AnyFile')(open_(), None))\nfp = open_()\nprint(of('PyRun_AnyFileFlags', ctypes.c_void_p)(fp, b'n', at), libc.ftell(fp) > 0, libc.fclose(fp))\nprint(of('PyRun_AnyFileEx', ctypes.c_int)(open_(), b'm', 1))\n")
    same((r[0], r[1]), (0, "??? ???\n0\nn n\n0 True 0\nm m\n0\n"))
    r = on("1 / 0\n", "print(of('PyRun_AnyFile')(open_(), b'n'))\n")
    same((r[0], r[1], "ZeroDivisionError" in r[2]), (0, "-1\n", True))
    # with -i a file with the name <stdin> or ??? is a terminal, and other ones are not
    same(on("x = 1\nx\n", "print(of('PyRun_AnyFile')(open_(), b'<stdin>'), of('PyRun_AnyFile')(open_(), None), of('PyRun_AnyFile')(open_(), b'n'))\nsys.stdout.flush()\nimport os\nos._exit(0)\n", "-i")[1], "1\n1\n0 0 0\n")


with tempfile.TemporaryDirectory() as where:
    pipe()
    files(where)
print("the loops have run")
