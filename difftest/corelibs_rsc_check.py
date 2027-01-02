"""Programs of their own, for difftest/corelibs_rsc.py: files, .pyc files, texts, and the C API of running and compiling, all by python3 itself. It ends with the line that the difftest waits for."""

import array
import ctypes
import importlib.util
import marshal
import os
import subprocess
import sys
import tempfile
from pathlib import Path

MAGIC = importlib.util.MAGIC_NUMBER
api = ctypes.pythonapi
O, P, I, C = ctypes.py_object, ctypes.c_void_p, ctypes.c_int, ctypes.c_char_p


class Flags(ctypes.Structure):
    _fields_ = [("flags", I), ("version", I)]


def of(name, result, *args):
    f = api[name]
    f.restype, f.argtypes = result, args
    return f


def raised(f, *args):
    try:
        r = f(*args)
    except BaseException as e:
        return type(e).__name__, str(e)
    raise AssertionError(r)


def same(a, b):
    assert a == b, (a, b)


def run(*args, **k):
    r = subprocess.run([sys.executable, "-I", "-S", *args], capture_output=True, text=True, timeout=60, **k)
    return r.returncode, r.stdout, r.stderr


def files(where):
    def put(name, data):
        p = Path(where, name)
        p.write_bytes(data)
        return str(p)
    head = lambda magic=MAGIC: magic + bytes(12)
    show = "import sys, atexit\nprint(__name__, __file__ == sys.argv[0], type(__loader__).__name__)\natexit.register(lambda: print('__file__' in globals()))\n"
    src = put("a.py", show.encode())
    same(run(src), (0, "__main__ True SourceFileLoader\nFalse\n", ""))
    code = lambda text: head() + marshal.dumps(compile(text, "made.py", "exec"))
    same(run(put("b.pyc", code(show))), (0, "__main__ True SourcelessFileLoader\nFalse\n", ""))
    # another name, but the first two bytes of a .pyc file
    same(run(put("c.txt", code(show)))[1], "__main__ True SourcelessFileLoader\nFalse\n")
    # the name says .pyc and the file is source; a wrong magic number; no code; a short header
    bad = lambda r, text: same((r[0], r[1], r[2].strip().split("\n")[-1]), (1, "", text))
    bad(run(put("d.pyc", b"print(1)\n")), "RuntimeError: Bad magic number in .pyc file")
    bad(run(put("e.pyc", head() + marshal.dumps(5))), "RuntimeError: Bad code object in .pyc file")
    bad(run(put("f.pyc", head()[:8])), "EOFError: EOF read where not expected")
    bad(run(put("g.pyc", head())), "RuntimeError: Bad code object in .pyc file")
    bad(run(put("h.py", b"1 / 0\n")), "ZeroDivisionError: division by zero")
    bad(run(put("i.py", b"a\0b\n")), "SyntaxError: source code cannot contain null bytes")
    same(run("-", input="print(__name__, '__file__' in globals(), __loader__.__name__)")[:2], (0, "__main__ True BuiltinImporter\n"))
    same(run("-c", "print(__name__, '__file__' in globals())")[:2], (0, "__main__ False\n"))
    same(run("-c", "import sys; print(sys._getframe().f_code.co_filename)")[1], "<string>\n")


def main(where):
    files(where)
    # _Py_SourceAsString(): the kinds of source
    for s in ("x = 1", b"x = 1", bytearray(b"x = 1"), memoryview(b"x = 1"), type("S", (str,), {})("x = 1")):
        d = {}
        exec(s, d)
        same(d["x"], 1)
    null = "SyntaxError", "source code string cannot contain null bytes"
    for s in ("a\0", b"\0", bytearray(b"a\0b"), memoryview(b"\0")):
        same((raised(compile, s, "f", "exec"), raised(eval, s)), (null, null))
    for s, n in ((5, 1), (None, 1), ([], 1), (memoryview(b"abcd")[::2], 1)):
        same(raised(compile, s, "f", "exec"), ("TypeError", "compile() arg 1 must be a string, bytes or AST object"))
        same(raised(exec, s), ("TypeError", "exec() arg 1 must be a string, bytes or code object"))
    same(raised(compile, "\udc80", "f", "exec")[0], "UnicodeEncodeError")
    # a buffer is released, also for a source that is refused
    a = array.array("b", b"x = 1")
    exec(a)
    a.append(1)
    a = array.array("b", b"x\0")
    same((raised(exec, a), raised(compile, a, "f", "exec")), (null, null))
    a.append(1)
    said = []

    class Source:
        def __init__(self, text):
            self.text = text

        def __buffer__(self, flags):
            said.append(("buffer", flags))
            return memoryview(self.text)

        def __release_buffer__(self, view):
            said.append(("release", bytes(view)))

    exec(Source(b"said.append('runs')"), {"said": said})
    same(said, [("buffer", 0), ("release", b"said.append('runs')"), "runs"])
    said.clear()
    same((raised(compile, Source(b"\0"), "f", "exec"), said), (null, [("buffer", 0), ("release", b"\0")]))
    # a str has no coding line, bytes have one
    d = {}
    exec("# coding: latin-1\nx = '\xe4'", d)
    same(d["x"], "\xe4")
    exec("# coding: latin-1\nx = '\xe4'".encode("latin-1"), d)
    same(d["x"], "\xe4")

    # the compiler of the C API
    comp, flags, both = of("Py_CompileString", O, C, C, I), of("Py_CompileStringFlags", O, C, C, I, P), of("Py_CompileStringExFlags", O, C, C, I, P, I)
    wrong = "ValueError", "invalid start argument"
    for start in (0, 255, 259, 344, 346, -1):
        same(raised(comp, b"1", b"f", start), wrong)
    same((eval(comp(b"1 + 1", b"f", 258)), comp(b"1", b"na\xc3\xa4", 257).co_filename), (2, "na\xe4"))
    import ast
    f = Flags(0x400, 15)
    t = flags(b"__debug__", b"f", 258, ctypes.addressof(f))
    same((type(t), type(t.body)), (ast.Expression, ast.Name))
    f = Flags(0x8400, 15)
    t = flags(b"__debug__", b"f", 258, ctypes.addressof(f))
    same((type(t), type(t.body)), (ast.Expression, ast.Constant))
    f = Flags(0x8000, 15)
    same(type(flags(b"1", b"f", 258, ctypes.addressof(f))).__name__, "code")
    f = Flags(0, 15)
    flags(b"from __future__ import annotations", b"f", 257, ctypes.addressof(f))
    same(f.flags & 0x1000000, 0x1000000)
    same((both(b"assert 0", b"f", 257, None, 1).co_consts, both(b"assert 0", b"f", 257, None, 0).co_consts == both(b"assert 0", b"f", 257, None, 1).co_consts), (both(b"", b"f", 257, None, 1).co_consts, False))
    same(raised(both, b"1 +", b"f", 258, None, -1)[0], "SyntaxError")

    # running: the globals, and what they get
    string = of("PyRun_String", O, C, I, O, O)
    d = {}
    same((string(b"5", 258, d, d), list(d), d["__builtins__"]), (5, ["__builtins__"], __import__("builtins").__dict__ if isinstance(d["__builtins__"], dict) else __import__("builtins")))
    d = {"__builtins__": {}}
    same(raised(string, b"len", 258, d, d)[0], "NameError")
    real = "SystemError", "globals must be a real dict or a real frozendict"
    same((raised(string, b"5", 7, {}, {}), raised(of("PyRun_String", O, C, I, P, O), b"5", 258, None, {})), (wrong, real))
    same(string(b"5", 258, frozendict(__builtins__={}), {}), 5)
    same(raised(string, b"5", 258, frozendict(), {})[0], "TypeError")

    # the functions that print: 0 or -1, and nothing is left
    text = """import ctypes, sys
api = ctypes.pythonapi
p = api.PyRun_SimpleString
p.argtypes = [ctypes.c_char_p]
print(p(b"y = 6"), y, p(b"1 / 0"), p(b"1 +"), sys.last_type.__name__)
p(b"raise SystemExit(4)")
print("not here")"""
    r = run("-c", text)
    same((r[0], r[1], r[2].count("Traceback"), "ZeroDivisionError" in r[2], "SyntaxError" in r[2]), (4, "0 6 -1 -1 SyntaxError\n", 1, True, True))
    # files of C: closeit
    libc = ctypes.CDLL(None)
    libc.fopen.restype, libc.fopen.argtypes, libc.fclose.argtypes, libc.ftell.argtypes = P, [C, C], [P], [P]
    path = os.path.join(where, "j.py").encode()
    Path(os.fsdecode(path)).write_text("z = __name__ if '__name__' in globals() else 'no name'\n")
    d = {}
    fp = libc.fopen(path, b"r")
    of("PyRun_File", O, P, C, I, O, O)(fp, path, 257, d, d)
    same((d["z"], libc.ftell(fp) > 0, libc.fclose(fp)), ("no name", True, 0))
    fp = libc.fopen(path, b"r")
    of("PyRun_FileEx", O, P, C, I, O, O, I)(fp, path, 257, d, d, 1)
    fp = libc.fopen(path, b"r")
    same(raised(of("PyRun_FileEx", O, P, C, I, O, O, I), fp, path, 5, d, d, 1), wrong)
    # a start that is refused leaves the file open, though closeit is 1
    same((libc.ftell(fp), libc.fclose(fp)), (0, 0))
    fp = libc.fopen(path, b"r")
    same(of("PyRun_SimpleFile", I, P, C)(fp, path), 0)
    same((sys.modules["__main__"].z, sys.modules["__main__"].__file__ == __file__, libc.fclose(fp)), ("__main__", True, 0))
    print("the sources have run")


with tempfile.TemporaryDirectory() as where:
    main(where)
