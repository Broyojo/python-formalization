"""Programs of their own, for difftest/corelibs_pex.py: the exit code and the stderr that SystemExit, sys.excepthook, sys.stderr and the module traceback give. It ends with the line that the difftest waits for."""

import subprocess
import sys

TB = 'Traceback (most recent call last):\n  File "<string>", line %d, in <module>\n'
# the program; its exit code; its stderr, or a function that looks at it
PLAIN = [
    # SystemExit: None, numbers, bool, large numbers, a text, an object, a str() that fails
    ("raise SystemExit", 0, ""),
    ("raise SystemExit(None)", 0, ""),
    ("raise SystemExit(0)", 0, ""),
    ("raise SystemExit(3)", 3, ""),
    ("raise SystemExit(True)", 1, ""),
    ("raise SystemExit(False)", 0, ""),
    ("raise SystemExit(256)", 0, ""),
    ("raise SystemExit(-1)", 255, ""),
    ("raise SystemExit(2**32 + 7)", 7, ""),
    ("raise SystemExit(2**63)", 255, ""),
    ("raise SystemExit(-10**30)", 255, ""),
    ("class I(int): pass\nraise SystemExit(I(9))", 9, ""),
    ("raise SystemExit('bye')", 1, "bye\n"),
    ("raise SystemExit('')", 1, "\n"),
    ("raise SystemExit(2.5)", 1, "2.5\n"),
    ("raise SystemExit(1, 2)", 1, "(1, 2)\n"),
    ("class C:\n    def __str__(self): 1 / 0\nraise SystemExit(C())", 1, "\n"),
    ("class C:\n    def __str__(self): raise SystemExit(5)\nraise SystemExit(C())", 1, "\n"),
    # a code that raises, or is given later
    ("class E(SystemExit):\n    @property\n    def code(self): 1 / 0\nraise E('text')", 1, "text\n"),
    ("class E(SystemExit): pass\ne = E(4)\ne.code = 6\nraise e", 6, ""),
    ("class E(SystemExit): code = 8\nraise E(4)", 8, ""),
    # where the text goes
    ("import sys\nsys.stderr = None\nraise SystemExit('bye')", 1, "bye\n"),
    ("import sys\ndel sys.stderr\nraise SystemExit('bye')", 1, "bye\n"),
    ("import sys\nclass F:\n    def write(self, t): raise OSError\n    def flush(self): pass\nsys.stderr = F()\nraise SystemExit('bye')", 1, "\n"),
    # without flush() the end of Python, which is behind Py_Exit(), makes 120 of it
    ("import sys\nclass F:\n    def write(self, t): raise OSError\nsys.stderr = F()\nraise SystemExit('bye')", 120, "\n"),
    # the hook is not asked for SystemExit, and sys.last_exc is not set
    ("import sys\nsys.excepthook = lambda *a: print('hook', file=sys.stderr)\nraise SystemExit(2)", 2, ""),
    # an exception with the hook, without one, and with one that fails
    ("1 / 0", 1, TB % 1 + "    1 / 0\n    ~~^~~\nZeroDivisionError: division by zero\n"),
    ("import sys\nsys.excepthook = lambda t, e, tb: print(t is type(e), e, tb is e.__traceback__, sys.last_exc is e, sys.last_type is t, sys.last_value is e, sys.last_traceback is tb, file=sys.stderr)\n1 / 0", 1, "True division by zero True True True True True\n"),
    ("import sys\ndel sys.excepthook\n1 / 0", 1, lambda t: t.startswith("sys.excepthook is missing\nTraceback (") and t.endswith("ZeroDivisionError: division by zero\n")),
    ("import sys\nsys.excepthook = None\n1 / 0", 1, lambda t: t.startswith("Error in sys.excepthook:\nTypeError: 'NoneType' object is not callable\n\nOriginal exception was:\nTraceback (") and t.endswith("ZeroDivisionError: division by zero\n")),
    ("import sys\ndef hook(*a): raise KeyError('k')\nsys.excepthook = hook\n1 / 0", 1, lambda t: t.startswith("Error in sys.excepthook:\nTraceback (") and "\nKeyError: 'k'\n\nOriginal exception was:\nTraceback (" in t and t.endswith("ZeroDivisionError: division by zero\n")),
    ("import sys\ndef hook(*a): raise SystemExit(7)\nsys.excepthook = hook\n1 / 0", 7, ""),
    ("import sys\ndef hook(*a): raise SystemExit('from the hook')\nsys.excepthook = hook\n1 / 0", 1, "from the hook\n"),
    # an audit hook that fails: RuntimeError means no output, another exception is told and the hook runs
    ("import sys\ndef audit(e, a):\n    if e == 'sys.excepthook': raise RuntimeError\nsys.addaudithook(audit)\n1 / 0", 1, ""),
    ("import sys\nsys.excepthook = lambda *a: print('hook', file=sys.stderr)\ndef audit(e, a):\n    if e == 'sys.excepthook': raise ValueError('no')\nsys.addaudithook(audit)\n1 / 0", 1, lambda t: t.startswith("Exception ignored in audit hook") and t.endswith("ValueError: no\nhook\n")),
    # sys.stderr for an exception: None gives no output, a missing one is told on the stderr of C
    ("import sys\nsys.stderr = None\n1 / 0", 1, ""),
    ("import sys\ndel sys.stderr\n1 / 0", 1, lambda t: "object type name: ZeroDivisionError\n" in t and t.endswith("lost sys.stderr\n")),
    # the module traceback is missing: the printing in C; the line of a SyntaxError is always 0 there
    ("import sys\nsys.modules['traceback'] = None\ntry:\n    {}['k']\nexcept KeyError as e:\n    raise ValueError('v') from e", 1, 'Traceback (most recent call last):\n  File "<string>", line 4, in <module>\nKeyError: \'k\'\n\nThe above exception was the direct cause of the following exception:\n\nTraceback (most recent call last):\n  File "<string>", line 6, in <module>\nValueError: v\n'),
    ("import sys\nsys.modules['traceback'] = None\ncompile('\\n\\n(', 'f.py', 'exec')", 1, 'Traceback (most recent call last):\n  File "<string>", line 3, in <module>\n  File "f.py", line 0\nSyntaxError: \'(\' was never closed (f.py, line 3)\n'),
    ("import sys\nsys.modules['traceback'] = None\nraise ExceptionGroup('g', [ValueError(1), KeyError(2)])", 1, TB % 3 + "ExceptionGroup: g (2 sub-exceptions)\n"),
    # with it: groups, notes, and a cycle
    ("raise ExceptionGroup('g', [ValueError(1)])", 1, "  + Exception Group Traceback (most recent call last):\n  |   File \"<string>\", line 1, in <module>\n  |     raise ExceptionGroup('g', [ValueError(1)])\n  | ExceptionGroup: g (1 sub-exception)\n  +-+---------------- 1 ----------------\n    | ValueError: 1\n    +------------------------------------\n"),
    ("e = ValueError('v')\ne.add_note('a note')\ne.__cause__ = e\nraise e", 1, TB % 4 + "    raise e\nValueError: v\na note\n"),
]
# the same with -i, which has no end by SystemExit: the exception is printed, and then the prompt reads the end of stdin
INSPECT = [("raise SystemExit(3)", 0, lambda t: "SystemExit: 3\n" in t), ("raise SystemExit", 0, lambda t: "SystemExit\n" in t)]


def run(program, *flags):
    r = subprocess.run([sys.executable, "-I", "-S", *flags, "-c", program], capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
    return r.returncode, r.stderr


def main():
    wrong = 0
    for flags, l in ((), PLAIN), (("-i",), INSPECT):
        for program, code, text in l:
            got = run(program, *flags)
            if got[0] != code or not (text(got[1]) if callable(text) else text == got[1]):
                print("%r gives %r, not %r" % (program, got, (code, text)))
                wrong += 1
    # KeyboardInterrupt ends the process by the signal
    r = run("raise KeyboardInterrupt")
    if r[0] != -2 or not r[1].endswith("KeyboardInterrupt\n"):
        print("KeyboardInterrupt", r)
        wrong += 1
    assert not wrong
    print("the programs have ended")


main()
