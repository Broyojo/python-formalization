"""The frames of importlib in a traceback, remove_importlib_frames() of Python/import.c: lean/PyLean/CoreLibs/Imr against __import__() of this python3.

_find_and_load() of importlib is replaced by a function that raises an exception with a traceback made for the case; its own entry is the first of this traceback. Then __import__() calls remove_importlib_frames(), and the test looks at the traceback that comes out and at tb_next of each traceback object."""

import ctypes
import sys
import types

import common

import _frozen_importlib

FILES = ["<frozen importlib._bootstrap>", "<frozen importlib._bootstrap_external>", "x.py", "<frozen importlib>", "<frozen importlib._bootstrap>x", "importlib/_bootstrap.py"]
NAMES = ["_call_with_frames_removed", "_find_and_load", "f", "_call_with_frames_removedx"]
get, put = ctypes.pythonapi.PyConfig_Get, ctypes.pythonapi.PyConfig_Set
get.argtypes, get.restype = [ctypes.c_char_p], ctypes.py_object
put.argtypes, put.restype = [ctypes.c_char_p, ctypes.py_object], ctypes.c_int
FRAME, RAISE = {}, {}
for f in FILES:
    for n in NAMES:
        space = {"sys": sys}
        exec(compile("def %s(): return sys._getframe()" % n, f, "exec"), space)
        FRAME[f, n] = space[n]()
        exec(compile("def %s(*a):\n global tb\n try: raise sys.corelibs_imr_e.with_traceback(sys.corelibs_imr_tb)\n finally: tb = sys.corelibs_imr_e.__traceback__" % n, f, "exec"), space)
        RAISE[f, n] = space[n], space
COUNT = {}
RESULT = {}


class Sub(ImportError):
    pass


def gen_case(rng):
    n = rng.choice([1, 1, 2, 3, 4, 5, 6, 8, 12])
    lib = rng.choice([0.5, 0.8, 0.9])
    files = [rng.choice(FILES[:2]) if rng.random() < lib else rng.choice(FILES[2:]) for _ in range(n)]
    names = [rng.choice(NAMES[:1] * rng.choice([0, 1, 2]) + NAMES[1:]) for _ in range(n)]
    kind = rng.choice([ImportError, ModuleNotFoundError, Sub, ValueError, KeyError, KeyboardInterrupt, SyntaxError, AttributeError])
    verbose = rng.choice([1, 2]) if rng.random() < 0.1 else 0
    tb, tbs = None, []
    for f, m in zip(files[:0:-1], names[:0:-1]):
        tb = types.TracebackType(tb, FRAME[f, m], 0, 1)
        tbs.insert(0, tb)
    e = kind("corelibs_imr")
    function, space = RAISE[files[0], names[0]]
    sys.corelibs_imr_e, sys.corelibs_imr_tb = e, tb
    was, _frozen_importlib._find_and_load = _frozen_importlib._find_and_load, function
    try:
        if verbose:
            put(b"verbose", verbose)
        try:
            __import__("corelibs_imr_no")
        except BaseException as x:
            assert x is e
            out = x.__traceback__.tb_next
        else:
            raise AssertionError
    finally:
        _frozen_importlib._find_and_load = was
        if verbose:
            put(b"verbose", 0)
    # The entry of the function that raises, as it was before remove_importlib_frames()
    first = space.pop("tb")
    assert first.tb_frame.f_code is function.__code__
    tbs.insert(0, first)
    number = lambda t: -1 if t is None else next(i for i, x in enumerate(tbs) if x is t)
    chain = []
    while out is not None:
        chain.append(number(out))
        out = out.tb_next
    c = {"mod": "corelibs", "fn": "imr.trim", "files": files, "names": names, "importError": issubclass(kind, ImportError), "verbose": verbose}
    RESULT[id(c)] = {"ok": [chain, [number(t.tb_next) for t in tbs]]}
    k = "verbose" if verbose else "ImportError" if issubclass(kind, ImportError) else "another exception"
    a = COUNT.setdefault(k, [0, 0])
    a[0] += 1
    a[1] += len(chain) < n
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases in which an entry goes
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
