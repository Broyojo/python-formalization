"""Differential test of Lib/curses/ascii.py.

    python3 difftest/textlibs_cursesascii.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The file is loaded without the package curses, whose C module may not be there. An object that is given writes down each operation that it is asked for and gives something made at random.
"""

import importlib.util
import os
import sys

import common
from textlibs_lzbfiles import C, F, P, T, U, X, Y, boolish, flt, known, most, r_

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {}
spec = importlib.util.spec_from_file_location("curses_ascii", os.path.join(os.path.dirname(os.__file__), "curses", "ascii.py"))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
NAMES = ["_ctoi", "isalnum", "isalpha", "isascii", "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint", "ispunct", "isspace", "isupper", "isxdigit", "isctrl", "ismeta", "ascii", "ctrl", "alt", "unctrl"]


class Char(X):
    """An object with the operators that the file uses"""
    __lt__, __gt__, __le__, __ge__ = [(lambda n: lambda self, o: self.w.call(n, (self, o), {}, boolish, [TypeError]))(n) for n in ("<", ">", "<=", ">=")]
    __and__ = lambda self, o: self.w.call("&", (self, o), {}, bits, [TypeError])
    __or__ = lambda self, o: self.w.call("|", (self, o), {}, bits, [TypeError])


class Text(str):
    """A subclass of str"""


Char.__name__ = Char.__qualname__ = "AnObject"
T.VALUES[Text] = lambda x: U.val(str(x))
bits = r_(5, 65, 126, 127, 0, 200, 0x10ffff, 0x110000, -1, -40, 2 ** 31, 2 ** 63, 2 ** 70)
EDGES = sorted({e + d for e in (0, 9, 13, 31, 32, 33, 48, 57, 65, 70, 90, 97, 102, 122, 126, 127, 128, 159, 160, 255, 256) for d in (-1, 0, 1)})
number = lambda w: w.rng.choice([w.rng.choice(EDGES), w.rng.choice(EDGES), w.rng.randrange(128), w.rng.randrange(-300, 300)])
letter = lambda w: chr(w.rng.choice([w.rng.choice(EDGES[1:]), w.rng.randrange(128), w.rng.randrange(128), 0x10ffff, 0xd800, w.rng.randrange(0x110000)]))
odd = r_("", "ab", "a\n", Text("a"), Text("ab"), None, True, False, b"a", b"", bytearray(b"a"), (), (1,), ("a", "b"), lambda w: known([65]), lambda w: known({}), 2 ** 63, -2 ** 70, 10 ** 30, *[lambda w, x=x: flt(w, x) for x in (65.0, 65.5, 9.0, 32.0, 127.0, 126.5, -0.0, 1e308, float("nan"), float("inf"), float("-inf"))], Char, Char, Char, Char)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        Y.NOW[0] = C.LAST[0] = w
        return P.out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


for n in NAMES:
    add("AS." + n, getattr(A, n), most(r_(number, letter), odd), weight=3 if n in ("unctrl", "ispunct", "isxdigit", "iscntrl") else 1)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
