"""Differential test of Lib/curses/textpad.py.

    python3 difftest/textlibs_textpadmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the window, bytes() and, where another function calls them, Textbox, rectangle() and curses.newwin() are stand-ins that write down what is asked of them and give or raise something made at random. The places are mostly those of a small window. No terminal is used.
"""

import ast
import curses
import curses.ascii
import curses.textpad as M
import linecache
import sys

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"()": .15, "._decode": .1}
BAD = [curses.error, TypeError, ValueError, KeyboardInterrupt]
U.ERR += [curses.error]
K = M.Textbox
A = curses.ascii
assert (curses.A_CHARTEXT, curses.A_ATTRIBUTES) == (0xff, 0xffffff00)
assert (curses.KEY_LEFT, curses.KEY_RIGHT, curses.KEY_UP, curses.KEY_DOWN, curses.KEY_BACKSPACE) == (260, 261, 259, 258, 263)
CORNERS = ["VLINE", "HLINE", "ULCORNER", "URCORNER", "LRCORNER", "LLCORNER"]
for n in CORNERS:                       # initscr() sets them
    c = type("curses.ACS_" + n, (), {})
    c.__qualname__ = c.__name__
    setattr(curses, "ACS_" + n, c)
T.VALUES[type] = lambda x: {"m": x.__name__}
main = next(n for n in ast.parse(open(M.__file__).read()).body if isinstance(n, ast.If))
main.body = main.body[:1]
ROOM = {}
exec(compile(ast.Module(main.body, []), M.__file__, "exec"), M.__dict__, ROOM)


def out(w):
    """A comparison of two objects of which the type of one is a subclass of the type of the other, where Python asks the subclass first, is no case, and neither is one with an object that has no order, where Python asks the other one."""
    Y.NOW[0] = C.LAST[0] = w
    call = w.call
    if w.op in ("TX.frame", "TX.test", "TX.init"):      # long rows of calls
        w.aims = {"()": .04}

    def asked(n, a, *l, **k):
        if n in ("<", "<=", ">", ">="):
            f = sys._getframe(1)
            while f.f_code.co_filename != M.__file__:
                f = f.f_back
            if f" {n} " not in linecache.getline(M.__file__, f.f_lineno):       # the second object is asked
                raise U.P.Shape
        return call(n, a, *l, **k)
    w.call = asked
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    new = []
    if w.op == "TX.decode":
        new = [(M, "bytes", lambda l: w.call("bytes", (known(l),), {}, lambda w: X(w, {"decode": meth(letter, BAD)}), [MemoryError]))]
    if w.op == "TX.test":
        new = [(curses, "newwin", fn("curses.newwin")), (M, "rectangle", fn("rectangle")), (M, "Textbox", fn("Textbox", lambda w: X(w, {"edit": meth(r_("text\n", "", X), BAD)})))]
    return V.Both(P.out(w), Patch(*new))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


place = most(r_(0, 0, 1, 1, 2, 3), r_(X, True, -1, 10 ** 20, lambda w: flt(w, 1.5)))
size = most(r_(0, 1, 1, 2, 3), r_(True, -1, lambda w: flt(w, 1.5)))
pair = most(lambda w: (place(w), place(w)), r_((), (1,), (1, 2, 3), None, lambda w: known([1, 2])))
letter = most(r_("a", " ", " ", "é", "\x01", "\ufffd"), r_(X, "", "ab"))
cell = most(r_(97, 32, 7, 97 | 1 << 21, 255, 32 | 1 << 8, 1 << 31 | 5), r_(0, True, -1, 1 << 40, None, "a", lambda w: flt(w, 1.0)))
window = lambda w: X(w, {"getmaxyx": meth(pair, BAD), "getyx": meth(pair, BAD), "encoding": r_("utf-8", "latin-1", None), "instr": meth(lambda w: Row(w, {"decode": meth(letter, BAD)}), BAD), "inch": meth(cell, BAD), "getch": meth(key, BAD),
                         **{n: meth(None, BAD) for n in ("vline", "hline", "addstr", "keypad", "insch", "addch", "move", "delch", "deleteln", "clrtoeol", "refresh", "insertln")}})


class Row(X):
    """The bytes that instr() gives"""
    decode = lambda self, *a: self.w.call("decode", (self, *a), {}, letter, BAD)
    __getitem__ = lambda self, i: self.w.call("[]", (self, i), {}, r_(97, 32, 233, 0, 255), [IndexError])


Row.__name__ = Row.__qualname__ = "AnObject"
COMMANDS = [A.SOH, A.STX, 260, A.BS, 263, A.DEL, A.EOT, A.ENQ, A.ACK, 261, A.BEL, A.NL, A.VT, A.FF, A.SO, 258, A.SI, A.DLE, 259]
key = most(r_(*COMMANDS, *COMMANDS, 97, 32, 65, 300, 9, 97 | 1 << 21), r_(0, -1, 255, 256, True, False, None, "a", "", X, lambda w: flt(w, 1.0), b"a", 10 ** 30))
flag = r_(1, 0, True, False, X)
box = lambda w, size: X(w, {"win": window, "maxy": size, "maxx": size, "stripspaces": flag, "insert_mode": flag, "_decode": meth(letter, BAD), "_char_at": meth(letter, BAD), "_cell_at": meth(cell, BAD), "_isprint": meth(r_(True, True, False, X), BAD), "_printable_key": meth(r_(False, False, False, False, False, False, False, True, X), BAD),
                     "_end_of_line": meth(place, BAD), "_insert_printable_char": meth(None, BAD), "_update_max_yx": meth(None, BAD), "do_command": meth(r_(1, 1, 0, X), BAD), "gather": meth(r_("text\n", X), BAD)})
me = lambda w: box(w, place)
spot = lambda w: w.rng.choice([(), (place(w), place(w))])
add("TX.frame", M.rectangle, window, place, place, place, place)
add("TX.init", K.__init__, lambda w: X(w, {"_update_max_yx": meth(None, BAD)}), window, **opt(insert_mode=r_(False, True, X, None)))
add("TX.max", K._update_max_yx, me)
add("TX.decode", K._decode, me, cell)
add("TX.char", lambda o, l: K._char_at(o, *l), me, spot)
add("TX.cell", lambda o, l: K._cell_at(o, *l), me, spot)
add("TX.shown", K._isprint, me, cell, weight=.5)
add("TX.key", K._printable_key, me, key)
add("TX.end", K._end_of_line, me, place, weight=2)
add("TX.insert", K._insert_printable_char, me, cell, weight=4)
add("TX.command", K.do_command, me, key, weight=10)
add("TX.gather", K.gather, lambda w: box(w, size), weight=3)
add("TX.edit", K.edit, me, **opt(validate=most(lambda w: X(w, ret=key), r_(None, 0, "", 5))), weight=3)
add("TX.test", ROOM["test_editbox"], window)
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
