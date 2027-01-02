"""Differential test of Lib/_pyrepl/commands.py: the commands that do not change the buffer themselves.

    python3 difftest/textlibs_pyreplcommands.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the reader, its console, os, time, the pager and the helper are stand-ins that write down what is asked of them and give or raise something made at random. No signal is sent and no terminal is used.
"""

import sys
import types

import site

import _sitebuiltins
from _pyrepl import commands as M, pager

import common
import textlibs_interps as I
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {}
BAD = [ValueError, KeyboardInterrupt, OSError]


def a_list(l):
    """A list that the module makes and hands on is a list and no tuple"""
    return {"d": {"d": [U.val(v) for v in l]}}


T.VALUES[list] = a_list


class Guard(X):
    """What reader.suspend() gives"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, X, [OSError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, lambda w: None, [OSError])


Guard.__name__ = Guard.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    new = [(M, "issubclass", fn("issubclass", r_(True, False), [TypeError])), (M, "trace", fn("trace", None, [OSError])), (M, "os", NS(getpid=fn("os.getpid", r_(12, 345), []), kill=fn("os.kill", None, [OSError]), linesep="\n")),
           (M, "time", NS(time=fn("time.time", r_(5, lambda w: flt(w, 1.5), 7, X), []))), (M, "RenderedScreen", NS(empty=fn("RenderedScreen.empty", X, []))), (_sitebuiltins, "_Helper", fn("_sitebuiltins._Helper", lambda w: X(w, {}, some), [TypeError])),
           (pager, "get_pager", fn("get_pager", lambda w: X(w, {}, None), [OSError])), (site, "gethistoryfile", fn("gethistoryfile", r_("/h", X), [OSError]))]
    return V.Both(P.out(w), Patch(*new))


def add(n, f, *fixed, **k):
    n = "PC." + n

    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


count = most(r_(1, 1, 1, 2, 3, 0), r_(-1, True, None, "a", 2.0, 1.5, ()))
place = r_(0, 1, 2, 3, 5)
text = r_("ab", "x\n", "", "é", "1")
pending = lambda w: X(w, {"data": most(r_("", "abc", "é'"), r_(None, 5, b"a"))})
tail = lambda w: X(w, {"data": w.rng.choice(["abc", "\x1b[201~", "x\x1b[201~y", "\x1b[20", "1~", "\x1b[201~", "", "\x1b[201~\x1b[201~z"]) if w.rng.random() < .97 else w.rng.choice([lambda w: None, 5])})
console = lambda w: X(w, {"clear": meth(None, BAD), "finish": meth(None, BAD), "prepare": meth(None, BAD), "restore": meth(None, BAD), "repaint": meth(None, BAD), "getpending": meth(tail if w.op == "PC.bracketed" else pending, [OSError]), "sync_rendered_screen": meth(None, BAD), "posxy": r_((0, 1), X)})


def reader(w):
    arg, pos = w.rng.choice([None, None, 0, 1, 5, -1, -3, 42]), place(w)
    same = lambda v: lambda w: v
    return X(w, {"console": console, "arg": same(arg), "pos": same(pos), "buffer": r_(lambda w: known(["a", "b"]), lambda w: known([]), lambda w: known(["a", "b", "\n", "c", "d"])), "history": r_(lambda w: known([]), lambda w: known(["a"]), lambda w: known(["a", "é\n", ""])),
        "kill_ring": r_(lambda w: known([]), lambda w: known([known(["a"])]), lambda w: known([known(["a"]), known(["b", "c"])])), "paste_mode": boolish, **{n: meth(None, BAD) for n in ("invalidate_prompt", "invalidate_full", "invalidate_buffer", "error", "insert", "finish")},
        **{n: meth(place, [IndexError]) for n in ("bol", "eol", "bow", "eow")}, "get_arg": meth(count, [ValueError]), "suspend": meth(lambda w: Guard(w), [ValueError])})


words = lambda w: known(w.rng.choice([["a"], ["a", "b"], ["\x1b", "é"], ["'"], []] if w.op != "PC.digit" else [["-"], ["5"], ["-"], ["7"], ["a", "3"], ["0"], ["\u0663"], ["x"], ["\u00b2"], ["12"], [""], ["-1"], []]))
me = lambda w: X(w, {"reader": (lambda r: lambda w: r)(reader(w)), "event": (lambda e: lambda w: e)(words(w)), "event_name": r_("left", "é", "%s", ""), "kill_range": meth(None, [ValueError, IndexError])})
add("init", M.Command.__init__, X, some, some, some)
add("do", M.Command.do, X)
add("accept", M.accept.do, X)
add("kill", M.is_kill, r_(None, X))
add("yankis", M.is_yank, r_(None, X))
for n, f in dict(digit=M.digit_arg, clear=M.clear_screen, refresh=M.refresh, repaint=M.repaint, discard=M.unix_line_discard, rubout=M.unix_word_rubout, backrub=M.backward_kill_word, killword=M.kill_word, yank=M.yank, interrupt=M.interrupt, ctrlc=M.ctrl_c, suspend=M.suspend, left=M.left, right=M.right, bol=M.beginning_of_line, eol=M.end_of_line, home=M.home, end=M.end, forward=M.forward_word, backward=M.backward_word, self=M.self_insert, newline=M.insert_nl, help=M.help, badkey=M.invalid_key, badcommand=M.invalid_command, history=M.show_history, paste=M.paste_mode, bracketed=M.perform_bracketed_paste).items():
    add(n, f.do, me, weight=3 if n in ("digit", "self", "left", "right", "bracketed", "suspend") else 1)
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
