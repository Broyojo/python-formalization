import PyLean.TextLibs.Tmm.WrongTmm
import PyLean.TextLibs.Tmt.Entries
import PyLean.TextLibs.Tmm.WrongTmm1
import PyLean.TextLibs.Tmm.WrongTmm2
import PyLean.TextLibs.Tmm.WrongTmm3

/-! Lib/timeit.py, main(): the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def TimeitMain : Prop := Law (fun p : Option V × Option V => TmmMain p.1 p.2) (fun p => tmmMain p.1 p.2) ∧ Law (fun p : V × V × V × V × V => TmmRun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (fun p => tmmRun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧ Law (fun p : TmmLook × Int × Binary64.F64 => TmmSay p.1 p.2.1 p.2.2) (fun p => tmmSay p.1 p.2.1 p.2.2)
theorem timeitMain : TimeitMain := ⟨law tmmMain_iff, law tmmRun_iff, law tmmSay_iff⟩

def tmmFrame : String := " Limits: argparse.ArgumentParser() and its parser, what parse_args() gives, Timer() and its object, _colorize, sys.argv, sys.path, sys.stderr, print() and warnings.warn_explicit() are objects and functions of the outside. What main() reads of them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind, unless a kind is named here. From parse_args() come what the options promise: lists of texts for statement and setup, ints for number, repeat and verbose, and for unit None or one of the four names; process, target_time and the other objects may be anything. The times of t.repeat() are a list of floats, and the number of t.autorange() is an int, so a _wrap_timer whose clock counts in ints is not covered. A verbose so great that % refuses the precision is left out. An exception is known by its class names and its text. "
def tmmTried : String := " Difftest: difftest/textlibs_timeitmod.py: the real main() runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, with the same texts, and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def tmmEntries : List Entry := [
  { id := "timeit-main", pyFile := "Lib/timeit.py", pyFns := ["main"]
    statement := "main(args=None, *, _wrap_timer=None). For args None, or left out, sys.argv[1:] is taken. c = _colorize.can_colorize(), and the theme is _colorize.get_theme(force_color=c).timeit. The parser is made with its description and its epilog, and the seven options and the statement are added with their settings, which the law lists. A SystemExit of parse_args() goes no further: its code is given; another exception goes on. The timer is time.process_time when process is true and else default_timer. The statement and the setup are the texts of their lists with a newline between two of them, and 'pass' when this is empty. At least one repeat is made. '.' is put in front of sys.path, then _wrap_timer(timer) takes the place of the timer unless _wrap_timer is None, and t = Timer(stmt, setup, timer). For the number 0, t.autorange(callback, target_time) finds it, where callback is None when verbose is 0; an empty line is printed afterwards when verbose is not 0. Then t.repeat(repeat, number). An exception of any kind in one of these two, or in this empty line, is shown by t.print_exc(colorize=c), and 1 is given. For verbose the line 'raw times: ' with all times, and an empty line, are printed. Then the line '<number> loops, best of <repeat>: <time> per loop' with the shortest time of one loop, where 'loop' stands for the number 1. When the longest time is at least four times the shortest one, print(file=sys.stderr) and warnings.warn_explicit(text, UserWarning, '', 0) follow, with both times in the text. None. A time is written with the unit that was asked for, or else with the greatest of sec, msec, usec and nsec that is not greater than the time, and nsec when there is none, as for a nan; the digits are those of '%.*g' with the precision 3, and one more for each verbose after the first. The times are divided and compared as exact doubles. A number 0 from autorange() is a ZeroDivisionError, a number that no double can hold an OverflowError, and no time at all the ValueError of min(). The callback(number, time_taken): prints '<number> loops -> <time> sec', again with 'loop' for the number 1. None."
    source := "Lib/timeit.py:222-427", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TimeitMain, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.timeitMain
    notes := "Tmm/Model.lean. The colours of the theme stand in the texts where the source has them, and the law tells each place. The callback is in the law of main() as a value that holds the theme, the reset text and the precision; the third conjunct tells what a call of it does. The second conjunct is the part of main() after the parser, which the law of main() holds too. Wrong functions refuted (Tmm/WrongTmm1.lean, Tmm/WrongTmm2.lean, Tmm/WrongTmm3.lean): tmmMain_wrong1 to 6, tmmRun_wrong1 to 22, tmmSay_wrong1 to 4." ++ utFrame ++ whFrame ++ tmmFrame ++ tmmTried }
]
end PyLean.TextLibs
