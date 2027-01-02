import PyLean.TextLibs.Tmt.WrongTmt
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Tmt.WrongTmt1
import PyLean.TextLibs.Tmt.WrongTmt2

/-! Lib/timeit.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def TimeitTimerInit : Prop := Law TmtReindent tmtReindent ∧ Law TmtInit tmtInit
theorem timeitTimerInit : TimeitTimerInit := ⟨law tmtReindent_iff, law tmtInit_iff⟩
def TimeitPrintExc : Prop := Law TmtExc tmtExc
theorem timeitPrintExc : TimeitPrintExc := law tmtExc_iff
def TimeitRuns : Prop := Law TmtTimeit tmtTimeit ∧ Law TmtRepeat tmtRepeat ∧ Law TmtAuto tmtAuto
theorem timeitRuns : TimeitRuns := ⟨law tmtTimeit_iff, law tmtRepeat_iff, law tmtAuto_iff⟩
def TimeitFunctions : Prop := Law TmtCall tmtCall ∧ Law TmtCalls tmtCalls
theorem timeitFunctions : TimeitFunctions := ⟨law tmtCall_iff, law tmtCalls_iff⟩

def tmtFrame : String := " Limits that all entries of this file share: self, compile(), exec(), globals(), callable() of an object, Timer() where a function of the module makes one, gc, itertools.repeat(), traceback.print_exc() and linecache.cache are objects and functions of the outside. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. So these laws do not say how long a statement takes, nor what compile() thinks of it. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Where a parameter is left out, the law has the default. default_timer is time.perf_counter as an object that is only handed on. `None.` at the end of a sentence says what the function gives. "
def tmtTried : String := " Difftest: difftest/textlibs_timeitmod.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def tmtEntries : List Entry := [
  { id := "timeit-timer-init", pyFile := "Lib/timeit.py", pyFns := ["reindent", "Timer.__init__"]
    statement := "reindent(src, indent): src with indent blanks after each \"\\n\", none for an indent below 1; the first line stays as it is. For an indent that is no int a TypeError \"can't multiply sequence by non-int of type 'KIND'\", and for an int that does not fit a Py_ssize_t an OverflowError, also when src has no \"\\n\". For an src that is no str, src.replace(\"\\n\", \"\\n\" and the blanks) is called, which is a TypeError for bytes. Timer.__init__(self, stmt='pass', setup='pass', timer=default_timer, globals=None): self.timer = timer. The globals are globals() of timeit when globals is None, and else globals itself, also when it is empty. setup that is a str: it is compiled by compile(setup, '<timeit-src>', 'exec'), and its text with 4 blanks after each \"\\n\" goes into the template; a callable setup: `_setup()` goes there, and the function gets the parameter `_setup=_setup`; else a ValueError \"setup is neither a string nor callable\". Then stmt in the same way, with 8 blanks, `_stmt()`, `_stmt=_stmt` and \"stmt is neither a string nor callable\"; a str is compiled behind the setup text and \"\\n\" when setup is a str, and alone when it is a function. self.src = the template `def inner(_it, _timer...)` with these texts, which the law writes out. It is compiled by compile(src, '<timeit-src>', 'exec') and run by exec(code, globals, names), where names is a new dict with _setup and _stmt for those that are functions. self.inner = what this leaves in names as inner. When a check or a compile() fails, self.timer is set already, and self.inner is not."
    source := "Lib/timeit.py:36-106", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TimeitTimerInit, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.timeitTimerInit
    notes := "Tmt/Model.lean. exec() stands in the law for the call together with the look at names['inner']; its KeyError for source without an inner is an exception of this call. An indent with a * or an __index__ of its own, and the MemoryError of a count that fits but is too great, are not covered. The OverflowError has the text \"cannot fit 'int' into an index-sized integer\" in the law; the interpreter gives \"Python int too large to convert to C ssize_t\" once the line has run often enough to be specialized (Python/specialize.c:2150), and the difftest takes the two for one. In the template the pieces are put in without a look at braces in them. Wrong functions refuted (Tmt/WrongTmt1.lean): tmtReindent_wrong1 to 5, tmtInit_wrong1 to 12." ++ utFrame ++ whFrame ++ tmtFrame ++ tmtTried },
  { id := "timeit-print-exc", pyFile := "Lib/timeit.py", pyFns := ["Timer.print_exc"]
    statement := "Timer.print_exc(self, file=None, **kwargs): unless self.src is None, linecache.cache['<timeit-src>'] = (len(self.src), None, self.src.split(\"\\n\"), '<timeit-src>'), where self.src is read once for the test, once for len() and once for split(). Then traceback.print_exc(file=file, colorize=False, **kwargs) is called; a colorize that was given is handed on as it is, in its place among the others, also when it is None. None."
    source := "Lib/timeit.py:108-139", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TimeitPrintExc, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.timeitPrintExc
    notes := "Tmt/Model.lean. Which exception is printed is found by traceback.print_exc() itself and is not in the law. A file by position and by name are the same. Wrong functions refuted (Tmt/WrongTmt1.lean): tmtExc_wrong1 to 5." ++ utFrame ++ whFrame ++ tmtFrame ++ tmtTried },
  { id := "timeit-runs", pyFile := "Lib/timeit.py", pyFns := ["Timer.timeit", "Timer.repeat", "Timer.autorange"]
    statement := "Timer.timeit(self, number=1000000): itertools.repeat(None, number), then gc.isenabled(), then gc.disable(), and self.inner(it, self.timer) gives the answer. Afterwards gc.enable() is called when isenabled() gave something true, also when self.inner raised an exception of any kind, which then goes on; an exception of gc.enable() comes in its place. When isenabled() gave something false, the collector stays off. An exception of itertools.repeat() or gc.disable() comes before this. Timer.repeat(self, repeat=5, number=1000000): a new list of the answers of self.timeit(number), which is asked repeat times, one after the other; the empty list for a repeat below 1; a TypeError \"'KIND' object cannot be interpreted as an integer\" for one that is no int. Timer.autorange(self, callback=None, target_time=0.2): for number = 1, 2, 5, 10, 20, 50, 100 and so on, time_taken = self.timeit(number); then callback(number, time_taken) is called when callback is true; and the answer is (number, time_taken) for the first one with time_taken >= target_time."
    source := "Lib/timeit.py:141-207", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TimeitRuns, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.timeitRuns
    notes := "Tmt/Model.lean. A time that never reaches the target makes autorange() run for ever; the law gives no outcome then. A repeat with an __index__ of its own is not covered. Wrong functions refuted (Tmt/WrongTmt1.lean, Tmt/WrongTmt2.lean): tmtTimeit_wrong1 to 6, tmtRepeat_wrong1 to 6, tmtAuto_wrong1 to 6." ++ utFrame ++ whFrame ++ tmtFrame ++ tmtTried },
  { id := "timeit-functions", pyFile := "Lib/timeit.py", pyFns := ["timeit", "repeat"]
    statement := "timeit(stmt='pass', setup='pass', timer=default_timer, number=1000000, globals=None): Timer(stmt, setup, timer, globals).timeit(number). repeat(stmt='pass', setup='pass', timer=default_timer, repeat=5, number=1000000, globals=None): Timer(stmt, setup, timer, globals).repeat(repeat, number). The answer is given as it is. An exception of Timer() comes before the method is read."
    source := "Lib/timeit.py:210-219", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TimeitFunctions, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.timeitFunctions
    notes := "Tmt/Model.lean. Wrong functions refuted (Tmt/WrongTmt2.lean): tmtCall_wrong1 to 5, tmtCalls_wrong1 to 5." ++ utFrame ++ whFrame ++ tmtFrame ++ tmtTried }
]
end PyLean.TextLibs
