import PyLean.Registry
import PyLean.CoreLibs.TraceMod.Laws
import PyLean.CoreLibs.TraceMod.Entries

/-! Lib/trace.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.TraceMod
open PyLean.Registry

def IgnoreAll : Prop := NamesLaw names ∧ IgnoredLaw isIgnored
theorem ignoreAll_proven : IgnoreAll := ⟨names_law, ignored_law⟩
def IgnoreWrong : Prop := ¬NamesLaw wNa1 ∧ ¬NamesLaw wNa2 ∧ ¬NamesLaw wNa3 ∧ ¬NamesLaw wNa4 ∧ ¬IgnoredLaw wIg1 ∧ ¬IgnoredLaw wIg2 ∧ ¬IgnoredLaw wIg3
theorem ignoreWrong_proven : IgnoreWrong := ⟨wNa1_no, wNa2_no, wNa3_no, wNa4_no, wIg1_no, wIg2_no, wIg3_no⟩
def UpdateAll : Prop := UpdateLaw @update
theorem updateAll_proven : UpdateAll := update_law
def UpdateWrong : Prop := ¬UpdateLaw @wUp1 ∧ ¬UpdateLaw @wUp2 ∧ ¬UpdateLaw @wUp3
theorem updateWrong_proven : UpdateWrong := ⟨wUp1_no, wUp2_no, wUp3_no⟩
def LinesAll : Prop := LinesLaw linesOf ∧ FindLaw findLines
theorem linesAll_proven : LinesAll := ⟨lines_law, find_law⟩
def LinesWrong : Prop := ¬LinesLaw wLi1 ∧ ¬LinesLaw wLi2 ∧ ¬LinesLaw wLi3 ∧ ¬FindLaw wFi1 ∧ ¬FindLaw wFi2 ∧ ¬FindLaw wFi3
theorem linesWrong_proven : LinesWrong := ⟨wLi1_no, wLi2_no, wLi3_no, wFi1_no, wFi2_no, wFi3_no⟩
def CountAll : Prop := CountLaw localCount
theorem countAll_proven : CountAll := count_law
def CountWrong : Prop := ¬CountLaw wCo1 ∧ ¬CountLaw wCo2 ∧ ¬CountLaw wCo3
theorem countWrong_proven : CountWrong := ⟨wCo1_no, wCo2_no, wCo3_no⟩
def RunsAll : Prop := RunLaw @run ∧ RunctxLaw @runctx ∧ RunfuncLaw @runfunc
theorem runsAll_proven : RunsAll := ⟨run_law, runctx_law, runfunc_law⟩
def RunsWrong : Prop := ¬RunctxLaw @wRx1 ∧ ¬RunctxLaw @wRx2 ∧ ¬RunctxLaw @wRx3 ∧ ¬RunctxLaw @wRx4 ∧ ¬RunctxLaw @wRx5 ∧ ¬RunctxLaw @wRx6 ∧ ¬RunctxLaw @wRx7 ∧ ¬RunLaw @wRu1 ∧ ¬RunLaw @wRu2 ∧ ¬RunLaw @wRu3 ∧ ¬RunLaw @wRu4 ∧ ¬RunLaw @wRu5 ∧ ¬RunfuncLaw @wRf1 ∧ ¬RunfuncLaw @wRf2 ∧ ¬RunfuncLaw @wRf3 ∧ ¬RunfuncLaw @wRf4 ∧ ¬RunfuncLaw @wRf5 ∧ ¬RunfuncLaw @wRf6
theorem runsWrong_proven : RunsWrong := ⟨wRx1_no, wRx2_no, wRx3_no, wRx4_no, wRx5_no, wRx6_no, wRx7_no, wRu1_no, wRu2_no, wRu3_no, wRu4_no, wRu5_no, wRf1_no, wRf2_no, wRf3_no, wRf4_no, wRf5_no, wRf6_no⟩

def entries : List PyLean.Registry.Entry := [
  { id := "trace-ignore", pyFile := "Lib/trace.py", pyFns := ["_Ignore.names", "CoverageResults.is_ignored_filename"]
    statement := "names(filename, modulename): an answer that is known is given again, and nothing changes. Else it is 1 if the module is one of the ignored modules or below one (its name, a point, and more), or has no file (None), or its file begins with an ignored directory and a slash; and 0 if not. It is kept, as the last item, and nothing else changes. is_ignored_filename: the name begins with '<' and ends with '>' (a body of one expression)."
    source := "Lib/trace.py:74-115, :179-183", status := .proven, prop := ``IgnoreAll, thm := some ``ignoreAll_proven
    notes := "Limits: names are texts, on POSIX. The directories are those that __init__ keeps (normalized). Direct test: difftest/corelibs_trace.py --cases 20000, seeds 1 to 4: the real methods; results, exceptions, dicts in their order and the log of calls compared." },
  { id := "trace-ignore-wrong", pyFile := "Lib/trace.py", pyFns := ["_Ignore.names", "CoverageResults.is_ignored_filename"]
    statement := "Seven wrong functions do not have the laws of trace-ignore. names: a directory without the slash; a prefix without the point; the answer not kept; a module without a file not ignored. is_ignored_filename: only the first character; either of the two; '<string>' alone."
    source := "Lib/trace.py:74-115, :179-183", status := .proven, prop := ``IgnoreWrong, thm := some ``ignoreWrong_proven
    notes := "Laws.lean." },
  { id := "trace-update", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.update"]
    statement := "update(other), for keys of any type: the keys of the three dicts are those that are there, then the new ones of other in its order. A count is the sum of both, or that of other if there was none; every function and every pair of other gets the value 1 whatever it has there; all others stay as they are. It holds also for other = self, whose counts are doubled."
    source := "Lib/trace.py:185-201", status := .proven, prop := ``UpdateAll, thm := some ``updateAll_proven
    notes := "Limits: the attributes are dicts, the counts ints, and the == of keys does not raise. The dicts of self are changed in place; that they are the same objects is not said. other is as before if it is another object (asserted by the test). Direct test: difftest/corelibs_trace.py --cases 20000, seeds 1 to 4: the real methods; results, exceptions, dicts in their order and the log of calls compared." },
  { id := "trace-update-wrong", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.update"]
    statement := "Three wrong functions do not have the law of trace-update: the count of other in place of the sum; the value of other for a function; the callers left out."
    source := "Lib/trace.py:185-201", status := .proven, prop := ``UpdateWrong, thm := some ``updateWrong_proven
    notes := "Laws.lean." },
  { id := "trace-lines", pyFile := "Lib/trace.py", pyFns := ["_find_lines_from_code", "_find_lines"]
    statement := "_find_lines_from_code(code, strs): each line that dis.findlinestarts gives and that is no key of strs, once, where it comes up first, with the value 1 (None is a line too). _find_lines: the same for the lines of the code and of all code objects in its constants, at any depth, in order."
    source := "Lib/trace.py:331-351", status := .proven, prop := ``LinesAll, thm := some ``linesAll_proven
    notes := "Limits: a code object is given by the lines of dis.findlinestarts and its constants, those that are code or not; recursion deeper than the limit of the interpreter is not considered. Direct test: difftest/corelibs_trace.py --cases 20000, seeds 1 to 4: the real methods; results, exceptions, dicts in their order and the log of calls compared." },
  { id := "trace-lines-wrong", pyFile := "Lib/trace.py", pyFns := ["_find_lines_from_code", "_find_lines"]
    statement := "Six wrong functions do not have the laws of trace-lines: strs not looked at; None left out; the number of times as value; only the code itself; one level only; strs not used for the inner ones."
    source := "Lib/trace.py:331-351", status := .proven, prop := ``LinesWrong, thm := some ``linesWrong_proven
    notes := "Laws.lean." },
  { id := "trace-count", pyFile := "Lib/trace.py", pyFns := ["Trace.localtrace_count"]
    statement := "localtrace_count(frame, why, arg): for 'line' the count of (co_filename, f_lineno) is one more than it was, 1 if there was none, and all others stay; for any other event nothing changes. The answer is always self.localtrace itself."
    source := "Lib/trace.py:590-596", status := .proven, prop := ``CountAll, thm := some ``countAll_proven
    notes := "Limits: names are texts, f_lineno is an int and counts are ints; arg is not looked at. Direct test: difftest/corelibs_trace.py --cases 20000, seeds 1 to 4: the real methods; results, exceptions, dicts in their order and the log of calls compared." },
  { id := "trace-count-wrong", pyFile := "Lib/trace.py", pyFns := ["Trace.localtrace_count"]
    statement := "Three wrong functions do not have the law of trace-count: every event counted; always 1; the file left out."
    source := "Lib/trace.py:590-596", status := .proven, prop := ``CountWrong, thm := some ``countWrong_proven
    notes := "Laws.lean." },
  { id := "trace-runs", pyFile := "Lib/trace.py", pyFns := ["Trace.run", "Trace.runctx", "Trace.runfunc"]
    statement := "runctx(cmd, globals=None, locals=None): threading.settrace and sys.settrace get self.globaltrace; the command is executed; then sys.settrace(None) and threading.settrace(None), also after an exception, which then goes out. An exception of the first two ends it at once; one of the last two wins. None for globals or locals is a new dict, one for each. With donothing the command alone is executed. The answer is None. run(cmd) is that with the dict of __main__ for both. runfunc(func, *args, **kw): the same with sys.settrace alone; the function gets exactly these arguments, and the value of the call is the answer."
    source := "Lib/trace.py:441-468", status := .proven, prop := ``RunsAll, thm := some ``runsAll_proven
    notes := "Limits: settrace, exec and the function are any functions of the world; objects are known by identity. donothing is set exactly if there is no globaltrace, as __init__ leaves it. A command is a text; a code object, which main passes, is not considered. Direct test: difftest/corelibs_trace.py --cases 20000, seeds 1 to 4: the real methods; results, exceptions, dicts in their order and the log of calls compared." },
  { id := "trace-runs-wrong", pyFile := "Lib/trace.py", pyFns := ["Trace.run", "Trace.runctx", "Trace.runfunc"]
    statement := "Eighteen wrong functions do not have the laws of trace-runs. runctx: no end after an exception; traced though donothing is set; the hook of threading left; one new dict for both; globaltrace_lt for sys, or for both, whatever self.globaltrace is; an answer that is not None. run: new dicts; no end after an exception; donothing not looked at; always globaltrace_lt; an answer. runfunc: no end after an exception; threading too; the value dropped; no keywords; no arguments; always globaltrace_lt."
    source := "Lib/trace.py:441-468", status := .proven, prop := ``RunsWrong, thm := some ``runsWrong_proven
    notes := "Laws.lean." }] ++ moreEntries
end PyLean.CoreLibs.TraceMod
