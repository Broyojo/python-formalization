import PyLean.Registry
import PyLean.CoreLibs.LsprofMod.Diff
import PyLean.CoreLibs.LsprofMod.CallsWrong

/-! Modules/_lsprof.c, CPython 3.15.2: the entries. -/

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Registry

def TimerAll : Prop := TimerLaw @callTimer ∧ ReadsAll ∧ Quiet
theorem timerAll_proven : TimerAll := ⟨timer_law, readsAll, quiet⟩
def EnterAll : Prop := EnterLaw @enter
theorem enterAll_proven : EnterAll := enter_law
def LeaveAll : Prop := LeaveLaw @leave ∧ StopLaw @stop ∧ FlushLaw @flush
theorem leaveAll_proven : LeaveAll := ⟨leave_law, stop_law, flush_law⟩
def BuiltinAll : Prop := DescribeLaw describe ∧ CfuncLaw getCfunc
theorem builtinAll_proven : BuiltinAll := ⟨describe_law, cfunc_law⟩
def CallbackAll : Prop := CallbacksLaw {}
theorem callbackAll_proven : CallbackAll := callbacks_law
def StatsAll : Prop := StatsLaw getstats ∧ PendingLaw pending ∧ Stays
theorem statsAll_proven : StatsAll := ⟨stats_law, pending_law, stays⟩
def SwitchAll : Prop := SwitchLaw setSubcalls setBuiltins ∧ EnableLaw (fun W p s b w => enable W p s b w) ∧ DisableLaw @disable ∧ ClearLaw clear ∧ InitLaw (fun W p t u s b w => init W p t u s b w) ∧
  DefaultsLaw (fun W p t u s b w => init W p t u s b w) (fun W p s b w => enable W p s b w)
theorem switchAll_proven : SwitchAll := ⟨switch_law, enable_law, disable_law, clear_law, init_law', defaults_law⟩
def TimerWrong : Prop := ¬TimerLaw @wTi1 ∧ ¬TimerLaw @wTi2 ∧ ¬TimerLaw @wTi3 ∧ ¬TimerLaw @wTi4 ∧ ¬TimerLaw @wTi5
theorem timerWrong_proven : TimerWrong := ⟨wTi1_no, wTi2_no, wTi3_no, wTi4_no, wTi5_no⟩
def EnterWrong : Prop := ¬EnterLaw @wEn1 ∧ ¬EnterLaw @wEn2 ∧ ¬EnterLaw @wEn3 ∧ ¬EnterLaw @wEn4 ∧ ¬EnterLaw @wEn5
theorem enterWrong_proven : EnterWrong := ⟨wEn1_no, wEn2_no, wEn3_no, wEn4_no, wEn5_no⟩
def LeaveWrong : Prop := ¬LeaveLaw @wLe1 ∧ ¬LeaveLaw @wLe2 ∧ ¬LeaveLaw @wLe3 ∧ ¬LeaveLaw @wLe4 ∧ ¬LeaveLaw @wLe5 ∧ ¬LeaveLaw @wLe6 ∧ ¬StopLaw @wSp1 ∧ ¬StopLaw @wSp2 ∧
  ¬StopLaw @wSp3 ∧ ¬FlushLaw @wFl1 ∧ ¬FlushLaw @wFl2 ∧ ¬FlushLaw @wFl3
theorem leaveWrong_proven : LeaveWrong := ⟨wLe1_no, wLe2_no, wLe3_no, wLe4_no, wLe5_no, wLe6_no, wSp1_no, wSp2_no, wSp3_no, wFl1_no, wFl2_no, wFl3_no⟩
def BuiltinWrong : Prop := ¬DescribeLaw wDe1 ∧ ¬DescribeLaw wDe2 ∧ ¬DescribeLaw wDe3 ∧ ¬DescribeLaw wDe4 ∧ ¬DescribeLaw wDe5 ∧ ¬CfuncLaw wCf1 ∧ ¬CfuncLaw wCf2 ∧ ¬CfuncLaw wCf3
theorem builtinWrong_proven : BuiltinWrong := ⟨wDe1_no, wDe2_no, wDe3_no, wDe4_no, wDe5_no, wCf1_no, wCf2_no, wCf3_no⟩
def CallbackWrong : Prop := ¬CallbacksLaw wCb1 ∧ ¬CallbacksLaw wCb2 ∧ ¬CallbacksLaw wCb3 ∧ ¬CallbacksLaw wCb4 ∧ ¬CallbacksLaw wCb5 ∧ ¬CallbacksLaw wCb6
theorem callbackWrong_proven : CallbackWrong := ⟨wCb1_no, wCb2_no, wCb3_no, wCb4_no, wCb5_no, wCb6_no⟩
def StatsWrong : Prop := ¬StatsLaw wGt1 ∧ ¬StatsLaw wGt2 ∧ ¬StatsLaw wGt3 ∧ ¬StatsLaw wGt4 ∧ ¬StatsLaw wGt5 ∧ ¬StatsLaw wGt6 ∧ ¬StatsLaw wGt7 ∧ ¬PendingLaw wPe1 ∧
  ¬PendingLaw wPe2 ∧ ¬PendingLaw wPe3
theorem statsWrong_proven : StatsWrong := ⟨wGt1_no, wGt2_no, wGt3_no, wGt4_no, wGt5_no, wGt6_no, wGt7_no, wPe1_no, wPe2_no, wPe3_no⟩
def SwitchWrong : Prop := ¬SwitchLaw wSw1 setBuiltins ∧ ¬SwitchLaw setSubcalls wSw2 ∧ ¬SwitchLaw wSw3 setBuiltins ∧ ¬SwitchLaw setSubcalls wSw4 ∧ ¬SwitchLaw setBuiltins setSubcalls ∧ ¬EnableLaw @wOn1 ∧ ¬EnableLaw @wOn2 ∧ ¬EnableLaw @wOn3 ∧
  ¬EnableLaw @wOn4 ∧ ¬EnableLaw @wOn5 ∧ ¬DisableLaw @wOf1 ∧ ¬DisableLaw @wOf2 ∧ ¬DisableLaw @wOf3 ∧ ¬DisableLaw @wOf4 ∧ ¬DisableLaw @wOf5 ∧ ¬ClearLaw wCl1 ∧
  ¬ClearLaw wCl2 ∧ ¬ClearLaw wCl3 ∧ ¬InitLaw @wIn1 ∧ ¬InitLaw @wIn2 ∧ ¬InitLaw @wIn3 ∧ ¬InitLaw @wIn4 ∧ ¬InitLaw @wIn5
theorem switchWrong_proven : SwitchWrong := ⟨wSw1_no, wSw2_no, wSw3_no, wSw4_no, swap_no, wOn1_no, wOn2_no, wOn3_no, wOn4_no, wOn5_no, wOf1_no, wOf2_no, wOf3_no, wOf4_no, wOf5_no, wCl1_no, wCl2_no, wCl3_no, wIn1_no, wIn2_no, wIn3_no, wIn4_no, wIn5_no⟩

def limits : String := "Limits: one thread; functions, timers and code objects are their identities; memory does not run out in the model, so the flag for that is an input; the numbers of calls and the levels stay in a C long; the repr of a builtin's attribute and __get__ do not call the profiler."
def test : String := "Direct test: difftest/corelibs_lsprof.py --cases 20000, seeds 1 to 4: sequences of calls on a real _lsprof.Profiler with a scripted timer, sys.unraisablehook and sys.monitoring, which raise and call the profiler themselves; all answers, exceptions with their text, the results of getstats by the bits of their floats and the log of outside calls compared."

def entries : List Registry.Entry := [
  { id := "lsprof-timer", pyFile := "Modules/_lsprof.c"
    pyFns := ["CallExternalTimer", "call_timer"]
    statement := "The time of a profiler. Without a timer it is the clock's, and nothing changes. With one it is called once, and the number of its answer is the time. If the time unit is above 0: an int or what __index__ gives, if it fits in 64 bits (else OverflowError 'Python int too large to convert to C int64_t'); TypeError for a float and every other object, with the name of its type cut at 200 bytes. Else, also for a unit that is 0, negative or NaN, the answer is in seconds: an int or __index__ times 1000000000, if both fit; a float or what __float__ gives, times 1e9 as a float, rounded down, if that fits; OverflowError 'timestamp out of range for C PyTime_t' where not, also in place of an OverflowError of __index__; ValueError for NaN; TypeError 'must be real number, not NAME', the name cut at 50 bytes. An exception of the timer or of the conversion goes to sys.unraisablehook, once, after the timer, and the time is 0. Every answer is one of these. The profiler is the same afterwards but for its flags, which the code that runs in the timer, the conversion or the hook may have changed; and that code can change no more, since while the timer runs the profiler refuses or ignores every call: Quiet, for the callbacks, getstats, enable, disable, clear and the constructor."
    source := "Modules/_lsprof.c:93-141 with Python/pytime.c:622-693, Objects/longobject.c:6808-6834", status := .proven, prop := ``TimerAll, thm := some ``timerAll_proven
    notes := s!"The specification is a relation on answers (Whole, Units, Floor, Nanos), not the body. The answer with its conversion is one step of the outside. {limits} {test}" },
  { id := "lsprof-timer-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["CallExternalTimer", "call_timer"]
    statement := "Five wrong functions do not have the laws of lsprof-timer: an exception that is not reported; the clock in place of the timer; seconds in spite of a unit; the timer counted as running for good; the clock's time after an exception."
    source := "Modules/_lsprof.c:93-141 with Python/pytime.c:622-693, Objects/longobject.c:6808-6834", status := .proven, prop := ``TimerWrong, thm := some ``timerWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-enter", pyFile := "Modules/_lsprof.c"
    pyFns := ["newProfilerEntry", "getEntry", "getSubEntry", "newSubEntry", "initContext", "ptrace_enter_call"]
    statement := "The start of a call of the function k. While a timer runs (activeTimers is not 0): nothing changes. Else, in this order: the entry of k, or a new one with zeros and the description of k if there was none, is one level deeper; if subcalls are recorded and a function is on the stack, the sub-entry of k in the entry of the topmost, or a new one with zeros, is one level deeper too; the new context is on the stack. All other fields, entries and sub-entries stay. Then the timer is read, and its time is the start of the new context, with no time of calls. An old entry keeps its description."
    source := "Modules/_lsprof.c:214-271, :308-325, :357-403", status := .proven, prop := ``EnterAll, thm := some ``enterAll_proven
    notes := s!"The specification says for every entry j what it is while the timer runs. {limits} {test}" },
  { id := "lsprof-enter-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["newProfilerEntry", "getEntry", "getSubEntry", "newSubEntry", "initContext", "ptrace_enter_call"]
    statement := "Five wrong functions do not have the laws of lsprof-enter: no sub-entry; an old entry not deeper; the last description kept; recorded while a timer runs; the start not kept."
    source := "Modules/_lsprof.c:214-271, :308-325, :357-403", status := .proven, prop := ``EnterWrong, thm := some ``enterWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-leave", pyFile := "Modules/_lsprof.c"
    pyFns := ["getEntry", "getSubEntry", "Stop", "ptrace_leave_call", "flush_unmatched"]
    statement := "The end of a call of the function k. While a timer runs, or without a context, nothing changes. If k has no entry the topmost context is taken away, and the timer is not read. Else the timer is read, and with tt = time - start and it = tt - time of calls (64 bits, with wraparound): the time tt goes to the time of calls of the next context; the topmost context goes, whichever function it was of; the entry of k has one call more, one level less and it more inline time, and tt more total time if it is at level 0 now, else one recursive call more. If subcalls are recorded (read after the timer) and there is a next context, the sub-entry of k in the entry of its function changes in the same way, if it is there. Everything else stays. flush_unmatched does this for each context from the top, with the function of the context, until none is left."
    source := "Modules/_lsprof.c:242-252, :328-354, :406-430, :872-885", status := .proven, prop := ``LeaveAll, thm := some ``leaveAll_proven
    notes := s!"The specification says what every entry and sub-entry becomes, field by field (Stopped, Ended, EndedSub); Flushed is a chain of these steps. {limits} {test}" },
  { id := "lsprof-leave-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["getEntry", "getSubEntry", "Stop", "ptrace_leave_call", "flush_unmatched"]
    statement := "Twelve wrong functions do not have the laws of lsprof-leave: ptrace_leave_call: the total time also of an inner call; the time of calls not taken off; the next context not told; no sub-entry; a context taken away while a timer runs; the stack left for an unknown function. Stop: the entry of the context in place of the function's; the stack left; the timer not read. flush_unmatched: the contexts dropped; one left; only the topmost."
    source := "Modules/_lsprof.c:242-252, :328-354, :406-430, :872-885", status := .proven, prop := ``LeaveWrong, thm := some ``leaveWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-builtins", pyFile := "Modules/_lsprof.c"
    pyFns := ["normalizeUserObj", "get_cfunc_from_callable"]
    statement := "The description of a builtin. With m_self: the repr of what the type of m_self has under the name of the builtin, if it has something and the repr does not raise; else '<built-in method MODULE.NAME>' if its module is a str, also 'builtins', and '<built-in method NAME>' if not. Without m_self: '<MODULE.NAME>' if the module is a str or a module object with a name, but '<NAME>' if that is 'builtins' or there is none. Which builtin a call is of: the called object itself; for a method descriptor what binding it to the first argument gives, and none if that argument is sys.monitoring.MISSING or binding raises; none for any other object, a slot wrapper and a class method descriptor among them."
    source := "Modules/_lsprof.c:147-211, :691-718", status := .proven, prop := ``BuiltinAll, thm := some ``builtinAll_proven
    notes := s!"A builtin that is itself given as the code of _pystart_callback is described in the same way; that call is not modelled. The module of a builtin is a str, not one of a subclass. {limits} {test}" },
  { id := "lsprof-builtins-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["normalizeUserObj", "get_cfunc_from_callable"]
    statement := "Eight wrong functions do not have the laws of lsprof-builtins: normalizeUserObj: only the name; 'builtins' shown for a function; the repr not used; a module object not used; 'builtins' left out for a method. get_cfunc_from_callable: MISSING as an argument; no descriptors; nothing without an argument."
    source := "Modules/_lsprof.c:147-211, :691-718", status := .proven, prop := ``BuiltinWrong, thm := some ``builtinWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-callbacks", pyFile := "Modules/_lsprof.c"
    pyFns := ["_lsprof_Profiler__pystart_callback_impl", "_lsprof_Profiler__pythrow_callback_impl", "_lsprof_Profiler__pyreturn_callback_impl", "_lsprof_Profiler__ccall_callback_impl", "_lsprof_Profiler__creturn_callback_impl"]
    statement := "All five callbacks give None. _pystart_callback and _pythrow_callback start a call of the code object, _pyreturn_callback ends one; the other arguments are not looked at. _ccall_callback and _creturn_callback do nothing if builtins are not recorded or the call is of no builtin; else they start and end a call whose key is the method definition of the builtin, so that a method of two objects is one function, and whose description is that of the builtin."
    source := "Modules/_lsprof.c:637-689, :733-780", status := .proven, prop := ``CallbackAll, thm := some ``callbackAll_proven
    notes := s!"Start and end are those of lsprof-enter and lsprof-leave. _pythrow_callback has the same body as _pystart_callback, so one model stands for both; the test calls both. {limits} {test}" },
  { id := "lsprof-callbacks-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["_lsprof_Profiler__pystart_callback_impl", "_lsprof_Profiler__pythrow_callback_impl", "_lsprof_Profiler__pyreturn_callback_impl", "_lsprof_Profiler__ccall_callback_impl", "_lsprof_Profiler__creturn_callback_impl"]
    statement := "Six wrong functions do not have the laws of lsprof-callbacks: a builtin started, and one ended, with the switch off; the end of a builtin ignored; a builtin described by its name; a start inside a function ignored; a return that ends the topmost function whichever it names."
    source := "Modules/_lsprof.c:637-689, :733-780", status := .proven, prop := ``CallbackWrong, thm := some ``callbackWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-getstats", pyFile := "Modules/_lsprof.c"
    pyFns := ["pending_exception", "statsForSubEntry", "statsForEntry", "_lsprof_Profiler_getstats_impl"]
    statement := "getstats(): if a MemoryError was kept it is raised with 'memory was exhausted while profiling', and it is kept no longer; the other flags stay. Else the profiler does not change, and there is a row for each entry with a call that has ended: description, calls, recursive calls, total and inline time, each time as factor * time in floats, and the calls: None if the function has no sub-entry, else a row for each of them, also with no call ended, with the description of its function. The factor is the time unit; it is 1/1000000000 without a timer or if the unit is 0.0 or -0.0. For every profiler in which each sub-entry is of a function with an entry; a new one is so, and every method leaves it so."
    source := "Modules/_lsprof.c:433-442, :486-544, :578-603", status := .proven, prop := ``StatsAll, thm := some ``statsAll_proven
    notes := s!"The order of the rows is that of addresses in CPython; the model has the order of the first call, and the test sorts both. {limits} {test}" },
  { id := "lsprof-getstats-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["pending_exception", "statsForSubEntry", "statsForEntry", "_lsprof_Profiler_getstats_impl"]
    statement := "Ten wrong functions do not have the laws of lsprof-getstats: getstats: functions with no ended call; an empty list for None; always nanoseconds; the two times exchanged; the MemoryError at every call; the factor left out in the calls; recursive calls taken off. pending_exception: kept for ever; dropped; the other flags cleared too."
    source := "Modules/_lsprof.c:433-442, :486-544, :578-603", status := .proven, prop := ``StatsWrong, thm := some ``statsWrong_proven, notes := "Wrong.lean and CallsWrong.lean." },
  { id := "lsprof-switches", pyFile := "Modules/_lsprof.c"
    pyFns := ["setSubcalls", "setBuiltins", "_lsprof_Profiler_enable_impl", "_lsprof_Profiler_disable_impl", "clearEntries", "_lsprof_Profiler_clear_impl", "profiler_init_impl"]
    statement := "setSubcalls and setBuiltins: 0 clears the one flag, a positive number sets it, a negative one changes nothing. enable(subcalls=True, builtins=True): sets the two switches; then sys.monitoring, use_tool_id(tool, 'cProfile'), for each of the nine events the callback is looked up on the profiler and registered, and set_events with all of them (221215); the first exception ends it, with the switches changed and not enabled; else it is enabled. disable(): RuntimeError 'cannot disable profiler in external timer' while a timer runs, with nothing changed. If enabled: sys.monitoring, None registered for the nine events, set_events 0, free_tool_id; the first exception ends it, still enabled; else it is not enabled any more, and the contexts that are left end, from the top. Then, and also if it was not enabled, a kept MemoryError is raised. clear(): RuntimeError 'cannot clear profiler in external timer' while a timer runs; else entries and contexts are gone and the rest stays. Profiler(timer, timeunit=0.0, subcalls=True, builtins=True): RuntimeError 'cannot initialize profiler in external timer' while a timer runs; else the switches, unit, timer (none if it is not given) and tool 2 are set, then sys.monitoring.MISSING is looked up, whose exception goes out, with no MISSING kept; entries, contexts and whether it is enabled stay, so also in a second __init__."
    source := "Modules/_lsprof.c:289-305, :606-624, :782-797, :815-869, :896-946, :956-966, :1022-1049", status := .proven, prop := ``SwitchAll, thm := some ``switchAll_proven
    notes := s!"The order of the calls of sys.monitoring is the order of a list of steps (Steps). An explicit timer=None is an object like others for the C code. {limits} {test}" },
  { id := "lsprof-switches-wrong", pyFile := "Modules/_lsprof.c"
    pyFns := ["setSubcalls", "setBuiltins", "_lsprof_Profiler_enable_impl", "_lsprof_Profiler_disable_impl", "clearEntries", "_lsprof_Profiler_clear_impl", "profiler_init_impl"]
    statement := "Twenty-three wrong functions do not have the laws of lsprof-switches: the switches: on for a negative number, on only for 1 (for each of the two), the two exchanged; enable: enabled in spite of an exception; the switches exchanged; the exception dropped; nothing if enabled; the entries cleared; disable: contexts dropped; not refused in a timer; not enabled after an exception; no MemoryError if not enabled; contexts ended if not enabled; clear: contexts kept; not refused; flags cleared; the constructor: entries cleared; not refused; no unit without a timer; another tool; not enabled any more."
    source := "Modules/_lsprof.c:289-305, :606-624, :782-797, :815-869, :896-946, :956-966, :1022-1049", status := .proven, prop := ``SwitchWrong, thm := some ``switchWrong_proven, notes := "Wrong.lean and CallsWrong.lean." } ]
end PyLean.CoreLibs.LsprofMod
