import PyLean.TextLibs.Dt.RunnerLaw3
import PyLean.TextLibs.Dt.CheckerWrong

/-! Wrong functions for the laws of DocTestRunner, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def runNs : List String := ["self._checker", "self._verbose", "self.optionflags", "self.original_optionflags", "self.tries", "self.failures", "self.skips", "self._stats", "self._fakeout", "self.debugger", "self.test", "self.save_linecache_getlines",
  "sys.stdout", "pdb.set_trace", "linecache.getlines", "sys.displayhook", "_colorize.can_colorize", "builtins._"]
/-- A runner with these flags; the attributes in more come first. -/
def ru (flags : Int) (more : List (String × V) := []) : S := have_ (more ++ [("self._checker", .obj 20), ("self._verbose", .bool true), ("self.optionflags", .int flags), ("self.tries", .int 1), ("self.failures", .int 1), ("self.skips", .int 1), ("self._stats", dictV []),
  ("self._fakeout", .obj 21), ("self.debugger", .obj 22), ("self.DIVIDER", st "***"), ("sys.argv", V.list [st "x", st "-v"]), ("sys.stdout", .obj 23), ("pdb.set_trace", .obj 24), ("linecache.getlines", .obj 25), ("sys.displayhook", .obj 26), ("sys.__displayhook__", .obj 28), ("_colorize.can_colorize", .obj 27)])
def tx (s : String) : A := .ok (st s)

/-! ### __init__ and the reports -/
def RunnerInitLaw (p : Option V → Option V → Option V → M V) : Prop := ∀ xa xb xc a b c, Arg xa .none a → Arg xb .none b → Arg xc (.int 0) c → ∀ w s, RunnerInitAt a b c w s (p xa xb xc w s)
theorem runnerInit_wrong {p} (a b c) (h : look runNs (p a b c w0 (ru 0)) ≠ look runNs (runnerInitA a b c w0 (ru 0))) : ¬RunnerInitLaw p := fun L => off runNs (runnerInit_iff.1 (L a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 (ru 0))) h
/-- Without verbose it is False, whatever sys.argv has. -/
theorem runnerInit_wrong1 : ¬RunnerInitLaw (fun a b c => runnerInitA a (some (dflt b (.bool false))) c) := runnerInit_wrong none none none (by decide +kernel)
/-- optionflags is 1 when it is left out. -/
theorem runnerInit_wrong2 : ¬RunnerInitLaw (fun a b c => runnerInitA a b (some (dflt c (.int 1)))) := runnerInit_wrong none none none (by decide +kernel)
/-- The checker is dropped. -/
theorem runnerInit_wrong3 : ¬RunnerInitLaw (fun _ b c => runnerInitA none b c) := runnerInit_wrong (some (.obj 5)) none none (by decide +kernel)
/-- A checker that is false but not None is kept. -/
theorem runnerInit_wrong4 : ¬RunnerInitLaw (fun a b c => if a = some (.int 0) then clAfter (runnerInitA a b c) [("self._checker", .int 0)] else runnerInitA a b c) := runnerInit_wrong (some (.int 0)) none none (by decide +kernel)
/-- Without sys.argv the error is that for an attribute of the class. -/
theorem runnerInit_wrong5 : ¬RunnerInitLaw (fun a b c => do
    let v ← (if dflt b .none = .none then do return .bool (decide (st "-v" ∈ (← listM (← rn "sys.argv"))) : Bool) else return dflt b .none)
    runnerInitA a (some v) c) := fun L => off [] (runnerInit_iff.1 (L none none none _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 ab)) (by decide +kernel)
/-- Without sys.argv the runner is quiet. -/
theorem runnerInit_wrong6 : ¬RunnerInitLaw (fun a b c => tryX (runnerInitA a b c) ["AttributeError"] fun _ => runnerInitA a (some (.bool false)) c) := fun L => off [] (runnerInit_iff.1 (L none none none _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 ab)) (by decide +kernel)
theorem skip_wrong {p : V → V → V → M V} (h : look runNs (p (.obj 1) .none .none w0 (ru 0)) ≠ look runNs (reportSkip (.obj 1) .none .none w0 (ru 0))) : ¬SkipLaw p := fun L => off runNs (L _ _ _ w0 (ru 0)) h
/-- It says that the example is skipped. -/
theorem skip_wrong1 : ¬SkipLaw (fun a _ _ => sayOut a (cs "skipped\n")) := skip_wrong (by decide +kernel)
/-- It gives the example. -/
theorem skip_wrong2 : ¬SkipLaw (fun a _ _ => return a) := skip_wrong (by decide +kernel)
/-- It counts. -/
theorem skip_wrong3 : ¬SkipLaw (fun _ _ _ => do addTo "self.skips" 1; return .none) := skip_wrong (by decide +kernel)
def StartLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, StartAt_ a c w s (p a b c w s)
theorem start_wrong {p} (w s) (h : look runNs (p (.obj 1) .none (.obj 2) w s) ≠ look runNs (reportStart (.obj 1) .none (.obj 2) w s)) : ¬StartLaw p := fun L => off runNs (start__iff.1 (L (.obj 1) .none (.obj 2) w s)) h
/-- It reports without _verbose too. -/
theorem start_wrong1 : ¬StartLaw (fun a b c => do let v ← rn "self._verbose"; set "self._verbose" (.bool true); let r ← reportStart a b c; set "self._verbose" v; return r) := start_wrong (tell [tx "w", tx "s", tx "s", tx "w", tx "w"]) (ru 0 [("self._verbose", .none)]) (by decide +kernel)
/-- An empty want is shown as Expecting and nothing behind it. -/
theorem start_wrong2 : ¬StartLaw (fun a _ c => do
    if (← rn "self._verbose").truth = true then
      let _ ← readA c "want"
      let x ← indentV (← readA c "source")
      let y ← indentV (← readA c "want")
      sayOut a (cs "Trying:\n" ++ (x ++ (cs "Expecting:\n" ++ y)))
    else return .none) := start_wrong (tell [tx "", tx "s", tx "s", tx "", tx ""]) (ru 0) (by decide +kernel)
/-- An exception of the source is passed over. -/
theorem start_wrong3 : ¬StartLaw (fun a b c => tryX (reportStart a b c) ["AttributeError"] fun _ => return .none) := start_wrong (tell [AE]) (ru 0) (by decide +kernel)
def SuccessLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, SuccessAt a w s (p a b c d w s)
theorem success_wrong {p} (w s) (h : look runNs (p (.obj 1) .none .none .none w s) ≠ look runNs (reportSuccess (.obj 1) .none .none .none w s)) : ¬SuccessLaw p := fun L => off runNs (success_iff.1 (L (.obj 1) .none .none .none w s)) h
/-- ok is said without _verbose too. -/
theorem success_wrong1 : ¬SuccessLaw (fun a _ _ _ => sayOut a (cs "ok\n")) := success_wrong w0 (ru 0 [("self._verbose", .none)]) (by decide +kernel)
/-- The line end is dropped. -/
theorem success_wrong2 : ¬SuccessLaw (fun a _ _ _ => do if (← rn "self._verbose").truth = true then sayOut a (cs "ok") else return .none) := success_wrong w0 (ru 0) (by decide +kernel)
/-- An exception of out is passed over. -/
theorem success_wrong3 : ¬SuccessLaw (fun a b c d => tryX (reportSuccess a b c d) ["Exception"] fun _ => return .none) := success_wrong (tell [.error RT]) (ru 0) (by decide +kernel)
def FailureLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, FailureAt a b c d w s (p a b c d w s)
theorem failure_wrong {p} (w) (h : look runNs (p (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 64)) ≠ look runNs (reportFailure (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 64))) : ¬FailureLaw p := fun L => off runNs (failure_iff.1 (L (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 64))) h
/-- The flags are dropped. -/
theorem failure_wrong1 : ¬FailureLaw (fun a b c d => altered (renamed "output_difference" fun x => { x with args := x.args.dropLast ++ [.int 0] }) (reportFailure a b c d)) := failure_wrong (tell [tx "h", tx "d"]) (by decide +kernel)
/-- The header is left out. -/
theorem failure_wrong2 : ¬FailureLaw (fun a b c d => altered (renamed "call" fun x => { x with args := [a, st "d"] }) (reportFailure a b c d)) := failure_wrong (tell [tx "h", tx "d"]) (by decide +kernel)
/-- The test and the example are exchanged. -/
theorem failure_wrong3 : ¬FailureLaw (fun a b c d => reportFailure a c b d) := failure_wrong (tell [tx "h", tx "d"]) (by decide +kernel)
def UnexpectedLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, UnexpectedAt a b c d w s (p a b c d w s)
theorem unexpected_wrong {p} (w) (h : look runNs (p (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 0)) ≠ look runNs (reportUnexpected (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 0))) : ¬UnexpectedLaw p := fun L => off runNs (unexpected_iff.1 (L (.obj 1) (.obj 2) (.obj 3) (.obj 4) w (ru 0))) h
/-- The traceback is not indented. -/
theorem unexpected_wrong1 : ¬UnexpectedLaw (fun a b c d => do let h ← text (← call "self._failure_header" [b, c]); let t ← text (← call "_exception_traceback" [d]); sayOut a (h ++ (cs "Exception raised:\n" ++ t))) := unexpected_wrong (tell [tx "h", tx "t", tx "t"]) (by decide +kernel)
/-- exc_info is dropped. -/
theorem unexpected_wrong2 : ¬UnexpectedLaw (fun a b c _ => reportUnexpected a b c .none) := unexpected_wrong (tell [tx "h", tx "t", tx "t"]) (by decide +kernel)
/-- An exception of the traceback is passed over. -/
theorem unexpected_wrong3 : ¬UnexpectedLaw (fun a b c d => tryX (reportUnexpected a b c d) ["RuntimeError"] fun _ => return .none) := unexpected_wrong (tell [tx "h", .error RT]) (by decide +kernel)
def HeaderLaw (p : V → V → M V) : Prop := ∀ a b w s, HeaderAt a b w s (p a b w s)
theorem header_wrong {p} (w) (h : look runNs (p (.obj 1) (.obj 2) w (ru 0)) ≠ look runNs (failureHeader (.obj 1) (.obj 2) w (ru 0))) : ¬HeaderLaw p := fun L => off runNs (header_iff.1 (L (.obj 1) (.obj 2) w (ru 0))) h
def inFile (color : A) : List A := [color, tx "f.py", .ok (.int 3), .ok (.int 2), .ok (.int 3), .ok (.int 2), tx "f.py", tx "n", tx "s\n", tx "    s\n"]
/-- The line is one less: both are counted from 0. -/
theorem header_wrong1 : ¬HeaderLaw (fun a b => do let r ← failureHeader a b; return if r = st "***\nFile \"f.py\", line 6, in n\nFailed example:\n    s\n" then st "***\nFile \"f.py\", line 5, in n\nFailed example:\n    s\n" else r) := header_wrong (tell (inFile ok)) (by decide +kernel)
/-- There are no colors. -/
theorem header_wrong2 : ¬HeaderLaw (fun a b => do let _ ← call "can_colorize"; restHeader a b (← shown (← rn "self.DIVIDER"))) := header_wrong (tell (inFile T1)) (by decide +kernel)
/-- Without a file a line of None is a ?, instead of the TypeError. -/
theorem header_wrong3 : ¬HeaderLaw (fun a b => tryX (failureHeader a b) ["TypeError"] fun _ => return st "Line ?") := header_wrong (tell [ok, ok, ok]) (by decide +kernel)

/-! ### __run -/
def InnerLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, InnerAt a b c w s (p a b c w s)
theorem inner_wrong {p} (w s) (h : look runNs (p (.obj 1) (.obj 2) (.obj 3) w s) ≠ look runNs (runInner (.obj 1) (.obj 2) (.obj 3) w s)) : ¬InnerLaw p := fun L => off runNs (inner_iff.1 (L (.obj 1) (.obj 2) (.obj 3) w s)) h
/-- The checker's method and the examples -/
def shows (n : Nat) (l : List A) : World := tell ([o 30, .ok (V.list ((List.range n).map fun i => .obj (40 + i)))] ++ l)
/-- An example without options that runs, up to the check: options, report_start, name, source, compile, globs, exec, set_continue, getvalue, truncate, want -/
def runs : List A := [ok, ok, tx "n", tx "s", o 31, o 32, ok, ok, tx "g", ok, tx "w"]
/-- An example that raises e: options, report_start, name, source, compile, globs, exec, set_continue, getvalue, truncate -/
def raises (e : X) : List A := [ok, ok, tx "n", tx "s", o 31, o 32, .error e, ok, tx "g", ok]
def SX : X := builtinX "SyntaxError" [] (cs "s")
/-- A KeyboardInterrupt is a failure of the example. -/
theorem inner_wrong1 : ¬InnerLaw (fun a b c => tryX (runInner a b c) ["KeyboardInterrupt"] fun _ => return .none) := inner_wrong (shows 1 (raises KI)) (ru 0) (by decide +kernel)
/-- The compiler flags are dropped. -/
theorem inner_wrong2 : ¬InnerLaw (fun a _ c => runInner a (.int 0) c) := inner_wrong (shows 1 (runs ++ [T1])) (ru 0) (by decide +kernel)
/-- The flags of an example stay for the next, and behind the last. -/
theorem inner_wrong3 : ¬InnerLaw (fun a b c => do let r ← runInner a b c; set "self.optionflags" (.int 16); return r) := inner_wrong (shows 1 ([T1, o 33, .ok (V.list [V.list [.int 16, .bool true]])])) (ru 0) (by decide +kernel)
/-- FAIL_FAST is not looked at. -/
theorem inner_wrong4 : ¬InnerLaw (fun a b c => do set "self.optionflags" (.int 0); let r ← runInner a b c; set "self.optionflags" (.int 1024); return r) := inner_wrong (shows 2 (runs ++ [ok, ok] ++ runs)) (ru 1024) (by decide +kernel)
/-- After a failure the others are not run with REPORT_ONLY_FIRST_FAILURE, as if it were FAIL_FAST. -/
theorem inner_wrong5 : ¬InnerLaw (fun a b c => do set "self.optionflags" (.int 1024); let r ← runInner a b c; set "self.optionflags" (.int 512); return r) := inner_wrong (shows 2 (runs ++ [ok, ok] ++ runs)) (ru 512) (by decide +kernel)
/-- The debugger is not told when an example raises. -/
theorem inner_wrong6 : ¬InnerLaw (fun a b c => altered (renamed "set_continue" fun x => if x.kw = [] then x else { x with fn := cs "nothing" }) (runInner a b c)) := inner_wrong (shows 1 (raises RT)) (ru 0) (by decide +kernel)
/-- A SyntaxError without its line is compared as it is, instead of the StopIteration. -/
theorem inner_wrong7 : ¬InnerLaw (fun a b c => tryX (runInner a b c) ["StopIteration"] fun _ => return .none) := inner_wrong (shows 1 (raises SX ++ [.ok (V.list [st "x"]), tx "E", tx "m", tx "E"])) (ru 0) (by decide +kernel)

/-! ### __record_outcome, merge, __patched_linecache_getlines -/
def three3 (a b c : Int) : V := V.list [.int a, .int b, .int c]
def RecordLaw (p : V → Int → Int → Int → M V) : Prop := ∀ a f t k w s, RecordAt a f t k w s (p a f t k w s)
theorem record_wrong {p} (h : look runNs (p (.obj 1) 1 2 3 (tell [tx "n", tx "n"]) (ru 0 [("self._stats", dictV [(cs "n", three3 1 1 1)])])) ≠ look runNs (recordOutcome (.obj 1) 1 2 3 (tell [tx "n", tx "n"]) (ru 0 [("self._stats", dictV [(cs "n", three3 1 1 1)])]))) : ¬RecordLaw p :=
  fun L => off runNs (record_iff.1 (L (.obj 1) 1 2 3 _ _)) h
/-- The skipped are not counted. -/
theorem record_wrong1 : ¬RecordLaw (fun a f t _ => recordOutcome a f t 0) := record_wrong (by decide +kernel)
/-- What the name had before is lost. -/
theorem record_wrong2 : ¬RecordLaw (fun a f t k => do let r ← recordOutcome a f t k; set "self._stats" (dictV [(cs "n", three3 f t k)]); return r) := record_wrong (by decide +kernel)
/-- The totals stay as they were. -/
theorem record_wrong3 : ¬RecordLaw (fun a f t k => do let x ← rn "self.tries"; let r ← recordOutcome a f t k; set "self.tries" x; return r) := record_wrong (by decide +kernel)
/-- Failures and tries are exchanged. -/
theorem record_wrong4 : ¬RecordLaw (fun a f t k => recordOutcome a t f k) := record_wrong (by decide +kernel)
def MergeLaw (p : V → M V) : Prop := ∀ a w s, MergeAt a w s (p a w s)
def two2 : S := ru 0 [("self._stats", dictV [(cs "n", three3 1 1 1)])]
def others : World := tell [.ok (dictV [(cs "m", three3 0 1 0), (cs "n", three3 0 2 1)])]
theorem merge_wrong {p} (w) (h : look runNs (p (.obj 1) w two2) ≠ look runNs (merge (.obj 1) w two2)) : ¬MergeLaw p := fun L => off runNs (merge_iff.1 (L (.obj 1) w two2)) h
/-- What the other has takes the place of what was there, as in dict.update. -/
theorem merge_wrong1 : ¬MergeLaw (fun a => do let r ← merge a; set "self._stats" (dictV [(cs "n", three3 0 2 1), (cs "m", three3 0 1 0)]); return r) := merge_wrong others (by decide +kernel)
/-- Names that are new are dropped. -/
theorem merge_wrong2 : ¬MergeLaw (fun a => do let r ← merge a; set "self._stats" (dictV [(cs "n", three3 1 3 2)]); return r) := merge_wrong others (by decide +kernel)
/-- The totals are counted too. -/
theorem merge_wrong3 : ¬MergeLaw (fun a => do let r ← merge a; addTo "self.tries" 3; return r) := merge_wrong others (by decide +kernel)
/-- An object without _stats changes nothing, instead of the AttributeError. -/
theorem merge_wrong4 : ¬MergeLaw (fun a => tryX (merge a) ["AttributeError"] fun _ => return .none) := merge_wrong (tell [AE]) (by decide +kernel)
/-- module_globals is None when it is left out. -/
def PatchedLaw (p : T → Option V → M V) : Prop := ∀ f xg g, Arg xg .none g → ∀ w s, PatchedAt f g w s (p f xg w s)
def withTest : S := ru 0 [("self.test", .obj 5), ("self.save_linecache_getlines", .obj 6)]
theorem patched_wrong {p} (f g w) (h : look runNs (p f g w withTest) ≠ look runNs (patchedGetlinesA f g w withTest)) : ¬PatchedLaw p := fun L => off runNs (patched_iff.1 (L f g _ (arg_iff.2 rfl) w withTest)) h
/-- module_globals is dropped. -/
theorem patched_wrong1 : ¬PatchedLaw (fun f _ => patchedGetlinesA f none) := patched_wrong (cs "a.py") (some (.obj 7)) w0 (by decide +kernel)
/-- The name of the test is not compared. -/
theorem patched_wrong2 : ¬PatchedLaw (fun f g => altered (renamed "call" fun x => { x with args := [] }) (patchedGetlinesA f g)) := patched_wrong (cs "<doctest n[0]>") none (tell [tx "m"]) (by decide +kernel)
/-- An example that is not there has no lines, instead of the IndexError. -/
theorem patched_wrong3 : ¬PatchedLaw (fun f g => tryX (patchedGetlinesA f g) ["IndexError"] fun _ => return .nil) := patched_wrong (cs "<doctest n[1]>") none (tell [tx "n", .ok .nil]) (by decide +kernel)
/-- module_globals is {} when it is left out. -/
theorem patched_wrong4 : ¬PatchedLaw (fun f g => patchedGetlinesA f (some (dflt g (dictV [])))) := patched_wrong (cs "a.py") none w0 (by decide +kernel)

/-! ### run -/
/-- compileflags and out are None, and clear_globs True, when they are left out; the writer for another encoding is that of WriterAt. -/
def RunLaw (p : V → Option V → Option V → Option V → M V) (q : V → V → V → M V) : Prop := (∀ t xa xb xc a b c, Arg xa .none a → Arg xb .none b → Arg xc (.bool true) c → ∀ w s, RunAt t a b c w s (p t xa xb xc w s)) ∧ ∀ e o v w s, WriterAt e o v w s (q e o v w s)
theorem run_wrong {p q} (a b c w) (h : look runNs (p (.obj 1) a b c w (ru 0)) ≠ look runNs (runTestA (.obj 1) a b c w (ru 0))) : ¬RunLaw p q := fun L => off runNs (run_iff.1 (L.1 (.obj 1) a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w (ru 0))) h
/-- The globals stay when clear_globs is left out. -/
theorem run_wrong1 : ¬RunLaw (fun t a b c => runTestA t a b (some (dflt c (.bool false)))) outWriter := run_wrong (some (.int 0)) (some (.obj 9)) none w0 (by decide +kernel)
/-- sys.stdout is not put back when __run raises. -/
theorem run_wrong2 : ¬RunLaw (fun t a b c => fun w s => match runTestA t a b c w s with | (.error e, s) => (.error e, s.put [(cs "sys.stdout", .obj 21)]) | r => r) outWriter :=
  run_wrong (some (.int 0)) (some (.obj 9)) none (tell [ok, o 8, ok, o 7, ok, ok, .error RT]) (by decide +kernel)
/-- compileflags is dropped: the flags are always taken from the globals. -/
theorem run_wrong3 : ¬RunLaw (fun t _ b c => runTestA t none b c) outWriter := run_wrong (some (.int 0)) (some (.obj 9)) none w0 (by decide +kernel)
/-- What __run gives is lost. -/
theorem run_wrong4 : ¬RunLaw (fun t a b c => do let _ ← runTestA t a b c; return .none) outWriter := run_wrong (some (.int 0)) (some (.obj 9)) none (tell [ok, o 8, ok, o 7, ok, ok, o 6]) (by decide +kernel)
/-- The runner with the attribute n taken away -/
def without (n : String) : S := { ru 0 with attrs := fun k => if k = cs n then none else (ru 0).attrs k }
/-- The error for a module attribute that is not there, given as one of the class: f gives the other text for the attribute n. -/
def classText (m a : String) (p : V → Option V → Option V → Option V → M V) : V → Option V → Option V → Option V → M V := fun t x y z w s =>
  match p t x y z w s with | (.error e, s) => (.error (if e = modX m a then noAttr (cs (m ++ "." ++ a)) "DocTestRunner" else e), s) | r => r
theorem classText_wrong {q} (m a : String) (h : look runNs (classText m a runTestA (.obj 1) (some (.int 0)) (some (.obj 9)) none w0 (without (m ++ "." ++ a))) ≠ look runNs (runTestA (.obj 1) (some (.int 0)) (some (.obj 9)) none w0 (without (m ++ "." ++ a)))) :
    ¬RunLaw (classText m a runTestA) q := fun L => off runNs (run_iff.1 (L.1 (.obj 1) (some (.int 0)) (some (.obj 9)) none _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 (without (m ++ "." ++ a)))) h
theorem run_wrong6 {q} : ¬RunLaw (classText "sys" "stdout" runTestA) q := classText_wrong _ _ (by decide +kernel)
theorem run_wrong7 {q} : ¬RunLaw (classText "pdb" "set_trace" runTestA) q := classText_wrong _ _ (by decide +kernel)
theorem run_wrong8 {q} : ¬RunLaw (classText "linecache" "getlines" runTestA) q := classText_wrong _ _ (by decide +kernel)
theorem run_wrong9 {q} : ¬RunLaw (classText "sys" "displayhook" runTestA) q := classText_wrong _ _ (by decide +kernel)
theorem run_wrong10 {q} : ¬RunLaw (classText "sys" "__displayhook__" runTestA) q := classText_wrong _ _ (by decide +kernel)
theorem run_wrong11 {q} : ¬RunLaw (classText "_colorize" "can_colorize" runTestA) q := classText_wrong _ _ (by decide +kernel)
/-- The writer encodes with the error handler strict. -/
theorem run_wrong5 {p} : ¬RunLaw p (fun e o v => altered (renamed "encode" fun x => { x with args := x.args.dropLast ++ [st "strict"] }) (outWriter e o v)) := fun L => off [] (writer_iff.1 (L.2 (st "ascii") (.obj 1) (st "t") w0 ab)) (by decide +kernel)

/-! ### summarize -/
def SummaryLaw (p : Option V → M V) : Prop := ∀ xv v, Arg xv .none v → ∀ w s, SummaryAt v w s (p xv w s)
def colors : List A := [o 1, tx "", tx "", tx "", tx "", tx "", tx ""]
theorem summary_wrong {p} (v w s) (h : look runNs (p v w s) ≠ look runNs (summarizeA v w s)) : ¬SummaryLaw p := fun L => off runNs (summary_iff.1 (L v _ (arg_iff.2 rfl) w s)) h
def stats (l : List (String × V)) (verbose : Bool) : S := ru 0 [("self._stats", dictV (l.map fun x => (cs x.1, x.2))), ("self._verbose", .bool verbose)]
/-- verbose is False when it is left out, and not what the runner has. -/
theorem summary_wrong1 : ¬SummaryLaw (fun v => summarizeA (some (dflt v (.bool false)))) := summary_wrong none (tell (colors ++ [tx "0 items"])) (stats [] true) (by decide +kernel)
/-- A failed test is counted among those that passed. -/
theorem summary_wrong2 : ¬SummaryLaw (fun v => altered (renamed "print" fun x => if x.args = [st "   1 of   2 in a"] then { x with args := [st " 2 tests in a"] } else x) (summarizeA v)) :=
  summary_wrong (some (.bool false)) (tell (colors ++ [ok, tx "1 item"])) (stats [("a", three3 1 2 0)] false) (by decide +kernel)
/-- More failures than tries are taken as they are, instead of the AssertionError. -/
theorem summary_wrong3 : ¬SummaryLaw (fun v => tryX (summarizeA v) ["AssertionError"] fun _ => return .none) := summary_wrong none w0 (stats [("a", three3 2 1 0)] false) (by decide +kernel)
/-- The skipped are not in the result. -/
theorem summary_wrong4 : ¬SummaryLaw (fun v => altered (renamed "TestResults" fun x => { x with kw := [] }) (summarizeA v)) := summary_wrong (some (.bool false)) (tell colors) (stats [("a", three3 0 1 1)] false) (by decide +kernel)

def ReportsHere : Prop := RunnerInitLaw runnerInitA ∧ SkipLaw reportSkip ∧ StartLaw reportStart ∧ SuccessLaw reportSuccess ∧ FailureLaw reportFailure ∧ UnexpectedLaw reportUnexpected ∧ HeaderLaw failureHeader
theorem reportsHere : ReportsHere := ⟨fun _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact runnerInit_iff.2 rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => start__iff.2 rfl, fun _ _ _ _ _ _ => success_iff.2 rfl,
  fun _ _ _ _ _ _ => failure_iff.2 rfl, fun _ _ _ _ _ _ => unexpected_iff.2 rfl, fun _ _ _ _ => header_iff.2 rfl⟩
def InnerHere : Prop := InnerLaw runInner
theorem innerHere : InnerHere := fun _ _ _ _ _ => inner_iff.2 rfl
def RunHere : Prop := RunLaw runTestA outWriter ∧ PatchedLaw patchedGetlinesA
theorem runHere : RunHere := ⟨⟨fun _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact run_iff.2 rfl, fun _ _ _ _ _ => writer_iff.2 rfl⟩, fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact patched_iff.2 rfl⟩
def StatsHere : Prop := RecordLaw recordOutcome ∧ MergeLaw merge ∧ SummaryLaw summarizeA
theorem statsHere : StatsHere := ⟨fun _ _ _ _ _ _ => record_iff.2 rfl, fun _ _ _ => merge_iff.2 rfl, fun _ _ h _ _ => by rw [arg_iff.1 h]; exact summary_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
