import PyLean.TextLibs.Dt.Debug

/-! Lib/doctest.py: testmod, testfile, run_docstring_examples and set_unittest_reportflags (:2009-2305), with their laws. The frame is that of Pdb/Out.lean; a global of doctest is an attribute of the state, as doctest.master. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The error for an attribute that None, a bool, an int or a text does not have -/
def noAttrOf (v : V) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ (typeName v ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))
/-- `o.n` for a name n that None, bools, ints and texts do not have; another object is asked for it. -/
def readP (o : V) (n : String) : M V := if plain o = true then raise (noAttrOf o n) else readA o n
def ReadP {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain o = true → y = (.error (noAttrOf o n), s)) ∧ (¬plain o = true → Read o n w s y K)
theorem readP_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ReadP o n w s y K ↔ y = Then (readP o n w s) k := by
  unfold ReadP readP; rw [ite_run, then_ite]; exact if_iff Iff.rfl (read_iff h)
/-- A global of doctest -/
def noName (n : String) : X := builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))
def globM (n : String) : M V := fun _ s => match s.attrs (cs ("doctest." ++ n)) with | some v => (.ok v, s) | none => (.error (noName n), s)
def Glob {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs ("doctest." ++ n)) = none → y = (.error (noName n), s)) ∧ ∀ v, s.attrs (cs ("doctest." ++ n)) = some v → K v
theorem glob_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Glob s n y K ↔ y = Then (globM n w s) k := by
  unfold Glob globM
  cases hs : s.attrs (cs ("doctest." ++ n)) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩
/-- One of two steps -/
def Choice {α : Type} (c : Prop) (A B x : R α) : Prop := (c → x = A) ∧ (¬c → x = B)
theorem choice_iff {α : Type} {c : Prop} [Decidable c] {A B x : R α} : Choice c A B x ↔ x = if c then A else B := if_iff Iff.rfl Iff.rfl

/-! ### What testmod and testfile have in common -/
def makeRunner (raise_ verbose flags : V) : M V := if raise_.truth = true then call "DebugRunner" [] [(cs "verbose", verbose), (cs "optionflags", flags)] else call "DocTestRunner" [] [(cs "verbose", verbose), (cs "optionflags", flags)]
def runnerResults (runner : V) : M V := do
  let f ← readA runner "failures"
  let t ← readA runner "tries"
  let k ← readA runner "skips"
  call "TestResults" [f, t] [(cs "skipped", k)]
/-- :2108-2116 and :2232-2240 -/
def finish (runner report : V) : M V := do
  let _ ← (if report.truth = true then call "summarize" [runner] else return .none)
  let m ← globM "master"
  if m = .none then
    set "doctest.master" runner
    runnerResults runner
  else
    let _ ← call "merge" [m, runner]
    runnerResults runner
def RunnerIs (raise_ verbose flags : V) (w : World) (s : S) (x : R V) : Prop := Choice (raise_.truth = true) (w.ask "DebugRunner" [] s [(cs "verbose", verbose), (cs "optionflags", flags)]) (w.ask "DocTestRunner" [] s [(cs "verbose", verbose), (cs "optionflags", flags)]) x
def ResultsOf (runner : V) (w : World) (s : S) (y : R V) : Prop := Read runner "failures" w s y fun f s => Read runner "tries" w s y fun t s => Read runner "skips" w s y fun k s => y = w.ask "TestResults" [f, t] s [(cs "skipped", k)]
/-- The summary, when it is asked for; the runner becomes doctest.master, or this gets its counts; the three counts of the runner are the answer. -/
def FinishAt (runner report : V) (w : World) (s : S) (y : R V) : Prop := Step (Choice (report.truth = true) (w.ask "summarize" [runner] s) (.ok .none, s)) y fun _ s => Glob s "master" y fun m =>
  (m = .none → ResultsOf runner w (s.put [(cs "doctest.master", runner)]) y) ∧ (¬m = .none → On (w.ask "merge" [m, runner] s) y fun _ s => ResultsOf runner w s y)
theorem runnerIs_iff {a b c w s x} : RunnerIs a b c w s x ↔ x = makeRunner a b c w s := by unfold makeRunner; rw [ite_run]; exact choice_iff
theorem results_iff {r w s y} : ResultsOf r w s y ↔ y = runnerResults r w s := by
  unfold runnerResults; simp only [bind_run]; exact read_iff fun _ _ => read_iff fun _ _ => read_iff fun _ _ => Iff.rfl
theorem finish_iff {a b w s y} : FinishAt a b w s y ↔ y = finish a b w s := by
  unfold finish; simp only [bind_run, ite_run, set_run, then_ok, ask_run]
  exact step_iff (fun _ => choice_iff) fun _ _ => glob_iff fun _ => if_iff results_iff (on_iff fun _ _ => results_iff)
/-- `for t in l: runner.run(t, **kw)` -/
def runAll (runner : V) (kw : List (T × V)) (l : List V) : M V := eachP (fun t => call "run" [runner, t] kw) l
def RunAll (runner : V) (kw : List (T × V)) (w : World) (l : List V) (s : S) (x : R V) : Prop := Every (fun t s z => z = w.ask "run" [runner, t] s kw) x l s
theorem runAll_iff {r kw w l s x} : RunAll r kw w l s x ↔ x = runAll r kw l w s := every_iff (w := w) (f := fun t => call "run" [r, t] kw) (fun _ _ _ => Iff.rfl) l s

/-! ### testmod (:2014-2116) -/
structure ModArgs (α : Type) where (m name globs verbose report optionflags extraglobs raiseOnError excludeEmpty : α)
/-- v has what is given, and the default for what is left out. -/
def ModFilled (g : ModArgs (Option V)) (v : ModArgs V) : Prop := Arg g.m .none v.m ∧ Arg g.name .none v.name ∧ Arg g.globs .none v.globs ∧ Arg g.verbose .none v.verbose ∧ Arg g.report (.bool true) v.report ∧
  Arg g.optionflags (.int 0) v.optionflags ∧ Arg g.extraglobs .none v.extraglobs ∧ Arg g.raiseOnError (.bool false) v.raiseOnError ∧ Arg g.excludeEmpty (.bool false) v.excludeEmpty
def modFill (g : ModArgs (Option V)) : ModArgs V := ⟨dflt g.m .none, dflt g.name .none, dflt g.globs .none, dflt g.verbose .none, dflt g.report (.bool true), dflt g.optionflags (.int 0), dflt g.extraglobs .none, dflt g.raiseOnError (.bool false), dflt g.excludeEmpty (.bool false)⟩
theorem modFilled_iff {g v} : ModFilled g v ↔ v = modFill g := by
  unfold ModFilled modFill; simp only [arg_iff]; rcases v with ⟨_, _, _, _, _, _, _, _, _⟩; simp
def testmod (a : ModArgs V) : M V := do
  let m ← (if a.m = .none then call "sys.modules.get" [st "__main__"] else return a.m)
  if (← call "inspect.ismodule" [m]).truth = false then raise (typeX (cs "testmod: module required; " ++ (← reprM m))) else
  let name ← (if a.name = .none then readP m "__name__" else return a.name)
  let finder ← call "DocTestFinder" [] [(cs "exclude_empty", a.excludeEmpty)]
  let runner ← makeRunner a.raiseOnError a.verbose a.optionflags
  let l ← listM (← call "find" [finder, m, name] [(cs "globs", a.globs), (cs "extraglobs", a.extraglobs)])
  let _ ← runAll runner [] l
  finish runner a.report
def testmodA (g : ModArgs (Option V)) : M V := testmod (modFill g)
def TestmodAt (a : ModArgs V) (w : World) (s : S) (y : R V) : Prop := Step (Choice (a.m = .none) (w.ask "sys.modules.get" [.str (cs "__main__")] s) (.ok a.m, s)) y fun m s => On (w.ask "inspect.ismodule" [m] s) y fun b s =>
  (b.truth = false → Repr m w s y fun t s => y = (.error (builtinX "TypeError" [] (cs "testmod: module required; " ++ t)), s)) ∧ (¬b.truth = false →
    Step (fun x => (a.name = .none → ReadP m "__name__" w s x fun n s => x = (.ok n, s)) ∧ (¬a.name = .none → x = (.ok a.name, s))) y fun name s =>
    On (w.ask "DocTestFinder" [] s [(cs "exclude_empty", a.excludeEmpty)]) y fun finder s => Step (RunnerIs a.raiseOnError a.verbose a.optionflags w s) y fun runner s =>
    On (w.ask "find" [finder, m, name] s [(cs "globs", a.globs), (cs "extraglobs", a.extraglobs)]) y fun l s => IsList l s y fun l => Step (RunAll runner [] w l s) y fun _ s => FinishAt runner a.report w s y)
theorem then_pure {α : Type} (r : R α) : (Then r fun a s => (.ok a, s)) = r := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem testmod_iff {a w s y} : TestmodAt a w s y ↔ y = testmod a w s := by
  unfold testmod; simp only [bind_run, ite_run, ask_run]
  refine step_iff (fun _ => choice_iff) fun m _ => on_iff fun _ s1 => if_iff (repr_iff fun _ _ => Iff.rfl) (step_iff (r := if a.name = .none then readP m "__name__" w s1 else (.ok a.name, s1)) (fun x => ?_) fun _ _ => on_iff fun _ _ => step_iff (fun _ => runnerIs_iff) fun _ _ => on_iff fun _ _ => isList_iff fun _ =>
    step_iff (fun _ => runAll_iff) fun _ _ => finish_iff)
  exact if_iff (by have := readP_iff (o := m) (n := "__name__") (w := w) (s := s1) (y := x) (K := fun n s => x = (.ok n, s)) (k := fun n s => (.ok n, s)) fun _ _ => Iff.rfl; rw [then_pure] at this; exact this) Iff.rfl

/-! ### testfile (:2119-2240) -/
structure FileArgs (α : Type) where (moduleRelative name package globs verbose report optionflags extraglobs raiseOnError parser encoding : α)
def FileFilled (g : FileArgs (Option V)) (v : FileArgs V) : Prop := Arg g.moduleRelative (.bool true) v.moduleRelative ∧ Arg g.name .none v.name ∧ Arg g.package .none v.package ∧ Arg g.globs .none v.globs ∧ Arg g.verbose .none v.verbose ∧
  Arg g.report (.bool true) v.report ∧ Arg g.optionflags (.int 0) v.optionflags ∧ Arg g.extraglobs .none v.extraglobs ∧ Arg g.raiseOnError (.bool false) v.raiseOnError ∧ Arg g.parser (.meth (cs "parser")) v.parser ∧ Arg g.encoding .none v.encoding
def fileFill (g : FileArgs (Option V)) : FileArgs V := ⟨dflt g.moduleRelative (.bool true), dflt g.name .none, dflt g.package .none, dflt g.globs .none, dflt g.verbose .none, dflt g.report (.bool true), dflt g.optionflags (.int 0), dflt g.extraglobs .none,
  dflt g.raiseOnError (.bool false), dflt g.parser (.meth (cs "parser")), dflt g.encoding .none⟩
theorem fileFilled_iff {g v} : FileFilled g v ↔ v = fileFill g := by
  unfold FileFilled fileFill; simp only [arg_iff]; rcases v with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; simp
def packageX : X := builtinX "ValueError" [] (cs "Package may only be specified for module-relative paths.")
/-- `a, b = v` for None or a pair -/
def unpack2 (v : V) : M (V × V) := if v = .none then raise (typeX (cs "cannot unpack non-iterable NoneType object")) else pair v
def Unpack2 {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := (v = .none → y = (.error (builtinX "TypeError" [] (cs "cannot unpack non-iterable NoneType object")), s)) ∧ (¬v = .none → IsPair v s y K)
theorem unpack2_iff {β : Type} {v s w} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : Unpack2 v s y K ↔ y = Then (unpack2 v w s) k := by
  unfold unpack2; rw [ite_run, then_ite]; exact if_iff Iff.rfl (isPair_iff h)
/-- `encoding or "utf-8"` -/
def orUtf8 (e : V) : V := if e.truth = true then e else st "utf-8"
def OrUtf8 (e v : V) : Prop := (e.truth = true → v = e) ∧ (¬e.truth = true → v = .str (cs "utf-8"))
theorem orUtf8_iff {e v} : OrUtf8 e v ↔ v = orUtf8 e := by unfold OrUtf8 orUtf8; by_cases h : e.truth = true <;> simp [h, st]
def testfile (filename : V) (a : FileArgs V) : M V := do
  if a.package.truth = true ∧ ¬a.moduleRelative.truth = true then raise packageX else
  let (text, filename) ← unpack2 (← call "_load_testfile" [filename, a.package, a.moduleRelative, orUtf8 a.encoding])
  let name ← (if a.name = .none then call "os.path.basename" [filename] else return a.name)
  let globs ← globsOf .none a.globs a.extraglobs
  let runner ← makeRunner a.raiseOnError a.verbose a.optionflags
  let test ← call "get_doctest" [a.parser, text, globs, name, filename, .int 0]
  let _ ← call "run" [runner, test]
  finish runner a.report
def testfileA (filename : V) (g : FileArgs (Option V)) : M V := testfile filename (fileFill g)
/-- The globals: a new dict or a copy, the extra ones over them, and `__name__`, which is `'__main__'` when it is not there (GlobsAt without a module) -/
def TestfileAt (filename : V) (a : FileArgs V) (w : World) (s : S) (y : R V) : Prop := (a.package.truth = true ∧ ¬a.moduleRelative.truth = true → y = (.error (builtinX "ValueError" [] (cs "Package may only be specified for module-relative paths.")), s)) ∧
  (¬(a.package.truth = true ∧ ¬a.moduleRelative.truth = true) → ∀ e, OrUtf8 a.encoding e → On (w.ask "_load_testfile" [filename, a.package, a.moduleRelative, e] s) y fun p s => Unpack2 p s y fun text filename =>
    Step (Choice (a.name = .none) (w.ask "os.path.basename" [filename] s) (.ok a.name, s)) y fun name s => Step (GlobsAt .none a.globs a.extraglobs w s) y fun globs s => Step (RunnerIs a.raiseOnError a.verbose a.optionflags w s) y fun runner s =>
    On (w.ask "get_doctest" [a.parser, text, globs, name, filename, .int 0] s) y fun test s => On (w.ask "run" [runner, test] s) y fun _ s => FinishAt runner a.report w s y)
theorem testfile_iff {f a w s y} : TestfileAt f a w s y ↔ y = testfile f a w s := by
  unfold TestfileAt testfile; simp only [the_iff fun _ => orUtf8_iff, bind_run, ite_run, ask_run]
  exact if_iff Iff.rfl (on_iff fun _ _ => unpack2_iff fun _ _ => step_iff (fun _ => choice_iff) fun _ _ => step_iff (fun _ => globs_iff) fun _ _ => step_iff (fun _ => runnerIs_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => finish_iff)

/-! ### run_docstring_examples (:2243-2264) -/
def runExamples (f globs verbose name compileflags optionflags : V) : M V := do
  let finder ← call "DocTestFinder" [] [(cs "verbose", verbose), (cs "recurse", .bool false)]
  let runner ← call "DocTestRunner" [] [(cs "verbose", verbose), (cs "optionflags", optionflags)]
  let l ← listM (← call "find" [finder, f, name] [(cs "globs", globs)])
  runAll runner [(cs "compileflags", compileflags)] l
def runExamplesA (f globs : V) (verbose name compileflags optionflags : Option V) : M V := runExamples f globs (dflt verbose (.bool false)) (dflt name (st "NoName")) (dflt compileflags .none) (dflt optionflags (.int 0))
def RunExamplesAt (f globs verbose name compileflags optionflags : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "DocTestFinder" [] s [(cs "verbose", verbose), (cs "recurse", .bool false)]) y fun finder s =>
  On (w.ask "DocTestRunner" [] s [(cs "verbose", verbose), (cs "optionflags", optionflags)]) y fun runner s => On (w.ask "find" [finder, f, name] s [(cs "globs", globs)]) y fun l s => IsList l s y fun l =>
    RunAll runner [(cs "compileflags", compileflags)] w l s y
theorem runExamples_iff {a b c d e f w s y} : RunExamplesAt a b c d e f w s y ↔ y = runExamples a b c d e f w s := by
  unfold runExamples; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => runAll_iff

/-! ### set_unittest_reportflags (:2272-2305); REPORTING_FLAGS (:175-179) is 64 | 128 | 256 | 512 | 1024. -/
/-- An exception as a value is raised. -/
def Raised {α : Type} (v : V) (s : S) (y : R α) : Prop := (∀ e, v = excObj e → y = (.error e, s)) ∧ ((∀ e, v ≠ excObj e) → y = (.error badShape, s))
theorem texts_eq {l : List V} {r : List T} (h : l.mapM (fun | .str t => some t | _ => none : V → Option T) = some r) : l = r.map .str := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons x l ih =>
    rw [List.mapM_cons] at h
    cases x with
    | str t => cases hl : l.mapM (fun | .str t => some t | _ => none : V → Option T) with
      | none => simp [hl] at h
      | some q => simp [hl] at h; subst h; rw [ih hl]; rfl
    | _ => cases h
theorem raised_v {v : V} {w s} {y : R V} : Raised v s y ↔ y = raiseV v w s := by
  constructor
  · intro ⟨h1, h2⟩
    by_cases h : ∃ e, v = excObj e
    · obtain ⟨e, rfl⟩ := h; rw [raiseV_exc]; exact h1 e rfl
    · rw [h2 fun e q => h ⟨e, q⟩]
      unfold raiseV; split
      · rename_i m t
        simp only [bind_run]; unfold textsM
        cases ht : textsOf m with
        | none => rfl
        | some l =>
          exfalso; apply h; refine ⟨⟨l, t⟩, ?_⟩
          unfold textsOf at ht
          cases hm : m.members with
          | none => rw [hm] at ht; cases ht
          | some q => rw [hm] at ht; rw [members_some hm, texts_eq ht]; rfl
      · rfl
  · rintro rfl
    refine ⟨fun e h => by rw [h, raiseV_exc], fun h => ?_⟩
    unfold raiseV; split
    · rename_i m t
      simp only [bind_run]; unfold textsM
      cases ht : textsOf m with
      | none => rfl
      | some l =>
        exfalso; apply h ⟨l, t⟩
        unfold textsOf at ht
        cases hm : m.members with
        | none => rw [hm] at ht; cases ht
        | some q => rw [hm] at ht; rw [members_some hm, texts_eq ht]; rfl
    · rfl
/-- `i & REPORTING_FLAGS == i` -/
def reporting : Int → Bool | .ofNat n => n &&& 1984 == n | .negSucc _ => false
/-- i is not below 0, and has no other bits than 6 (REPORT_UDIFF) to 10 (FAIL_FAST). -/
def Reporting (i : Int) : Prop := 0 ≤ i ∧ ∀ k, i.toNat.testBit k = true → 6 ≤ k ∧ k ≤ 10
theorem mask_bits (k : Nat) : (1984 : Nat).testBit k = true ↔ 6 ≤ k ∧ k ≤ 10 := by
  by_cases h : k < 11
  · have : ∀ k < 11, ((1984 : Nat).testBit k = true ↔ 6 ≤ k ∧ k ≤ 10) := by decide
    exact this k h
  · have : (1984 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1984 < 2 ^ 11) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this]; constructor
    · intro q; cases q
    · omega
theorem reporting_iff {i : Int} : Reporting i ↔ reporting i = true := by
  cases i with
  | negSucc n => exact ⟨fun h => absurd h.1 (by omega), fun h => by cases h⟩
  | ofNat n =>
    show (0 ≤ (n : Int) ∧ ∀ k, n.testBit k = true → 6 ≤ k ∧ k ≤ 10) ↔ (n &&& 1984 == n) = true
    rw [beq_iff_eq]
    constructor
    · intro ⟨_, h⟩; refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_and]
      cases hn : n.testBit k with
      | false => rfl
      | true => rw [(mask_bits k).2 (h k hn)]; rfl
    · intro h; refine ⟨by omega, fun k hk => (mask_bits k).1 ?_⟩
      rw [← h, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
def opX (op : String) (a b : V) : X := typeX (cs "unsupported operand type(s) for " ++ (cs op ++ (cs ": '" ++ (typeName a ++ (cs "' and '" ++ (typeName b ++ cs "'"))))))
def flagsBad (flags : V) : M V := do raiseV (← call "ValueError" [st "Only reporting flags allowed", flags])
def flagsGood (flags : V) : M V := do
  let old ← globM "_unittest_reportflags"
  set "doctest._unittest_reportflags" flags
  return old
def setReportflags (flags : V) : M V := match numOf flags with
  | some i => if reporting i = true then flagsGood flags else flagsBad flags
  | none => if plain flags = true then raise (opX "&" flags (.int 1984)) else do
    let r ← call "&" [flags, .int 1984]
    if (← call "!=" [r, flags]).truth = true then flagsBad flags else flagsGood flags
/-- An int, True or False is compared here; for another object & and != are calls. The ValueError is made with the text and the flags as its two arguments. -/
def ReportflagsAt (flags : V) (w : World) (s : S) (y : R V) : Prop :=
  let Bad (s : S) : Prop := On (w.ask "ValueError" [.str (cs "Only reporting flags allowed"), flags] s) y fun v s => Raised v s y
  let Good (s : S) : Prop := Glob s "_unittest_reportflags" y fun old => y = (.ok old, s.put [(cs "doctest._unittest_reportflags", flags)])
  (∀ i, numOf flags = some i → (Reporting i → Good s) ∧ (¬Reporting i → Bad s)) ∧
  (numOf flags = none → (plain flags = true → y = (.error (opX "&" flags (.int 1984)), s)) ∧ (¬plain flags = true → On (w.ask "&" [flags, .int 1984] s) y fun r s => On (w.ask "!=" [r, flags] s) y fun b s => (b.truth = true → Bad s) ∧ (¬b.truth = true → Good s)))
theorem reportflags_iff {f w s y} : ReportflagsAt f w s y ↔ y = setReportflags f w s := by
  have bad : ∀ s, (On (w.ask "ValueError" [.str (cs "Only reporting flags allowed"), f] s) y fun v s => Raised v s y) ↔ y = flagsBad f w s := fun s => on_iff fun _ _ => raised_v
  have good : ∀ s, (Glob s "_unittest_reportflags" y fun old => y = (.ok old, s.put [(cs "doctest._unittest_reportflags", f)])) ↔ y = flagsGood f w s := fun s => glob_iff fun _ => Iff.rfl
  unfold ReportflagsAt setReportflags; simp only [bad, good, reporting_iff]
  cases h : numOf f with
  | some i =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, ite_run]; exact if_iff Iff.rfl Iff.rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run, bind_run, ask_run]
    exact if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt
