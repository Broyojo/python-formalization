import PyLean.TextLibs.Dt.Tests

/-! Wrong functions for the laws of testmod, testfile, run_docstring_examples and set_unittest_reportflags, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def TestmodLaw (p : ModArgs (Option V) → M V) : Prop := ∀ g a, ModFilled g a → ∀ w s, TestmodAt a w s (p g w s)
def TestfileLaw (p : V → FileArgs (Option V) → M V) : Prop := ∀ f g a, FileFilled g a → ∀ w s, TestfileAt f a w s (p f g w s)
def RunExamplesLaw (p : V → V → Option V → Option V → Option V → Option V → M V) : Prop := ∀ f g xa xb xc xd a b c d, Arg xa (.bool false) a → Arg xb (.str (cs "NoName")) b → Arg xc .none c → Arg xd (.int 0) d → ∀ w s, RunExamplesAt f g a b c d w s (p f g xa xb xc xd w s)
def ReportflagsLaw (p : V → M V) : Prop := ∀ f w s, ReportflagsAt f w s (p f w s)
def TestsHere : Prop := TestmodLaw testmodA ∧ TestfileLaw testfileA ∧ RunExamplesLaw runExamplesA ∧ ReportflagsLaw setReportflags
theorem testsHere : TestsHere := ⟨fun _ _ h _ _ => by rw [modFilled_iff.1 h]; exact testmod_iff.2 rfl, fun _ _ _ h _ _ => by rw [fileFilled_iff.1 h]; exact testfile_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact runExamples_iff.2 rfl, fun _ _ _ => reportflags_iff.2 rfl⟩

def tsNs : List String := ["doctest.master", "doctest._unittest_reportflags"]
/-- doctest.master is m. -/
def ms (m : V) : S := have_ [("doctest.master", m), ("doctest._unittest_reportflags", .int 64)]
def mod0 : ModArgs (Option V) := ⟨none, none, none, none, none, none, none, none, none⟩
def file0 : FileArgs (Option V) := ⟨none, none, none, none, none, none, none, none, none, none, none⟩
/-- The module, True, its name, the finder, the runner, two tests, and so on -/
def modW : World := tell [o 1, .ok (.bool true), .ok (st "m"), o 2, o 3, .ok (V.list [.obj 4, .obj 5]), ok, ok, ok]
theorem testmod_wrong {p} (g m w) (d : look tsNs (p g w (ms m)) ≠ look tsNs (testmodA g w (ms m))) : ¬TestmodLaw p := fun L => off tsNs (testmod_iff.1 (L g _ (modFilled_iff.2 rfl) w (ms m))) d
/-- The report is not written when it is left out. -/
theorem testmod_wrong1 : ¬TestmodLaw (fun g => testmodA { g with report := some (dflt g.report (.bool false)) }) := testmod_wrong mod0 .none modW (by decide +kernel)
/-- optionflags is 1 when it is left out. -/
theorem testmod_wrong2 : ¬TestmodLaw (fun g => testmodA { g with optionflags := some (dflt g.optionflags (.int 1)) }) := testmod_wrong mod0 .none modW (by decide +kernel)
/-- extraglobs is dropped. -/
theorem testmod_wrong3 : ¬TestmodLaw (fun g => testmodA { g with extraglobs := none }) := testmod_wrong { mod0 with extraglobs := some (.obj 9) } .none modW (by decide +kernel)
/-- An error of one test does not stop the others. -/
theorem testmod_wrong4 : ¬TestmodLaw (fun g => tryX (testmodA g) ["RuntimeError"] fun _ => return .none) := testmod_wrong mod0 .none (tell [o 1, .ok (.bool true), .ok (st "m"), o 2, o 3, .ok (V.list [.obj 4, .obj 5]), .error RT]) (by decide +kernel)
/-- The runner always becomes the master, and the old counts are lost. -/
theorem testmod_wrong5 : ¬TestmodLaw (fun g w s => testmodA g w { s with attrs := fun n => if n = cs "doctest.master" then some .none else s.attrs n }) := testmod_wrong mod0 (.obj 8) modW (by decide +kernel)
/-- raise_on_error makes no difference. -/
theorem testmod_wrong6 : ¬TestmodLaw (fun g => testmodA { g with raiseOnError := none }) := testmod_wrong { mod0 with raiseOnError := some (.bool true) } .none modW (by decide +kernel)
/-- The TypeError has the text of str. -/
theorem testmod_wrong7 : ¬TestmodLaw (fun g => if g.m = some (st "a") then (do let _ ← call "inspect.ismodule" [st "a"]; raise (typeX (cs "testmod: module required; a"))) else testmodA g) := testmod_wrong { mod0 with m := some (st "a") } .none (tell [.ok (.bool false)]) (by decide +kernel)

def fileW : World := tell [.ok (V.list [st "text", st "/d/f"]), .ok (st "f"), o 3, o 4, ok, ok]
theorem testfile_wrong {p} (g m w) (d : look tsNs (p (st "f") g w (ms m)) ≠ look tsNs (testfileA (st "f") g w (ms m))) : ¬TestfileLaw p := fun L => off tsNs (testfile_iff.1 (L _ g _ (fileFilled_iff.2 rfl) w (ms m))) d
/-- The path is not relative to a module when nothing is said. -/
theorem testfile_wrong1 : ¬TestfileLaw (fun f g => testfileA f { g with moduleRelative := some (dflt g.moduleRelative (.bool false)) }) := testfile_wrong file0 .none fileW (by decide +kernel)
/-- An empty encoding is given on. -/
theorem testfile_wrong2 : ¬TestfileLaw (fun f g => altered (renamed "_load_testfile" fun c => { c with args := c.args.dropLast ++ [dflt g.encoding (st "utf-8")] }) (testfileA f g)) := testfile_wrong { file0 with encoding := some (st "") } .none fileW (by decide +kernel)
/-- A package with a path that is not relative is passed over. -/
theorem testfile_wrong3 : ¬TestfileLaw (fun f g => if (dflt g.moduleRelative (.bool true)).truth = true then testfileA f g else testfileA f { g with package := none }) := testfile_wrong { file0 with moduleRelative := some (.bool false), package := some (.obj 7) } .none fileW (by decide +kernel)
/-- The examples count from line 1. -/
theorem testfile_wrong4 : ¬TestfileLaw (fun f g => altered (renamed "get_doctest" fun c => { c with args := c.args.dropLast ++ [.int 1] }) (testfileA f g)) := testfile_wrong file0 .none fileW (by decide +kernel)
/-- The parser that was given is dropped. -/
theorem testfile_wrong5 : ¬TestfileLaw (fun f g => testfileA f { g with parser := none }) := testfile_wrong { file0 with parser := some (.obj 7) } .none fileW (by decide +kernel)
/-- The runner is not kept as the master. -/
theorem testfile_wrong6 : ¬TestfileLaw (fun f g w s => (((testfileA f g w s).1, ((testfileA f g w s).2.put [(cs "doctest.master", .none)])) : R V)) := testfile_wrong file0 .none fileW (by decide +kernel)

def exW : World := tell [o 1, o 2, .ok (V.list [.obj 4, .obj 5])]
theorem runExamples_wrong {p} (a b c d w) (h : look [] (p (.obj 6) (.obj 7) a b c d w ab) ≠ look [] (runExamplesA (.obj 6) (.obj 7) a b c d w ab)) : ¬RunExamplesLaw p := fun L => off [] (runExamples_iff.1 (L _ _ a b c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)) h
/-- The name is '' when it is left out. -/
theorem runExamples_wrong1 : ¬RunExamplesLaw (fun f g a b c d => runExamplesA f g a (some (dflt b (st ""))) c d) := runExamples_wrong none none none none exW (by decide +kernel)
/-- The members of the object are tested too. -/
theorem runExamples_wrong2 : ¬RunExamplesLaw (fun f g a b c d => altered (renamed "DocTestFinder" fun x => { x with kw := x.kw.take 1 ++ [(cs "recurse", .bool true)] }) (runExamplesA f g a b c d)) := runExamples_wrong none none none none exW (by decide +kernel)
/-- compileflags is dropped. -/
theorem runExamples_wrong3 : ¬RunExamplesLaw (fun f g a b _ d => runExamplesA f g a b none d) := runExamples_wrong none none (some (.int 5)) none exW (by decide +kernel)
/-- An error of a test is passed over. -/
theorem runExamples_wrong4 : ¬RunExamplesLaw (fun f g a b c d => tryX (runExamplesA f g a b c d) ["RuntimeError"] fun _ => return .none) := runExamples_wrong none none none none (tell [o 1, o 2, .ok (V.list [.obj 4]), .error RT]) (by decide +kernel)

theorem reportflags_wrong {p} (f w) (h : look tsNs (p f w (ms .none)) ≠ look tsNs (setReportflags f w (ms .none))) : ¬ReportflagsLaw p := fun L => off tsNs (reportflags_iff.1 (L f w (ms .none))) h
/-- The new flags are given back. -/
theorem reportflags_wrong1 : ¬ReportflagsLaw (fun f => do let _ ← setReportflags f; return f) := reportflags_wrong (.int 128) w0 (by decide +kernel)
/-- FAIL_FAST is no reporting flag. -/
theorem reportflags_wrong2 : ¬ReportflagsLaw (fun f => if f = .int 1024 then flagsBad f else setReportflags f) := reportflags_wrong (.int 1024) w0 (by decide +kernel)
/-- One reporting flag among the others is enough. -/
theorem reportflags_wrong3 : ¬ReportflagsLaw (fun f => match numOf f with | some (.ofNat n) => if n &&& 1984 ≠ 0 then flagsGood f else flagsBad f | _ => setReportflags f) := reportflags_wrong (.int 72) w0 (by decide +kernel)
/-- All ints are taken. -/
theorem reportflags_wrong4 : ¬ReportflagsLaw (fun f => if (numOf f).isSome = true then flagsGood f else setReportflags f) := reportflags_wrong (.int 8) w0 (by decide +kernel)
/-- None clears the flags. -/
theorem reportflags_wrong5 : ¬ReportflagsLaw (fun f => if f = .none then flagsGood (.int 0) else setReportflags f) := reportflags_wrong .none w0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt
