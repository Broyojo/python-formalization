import PyLean.TextLibs.Tb.SuggestSpec
import PyLean.TextLibs.Tb.FramesWrong

/-! Functions that the statements of SuggestSpec.lean refute, in the world of Tape.lean. -/

namespace PyLean.TextLibs.Tb.Tp

open PyLean PyLean.CoreLibs.Cli

/-- A step that says no, and one with a number. -/
def nay (n : Int) : Item := { it n with b := false }
def nu (n : Int) : Item := { it 1 with i := n, b := false }
def halt : Item := { it 1 with stop := true }

/-- Any object with a `__dict__`; only the presence of the name; False if the object is no module but has the name. -/
theorem lazy_wrong : ¬Only (LazySteps tW) (fun x => do let d ← tW.call "getattr(_, '__dict__', None)" [x.1]; tW.test "isinstance(_, LazyImportType)" [← tW.call "_.get(_)" [d, x.2]]) ∧
    ¬Only (LazySteps tW) (fun x => do let _ ← isLazy tW x.1 x.2; return true) ∧ ¬Only (LazySteps tW) (fun x => tW.test "isinstance(_, ModuleType)" [x.1]) :=
  ⟨wrong lazy_only tW, (ob 1, ob 2), [nay 1], wrong lazy_only tW, (ob 1, ob 2), [nay 1], wrong lazy_only tW, (ob 1, ob 2), [it 1]⟩
def names : List Item := [it 1, it 2, nay 3, halt]
/-- Names with an underscore too; all names and not 20; the name alone; an exception goes out. -/
theorem checkNested_wrong : ¬Only (CheckNestedSteps tW 99) (fun x => do let l ← filterX tW 99 x.2.2 fun _ => pure true; nestedLoop tW x.1 x.2.1 (l.take 20)) ∧
    ¬Only (CheckNestedSteps tW 99) (fun x => do let l ← filterX tW 99 x.2.2 (fun x => do return !(← tW.truth (← tW.call "_.startswith(_)" [x, tW.str (cs "_")]))); nestedLoop tW x.1 x.2.1 (l.take 19)) ∧
    ¬Only (CheckNestedSteps tW 99) (fun x => do let r ← checkNested tW 99 x.1 x.2.1 x.2.2; return (if r = [0] then r else str (cs "a"))) ∧
    ¬Only (CheckNestedSteps tW 99) (fun x => checkNested tW 99 x.1 x.2.1 x.2.2 >>= fun r => if r = [0] then raise (.valueError "x") else pure r) :=
  ⟨wrong checkNested_only tW 99, (ob 1, ob 2, ob 3), names, wrong checkNested_only tW 99, (ob 1, ob 2, ob 3), (it 1 :: (List.range 20).flatMap (fun _ => [it 2, it 4, nay 3]) ++ [halt] ++ List.replicate 40 (it 1)),
    wrong checkNested_only tW 99, (ob 1, ob 2, ob 3), [it 1, it 2, it 4, nay 3, halt, it 5, nay 6, it 7, nay 1, it 8, it 9, nay 1, it 5, it 6, it 7], wrong checkNested_only tW 99, (ob 1, ob 2, ob 3), [halt, halt]⟩
/-- No hint; the hint as it is; the last type. -/
theorem crossHint_wrong : ¬Only (CrossHintSteps tW) (fun _ => pure tW.none) ∧ ¬Only (CrossHintSteps tW) (fun x => match hints.find? fun p => cs p.1 = x.2 with
      | none => pure tW.none | some p => hintLoop tW x.1 (p.2.map fun h => (h.1, h.2.1, true))) ∧
    ¬Only (CrossHintSteps tW) (fun x => match hints.find? fun p => cs p.1 = x.2 with | none => pure tW.none | some p => hintLoop tW x.1 p.2.reverse) :=
  ⟨wrong crossHint_only tW, (ob 1, cs "push"), [it 1], wrong crossHint_only tW, (ob 1, cs "push"), [it 1], wrong crossHint_only tW, (ob 1, cs "remove"), [it 1]⟩
def keep (x y : V) : M St Bool := do
  if (← tW.test "isinstance(_, str)" [y]) = true then return !(← tW.truth (← tW.call "_is_lazy_import(_, _)" [x, y])) else return false
/-- Each error goes on to the type; not sorted; the lazy imports only. -/
theorem safeDir_wrong : ¬Only (SafeDirSteps tW 9) (fun x => do let _ ← tryX (tW.call "_.__dir__()" [x]) fun _ => some (tW.call "_.__dir__(_)" [tW.typ x, x]); return tW.none) ∧
    ¬Only (SafeDirSteps tW 9) (fun x => do return tW.lst (← filterX tW 9 (← tW.call "_.__dir__()" [x]) (keep x))) ∧ ¬Only (SafeDirSteps tW 9) (fun x => do let _ ← safeDir tW 9 x; return ob 1) :=
  ⟨wrong safeDir_only tW 9, ob 1, [val], wrong safeDir_only tW 9, ob 1, [it 1, it 2, halt], wrong safeDir_only tW 9, ob 1, [it 1, it 2, halt, it 5]⟩

/-- `d` for a NameError with the frame `[4, 5]`, up to `import _suggestions`, which fails. -/
def upto (l : List Item) : List Item :=
  [it 1, it 2, it 2, nay 1, nay 1, nay 1, it 1] ++ [no, it 5, it 1, it 1, it 1, it 1, it 1, it 1, it 1, it 1, it 1] ++ l ++ [halt, it 1, nay 1, imp]
def someName (k : Int) : List Item := [{ it 1 with x := some (ob k) }, it 1]
/-- The names alone, `[4, 6]` and `[4, 7]`, with the distances 2 and 1 from a wrong name of 5 characters. -/
def two : List Item := upto (someName 6 ++ someName 7) ++ [nu 5, nay 1, nu 5, nu 2, nay 1, nu 5, nu 1]
def arg : V × V × V := (ob 1, ob 2, ob 3)
/-- Always None; the first that is close enough; the normalized name not used; the module of the interpreter not asked; other errors kept. -/
theorem compute_wrong : ¬Only (ComputeSteps tW 40) (fun x => do let _ ← computeSuggestion tW 40 x.1 x.2.1 x.2.2; return [0]) ∧
    ¬Only (ComputeSteps tW 40) (fun x => do let r ← computeSuggestion tW 40 x.1 x.2.1 x.2.2; return if r = ob 7 then ob 6 else r) ∧
    ¬Only (ComputeSteps tW 40) (fun x => kindsBody tW 40 x.1 x.2.1 x.2.2 false) ∧ ¬Only (ComputeSteps tW 40) (fun x => if x.2.2 = [0] then raise (.typeError "x") else computeSuggestion tW 40 x.1 x.2.1 x.2.2) :=
  ⟨wrong compute_only tW 40, arg, two, wrong compute_only tW 40, arg, two, wrong compute_only tW 40, arg, two, wrong compute_only tW 40, (ob 1, ob 2, [0]), []⟩

def file : List Item := [it 1, it 2, it 1, it 3, it 4, nay 1, { it 1 with o := seq 5 [ob 7, ob 8, ob 9] }, nay 1, it 1, it 2, it 3, it 4, it 5]
/-- The first suffix; an entry with the right start only; the entry and not its name. -/
theorem find_wrong : ¬Only (FindSteps tW 9) (fun x => do let _ ← tW.truth x; let _ ← tW.truth (← tW.call "importlib.machinery.EXTENSION_SUFFIXES" []); item tW (← tW.call "importlib.machinery.EXTENSION_SUFFIXES" []) 0) ∧
    ¬Only (FindSteps tW 9) (fun x => do let _ ← findIncompatible tW 9 x; return tW.none) ∧ ¬Only (FindSteps tW 9) (fun _ => pure tW.none) :=
  ⟨wrong find_only tW 9, ob 1, file, wrong find_only tW 9, ob 1, file ++ (List.replicate 12 (it 6)), wrong find_only tW 9, ob 1, file⟩
end PyLean.TextLibs.Tb.Tp
