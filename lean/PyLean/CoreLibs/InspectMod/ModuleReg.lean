import PyLean.CoreLibs.InspectMod.Main

/-! What the registry names for Module.lean, Details.lean and Main.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod.Cmd

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

/-- As in FilesReg.lean: 400 is a module with a file, 402 a class of it, 404 a function in this file, 408 a code of the file `<s>`, 412 none of these. 480 is `__main__`, which has 404 under its name 462, and 481 is `builtins`, which has it too. 461 is a spec. The module of the file `known` is known. -/
def Gw : G Sm Nat := { Fv with
  get := fun o n => look 11 [o, nameNum n] ((fattrs ++ [((400, "__name__"), 460), ((400, "__spec__"), 461), ((480, "__name__"), 464), ((480, "__spec__"), 461), ((461, "origin"), 0), ((461, "cached"), 0), ((461, "loader"), 441), ((404, "__name__"), 462), ((404, "__qualname__"), 463), ((401, "__name__"), 465), ((401, "__spec__"), 461)]).lookup (o, n))
  getO := fun o n => look 21 [o, n] (if (o = 480 ∨ o = 481) ∧ n = 462 then some 404 else none)
  text := fun o => if o = 460 then cs "m" else if o = 463 then cs "C.f" else if o = 464 then cs "__main__" else if o = 465 then cs "x" else Fv.text o
  inFile := fun p => op 50 p (p = cs "known")
  byFile := fun p => op 51 p 420
  setFile := fun p n => op 52 (n :: p) ()
  sameFile := fun f n => op 53 [f, n] false
  setName := fun n f => op 54 [n, f] ()
  modules := op 55 [] [(470, 400), (471, 401)]
  mainMod := op 56 [] 480
  builtins := op 57 [] 481
  realpath := fun p => op 58 p (114 :: p)
  isTF := fun e => match e with | .py "TypeError" _ | .py "FileNotFoundError" _ => true | _ => false
  isException := fun e => match e with | .py _ _ => true | _ => false
  isBuiltin := fun n => op 59 [n] (n = 465)
  str := fun o => op 60 [o] [115, o] }
/-- Wrong `getmodule`: a module has none; the given file name does not matter; the other modules are not looked at; `builtins` goes before `__main__`; a TypeError for the file passes. -/
theorem getmoduleWrong : ¬ Only (GetmoduleIs Gw) (fun i => do if ← isA Gw.toI .module i.1 then pure 0 else getmodule Gw i) ∧ ¬ Only (GetmoduleIs Gw) (fun i => getmodule Gw (i.1, none)) ∧ ¬ Only (GetmoduleIs Gw) (getmodule { Gw with modules := pure [] }) ∧
    ¬ Only (GetmoduleIs Gw) (getmodule { Gw with mainMod := Gw.builtins, builtins := Gw.mainMod }) ∧ ¬ Only (GetmoduleIs Gw) (getmodule { Gw with isTF := fun _ => false }) :=
  ⟨notOnly (getmoduleE Gw) (400, none) s0 (by decide +kernel), notOnly (getmoduleE Gw) (404, some (cs "known")) s0 (by decide +kernel), notOnly (getmoduleE Gw) (404, none) s0 (by decide +kernel), notOnly (getmoduleE Gw) (404, none) s0 (by decide +kernel), notOnly (getmoduleE Gw) (412, none) s0 (by decide +kernel)⟩
def GetmoduleRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : G ω U), Only (GetmoduleIs W) (getmodule W)) ∧ (type_of% getmoduleWrong)
theorem getmoduleRow_proven : GetmoduleRow := ⟨fun _ _ _ W => getmoduleE W, getmoduleWrong⟩

/-- `Gw` where the first line of a class is behind the end of the file. -/
def Gx : G Sm Nat := { Gw with first := fun o => op 40 [o] 9 }
/-- Wrong `_get_details_for_cli`: the module that was looked in is always reported; the alias is left out; the line counts from 1; a failure of `findsource` passes; the `__name__` instead of the `__qualname__`. -/
theorem detailsWrong : ¬ Only (DetailsIs Gw) (getDetails { Gw with modGet := fun _ => pure 0 }) ∧ ¬ Only (DetailsIs Gw) (fun i => do pure ((← getDetails Gw i).filter (·.1 ≠ cs "alias"))) ∧
    ¬ Only (DetailsIs Gw) (fun i => do pure ((← getDetails Gw i).map fun p => (p.1, match p.2 with | .int n => .int (n + 1) | v => v))) ∧ ¬ Only (DetailsIs Gx) (getDetails { Gx with isException := fun _ => false }) ∧
    ¬ Only (DetailsIs Gw) (getDetails { Gw with get := fun o n => Gw.get o (if n = "__qualname__" then "__name__" else n) }) :=
  ⟨notOnly (detailsE Gw) (401, cs "x:C", 402) s0 (by decide +kernel), notOnly (detailsE Gw) (400, cs "m:f", 404) s0 (by decide +kernel), notOnly (detailsE Gw) (400, cs "m:f", 404) s0 (by decide +kernel), notOnly (detailsE Gx) (400, cs "m:C", 402) s0 (by decide +kernel),
    notOnly (detailsE Gw) (400, cs "m:f", 404) s0 (by decide +kernel)⟩
def dc (n : Int) : PStr := cs (toString n)
def someD : Details Nat := [(cs "target", .str (cs "m")), (cs "origin", .obj 0), (cs "cached", .obj 0), (cs "source", .str (cs "m.py"))]
/-- Wrong `_render_details_for_cli`: no line feed at the end; the alias is not shown; the error of a module is shown; the number of the line is None if it is missing. -/
theorem renderWrong : ¬ Only (RenderIs Gw dc) (fun d => do pure (← render Gw dc d).dropLast) ∧ ¬ Only (RenderIs Gw dc) (fun d => render Gw dc (d.filter (·.1 ≠ cs "alias"))) ∧
    ¬ Only (RenderIs Gw dc) (fun d => do let t ← render Gw dc d; match d.lookup (cs "error") with | some (.str e) => pure (t ++ e ++ [10]) | _ => pure t) ∧ ¬ Only (RenderIs Gw dc) (fun d => render Gw dc (d ++ [(cs "lineno", .obj 0)])) :=
  ⟨notOnly (renderE Gw dc) (someD ++ [(cs "lineno", .int 3)]) s0 (by decide +kernel), notOnly (renderE Gw dc) (someD ++ [(cs "alias", .str (cs "n")), (cs "lineno", .int 3)]) s0 (by decide +kernel), notOnly (renderE Gw dc) (someD ++ [(cs "loader", .str (cs "L")), (cs "error", .str (cs "E"))]) s0 (by decide +kernel),
    notOnly (renderE Gw dc) someD s0 (by decide +kernel)⟩
/-- For a module, and for another object with a line: all lines. -/
theorem renderExamples : ((render Gw dc (someD ++ [(cs "alias", .str (cs "n")), (cs "loader", .str (cs "L")), (cs "submodule_paths", .str (cs "P"))])) s0).1 = .ok (cs "Target: m (looked up as \"n\")\nOrigin: " ++ [115, 0] ++ cs "\nSource: m.py\nCached: " ++ [115, 0] ++ cs "\nLoader: L\nSubmodule search paths: P\n") ∧
    ((render Gw dc (someD ++ [(cs "lineno", .int 3)])) s0).1 = .ok (cs "Target: m\nOrigin: " ++ [115, 0] ++ cs "\nSource: m.py\nCached: " ++ [115, 0] ++ cs "\nLine: 3\n") := by decide +kernel
def DetailsRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : G ω U), Only (DetailsIs W) (getDetails W)) ∧ (type_of% detailsWrong)
theorem detailsRow_proven : DetailsRow := ⟨fun _ _ _ W => detailsE W, detailsWrong⟩
def RenderRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : G ω U) (dec : Int → PStr), Only (RenderIs W dec) (render W dec)) ∧ (type_of% renderWrong) ∧ (type_of% renderExamples)
theorem renderRow_proven : RenderRow := ⟨fun _ _ _ W dec => renderE W dec, renderWrong, renderExamples⟩

/-- `m` is the module 400, with the function 404 as `f` and the code 408 as `s`. -/
def Hw : H Sm Nat := { Gw with
  importM := fun p => do op 61 p (); if p = cs "m" then pure 400 else err "ImportError" (cs "no")
  getP := fun o p => do op 62 (o :: p) (); if o = 400 ∧ p = cs "f" then pure 404 else if o = 400 ∧ p = cs "s" then pure 408 else err "AttributeError" p
  excName := fun e => match e with | .py c _ => cs c | _ => []
  excText := fun e => match e with | .py _ m => pure m | _ => pure []
  reconfigure := op 63 [] ()
  out := fun t => op 64 t ()
  errOut := fun t => op 65 t ()
  exitWith := fun v => match v with | .str t => .py "SystemExit" t | _ => .py "SystemExit" [] }
def Cw (argv : List PStr) : CliSys (Exc Nat) Sm Nat Nat where
  str := fun _ => 0
  argv := pure ([] :: argv)
  attr := fun _ => pure 0
  setStdout := fun _ => pure ()
  get := fun _ _ => pure 0
  meth := fun _ _ => pure 0
  call := fun _ _ => pure ()
  truth := fun _ => pure true
  openRb := fun _ => pure 0
  enter := fun _ => pure ()
  exit := fun _ => pure ()
  print := fun _ => pure ()
  text := fun _ => pure []
  decimal := fun _ => pure []
  excText := fun _ => pure []
  excArg := fun _ _ => pure 0
  isA := fun _ _ => false
  sysExit := fun n => .py "SystemExit" (dc n)
  noArgv0 := .py "IndexError" []
  out := .py "modelFuel" []
  out_isA := fun _ => rfl
  toEnv := demoEnv
  newParser := pure ()
  argv1 := pure argv
  printHelp := fun _ => op 66 [] ()
  printError := fun _ m => op 67 m ()
  formatHelp := fun _ => pure []
def cliOf (l : List String) : CliSys (Exc Nat) Sm Nat Nat := Cw (l.map cs)
/-- Wrong `_main`: `-d` does not matter; an error of the import passes; an object without source is the exit code 0; what stands behind the ':' is not looked up. -/
theorem mainWrong : ¬ Only (MainIs Hw (cliOf ["m:f", "-d"]) dc 9) (mainO Hw (cliOf ["m:f"]) dc 9) ∧ ¬ Only (MainIs Hw (cliOf ["n"]) dc 9) (mainO { Hw with isException := fun _ => false } (cliOf ["n"]) dc 9) ∧
    ¬ Only (MainIs Hw (cliOf ["m:s"]) dc 9) (mainO { Hw with exitWith := fun _ => .py "SystemExit" (dc 0) } (cliOf ["m:s"]) dc 9) ∧ ¬ Only (MainIs Hw (cliOf ["m:f"]) dc 9) (mainO { Hw with getP := fun o _ => pure o } (cliOf ["m:f"]) dc 9) :=
  ⟨notOnly (mainE Hw (cliOf ["m:f", "-d"]) dc 9) () s0 (by decide +kernel), notOnly (mainE Hw (cliOf ["n"]) dc 9) () s0 (by decide +kernel), notOnly (mainE Hw (cliOf ["m:s"]) dc 9) () s0 (by decide +kernel), notOnly (mainE Hw (cliOf ["m:f"]) dc 9) () s0 (by decide +kernel)⟩
/-- The four ways out. -/
theorem mainExamples : (mainO Hw (cliOf ["m:f"]) dc 9 () s0).1 = .ok () ∧ (mainO Hw (cliOf ["-d", "m"]) dc 9 () s0).1 = .ok () ∧ (mainO Hw (cliOf ["n"]) dc 9 () s0).1 = .error (.py "SystemExit" (cs "2")) ∧
    (mainO Hw (cliOf ["m:s"]) dc 9 () s0).1 = .error (.py "SystemExit" (cs "No source code available for defining module")) ∧ (mainO Hw (cliOf ["m:a.b"]) dc 9 () s0).1 = .error (.py "AttributeError" (cs "a")) := by decide +kernel
def MainRow : Prop := (∀ (ω U O V : Type) (_ : DecidableEq U) (W : H ω U) (C : CliSys (Exc U) ω O V) (dec : Int → PStr) (n : Nat), Only (MainIs W C dec n) (mainO W C dec n)) ∧ (type_of% mainWrong) ∧ (type_of% mainExamples)
theorem mainRow_proven : MainRow := ⟨fun _ _ _ _ _ W C dec n => mainE W C dec n, mainWrong, mainExamples⟩
end PyLean.CoreLibs.InspectMod.Cmd
