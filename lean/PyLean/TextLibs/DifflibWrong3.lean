import PyLean.TextLibs.DifflibWrong
import PyLean.TextLibs.DifflibPlain

/-!
Wrong functions that the statements about `_check_types`, `unified_diff` and `context_diff` reject.
-/

namespace PyLean.TextLibs.Difflib.Wrong

open PyLean PyLean.TextLibs.Difflib
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- `plainW` where every `repr` is `R`, and the state counts the calls of `can_colorize`. -/
def W3 : DWorld Nat Obj LineO := { plainW Nat with repr := fun _ => pure "R", canColorize := fun n => (.ok false, n + 1) }

/-- The message of a `TypeError`. -/
def msg {β : Type} (r : Py β × Nat) : String :=
  match r.1 with
  | .error (.typeError m) => m
  | _ => ""

def wOne : Obj := .line (.other "int" [49] true)
def ones : Obj := .list [.other "int" [49] true]

theorem wrongCheckTypes :
    -- no check; the text of the line for its repr; the arguments first; `b` not looked at; a `str` let through
    ¬CheckTypesIs (fun _ _ _ _ => pure ()) ∧
    ¬CheckTypesIs (fun W a b args => checkTypesM { W with repr := fun x => do let t ← W.format x; pure (String.ofList (t.map Char.ofNat)) } a b args) ∧
    ¬CheckTypesIs (fun W a b args => do argsCheckM W args; checkTypesM W a b args) ∧
    ¬CheckTypesIs (fun W a _ args => checkTypesM W a a args) ∧
    ¬CheckTypesIs (fun W a b args => do lineCheckM W a; lineCheckM W b; argsCheckM W args) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ msg, checkTypes_unique h W3 ones (strs []) [] 0
  · differ msg, checkTypes_unique h W3 ones (strs []) [] 0
  · differ msg, checkTypes_unique h W3 ones (strs []) [wOne] 0
  · differ msg, checkTypes_unique h W3 (strs []) ones [] 0
  · differ msg, checkTypes_unique h W3 (strs []) (txt [97]) [] 0

/-- What a run yields, and the last state. -/
def out (l : List (Py (Option Str) × Nat)) : List Str × Nat :=
  (l.map fun r => (r.1.toOption.getD none).getD [], (l.getLast?.map (·.2)).getD 0)

def names : DArgs Obj := { fromfile := some (txt [102]), tofile := some (txt [116]), fromfiledate := some (txt [49]), tofiledate := some (txt [50]) }

theorem wrongUnified :
    -- the file names swapped; the dates left out; a default of 2 lines; no line end by default; `can_colorize` always asked;
    -- no header and no check; the two sequences swapped
    ¬UnifiedIs (fun W a b x c => unifiedM W a b { x with fromfile := x.tofile, tofile := x.fromfile } c) ∧
    ¬UnifiedIs (fun W a b x c => unifiedM W a b { x with fromfiledate := none, tofiledate := none } c) ∧
    ¬UnifiedIs (fun W a b x c => unifiedM W a b { x with n := some (x.n.getD 2) } c) ∧
    ¬UnifiedIs (fun W a b x c => unifiedM W a b { x with lineterm := some (x.lineterm.getD (W.lit [])) } c) ∧
    ¬UnifiedIs (fun W a b x c => .act W.canColorize fun _ => unifiedM W a b x c) ∧
    ¬UnifiedIs (fun W a b x c => .act (themeM W c) fun t => match groupsM W a b (x.n.getD 3) with
      | .error e => .fail e
      | .ok gs => Prog.each gs (hunkUM W t a b (x.lineterm.getD (W.lit [10])))) ∧
    ¬UnifiedIs (fun W a b x c => unifiedM W b a x c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 1 0
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 1 0
  · differ out, unified_unique h W3 (strs [[97], [98], [99], [100]]) (strs [[97], [98], [99], [101]]) names none 3 0
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 1 0
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 1 0
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 1 0
  · differ out, unified_unique h W3 (strs [[97]]) (strs [[98]]) names none 4 0

theorem wrongContext :
    -- the file names swapped; the dates left out; a default of 2 lines; no `_check_types`; both sides always printed
    ¬ContextIs (fun W a b x => contextM W a b { x with fromfile := x.tofile, tofile := x.fromfile }) ∧
    ¬ContextIs (fun W a b x => contextM W a b { x with fromfiledate := none, tofiledate := none }) ∧
    ¬ContextIs (fun W a b x => contextM W a b { x with n := some (x.n.getD 2) }) ∧
    ¬ContextIs (fun W a b x => match groupsM W a b (x.n.getD 3) with
      | .error e => .fail e
      | .ok gs => Prog.each gs (hunkCM W a b (x.lineterm.getD (W.lit [10])))) ∧
    ¬ContextIs (fun W a b x => .act (checkArgsM W a b x) fun _ =>
      whole W a b x (toStr "*** ") (toStr "--- ") [] fun g => piecesC W a b (x.lineterm.getD (W.lit [10])) g ++
        if g.any (·.1 = .delete) then g.flatMap (fun o => (sliceL (W.elems b) o.2.2.2.1 o.2.2.2.2).map fun y => .add (toStr "  ") (W.line y))
        else []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ out, context_unique h W3 (strs [[97]]) (strs [[98]]) names 1 0
  · differ out, context_unique h W3 (strs [[97]]) (strs [[98]]) names 1 0
  · differ out, context_unique h W3 (strs [[97], [98], [99], [100]]) (strs [[97], [98], [99], [101]]) names 4 0
  · differ out, context_unique h W3 (strs [[97]]) (strs [[98]]) names 1 0
  · differ out, context_unique h W3 (strs [[97], [98]]) (strs [[97]]) names 9 0

end PyLean.TextLibs.Difflib.Wrong
