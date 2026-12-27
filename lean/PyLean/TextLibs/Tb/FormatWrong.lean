import PyLean.TextLibs.Tb.InitSpec
import PyLean.TextLibs.Tb.SuggestWrong

/-! Functions that the statements of FormatSpec.lean and InitSpec.lean refute, in the world of Tape.lean. -/

namespace PyLean.TextLibs.Tb.Tp

open PyLean PyLean.CoreLibs.Cli

def ones (k : Nat) : List Item := List.replicate k { it 1 with i := 1 }
/-- At depth 0; the nested exceptions without `show_group`; no color; each line twice; nested ones not shown at all. -/
theorem only_wrong : ¬Only (OnlySteps tW 9 yl) (fun a => formatOnlyGen tW 9 yl a.stk a.group a.colorize 0) ∧ ¬Only (OnlySteps tW 9 yl) (fun a => formatOnlyGen tW 9 yl a.stk (some [1, 1]) a.colorize a.depth) ∧
    ¬Only (OnlySteps tW 9 yl) (fun a => formatOnlyGen tW 9 yl a.stk a.group none a.depth) ∧ ¬Only (OnlySteps tW 9 yl) (fun a => formatOnlyGen tW 9 (fun v => do yl v; yl v) a.stk a.group a.colorize a.depth) ∧
    ¬Only (OnlySteps tW 9 yl) (fun a => formatOnlyGen tW 9 yl a.stk (some [1, 0]) a.colorize a.depth) :=
  ⟨wrong only_only tW 9 yl, ⟨ob 1, none, none, 2⟩, [it 1, it 1, it 1, nay 1], wrong only_only tW 9 yl, ⟨ob 1, none, none, 0⟩, (ones 9 ++ [halt] ++ ones 9 ++ [halt] ++ ones 9), wrong only_only tW 9 yl, ⟨ob 1, none, some [1, 1], 0⟩, [],
    wrong only_only tW 9 yl, ⟨ob 1, none, none, 0⟩, ones 3, wrong only_only tW 9 yl, ⟨ob 1, some [1, 1], none, 0⟩, (ones 9 ++ [halt] ++ ones 9 ++ [halt] ++ ones 9)⟩
def cause : List Item := [it 9, it 1, it 2, it 2, it 1, no, no] ++ List.replicate 60 { it 1 with b := false, stop := true, i := 1 }
/-- The chain always; never; the exception first and its cause behind it; a new context each time. -/
theorem format_wrong : ¬Only (FormatSteps tW 9 yl) (fun a => formatGen tW 9 yl a.stk none a.ctx a.colorize) ∧ ¬Only (FormatSteps tW 9 yl) (fun a => formatGen tW 9 yl a.stk (some [1, 0]) a.ctx a.colorize) ∧
    ¬Only (FormatSteps tW 9 yl) (fun a => do
      let ctx ← tW.call "_ExceptionPrintContext()" []
      let l ← chainOf tW 9 a.stk
      eachX (fun _ p => do (match p.1 with | some m => emit tW 9 yl ctx (str m) | none => pure ()); formatOne tW 9 yl a.stk ctx [1, 1] [1, 0] p.2) l ()) ∧
    ¬Only (FormatSteps tW 9 yl) (fun a => formatGen tW 9 yl a.stk a.chain none a.colorize) :=
  ⟨wrong format_only tW 9 yl, ⟨ob 1, some [1, 0], none, none⟩, [], wrong format_only tW 9 yl, ⟨ob 1, none, none, none⟩, cause, wrong format_only tW 9 yl, ⟨ob 1, none, none, none⟩, cause, wrong format_only tW 9 yl, ⟨ob 1, none, some (ob 2), none⟩, []⟩

/-- `lookup_lines` or `compact` or `save_exc_type` not looked at; the causes also with `_seen`; the text of the exception alone. -/
theorem init_wrong : ¬Only (InitSteps tW [9, 5] 9) (fun a => teInit tW [9, 5] 9 { a with lookup := none }) ∧ ¬Only (InitSteps tW [9, 5] 9) (fun a => teInit tW [9, 5] 9 { a with compact := none }) ∧
    ¬Only (InitSteps tW [9, 5] 9) (fun a => teInit tW [9, 5] 9 { a with save := none }) ∧ ¬Only (InitSteps tW [9, 5] 9) (fun a => do teInit tW [9, 5] 9 a; linkAll tW 9 a (a.seen.getD (ob 51))) ∧
    ¬Only (InitSteps tW [9, 5] 9) (fun a => do teInit tW [9, 5] 9 a; tW.setattr "_str" a.stk (← tW.call "_safe_string(_, _)" [a.value, str (cs "exception")])) :=
  let a : InitArgs V := { stk := ob 1, ty := ob 2, value := ob 3, tb := ob 4 }
  ⟨wrong init_only tW [9, 5] 9, { a with lookup := some [1, 0] }, [], wrong init_only tW [9, 5] 9, { a with compact := some [1, 1] }, [], wrong init_only tW [9, 5] 9, { a with save := some [1, 0] }, [],
    wrong init_only tW [9, 5] 9, { a with seen := some (ob 5) }, [], wrong init_only tW [9, 5] 9, a, []⟩
end PyLean.TextLibs.Tb.Tp
