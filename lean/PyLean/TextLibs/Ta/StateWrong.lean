import PyLean.TextLibs.Ta.ProcWrong
import PyLean.TextLibs.Ta.State

/-! Wrong functions for State.lean: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace PyLean.TextLibs.Ta.Pw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err)
local macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

abbrev MF := M (TF × (Tar × Fl)) Unit
/-- After an exception the member is `f` of what it was before and what it is -/
def onErr (f : TF → TF → TF) (m : MF) : MF := fun s => match m s with | (.error e, t, u) => (.error e, f s.1 t, u) | r => r
/-- tell raises -/
def fe : RW Fl := { fw with tell := fun s => (.error (.named "OSError" "x"), s) }
/-- int raises what is not a ValueError -/
def fi : RW Fl := { fw with txt := { W2 with int := fun _ => .error (.named "OSError" "int") } }
def sp0 (size : Int := 5) : TF := { sp with structs := some ([(8, 9)], false, 99), size := size }
def tarS : Tar := ⟨7, [(cs "uname", cs "gu"), (cs "size", cs "5")], L1, strictT⟩
/-- `_proc_builtin`: the member as it was before, after an exception; offset_data set before tell has answered; the size as the last step taken for the first -/
theorem builtinLeft_wrong : (¬BuiltinLeftSpec (F := Nat) fw fun _ => onErr (fun t _ => t) (builtinM fw)) ∧ (¬BuiltinLeftSpec (F := Nat) fe fun _ => do set_ fun t => { t with offsetData := 9 }; builtinM fe) ∧ (¬BuiltinLeftSpec (F := Nat) fi fun _ => onErr (fun t n => { n with uname := t.uname }) (builtinM fi)) ∧
    ¬BuiltinLeftSpec (F := Nat) fw fun _ => (do builtinM fw; set_ fun t => { t with name := cs "f" }) :=
  ⟨ko builtinLeft_spec, (), (ty 48 (-1), st [1, 2] 1), ko builtinLeft_spec, (), (ty 48, st [1, 2] 1), ko builtinLeft_spec, (), (ty 48, (tarS, ([1, 2], 1))), ko builtinLeft_spec, (), (ty 48 0 "g", st [1, 2] 1)⟩
/-- `_proc_sparse`: the member as it was before, after an exception; _sparse_structs kept then; sparse set only at the end; the size set before the offset -/
theorem sparseLeft_wrong : (¬SparseLeftSpec (F := Nat) fe fun n => onErr (fun t _ => t) (sparseM fe n)) ∧ (¬SparseLeftSpec (F := Nat) fe fun n => onErr (fun t n => { n with structs := t.structs }) (sparseM fe n)) ∧ (¬SparseLeftSpec (F := Nat) fe fun n => onErr (fun t n => { n with sparse := t.sparse }) (sparseM fe n)) ∧
    ¬SparseLeftSpec (F := Nat) fw fun n => onErr (fun _ n => { n with size := 99 }) (sparseM fw n) :=
  ⟨ko sparseLeft_spec, 3, (sp0, st []), ko sparseLeft_spec, 3, (sp0, st []), ko sparseLeft_spec, 3, (sp0, st []), ko sparseLeft_spec, 3, (sp0 (-1), st [])⟩
/-- `itn`: always bytes; always a bytearray; a bytearray for negative numbers only -/
theorem itnObj_wrong : (¬ItnObjSpec fun n d g => (itnObj n d g).map fun r => (false, r.2)) ∧ (¬ItnObjSpec fun n d g => (itnObj n d g).map fun r => (true, r.2)) ∧ ¬ItnObjSpec fun n d g => (itnObj n d g).map fun r => (decide (r.2.head? = some 255), r.2) := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨v, a, b⟩ := (H (.int 64) 3 1).2 (false, [128, 0, 64]) (by decide +kernel); cases a; exact absurd b (by decide)
  · obtain ⟨v, a, b⟩ := (H (.int 7) 3 1).2 (true, [48, 55, 0]) (by decide +kernel); cases a; exact absurd b (by decide)
  · obtain ⟨v, a, b⟩ := (H (.int 64) 3 1).2 (false, [128, 0, 64]) (by decide +kernel); cases a; exact absurd b (by decide)
end PyLean.TextLibs.Ta.Pw
