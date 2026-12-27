import PyLean.CoreLibs.EmailMod.Tape

/-! The world of EmailMod/Tape.lean, which knows products too. The difftests of this directory run the bodies in it, and the wrong functions are told apart in it. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def timesOf : String → V → V → Option V
  | "_ * _", .int a, .int b => some (.int (a * b))
  | "_ * _", .at 2 a, .int b => some (.at 2 (List.replicate b.toNat a).flatten)
  | _, _, _ => none
def rW : World St V := { eW with
  call := fun n a => match a with
    | [a, b] => match timesOf n a b with | some r => return r | none => eW.call n [a, b]
    | a => eW.call n a }
end PyLean.CoreLibs.EmailRest
