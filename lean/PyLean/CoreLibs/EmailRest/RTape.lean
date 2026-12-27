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
/-- UnicodeDecodeError is a UnicodeError too. -/
def isExcR (c : String) (v : V) : Bool := isExcM c v || ((c == "UnicodeError" || c == "ValueError") && isExcM "UnicodeDecodeError" v)
def rW : World St V := { eW with
  isExc := isExcR
  repr := fun v => match v with
    | .at 2 t => return (if t.contains 39 && !t.contains 34 then 34 :: t ++ [34] else 39 :: t ++ [39])
    | v => eW.repr v
  call := fun n a => match a with
    | [a, b] => match timesOf n a b with | some r => return r | none => eW.call n [a, b]
    | a => eW.call n a }
/-- The world for a wrong body that writes `[]` where the source has `{}` -/
def listed (W : World St V) : World St V := { W with call := fun n a => if n = "{}" then return W.lst [] else W.call n a }
/-- The names and values of a `**kw` -/
def kwIn (v : V) : List (String × V) := (pairs v).map fun p => (match p.1 with | .at 2 t => String.ofList (t.map Char.ofNat) | _ => "", p.2)
end PyLean.CoreLibs.EmailRest
