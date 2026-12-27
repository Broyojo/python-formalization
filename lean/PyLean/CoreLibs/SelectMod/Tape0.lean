import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SelectMod.Base

/-! The world of SubprocMod/Tape0.lean, which knows the bits of two ints too. The difftest runs the bodies in it, and the wrong functions are told apart in it. -/

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

export PyLean.CoreLibs.SubprocMod (kwIn pW)

/-- `a & b` and `a | b` for ints, in two's complement -/
def andI : Int → Int → Int
  | .ofNat a, .ofNat b => (a &&& b : Nat)
  | .ofNat a, .negSucc b | .negSucc b, .ofNat a => (a - (a &&& b) : Nat)
  | .negSucc a, .negSucc b => .negSucc (a ||| b)
def orI (a b : Int) : Int := -(andI (-a - 1) (-b - 1)) - 1
def sW : World St V := { pW with
  repr := fun v => match v with | .int i => pW.text (.int i) | .at 0 _ => return cs "None" | v => pW.repr v
  call := fun n a => match n, a with
    | "_ & _", [.int a, .int b] => return .int (andI a b)
    | "_ | _", [.int a, .int b] => return .int (orI a b)
    | "~_", [.int a] => return .int (-a - 1)
    | n, a => pW.call n a }
end PyLean.CoreLibs.SelectMod
