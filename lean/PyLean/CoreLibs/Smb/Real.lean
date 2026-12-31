import PyLean.CoreLibs.Smb.Model
import PyLean.CoreLibs.Gta.Real

/-! The world of the difftest difftest/corelibs_smb.py: that of Gta; the object n of the table has the address 2^40 + 16 n, and the C string n the address 2^41 + 16 n. The object 1 is True. -/

namespace PyLean.CoreLibs.Smb.Real

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

def world (G : Cfg) (strs : List B) : Smb.World Gta.Real.O Out := {
  toWorld := { Gta.Real.world G with
    -- PyLong_AsSsize_t() takes an int alone.
    asSsize := fun o s => if (intOf (valOf o s)).isSome then asInt G (-(2 ^ 63)) (2 ^ 63 - 1) "ssize_t" o s else err "TypeError" (cs "an integer is required") s }
  addr := fun o => 2 ^ 40 + 16 * o
  obj := fun a => (a - 2 ^ 40) / 16
  true_ := 1
  isBool := fun o s => match valOf o s with | .bool _ => true | _ => false
  negative := fun o s => match intOf (valOf o s) with | some i => i < 0 | .none => false
  asULong := asInt G 0 (2 ^ 64 - 1) "unsigned long"
  asULongLong := fun o s => match intOf (valOf o s) with
    | some i => if i < 2 ^ 64 then (.ok i, s) else err "OverflowError" (cs "int too big to convert") s
    | .none => (.ok 0, s)
  cstr := fun a _ => strs.getD ((a - 2 ^ 41) / 16) [] }
end PyLean.CoreLibs.Smb.Real
