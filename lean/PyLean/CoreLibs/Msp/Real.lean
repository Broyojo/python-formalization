import PyLean.CoreLibs.Msp.Model
import PyLean.CoreLibs.Gta.Real

/-! The world of the difftest difftest/corelibs_msp.py: that of Gta, where some objects are modules and some are classes with a tp_name that may be NULL -/

namespace PyLean.CoreLibs.Msp.Real

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

structure Mcfg where
  G : Cfg := {}
  /-- the modules, and the classes with tp_name and whether they are ready -/
  mods : List Nat := []
  types : List (Nat × Option B × Bool) := []
/-- What stands in the dict of the module in the end -/
def shown (o : Nat) (s : R) : String := match valOf o s with | .int i => s!"int {i}" | .str _ t => s!"str {t}" | _ => s!"v{o}"
def world (M : Mcfg) : Msp.World Gta.Real.O Out := {
  toWorld := Gta.Real.world M.G
  asIndexSize := fun o s => bind (index M.G o s) fun r s => match intOf (valOf r s) with
    | some i => if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then (.ok i, s) else err "OverflowError" (cs "cannot fit '" ++ cutUtf8 200 (tp M.G o s) ++ cs "' into an index-sized integer") s
    | .none => (.ok 0, s)
  isModule := fun o _ => o ∈ M.mods
  dictOf := fun o _ => some o
  modName := fun _ _ => []
  setItem := fun _ n v s => match Smb.strict n with
    | .none => (.error (.undecodable n), s)
    | some t => (.ok (), say s!"set {t.map Char.toNat} {shown v s}" s)
  decref := fun _ s => say "decref" s
  fromLong := fun n s => let (o, s) := alloc (.int n) s; (.ok o, s)
  fromString := fun b s => match Smb.strict b with
    | .none => (.error (.undecodable b), s)
    | some t => let (o, s) := alloc (.str .none (t.map Char.toNat)) s; (.ok o, s)
  ready := fun o _ => (M.types.find? (·.1 = o)).any (·.2.2)
  makeReady := fun o s => match M.types.find? (·.1 = o) with
    | some (_, .none, _) => err "SystemError" (cs "Type does not define the tp_name field.") s
    | _ => (.ok (), s)
  nameOf := fun o _ => ((M.types.find? (·.1 = o)).bind (·.2.1)).getD []
  create := fun s => (.ok (), s)
  write := fun _ s => (.ok (), s)
  finish := fun s => (.ok (), s) }
end PyLean.CoreLibs.Msp.Real
