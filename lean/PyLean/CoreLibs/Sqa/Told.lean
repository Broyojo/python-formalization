import PyLean.DiffCore

/-! What the difftests of Sqa, Sin and Sag have in common: the case tells which call of a function fails and with which exception, and what the functions answer that give a number. The model notes each call as the stand-ins of corelibs_sqa_shim.c do it. An object is the text of the call that made it. -/

namespace PyLean.CoreLibs.Sqa
open Lean PyLean PyLean.Diff
structure Told where
  /-- the name of a function, which call of it fails, and the exception -/
  fail : Option (String × Nat × String)
  nums : List (String × Int)
def told (j : Json) : Except String Told := do
  let fail ← match ← j.getObjVal? "fail" with
    | .null => pure none
    | x => do let a ← x.getArr?; pure (some (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?))
  let nums ← (← (← j.getObjVal? "nums").getArr?).toList.mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getInt?)
  return ⟨fail, nums⟩
/-- A call: what it is called, whether it fails with which exception, and the notes -/
def Told.call (t : Told) (name : String) (args : List String) (exc : Option String) (out : Array String) : String × Option String × Array String :=
  let text := s!"{name}({", ".intercalate args})"
  let n := (out.filter fun (x : String) => x.startsWith (name ++ "(")).size
  let bad := match t.fail with | some (f, k, e) => if f = name ∧ k = n then some e else none | none => none
  (text, bad, out.push (text ++ match exc with | some e => s!" with {e}" | none => ""))
def Told.num (t : Told) (name : String) : Int := (t.nums.find? fun x => x.1 == name).elim 0 (·.2)
end PyLean.CoreLibs.Sqa
