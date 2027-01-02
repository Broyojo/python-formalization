import PyLean.DiffCore
import PyLean.CoreLibs.Ucn.Model

/-! The cases of difftest/corelibs_ucn.py: one call. -/

namespace PyLean.CoreLibs.Ucn.Diff
open Lean PyLean.Diff

def words (l : List Nat) : String := " ".intercalate (l.map toString)
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let nat (k : String) := do pure (← (← j.getObjVal? k).getInt?).toNat
  let nats (x : Json) := do (← x.getArr?).toList.mapM fun x => do pure (← x.getInt?).toNat
  let lists (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM nats
  let s ← nats (← j.getObjVal? "s")
  let recs ← lists "recs"
  let of (i : Nat) (c : Nat) := match recs.find? fun r => r.getD 0 0 = c with | some r => r.getD i 0 | none => 77
  let T : Table := ⟨of 1, of 2⟩
  let (nfc, k, self) : Bool × Bool × Self := (decide ((← nat "nfc") ≠ 0), decide ((← nat "k") ≠ 0), match ← nat "older" with | 1 => .ucd320 | 2 => .null | _ => .module)
  let result ← j.getObjVal? "result"
  let given : Except (String × String) (List Nat) ← (if result.isNull then pure (.error ("MemoryError", "")) else do pure (.ok (← nats result)) : Except String _)
  let W : Forms := fun a o b t => if a = nfc ∧ o = self ∧ b = k ∧ t = s then given else .error ("no such call", "")
  let form ← (← j.getObjVal? "form").getStr?
  let out : Out → String
    | .bool b => s!"bool {if b then 1 else 0}" | .input => "input" | .made l => s!"made {words l}" | .error c t => s!"error {c} {t}"
  let r ← (match ← (← j.getObjVal? "f").getStr? with
    | "sort" => do pure ("[" ++ ", ".intercalate ((insertion T s (← nat "start") (← nat "end")).map toString) ++ "]")
    | "find" => do pure (toString (findIndex ((← lists "table").map fun r => ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0⟩) (← nat "code")))
    | "quick" => do pure (toString (quickcheck T self.older s nfc k ((← nat "yes") ≠ 0)))
    | "is" => pure (out (isNormalized T W self form s))
    | "normalize" => pure (out (normalize T W self form s))
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Ucn.Diff
