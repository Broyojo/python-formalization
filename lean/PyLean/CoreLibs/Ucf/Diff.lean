import PyLean.DiffCore
import PyLean.CoreLibs.Ucf.Model

/-! The cases of difftest/corelibs_ucf.py: one call. -/

namespace PyLean.CoreLibs.Ucf.Diff
open Lean PyLean.Diff

def words (l : List Nat) : String := " ".intercalate (l.map toString)
def Ev.word : Ev → String
  | .new n b => s!"new {n} {b.toNat}" | .grow n b => s!"grow {n} {b.toNat}" | .str s b => s!"str {words s} {b.toNat}" | .resize n b => s!"resize {n} {b.toNat}"
  | .freeOut => "freeOut" | .freeSort => "freeSort" | .drop => "drop"
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do pure (← (← j.getObjVal? k).getInt?)
  let nat (k : String) := do pure (← int k).toNat
  let nats (x : Json) := do (← x.getArr?).toList.mapM fun x => do pure (← x.getInt?).toNat
  let lists (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM nats
  let s ← nats (← j.getObjVal? "s")
  let facts ← lists "facts"
  let look (l : List (List Nat)) (i : Nat) (c : Nat) := match l.find? fun r => r.getD 0 0 = c with | some r => r.getD i 0 | none => 77777777
  let (data, index, comp, first, last) := (← lists "data", ← lists "index", ← lists "comp", ← lists "first", ← lists "last")
  let rows (l : List (List Nat)) : List Ucn.Reindex := l.map fun r => ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0⟩
  let T : Ucd.Tables := {
    index1 := id, index2 := id, records := fun c => ⟨0, look facts 1 c, 0, 0, 0, 0, 0, 0⟩
    categoryNames := fun _ => "", bidirectionalNames := fun _ => "", widthNames := fun _ => "", graphemeNames := fun _ => "", incbNames := fun _ => "", blocks := [], blockNames := fun _ => ""
    decompIndex1 := id, decompIndex2 := look facts 2, decompData := look data 1, decompPrefix := fun _ => ""
    toDecimal := fun _ => 0, toDigit := fun _ => 0, toNumeric := fun _ => 0, xidStart := fun _ => 0, xidContinue := fun _ => 0 }
  let D : Db := ⟨T, rows first, rows last, ← nat "total", look index 1, look comp 1⟩
  let self : Self := if (← nat "older") ≠ 0 then some ⟨fun c => ⟨0, look facts 3 c, 0, 0, 0, 0⟩, look facts 4⟩ else none
  let no ← int "no"
  let asks (log : List Ev) : Nat := (log.filter fun | .new .. | .grow .. | .str .. | .resize .. => true | _ => false).length
  let W : Env := fun log _ => (asks log : Int) ≠ no
  let k := decide ((← nat "k") ≠ 0)
  let out : Option Result → Except String String
    | none => throw "no fuel"
    | some (r, o, log) => pure ((match r with | .ok l => s!"ok {words l}" | .error .memory => "MemoryError" | .error .str => "LookupError") ++ s!" over {o.toNat} log " ++ ", ".intercalate (log.map Ev.word))
  let r ← (match ← (← j.getObjVal? "f").getStr? with
    | "sort" => do pure ("[" ++ ", ".intercalate ((counting D s (← nat "start") (← nat "end") (List.replicate (← nat "room") 99)).map toString) ++ "] over 0")
    | "nfd" => out (nfd W D self k 100000 s)
    | "nfc" => out (nfc W D self k 100000 s)
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Ucf.Diff
