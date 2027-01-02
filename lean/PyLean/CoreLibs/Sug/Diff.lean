import PyLean.DiffCore
import PyLean.CoreLibs.Sug.Model
import PyLean.UnicodeObj.Basic

/-! The cases of difftest/corelibs_sug.py. -/

namespace PyLean.CoreLibs.Sug.Diff
open Lean PyLean.Diff

/-- The bytes of a character -/
def enc (c : Nat) : List Nat :=
  if c < 128 then [c] else if c < 2048 then [192 + c / 64, 128 + c % 64] else if c < 65536 then [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]
  else [240 + c / 262144, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]
structure R where
  log : List String
  fail : Int
  exc : String
/-- The objects are numbers; equal numbers are one object. -/
def world (names : Array (List Nat)) (memory : Bool) : World Nat R where
  utf8 o s :=
    let s := { s with log := s!"utf8 {o}" :: s.log, fail := s.fail - 1 }
    if s.fail = -1 then (none, { s with exc := "ValueError: told to fail" })
    else match names[o]!.findIdx? fun c => 55296 ≤ c ∧ c < 57344 with
      | some i => (none, { s with exc := s!"UnicodeEncodeError: 'utf-8' codec can't encode character '\\ud800' in position {i}: surrogates not allowed" })
      | none => (some (names[o]!.flatMap enc), s)
  samePtr a b := a == b
  equal a b := names[a]! == names[b]!
  malloc n s := (memory, { s with log := s!"malloc {n}" :: s.log })
  noMemory s := { s with exc := "MemoryError: " }
  free s := { s with log := "free 0" :: s.log }

/-- CPython has one object for each text of no or of one Latin-1 character. -/
def canon (names : Array (List Nat)) (i : Nat) : Nat :=
  match names[i]! with
  | [] => (names.toList.findIdx? (· == [])).getD i
  | [c] => if c < 256 then (names.toList.findIdx? (· == [c])).getD i else i
  | _ => i

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fun x => x.getNat?

def handler : Handler := fun fn j => match fn with
  | "sub" => some do
    let a ← (← j.getObjVal? "a").getNat?; let b ← (← j.getObjVal? "b").getNat?
    pure (Json.mkObj [("ok", toJson (substitution_cost a b))])
  | "dist" => some do
    let a ← nats (← j.getObjVal? "a"); let b ← nats (← j.getObjVal? "b")
    pure (Json.mkObj [("ok", toJson (levenshtein_distance (← (← j.getObjVal? "same").getBool?) a b (← (← j.getObjVal? "max").getNat?)))])
  | "calc" => some do
    let names ← (← (← j.getObjVal? "names").getArr?).mapM nats
    let own ← (← j.getObjVal? "own").getBool?
    let dir := (List.range (names.size - 1)).map (fun i => canon names (i + 1)) ++ if own then [0] else []
    let (r, s) := calculateSuggestions (world names (← (← j.getObjVal? "memory").getBool?)) dir 0 ⟨[], ← (← j.getObjVal? "fail").getInt?, ""⟩
    let out := if s.exc ≠ "" then s.exc else match r with | some i => toString i | none => "-1"
    pure (Json.mkObj [("ok", toJson (s.log.reverse ++ [out]))])
  | "cost" => some do
    let names ← (← (← j.getObjVal? "names").getArr?).mapM nats
    let same ← (← j.getObjVal? "same").getBool?
    let (r, s) := editCost (world names (← (← j.getObjVal? "memory").getBool?)) 0 (if same then 0 else canon names 1) (← (← j.getObjVal? "max").getInt?) ⟨[], ← (← j.getObjVal? "fail").getInt?, ""⟩
    pure (Json.mkObj [("ok", toJson (s.log.reverse ++ [if s.exc ≠ "" then s.exc else toString r]))])
  | _ => none

end PyLean.CoreLibs.Sug.Diff
