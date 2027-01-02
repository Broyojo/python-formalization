import PyLean.DiffCore
import PyLean.CoreLibs.Una.Model

/-! The cases of difftest/corelibs_una.py: one call. -/

namespace PyLean.CoreLibs.Una.Diff
open Lean PyLean.Diff

def words (l : List Nat) : String := " ".intercalate (l.map toString)
/-- A str from UTF-8 with U+FFFD for what is none, as in PyErr_Format() -/
def decode (s : List Nat) : String := match String.fromUTF8? ⟨(s.map (·.toUInt8)).toArray⟩ with | some s => s | none => "not UTF-8"
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do pure (← (← j.getObjVal? k).getInt?)
  let nats (x : Json) := do (← x.getArr?).toList.mapM fun x => do pure (← x.getInt?).toNat
  let lists (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM nats
  let chunks := (← lists "bytes").map fun l => (l.headD 0, l.tail.toArray)
  let own := (← int "real") = 0
  let (pos1, pos2, codes, alias, seqs, old) := (← lists "pos1", ← lists "pos2", ← lists "codes", ← lists "alias", ← lists "seqs", ← lists "old")
  let look (l : List (List Nat)) (c other : Nat) := match l.find? fun r => r.headD 0 = c with | some r => r.getD 1 0 | none => other
  let T : Tables := {
    B := fun i => match chunks.find? fun p => p.1 ≤ i ∧ i < p.1 + p.2.size with | some p => p.2.getD (i - p.1) 255 | none => 255
    pos1 := fun i => if own then 0 else look pos1 i 99, pos2 := fun i => look pos2 i 88, code := fun i => look codes i 7, alias := fun i => look alias i 66
    seqs := fun i => match seqs.find? fun r => r.headD 0 = i with | some r => r.tail | none => [55] }
  let mem := (← nats (← j.getObjVal? "mem")).toArray
  let m : Nat → Nat := fun i => mem.getD i 0
  let (ia, ib, c, d) := (← int "a", ← int "b", (← int "c").toNat, ← int "d")
  let (a, b) := (ia.toNat, ib.toNat)
  let self : Self := if (← int "older") = 1 then some fun c => look old c 255 else none
  let fuel := 100000
  let yes (b : Bool) : String := if b then "1" else "0"
  let wrote : Option (Bool × List Nat) → Except String String | none => throw "no fuel" | some (r, l) => pure s!"{yes r} {words l}"
  let out : Option Out → Except String String
    | none => throw "no fuel"
    | some (.bytes l) => pure s!"bytes {words l}" | some (.chars l) => pure s!"chars {words l}" | some .default => pure "default"
    | some (.valueError t) => pure s!"ValueError {t}" | some (.keyError t l) => pure ("KeyError " ++ t.replace "%s" (decode l))
  let r ← (match ← (← j.getObjVal? "f").getStr? with
    | "prefix" => pure (toString (findPrefix a ranges))
    | "varint" => let (i, r) := varint T.B a; pure s!"{i} {r}"
    | "match" => pure (toString (matchEdge T.B m a b c d.toNat))
    | "node" => let (i, r) := decodeNode T.B a; pure s!"{i} {yes r}"
    | "final" => pure (yes (isFinal T.B a))
    | "count" => pure (toString (descendants T.B a))
    | "edge" => match decodeEdge T.B (a ≠ 0) b c with | none => pure "-1" | some e => pure s!"{yes e.last} {e.size} {e.label} {e.target}"
    | "search" => match lookupDawg T.B fuel m a with | none => throw "no fuel" | some i => pure (toString i)
    | "inverse" => wrote (inverseDawg T.B fuel a b)
    | "syllable" => let (l, p) := findSyllable m a b d; pure s!"{l} {p}"
    | "hex" => pure (match parseHex m ia with | none => "-1" | some v => toString v)
    | "getname" => wrote (getucname T self fuel a b (c ≠ 0))
    | "capiname" => wrote (capiGetucname T fuel a b (c ≠ 0))
    | "getcode" => match getcode T fuel m a with | none => throw "no fuel" | some none => pure "0 -" | some (some v) => pure s!"1 {v}"
    | "capicode" => match capiGetcode T fuel m a (b ≠ 0) with | none => throw "no fuel" | some (r, none) => pure s!"{yes r} -" | some (r, some v) => pure s!"{yes r} {v}"
    | "alias" => let (r, v) := checkAlias T a (b ≠ 0); pure s!"{yes r} {v}"
    | "name" => out (name T self fuel ia (b ≠ 0))
    | "lookup" => out (lookup T self fuel (mem.toList.take a))
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Una.Diff
