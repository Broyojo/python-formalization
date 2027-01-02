import PyLean.DiffCore
import PyLean.CoreLibs.Ucg.Model

/-! The cases of difftest/corelibs_ucg.py: a rule, a step from any state, or an iterator until it is over. -/

namespace PyLean.CoreLibs.Ucg.Diff
open Lean PyLean.Diff
open PyLean.CoreLibs.Ucd (Tables Rec)

/-- Tables in which the place of a character is the character -/
def tables (recs : List (List Nat)) : Tables where
  index1 k := k
  index2 k := k
  records c := match recs.find? fun r => r.getD 0 0 = c with | some r => ⟨0, 0, 0, 0, 0, r.getD 1 0, r.getD 2 0, r.getD 3 0⟩ | none => ⟨0, 0, 0, 0, 0, 99, 99, 99⟩
  categoryNames _ := ""
  bidirectionalNames _ := ""
  widthNames _ := ""
  graphemeNames _ := ""
  incbNames _ := ""
  blocks := []
  blockNames _ := ""
  decompIndex1 _ := 0
  decompIndex2 _ := 0
  decompData _ := 0
  decompPrefix _ := ""
  toDecimal _ := 0
  toDigit _ := 0
  toNumeric _ := 0
  xidStart _ := 0
  xidContinue _ := 0
/-- bad is the number of the call without memory -/
def loop (T : Tables) (bad : Int) : Nat → Int → Nat → Iter → List String
  | 0, _, _, _ => ["fuel"]
  | fuel + 1, n, over, it =>
    match iternext T (decide (bad ≠ n)) it with
    | (.over, it) => "over" :: if over = 1 then [] else loop T bad fuel (n + 1) 1 it
    | (.noMemory, it) => "memory" :: loop T bad fuel (n + 1) over it
    | (.new s, it) => s!"{s.start} {s.stop} {segmentRepr s} {" ".intercalate ((segmentStr s).map toString)}" :: loop T bad fuel (n + 1) over it

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let ints (x : Json) := do (← x.getArr?).toList.mapM (·.getInt?)
  let a ← ints (← j.getObjVal? "a")
  let g (i : Nat) := (a.getD i 0).toNat
  let s := (← ints (← j.getObjVal? "s")).map Int.toNat
  let recs ← (← (← j.getObjVal? "recs").getArr?).toList.mapM fun r => do pure ((← ints r).map Int.toNat)
  let T := tables recs
  let (start, pos, stop, bad) := (← int "start", ← int "pos", ← int "end", ← int "bad")
  let b (x : Bool) := if x then 1 else 0
  let out ← (match ← (← j.getObjVal? "f").getStr? with
    | "pict" => pure [toString (updatePict (g 0) (g 1) (g 2 ≠ 0))]
    | "incb" => pure [toString (updateIncb (g 0) (g 1))]
    | "ri" => pure [toString (b (updateRi (g 0 ≠ 0) (g 1)))]
    | "break" => pure [toString (b (graphemeBreak (g 0) (g 1) (g 2) (g 3 ≠ 0) (g 4)))]
    | "next" =>
      let it := init s start.toNat stop.toNat
      let it := if pos < 0 then it else { it with pos := pos.toNat, gcb := g 0, ep := g 1, incb := g 2, ri := g 3 ≠ 0 }
      let (r, it) := nextBreak T it
      pure [s!"{match r with | some r => (r : Int) | none => -1} 1 {it.start} {it.pos} {it.stop} {it.gcb} {it.ep} {it.incb} {b it.ri}"]
    | "iter" => (match iterGraphemes (decide (bad ≠ 0)) s start stop with
      | .new it => pure (loop T bad (s.length + 5) 1 0 it)
      | _ => pure ["memory"])
    | f => throw s!"no function {f}" : Except String (List String))
  pure (Json.mkObj [("ok", toJson out)])

end PyLean.CoreLibs.Ucg.Diff
