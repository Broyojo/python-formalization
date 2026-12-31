import PyLean.DiffCore
import PyLean.CoreLibs.Lct.Laws

/-! Difftest of Lct, difftest/corelibs_lct.py: the table as bytes, the first line, the size of the code -/

namespace PyLean.CoreLibs.Lct.Diff
open Lean PyLean PyLean.Diff
abbrev J := Except String
def get (j : Json) (k : String) : J Int := do (← j.getObjVal? k).getInt?
def ints (j : Json) (k : String) : J (List Int) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getInt?)
def mem (b : Array Nat) : Mem := fun i => if 0 ≤ i ∧ i < b.size then b.getD i.toNat 0 else if i = b.size then 0 else 255
def opt (v : Option Int) : Json := match v with | none => .null | some v => toJson v
partial def runLines (c : Code) (fuel : Nat) (r : Range) (out : Array Json) : Array Json := match lineNext_ fuel c r with
  | (none, _) => out
  | (some (a, b, l), r) => runLines c fuel r (out.push (.arr #[toJson a, toJson b, opt l]))
partial def runPos (c : Code) (fuel : Nat) (p : Pos) (out : Array Json) : Array Json := match posNext_ fuel c p with
  | (none, _) => out
  | (some (a, b, x, y), p) => runPos c fuel p (out.push (.arr #[opt a, opt b, opt x, opt y]))
def shownRange (b : Bool) (r : Range) : Json := .arr #[.bool b, toJson r.start, toJson r.fin, toJson r.line]
/-- What the law says of this table, when it is one: the entries cut at each byte from 128 on -/
def cut (b : List Nat) : Option Table :=
  let l := b.foldr (fun x (acc : List Nat × List (List Nat)) => if 128 ≤ x then ([], (x :: acc.1) :: acc.2) else (x :: acc.1, acc.2)) ([], [])
  if l.1 = [] then l.2.mapM fun c => (entry c).map fun e => (c, e) else none
def go (j : Json) : J Json := do
  let b := (← ints j "table").map Int.toNat
  let first ← get j "first"
  let nbytes ← get j "nbytes"
  let fuel := b.length + 1
  let c : Code := { mem := mem b.toArray, length := b.length, first, nbytes }
  let some t := cut b | throw "no table"
  let ls := runLines c fuel (newLines_ c) #[]
  let ps := runPos c fuel (newPositions_ c) #[]
  let ls' := (joined (ranges first [] t)).toArray.map fun x => Json.arr #[toJson x.1, toJson x.2.1, opt (orNone x.2.2)]
  let ps' := (places first [] t).toArray.map fun x => let y := shown x; Json.arr #[opt y.1, opt y.2.1, opt y.2.2.1, opt y.2.2.2]
  let addrs ← ints j "addrs"
  let as := addrs.map fun a => toJson (addr2Line_ fuel c a)
  let ss := (← ints j "safe").map fun a => toJson (safeAddr2Line_ fuel c a)
  let locs := if t.isEmpty then [] else addrs.map fun a => let (l, k) := addr2Location_ fuel c a; Json.arr #[toJson l, toJson k.column, toJson k.endline, toJson k.endcolumn]
  let mut r := (codeRange_ c).2
  let mut walk := #[toJson (codeRange_ c).1]
  for k in ← ints j "walk" do
    let (x, r') := if k = -1000 then next_ c.mem fuel r else if k = -2000 then previous_ c.mem fuel r else (true, (check_ c.mem fuel k r).2)
    let y := if k = -1000 ∨ k = -2000 then shownRange x r' else .arr #[toJson (check_ c.mem fuel k r).1, shownRange true r']
    walk := walk.push y
    r := r'
  return Json.mkObj [("ok", Json.mkObj [("lines", .arr ls), ("positions", .arr ps), ("law", .bool (ls == ls' && ps == ps')), ("addr", .arr as.toArray), ("safe", .arr ss.toArray), ("loc", .arr locs.toArray), ("walk", .arr walk), ("bare", toJson (removeColumns_ c.mem fuel b.length))])]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Lct.Diff
