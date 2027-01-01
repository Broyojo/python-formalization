import PyLean.DiffCore
import PyLean.CoreLibs.Imr.Model

/-! Difftest of Imr, difftest/corelibs_imr.py -/

namespace PyLean.CoreLibs.Imr.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- The entries of the traceback are 0, 1, ... in order; the answer is which ones are in the traceback at the end, and where tb_next of each leads. -/
def handler : Handler := fun fn j => some do
  if fn ≠ "trim" then throw "?"
  let strs (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun x => x.getStr?
  let files ← strs "files"
  let names ← strs "names"
  let n := files.length
  let verbose ← (← j.getObjVal? "verbose").getInt?
  let isErr ← (← j.getObjVal? "importError").getBool?
  let W : World Nat Nat := ⟨verbose, fun _ => isErr, fun b => (files.getD b "").toList, fun b => (names.getD b "").toList⟩
  let s : St Nat Nat := ⟨some 0, fun _ => if n = 0 then none else some 0, fun b => if b + 1 < n then some (b + 1) else none⟩
  let r := trim_ W n s
  let rec walk : Nat → Option Nat → List Nat
    | k + 1, some b => b :: walk k (r.next b)
    | _, _ => []
  let num (o : Option Nat) : Json := match o with | none => toJson (-1 : Int) | some b => toJson b
  return Json.mkObj [("ok", .arr #[.arr ((walk (n + 1) (r.tb 0)).map toJson).toArray, .arr ((List.range n).map fun b => num (r.next b)).toArray])]
end PyLean.CoreLibs.Imr.Diff
