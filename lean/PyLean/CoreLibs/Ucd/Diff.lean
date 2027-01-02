import PyLean.DiffCore
import PyLean.CoreLibs.Ucd.Model

/-! The cases of difftest/corelibs_ucd.py: one call of a function for a simple property. -/

namespace PyLean.CoreLibs.Ucd.Diff
open Lean PyLean.Diff

def rec (l : List Nat) : Rec := let g (i : Nat) := l.getD i 0; ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
def show' : Out → String
  | .long n => s!"int {n}" | .float b => s!"float {b}" | .str s => s!"str {s}" | .bool b => s!"bool {if b then 1 else 0}" | .given => "given" | .error c t => s!"error {c} {t}"

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let nat (k : String) := do pure (← int k).toNat
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let nats (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun x => do pure (← x.getInt?).toNat
  let strs (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
  let chr ← int "c"
  let c := ucs4 chr
  let (i1, i2, d1, d2) := (← nat "i1", ← nat "i2", ← nat "d1", ← nat "d2")
  let (r, zero, data, data0) := (← nats "rec", ← nats "zero", ← nats "data", ← nats "data0")
  let (pre, pre0) := (← str "prefix", ← str "prefix0")
  let names ← strs "names"
  let name (i : Nat) := names.getD i "?"
  let blocks ← (← (← j.getObjVal? "blocks").getArr?).toList.mapM fun b => do let b ← b.getArr?; pure (⟨(← b[0]!.getInt?).toNat, (← b[1]!.getInt?).toNat, (← b[2]!.getInt?).toNat⟩ : Block)
  let blockNames ← strs "blocknames"
  let (dec, dig, num, xs, xc) := (← int "dec", ← int "dig", ← nat "num", ← int "xs", ← int "xc")
  let only {α : Type} (a : Nat) (x y : α) (i : Nat) : α := if i = a then x else y
  let T : Tables := {
    index1 := only (c / 128) i1 77777, index2 := only (i1 * 128 + c % 128) i2 77777, records := fun i => if i = i2 then rec r else if i = 0 then rec zero else rec []
    categoryNames := name, bidirectionalNames := name, widthNames := name, graphemeNames := name, incbNames := name
    blocks, blockNames := fun n => ((blocks.zip blockNames).find? fun b => b.1.name = n).elim "?" (·.2)
    decompIndex1 := only (c / 128) d1 77777, decompIndex2 := only (d1 * 128 + c % 128) d2 77777
    decompData := fun i => if d2 ≤ i ∧ i < d2 + data.length then data.getD (i - d2) 0 else data0.getD i 0
    decompPrefix := fun p => if p = data.getD 0 0 % 256 then pre else if p = data0.getD 0 0 % 256 then pre0 else "?"
    toDecimal := only c dec 7, toDigit := only c dig 7, toNumeric := only c num 7, xidStart := only c xs 1, xidContinue := only c xc 1 }
  let old ← nats "old"
  let g (i : Nat) := old.getD i 0
  let self : Self := if (← int "which") ≤ 1 then none else some fun k => if k = c then ⟨g 0, g 1, g 2, g 3, g 4, g 5⟩ else ⟨1, 1, 1, 1, 1, 1⟩
  let d := (← int "d") ≠ 0
  let s ← (match ← str "f" with
    | "record" => (let r := getrecord T c; pure (" ".intercalate ([r.category, r.combining, r.bidirectional, r.mirrored, r.width, r.grapheme, r.incb, r.pict].map toString)))
    | "decimal" => pure (show' (decimal T self chr d)) | "digit" => pure (show' (digit T self chr d)) | "numeric" => pure (show' (numeric T self chr d))
    | "category" => pure (show' (category T self chr)) | "bidirectional" => pure (show' (bidirectional T self chr)) | "width" => pure (show' (width T self chr))
    | "combining" => pure s!"int {combining T self chr}" | "mirrored" => pure s!"int {mirrored T self chr}"
    | "decomposition" => pure (show' (decomposition T self chr)) | "decomprecord" => (let (a, b, n) := decompRecord T self c; pure s!"{a} {b} {n}")
    | "isxidstart" => pure (show' (isxidstart T chr)) | "isxidcontinue" => pure (show' (isxidcontinue T chr)) | "block" => pure (show' (block T chr))
    | "grapheme" => pure (show' (graphemeBreak T chr)) | "conjunct" => pure (show' (conjunctBreak T chr)) | "pictographic" => pure (show' (pictographic T chr))
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson s)])

end PyLean.CoreLibs.Ucd.Diff
