import PyLean.TextLibs.Pun.Diff
import PyLean.TextLibs.Idn.Model

/-! Handler for the cases `idna.` of difftest/textlibs_idna.py: the functions of Lib/stringprep.py and Lib/encodings/idna.py -/

namespace PyLean.TextLibs.Idn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (jT jI jR unT unI unEr Res Er)
open PyLean.TextLibs.Spr (Ucd Arg Out)

def unL {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
def unP {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do
  let a ← j.getArr?; return (← f (a.getD 0 .null), ← g (a.getD 1 .null))
/-- The answers of the database that python got; any other question is answered with "?". -/
def unU (j : Json) : Except String Ucd := do
  let c ← unL (unP (·.getNat?) (·.getStr?)) (← field j "cat")
  let b ← unL (unP (·.getNat?) (·.getStr?)) (← field j "bidi")
  let n ← unL (unP unT unT) (← field j "nfkc")
  return ⟨fun x => cs ((c.lookup x).getD "?"), fun x => cs ((b.lookup x).getD "?"), fun x => (n.lookup x).getD (cs "?")⟩
def unArg (j : Json) : Except String Arg := do
  let a ← j.getArr?; let x := a.getD 1 .null
  match (← (a.getD 0 .null).getStr?) with
  | "str" => match ← unT x with | [c] => return .chr c | t => return .text t.length
  | "bytes" => return .bytes false (← unT x)
  | "bytearray" => return .bytes true (← unT x)
  | _ => return .other (← unT x)
def unSrc (j : Json) : Except String Src := do
  let a ← j.getArr?; let x := a.getD 1 .null; let y := a.getD 2 .null
  match (← (a.getD 0 .null).getStr?) with
  | "str" => return .str (← unT x)
  | "bytes" => return .bytes false (← unT x)
  | "bytearray" => return .bytes true (← unT x)
  | "view" => return .view (some (← unT x, ← y.getNat?))
  | "released" => return .view none
  | "mmap" => return .mmap (some (← unT x))
  | "closed" => return .mmap none
  | "array" => return .array (← unT x) (← y.getNat?)
  | "int" => return .int (← y.getBool?) (← unI x)
  | _ => return .other (← unT x) (← y.getBool?)
def unLab (j : Json) : Except String Lab := do match ← unSrc j with | .str t => return .str t | .bytes _ b => return .bytes b | _ => throw "label"
def jO : Out → Json
  | .text t => .arr #["str", jT t]
  | .bytes arr b => .arr #[if arr then "bytearray" else "bytes", jT b]
def jP (p : List Nat × Nat) : Json := .arr #[jT p.1, jI p.2]
def run (fn : String) (j : Json) : Except String Json := do
  let a ← (← field j "args").getArr?
  let u ← unU (← field j "ucd")
  let g := fun i => a.getD i .null
  let b : (Arg → Res Bool) → Except String Json := fun f => do return jR Json.bool (f (← unArg (g 0)))
  let out ← match (fn.drop 5).toString with
  | "in_table_a1" => b (Spr.inA1 u)
  | "in_table_b1" => b Spr.inB1
  | "map_table_b3" => return .mkObj [("ok", jR jO (Spr.mapB3 (← unArg (g 0))))]
  | "map_table_b2" => return .mkObj [("ok", jR jO (Spr.mapB2 u (← unArg (g 0))))]
  | "in_table_c11" => b Spr.inC11
  | "in_table_c12" => b (Spr.inC12 u)
  | "in_table_c11_c12" => b (Spr.inC11C12 u)
  | "in_table_c21" => b (Spr.inC21 u)
  | "in_table_c22" => b (Spr.inC22 u)
  | "in_table_c21_c22" => b (Spr.inC21C22 u)
  | "in_table_c3" => b (Spr.inC3 u)
  | "in_table_c4" => b Spr.inC4
  | "in_table_c5" => b (Spr.inC5 u)
  | "in_table_c6" => b Spr.inC6
  | "in_table_c7" => b Spr.inC7
  | "in_table_c8" => b Spr.inC8
  | "in_table_c9" => b Spr.inC9
  | "in_table_d1" => b (Spr.inD1 u)
  | "in_table_d2" => b (Spr.inD2 u)
  | "nameprep" => pure (jR jT (nameprep u (← unT (g 0))))
  | "ToASCII" => pure (jR jT (toASCII u (← unT (g 0))))
  | "ToUnicode" => pure (jR jT (toUnicode u (← unLab (g 0))))
  | "Codec.encode" => pure (jR jP (encode u (← unSrc (g 0)) (← unEr (g 1))))
  | "Codec.decode" => pure (jR jP (decode u (← unSrc (g 0)) (← unEr (g 1))))
  | "_buffer_encode" => pure (jR jP (bufferEncode u (← unT (g 0)) ((← unEr (g 1)).getD (.str [])) (← (g 2).getBool?)))
  | "_buffer_decode" => pure (jR jP (bufferDecode u (← unLab (g 0)) ((← unEr (g 1)).getD (.str [])) (← (g 2).getBool?)))
  | n => throw n
  return .mkObj [("ok", out)]

end PyLean.TextLibs.Idn
