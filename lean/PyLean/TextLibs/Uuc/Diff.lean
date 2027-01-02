import PyLean.TextLibs.Uuc.Model
import PyLean.TextLibs.Chs.Coders
import PyLean.TextLibs.Uuc.Norm
import PyLean.DiffCore

/-! Difftest handler for Lib/encodings/uu_codec.py (`uuc.`); difftest/textlibs_uucodec.py. -/

namespace PyLean.TextLibs.Uuc

open Lean PyLean PyLean.Diff PyLean.UnicodeObj

def natsOf (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def exOf (j : Json) : Except String PyExc := do return .named (← getStr j "exc") (← getStr j "msg")
def optJ {α} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) := match j.getObjVal? k with
  | .ok .null => .ok none | .ok v => return some (← f v) | .error _ => .ok none
def inOf (j : Json) : Except String In := do match ← getStr j "k" with
  | "b" => do
    let b ← natsOf (← field j "v")
    match getNat j "n" with
    | .ok n => return .buffer b (.ok n)
    | .error _ => return .buffer b (.error (← exOf j))
  | "none" => return .none
  | "other" => return .other (← getStr j "cls")
  | _ => return .raises (← exOf j)
def errOf (j : Json) : Except String Err := do match ← getStr j "k" with
  | "text" => return .text (← natsOf (← field j "v"))
  | "eq" => return .other (.ok (← getBool j "v"))
  | _ => return .other (.error (← exOf j))
def nameOf (j : Json) : Except String Fname := do match ← getStr j "k" with
  | "text" => return .text (← natsOf (← field j "v"))
  | "other" => return .other (← getStr j "cls")
  | _ => return .raises (← exOf j)
def modeOf (j : Json) : Except String Mode := do match ← getStr j "k" with
  | "int" => return .int (← getInt j "v")
  | _ => return .other (← getStr j "cls")
open Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio in
/-- Lib/encodings/rot_13.py -/
def runRot (fn : String) (j : Json) : Except String Json := do
  let i ← field j "input"
  let k ← getStr i "k"
  let i : RotIn ← if k == "text" then RotIn.text <$> (field i "v" >>= natsOf) else RotIn.other <$> getStr i "cls"
  if fn == "uuc.rotCode" then return encPy (fun p => Json.arr #[toJson p.1, toJson p.2]) (rotCode () i (none : Option Unit))
  else return encPy toJson (rotStep () i (none : Option Unit))
/-- normalize_encoding() -/
def runNorm (j : Json) : Except String Json := do
  let i ← field j "input"
  let v := (field i "v" >>= natsOf)
  let k ← getStr i "k"
  let x : Norm.Name ← if k == "text" then Norm.Name.text <$> v else if k == "bytes" then Norm.Name.bytes <$> v else if k == "bytearray" then Norm.Name.bytearray <$> v else Norm.Name.other <$> getStr i "cls"
  let (l, r) := Norm.normalize (if ← getBool j "raise" then .error (.named Norm.told.2.1 Norm.told.1) else .ok ()) x
  return Json.mkObj [("ok", Json.arr #[Json.arr (l.map fun m => Json.arr #[toJson m.1, toJson m.2.1]).toArray, encPy toJson r])]
def run (fn : String) (j : Json) : Except String Json := do
  if fn.startsWith "uuc.rot" then return ← runRot fn j
  if fn == "uuc.norm" then return ← runNorm j
  let i ← inOf (← field j "input"); let e ← optJ j "errors" errOf
  let pair (p : List Nat × Nat) := Json.arr #[toJson p.1, toJson p.2]
  let self : Inc := ⟨(getStr j "cls").toOption.getD "", e⟩
  let fin : Option Bool := match j.getObjVal? "final" with | .ok (.bool b) => some b | .ok (.str _) => some true | _ => none
  match fn with
  | "uuc.encode" => return encPy pair (uuEncode i e (← optJ j "filename" nameOf) (← optJ j "mode" modeOf))
  | "uuc.decode" => return encPy pair (uuDecode i e)
  | "uuc.codecEncode" => return encPy pair (codecEncode i e)
  | "uuc.codecDecode" => return encPy pair (codecDecode i e)
  | "uuc.incEncode" => return encPy toJson (incEncode self i fin)
  | "uuc.incDecode" => return encPy toJson (incDecode self i fin)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Uuc
