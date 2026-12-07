import PyLean.UnicodeObj.CodecDiff
import PyLean.UnicodeObj.CodecUtf8Enc
import PyLean.UnicodeObj.CodecUtf7EncThm

/-! Difftest handler for the 3.15 UTF-8 encoder and UTF-7 (`fn` names `u8e_*`, `u7_*`;
difftest/unicodeobj_diff.py, slice `utf87`). -/

namespace PyLean.UnicodeObj.Utf8EncDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.CodecDiff

/-- A handler by name (`errors`), or a script, or a missing one. -/
def getEHX (j : Json) : Except String EH := do
  match j.getObjVal? "errors" with
  | .ok _ => return .std (← getHandler j)
  | .error _ => getEH j

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "u8e_encode" =>
    let s ← getSeq j "s"
    let r := unicodeEncodeUtf8 (.str s (← getBool j "filled")) (← getEHX j) (fun _ => none) cbFuel
    if (← getStr j "api") == "codecs" then
      return encPy (fun (b : Bytes) => Json.arr #[toJson b, toJson s.length]) r
    else return encPy toJson r
  | "u8e_ex" =>
    let v : Json := match pyEncodeUtf8Ex ((← getSeq j "s") ++ [0]) (← getHandler j) with
      | .ok b => Json.arr #[toJson (0 : Int), toJson b]
      | .encodingError p => Json.arr #[toJson (-2 : Int), toJson p]
      | .noMemory => Json.arr #[toJson (-1 : Int)]
      | .badHandler => Json.arr #[toJson (-3 : Int)]
    return Json.mkObj [("ok", v)]
  | "u7_decode" =>
    let b ← getSeq j "b"
    let final ← getBool j "final"
    let r := utf7DecodeX b (← getDHX j) final cbFuel
    -- with `final` codecs.utf_7_decode reports len(data), not the position: text only
    if final then return encPy toJson (r.map (·.1)) else return encPy encPair r
  | "u7_encode" =>
    let s ← getSeq j "s"
    return encPy (fun (b : Bytes) => Json.arr #[toJson b, toJson s.length]) (utf7EncodeC s)
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "u8e_" || fn.startsWith "u7_" then some (run fn j) else none

end PyLean.UnicodeObj.Utf8EncDiff
