import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.Utf8Ex
import PyLean.UnicodeObj.Utf8Count
import PyLean.UnicodeObj.WideWrap
import PyLean.UnicodeObj.CodecDiff
import PyLean.UnicodeObj.CharmapNone

/-! Difftest handler for `_Py_DecodeUTF8Ex` and `utf8_count_codepoints` (`fn` names `u8x_*`;
difftest/unicodeobj_cdecode_diff.py, run under `-X utf8`), and `PyUnicode_DecodeUTF16`/`32`
(`wide_dec`). -/

namespace PyLean.UnicodeObj.Utf8ExDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.Utf8Ex

def errorsOf (s : String) : ExErrors :=
  match s with
  | "strict" => .strict
  | "surrogateescape" => .surrogateescape
  | "surrogatepass" => .surrogatepass
  | _ => .other

/-- What `_testinternalcapi.DecodeLocaleEx(b, 0, errors)` makes of each return value
(Modules/_testinternalcapi.c:1086-1125). -/
def encEx : Option ExRes → Except String Json
  | none => throw "fuel"
  | some (.ok w) => return Json.mkObj [("ok", toJson w)]
  | some .noMemory => return Json.mkObj [("exc", toJson "MemoryError"), ("msg", toJson "")]
  | some (.decodeError p r) =>
    return Json.mkObj [("exc", toJson "RuntimeError"), ("msg", toJson s!"decode error: pos={p}, reason={r}")]
  | some .unsupported => return Json.mkObj [("exc", toJson "ValueError"), ("msg", toJson "unsupported error handler")]

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "u8x_ex" => encEx (pyDecodeUtf8Ex (← getSeq j "b") (errorsOf (← getStr j "errors")))
  | "u8x_count" =>
    match Utf8Count.utf8CountCodepoints (← getSeq j "b") (← getNat j "addr") with
    | none => throw "fuel"
    | some n => return Json.mkObj [("ok", toJson n)]
  | "wide_dec" =>
    let b ← getSeq j "b"
    let bo ← getInt j "bo"
    let H ← CodecDiff.getDHX j
    let (r, bo') := if (← getNat j "w") == 16 then pyUnicodeDecodeUTF16 b (some bo) H CodecDiff.cbFuel
      else pyUnicodeDecodeUTF32 b (some bo) H CodecDiff.cbFuel
    return encPy (fun (s : List Nat) => Json.arr #[toJson (bo'.getD 0), toJson s]) r
  | "cnone_dec" =>
    let b ← getSeq j "b"
    let r := charmapDecodeC b .none (.std (← CodecDiff.getHandler j)) CodecDiff.cbFuel
    return encPy (fun (s : List Nat) => Json.arr #[toJson s, toJson b.length]) r
  | "cnone_enc" =>
    let s ← getSeq j "s"
    let H : EH ← match j.getObjVal? "errors" with
      | .ok _ => pure (.std (← CodecDiff.getHandler j))
      | .error _ => CodecDiff.getEH j
    let r := charmapEncodeC s none H (fun _ => none) CodecDiff.cbFuel
    return encPy (fun (o : List Nat) => Json.arr #[toJson o, toJson s.length]) r
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "u8x_" || fn == "wide_dec" || fn.startsWith "cnone_" then some (run fn j) else none

end PyLean.UnicodeObj.Utf8ExDiff
