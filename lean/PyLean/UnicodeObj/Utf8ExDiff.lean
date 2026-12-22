import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.Utf8Ex
import PyLean.UnicodeObj.Utf8Count

/-! Difftest handler for `_Py_DecodeUTF8Ex` and `utf8_count_codepoints` (`fn` names `u8x_*`;
difftest/unicodeobj_utf8ex_diff.py, run under `-X utf8`). -/

namespace PyLean.UnicodeObj.Utf8ExDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.Utf8Ex

def errorsOf (s : String) : ExErrors :=
  match s with
  | "strict" => .strict
  | "surrogateescape" => .surrogateescape
  | "surrogatepass" => .surrogatepass
  | _ => .other

/-- What `_testinternalcapi.DecodeLocaleEx(b, 0, errors)` makes of each return value
(Modules/_testinternalcapi.c:1086-1131). -/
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
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "u8x_" then some (run fn j) else none

end PyLean.UnicodeObj.Utf8ExDiff
