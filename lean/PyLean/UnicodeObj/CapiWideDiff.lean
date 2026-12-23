import PyLean.UnicodeObj.CapiNewDiff
import PyLean.UnicodeObj.CapiWideUtf8

/-! Difftest handler for slice `capiw` of `difftest/unicodeobj_capi_diff.py` (`fn` names start with
`capiw_`): the `wchar_t` and UTF-8 export functions of `CapiWide` and `PyUnicodeWriter_WriteUCS4`,
called through `ctypes.pythonapi`. -/

namespace PyLean.UnicodeObj.CapiWideDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew
  PyLean.UnicodeObj.CapiNewDiff PyLean.UnicodeObj.CapiWide

def optArg (j : Json) (key : String) : Except String (Option CArg) := do
  let v ← field j key
  if v.isNull then return none else return some (← decArg v)

def optNat (j : Json) (key : String) : Except String (Option Nat) := do
  let v ← field j key
  if v.isNull then return none else return some (← getNat j key)

def u8ArgOf (j : Json) : Except String U8Arg := do
  let v ← field j "s"
  if v.isNull then return .nonStr else return .str (← getSeq j "s") (← getBool j "filled")

def encU8 (r : Py Bytes) : Json :=
  match r with
  | .ok b => Json.mkObj [("ok", toJson (b ++ [0])), ("same", Json.bool true)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "capiw_fwc" =>
    let v ← field j "b"
    let u : Option Str ← if v.isNull then pure none else pure (some (← getSeq j "b"))
    return encPy encSK (fromWideChar u (← getInt j "size") true)
  | "capiw_awc" =>
    let a ← optArg j "obj"
    let w : Option (List Nat) := (← optNat j "w").map (fun n => List.replicate n 0x12345)
    match asWideChar a w (← getInt j "size") with
    | none => throw "undefined behaviour case generated"
    | some o =>
      return encPy (fun n => Json.mkObj [("r", toJson n), ("buf", toJson o.buf)]) o.r
  | "capiw_awcs" =>
    let a ← optArg j "obj"
    return encPy (fun (p : List Nat × Option Nat) =>
      Json.mkObj [("buf", toJson p.1), ("size", match p.2 with | some n => toJson n | none => Json.null)])
      (asWideCharString a (← getBool j "psize") true)
  | "capiw_u8" =>
    let ps ← getBool j "psize"
    let o := asUtf8AndSize (← u8ArgOf j) ps
    return Json.mkObj [("ok", Json.mkObj [("r", encU8 o.r),
      ("psize", match o.psize with | some n => toJson n | none => Json.null)])]
  | "capiw_u8a" =>
    return Json.mkObj [("ok", Json.mkObj [("r", encU8 (asUtf8 (← u8ArgOf j)).r)])]
  | "capiw_nonul" =>
    return Json.mkObj [("ok", Json.mkObj [("r", encU8 (asUtf8NoNUL (← u8ArgOf j)).1)])]
  | "capiw_ucs4" =>
    let w0 : UWriter := {}
    let w1 := (applyOp w0 (.str (.str (← getSeq j "pre")))).1
    let r := applyOp w1 (.ucs4 (← getSeq j "u") (← getInt j "size"))
    let (u, k) := r.1.finish
    let rv : Json := match r.2 with
      | .ok n => toJson n
      | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
    return Json.mkObj [("ok", Json.mkObj [("rv", rv), ("k", toJson (kindCode k)), ("u", toJson u)])]
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "capiw_" then some (run fn j) else none

end PyLean.UnicodeObj.CapiWideDiff
