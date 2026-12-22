import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.SearchApi
import PyLean.UnicodeObj.CompareApi

/-! Difftest handler for the `scc` slice (`fn` names start with `scc_`): search (`str.find`,
`rfind`, `index`, `rindex`, `count`, `PyUnicode_Find`, `PyUnicode_Count`), comparison and
concatenation of `str` (Objects/unicodeobject.c). -/

namespace PyLean.UnicodeObj.SccDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.SrchApi PyLean.UnicodeObj.CmpApi

def encInt (i : Int) : Json := toJson i

def optArg (j : Json) (key : String) : Except String (Option Arg) :=
  match j.getObjVal? key with
  | .ok v => if v.isNull then .ok none else some <$> MethDiff.decArg v
  | .error _ => .ok none

def decObj (j : Json) (id : Nat) : Except String CObj := do
  match ← getStr j "k" with
  | "str" => return .str id (← getStr j "tp") (← getSeq j "s")
  | _ => return .other id (← getStr j "tp") (← getStr j "fq")

def encBoolInt (b : Bool) : Json := toJson (if b then (1 : Int) else 0)

def encRC : RC → Json
  | .bool b => toJson b
  | .notImplemented => Json.str "NI"

def utf8Of (s : Str) : List Nat := s.flatMap utf8EncodeChar

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "scc_cmp" =>
    let a ← decObj (← field j "a") 1
    let b ← if (← getBool j "same") then pure a else decObj (← field j "b") 2
    match ← getStr j "api" with
    | "compare" => return encPy encInt (pyUnicodeCompare a b)
    | "equal" => return encPy encBoolInt (pyUnicodeEqual a b)
    | "equalpriv" =>
      match a, b with
      | .str i1 _ s1, .str i2 _ s2 => return encBoolInt (pyUnicodeEqualPriv i1 s1 i2 s2) |> fun x => Json.mkObj [("ok", x)]
      | _, _ => throw "equalpriv needs strings"
    | "contains" => return encPy encBoolInt (pyUnicodeContains a b true)
    | _ =>
      match richCompare a b (← getInt j "op") with
      | some r => return encPy encRC r
      | none => throw "Py_UNREACHABLE case generated"
  | "scc_cwa" =>
    return Json.mkObj [("ok", encInt (compareWithAscii (← getSeq j "s") (← getSeq j "cs")))]
  | "scc_utf8" =>
    let s ← getSeq j "s"
    let b ← getSeq j "b"
    let cache : Option (List Nat) :=
      if (← getBool j "cache") && !(s.any isSurrogate) then some (utf8Of s) else none
    match (← field j "size").getInt? with
    | .ok size => return Json.mkObj [("ok", encBoolInt (equalToUtf8AndSize s cache b size))]
    | .error _ => return Json.mkObj [("ok", encBoolInt (equalToUtf8 s cache b))]
  | "scc_eqascii" =>
    return Json.mkObj [("ok", encBoolInt (equalToAsciiString (← getSeq j "s") (← getSeq j "cs")))]
  | "scc_find" =>
    let s ← getSeq j "s"
    let sub ← MethDiff.decArg (← field j "sub")
    let st ← optArg j "start"
    let en ← optArg j "end"
    let r := match ← getStr j "op" with
      | "find" => strFindM s sub st en true
      | "rfind" => strRFindM s sub st en true
      | "index" => strIndexM s sub st en true
      | "rindex" => strRIndexM s sub st en true
      | _ => strCountM s sub st en true
    return encPy encInt r
  | "scc_capi_find" =>
    let a ← MethDiff.decArg (← field j "str")
    let b ← MethDiff.decArg (← field j "sub")
    let st ← getInt j "start"
    let en ← getInt j "end"
    if (← getStr j "api") == "find" then
      return encPy encInt (pyUnicodeFind a b st en (← getInt j "dir") true)
    else
      return encPy encInt (pyUnicodeCount a b st en true)
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "scc_" then some (run fn j) else none

end PyLean.UnicodeObj.SccDiff
