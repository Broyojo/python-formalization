import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.SearchApi

/-! Difftest handler for the `scc` slice (`fn` names start with `scc_`): search (`str.find`,
`rfind`, `index`, `rindex`, `count`, `PyUnicode_Find`, `PyUnicode_Count`), comparison and
concatenation of `str` (Objects/unicodeobject.c). -/

namespace PyLean.UnicodeObj.SccDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.SrchApi

def encInt (i : Int) : Json := toJson i

def optArg (j : Json) (key : String) : Except String (Option Arg) :=
  match j.getObjVal? key with
  | .ok v => if v.isNull then .ok none else some <$> MethDiff.decArg v
  | .error _ => .ok none

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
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
