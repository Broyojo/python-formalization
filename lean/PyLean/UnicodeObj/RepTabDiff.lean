import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.RepTab

/-! Difftest handler for the `rtx` slice (`fn` names start with `rtx_`): `s * n`,
`str.expandtabs`, `str.__str__`, `str.__getnewargs__`, `str.__sizeof__` and
`str.isspace`/`isalpha`/`isalnum`/`istitle` (Objects/unicodeobject.c). -/

namespace PyLean.UnicodeObj.RepTabDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.RepTab
  PyLean.UnicodeObj.CatFill

def kindCode : Kind → Int
  | .ascii => 0 | .ucs1 => 1 | .ucs2 => 2 | .ucs4 => 4

/-- A result as the Python side describes it, for the argument `x` (identity 1) holding `s`,
exact or not. An exact `''` is the empty singleton and an exact one-character Latin-1 string the
`LATIN1` singleton (the Python side builds its arguments that way). -/
def encT (exact : Bool) (s : Str) (r : TRes) : Json :=
  let xEmpty := exact && s.isEmpty
  let xLatin1 : Option Nat := match s with
    | [c] => if exact && c < 256 then some c else none
    | _ => none
  let (v, ex, same, empty, lat, kind) : Str × Bool × Bool × Bool × Bool × Int := match r with
    | .same _ => (s, true, true, xEmpty, xLatin1.isSome, kindCode (canonicalKind s))
    | .empty => ([], true, xEmpty, true, false, 0)
    | .latin1 c => ([c], true, xLatin1 == some c, false, true, kindCode (canonicalKind [c]))
    | .fresh k u => (u, true, false, false, false, kindCode k)
  Json.mkObj [("v", toJson v), ("exact", toJson ex), ("same", toJson same), ("empty", toJson empty),
    ("latin1", toJson lat), ("kind", toJson kind)]

def optArg (j : Json) (key : String) : Except String (Option Arg) := do
  let v ← field j key
  if v.isNull then return none else return some (← MethDiff.decArg v)

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "rtx_repeat" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    let n ← MethDiff.decArg (← field j "n")
    return encPy (encT (!sub) s) (sequenceRepeat 1 (if sub then "RtxStr" else "str") s n true)
  | "rtx_expandtabs" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    let t ← optArg j "tabsize"
    return encPy (encT (!sub) s) (unicodeExpandtabs 1 (if sub then "RtxStr" else "str") s t true)
  | "rtx_str" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    let r := if (← getStr j "op") = "str" then unicodeStr 1 (if sub then "RtxStr" else "str") s true
      else unicodeGetnewargs s true true
    return encPy (encT (!sub) s) r
  | "rtx_sizeof" =>
    let s ← getSeq j "s"
    let asked ← getBool j "asked"
    let o := if (← getBool j "sub") then subObj s asked else exactObj s asked
    return Json.mkObj [("ok", toJson (unicodeSizeof o))]
  | "rtx_is" =>
    let s ← getSeq j "s"
    let r ← match (← getStr j "op") with
      | "isspace" => pure (unicodeIsSpace s)
      | "isalpha" => pure (unicodeIsAlpha s)
      | "isalnum" => pure (unicodeIsAlnum s)
      | "istitle" => pure (unicodeIsTitle s)
      | o => throw s!"bad op {o}"
    return Json.mkObj [("ok", toJson r)]
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "rtx_" then some (run fn j) else none

end PyLean.UnicodeObj.RepTabDiff
