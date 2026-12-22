import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.FormatDiff
import PyLean.UnicodeObj.RepTabDiff
import PyLean.UnicodeObj.JrsJoin
import PyLean.UnicodeObj.JrsModel

/-! Difftest handler for the `jrs` slice (`fn` names start with `jrs_`): `str.join`,
`str.replace` and `PyUnicode_Replace`, `str.split`/`str.rsplit` and `PyUnicode_Split`/`RSplit`,
`str.splitlines` and `PyUnicode_Splitlines` (Objects/unicodeobject.c). The argument `self` has
identity 1; the case gives the identities of `old` and `new` (`id1`, `id2`), equal when
they are one object: passed twice, or the empty or a `LATIN1` singleton built twice. -/

namespace PyLean.UnicodeObj.JrsDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.RepTab
  PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.Jrs PyLean.UnicodeObj.CmpApi

def selfTp (j : Json) : Except String String := do
  return if (← getBool j "sub") then "JrsStr" else "str"

/-- A method argument: `{"t": "str", "s": ...}`, `{"t": "none"}` or `{"t": "other", "tp": ...}`. -/
def decMArg (j : Json) (id : Nat) : Except String MArg := do
  match ← getStr j "t" with
  | "str" => return .str id "str" (← getSeq j "s")
  | "none" => return .none
  | "other" => return .other (← getStr j "tp")
  | t => throw s!"bad marg {t}"

/-- A C-API argument: a `str` or another object (`tp_name` and `%T` name). -/
def decCObj (j : Json) (id : Nat) : Except String CObj := do
  match ← getStr j "t" with
  | "str" => return .str id (if (← getBool j "sub") then "JrsStr" else "str") (← getSeq j "s")
  | "other" => return .other id (← getStr j "tp") (← getStr j "fq")
  | t => throw s!"bad cobj {t}"

def optArgJ (j : Json) (key : String) : Except String (Option Arg) := do
  let v ← field j key
  if v.isNull then return Option.none else return some (← MethDiff.decArg v)

/-- `RepTabDiff.encT`, except that `self` itself keeps its own type (a `str` subclass instance
comes back itself from the `split` shortcut). -/
def encR (exact : Bool) (s : Str) (r : TRes) : Json :=
  match r with
  | .same _ =>
    let xLatin1 : Bool := match s with
      | [c] => exact && c < 256
      | _ => false
    Json.mkObj [("v", toJson s), ("exact", toJson exact), ("same", toJson true),
      ("empty", toJson (exact && s.isEmpty)), ("latin1", toJson xLatin1),
      ("kind", toJson (RepTabDiff.kindCode (canonicalKind s)))]
  | r => RepTabDiff.encT exact s r

def encList (exact : Bool) (s : Str) (l : List TRes) : Json :=
  Json.arr (l.map (encR exact s)).toArray

def encJoin : Option (Str × Kind) → Json
  | Option.none => toJson "itself"
  | some (t, k) => Json.mkObj [("v", toJson t), ("kind", toJson (RepTabDiff.kindCode k))]

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "jrs_join" =>
    let s ← getSeq j "s"
    let seq ← FormatDiff.getJSeq (← field j "lean_seq")
    return encPy encJoin ((unicodeJoin s seq).map joinView)
  | "jrs_replace" =>
    let s ← getSeq j "s"
    let tp ← selfTp j
    let old ← decMArg (← field j "old") (← getNat j "id1")
    let new ← decMArg (← field j "new") (← getNat j "id2")
    let c ← optArgJ j "count"
    return encPy (encR (tp == "str") s) (unicodeReplace 1 tp s old new c true)
  | "jrs_capi_replace" =>
    let a ← decCObj (← field j "a") 1
    let b ← decCObj (← field j "b") (← getNat j "id1")
    let c ← decCObj (← field j "c") (← getNat j "id2")
    let (ex, s) := match a with
      | .str _ tp s => (tp == "str", s)
      | _ => (true, [])
    return encPy (encR ex s) (pyUnicodeReplace a b c (← getInt j "n") true)
  | "jrs_split" =>
    let s ← getSeq j "s"
    let tp ← selfTp j
    let rev ← getBool j "rev"
    let sep ← decMArg (← field j "sep") 2
    let m ← optArgJ j "maxsplit"
    return encPy (encList (tp == "str") s) (unicodeSplitCore rev 1 tp s sep m)
  | "jrs_capi_split" =>
    let a ← decCObj (← field j "a") 1
    let sepJ ← field j "sep"
    let sep ← if sepJ.isNull then pure Option.none else some <$> decCObj sepJ 2
    let (ex, s) := match a with
      | .str _ tp s => (tp == "str", s)
      | _ => (true, [])
    return encPy (encList ex s) (pyUnicodeSplitCore (← getBool j "rev") a sep (← getInt j "n"))
  | "jrs_splitlines" =>
    let s ← getSeq j "s"
    let tp ← selfTp j
    let tJ ← field j "truth"
    let truth : Option (Py Bool) ← if tJ.isNull then pure Option.none else
      match tJ.getObjVal? "ok" with
      | .ok v => pure (some (.ok (← v.getBool?)))
      | .error _ => pure (some (.error (MethDiff.decExc (← getStr tJ "exc") (← getStr tJ "msg"))))
    return encPy (encList (tp == "str") s) (unicodeSplitlines 1 tp s truth)
  | "jrs_capi_splitlines" =>
    let a ← decCObj (← field j "a") 1
    let (ex, s) := match a with
      | .str _ tp s => (tp == "str", s)
      | _ => (true, [])
    return encPy (encList ex s) (pyUnicodeSplitlines a (← getInt j "k"))
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "jrs_" then some (run fn j) else Option.none

end PyLean.UnicodeObj.JrsDiff
