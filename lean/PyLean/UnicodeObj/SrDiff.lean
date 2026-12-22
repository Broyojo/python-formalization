import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.RepTabDiff
import PyLean.UnicodeObj.SrSub
import PyLean.UnicodeObj.SrMaketrans

/-! Difftest handler for the `srs` slice (`fn` names start with `sr_`): `unicode_repr`,
`unicode_subscript`, `str.maketrans`, `unicode_hash` and `PyUnicode_FromOrdinal`, `GetLength`,
`ReadChar`, `WriteChar` (Objects/unicodeobject.c). The receiver has identity 1. -/

namespace PyLean.UnicodeObj.SrDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.RepTab
  PyLean.UnicodeObj.SubRepr

def decItem (j : Json) : Except String SubItem := do
  match ← getStr j "k" with
  | "obj" => return .obj (← MethDiff.decArg (← field j "a"))
  | "slice" => return .slice ⟨← MethDiff.decArg (← field j "a"), ← MethDiff.decArg (← field j "b"),
      ← MethDiff.decArg (← field j "c")⟩
  | k => throw s!"bad item {k}"

def decPyInt (j : Json) : Except String (Py Int) := do
  match j.getObjVal? "ok" with
  | .ok v => return .ok (← v.getInt?)
  | .error _ => return .error (MethDiff.decExc (← getStr j "exc") (← getStr j "msg"))

def decKey (j : Json) : Except String MtKey := do
  match ← getStr j "t" with
  | "str" => return .str (← getSeq j "s")
  | "int" => return .int (← getStr j "tp") (← getInt j "v") (← decPyInt (← field j "h"))
  | "other" => return .other (← getStr j "tp")
  | t => throw s!"bad key {t}"

def decOptSeq (j : Json) (k : String) : Except String (Option Str) := do
  let v ← field j k
  if v.isNull then return none else return some (← getSeq j k)

def decMtArg (j : Json) : Except String (MtArg Nat) := do
  match ← getStr j "t" with
  | "str" => return .str (← getSeq j "s")
  | "other" => return .other
  | "dict" =>
    if (← getStr j "how") == "sub" then return .other
    let items ← (← field j "items").getArr?
    let items ← items.toList.mapM fun it => do
      let a ← it.getArr?
      return ((← decKey a[0]!), (← a[1]!.getNat?))
    return .dict items
  | t => throw s!"bad maketrans arg {t}"

def encVal : MtVal Nat → Json
  | .int v => Json.mkObj [("int", toJson v)]
  | .none => Json.mkObj [("none", toJson true)]
  | .obj i => Json.mkObj [("obj", toJson i)]

def encEntries (l : List (MtEntry Nat)) : Json :=
  Json.arr (l.map fun e => Json.arr #[toJson e.tp, toJson e.key, encVal e.val]).toArray

/-- An injective code of a byte list as an `Int` that is never -1, so that the hash the model
computes tells which buffer it hashed. -/
def codeBytes (b : List Nat) : Int := b.foldr (fun (x : Nat) (acc : Int) => acc * 257 + ((x : Int) + 1)) 0

partial def decodeBytes (n : Int) : List Nat :=
  if n ≤ 0 then [] else ((n % 257).toNat - 1) :: decodeBytes (n / 257)

def decCObj (j : Json) : Except String CArg := do
  match ← getStr j "t" with
  | "str" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    return .str ⟨!sub, !sub, canonicalKind s, s, 1000, -1, false⟩
  | _ => return .other

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "sr_repr" =>
    return encPy (fun (r : Kind × Str) => Json.mkObj [("v", toJson r.2),
      ("kind", toJson (RepTabDiff.kindCode r.1))]) (unicodeReprPy (← getSeq j "s"))
  | "sr_sub" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    let item ← decItem (← field j "item")
    return encPy (RepTabDiff.encT (!sub) s) (subscriptT 1 (if sub then "SrStr" else "str") s item)
  | "sr_maketrans" =>
    let x ← decMtArg (← field j "x")
    return encPy encEntries (maketransImpl x (← decOptSeq j "y") (← decOptSeq j "z"))
  | "sr_hash" =>
    let s ← getSeq j "s"
    let sub ← getBool j "sub"
    let o : UObj := ⟨!sub, !sub, canonicalKind s, s, 1, -1, false⟩
    let r := unicodeHash codeBytes o
    let again := (unicodeHash codeBytes r.2).1 == r.1
    return Json.mkObj [("ok", Json.mkObj [("buf", toJson (decodeBytes r.1)), ("eq", toJson true),
      ("again", toJson again)])]
  | "sr_fromord" => return encPy (RepTabDiff.encT false []) (fromOrdinal (← getInt j "v"))
  | "sr_getlen" => return encPy toJson (getLength (← decCObj (← field j "o")))
  | "sr_readchar" => return encPy toJson (readChar (← decCObj (← field j "o")) (← getInt j "i"))
  | "sr_writechar" =>
    let how ← getStr j "how"
    let maxchar ← getNat j "maxchar"
    let fill ← getSeq j "fill"
    let s ← getSeq j "s"
    let ops ← (← field j "ops").getArr?
    let ops ← ops.toList.mapM fun o => do
      let a ← o.getArr?
      return ((← a[0]!.getInt?), (← a[1]!.getNat?))
    let n := fill.length
    let u0 : CArg :=
      if how == "fresh" || how == "incref" || how == "hashed" then
        if n = 0 then .str ⟨true, true, .ascii, [], 1000, 0, true⟩
        else .str ⟨true, true, kindOfMax maxchar, fill, if how == "incref" then 2 else 1,
          if how == "hashed" then 1 else -1, false⟩
      else if how == "literal" then .str ⟨true, true, canonicalKind s, s, 1000, -1, false⟩
      else if how == "sub" then .str ⟨false, false, canonicalKind s, s, 1000, -1, false⟩
      else .other
    let (u, outs) := ops.foldl (fun (acc : CArg × List Json) (op : Int × Nat) =>
      match writeChar acc.1 op.1 op.2 with
      | .ok o => (.str o, acc.2 ++ [encPy (fun (_ : Unit) => toJson (0 : Nat)) (.ok ())])
      | .error e => (acc.1, acc.2 ++ [encPy (fun (_ : Unit) => toJson (0 : Nat)) (.error e)])) (u0, [])
    let final : Str := match u with
      | .str o => o.units
      | .other => []
    return Json.mkObj [("ok", Json.mkObj [("ops", Json.arr outs.toArray), ("final", toJson final)])]
  | _ => throw "unknown"

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  if fn.startsWith "sr_" then some (run fn j) else none

end PyLean.UnicodeObj.SrDiff
