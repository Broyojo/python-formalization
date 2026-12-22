import PyLean.UnicodeObj.Utf8EncDiff
import PyLean.UnicodeObj.CodecUcs1Thm
import PyLean.UnicodeObj.CodecCharmapEncThm

/-! Difftest handler for the 3.15 Latin-1/ASCII codecs and the charmap codec (`fn` names `l1_*`,
`cm_*`; difftest/unicodeobj_diff.py, slice `l1cm`). -/

namespace PyLean.UnicodeObj.L1CmDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.CodecDiff PyLean.UnicodeObj.Utf8EncDiff

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "l1_encode" =>
    let s ← getSeq j "s"
    let limit ← getNat j "limit"
    let nameOf ← getCodeNames j
    match ← getStr j "api" with
    | "capi" => return encPy toJson (ucs1Strict limit (.str s) cbFuel)
    | "capi_nonstr" => return encPy toJson (ucs1Strict limit .nonStr cbFuel)
    | "codecs" =>
      return encPy (fun (b : Bytes) => Json.arr #[toJson b, toJson s.length])
        (ucs1Api limit (.str s) (← getEHX j) nameOf cbFuel)
    | _ => return encPy toJson (ucs1Api limit (.str s) (← getEHX j) nameOf cbFuel)
  | "l1_decode" =>
    let b ← getSeq j "b"
    return encPy (fun (r : Str × Kind) => Json.arr #[toJson r.1, toJson (r.2 == .ascii), toJson b.length])
      (latin1DecodeC b (.std .strict))
  | "cm_decode" =>
    let b ← getSeq j "b"
    let H ← getDHX j
    let mp : CmDecMap ← match ← getStr j "k" with
      | "none" => pure .none
      | "str" => pure (.str (← getSeq j "table"))
      | "strsub" =>
        -- a `str` subclass is not exactly a `str`: its `__getitem__` gives one character, or
        -- IndexError (a LookupError) past the end
        let t ← getSeq j "table"
        pure (.map fun x => if x < t.length then .str [t.getD x 0]
          else .raises (.indexError "string index out of range") false)
      | _ =>
        let arr ← (← field j "items").getArr?
        let items ← arr.toList.mapM fun e => do
          let pair ← e.getArr?
          let it ← match ← getStr pair[1]! "t" with
            | "lookuperr" => pure (MapItem.raises (.indexError "x") false)
            | "true" => pure (MapItem.int 1)
            | _ => getMapItem pair[1]!
          return (← pair[0]!.getNat?, it)
        pure (.map fun c => (items.lookup c).getD .missing)
    return encPy (fun (s : Str) => Json.arr #[toJson s, toJson b.length])
      (charmapDecodeC b mp H cbFuel)
  | "cm_encode" =>
    let s ← getSeq j "s"
    let nameOf ← getCodeNames j
    let mp : Option EncMap ← match ← getStr j "k" with
      | "none" => pure none
      | "build" => pure (some (← getEncMap (Json.mkObj [("k", "build"), ("table", ← field j "table")])))
      | _ =>
        let arr ← (← field j "items").getArr?
        let items ← arr.toList.mapM fun e => do
          let pair ← e.getArr?
          let i := pair[1]!
          let item : EncItem ← match ← getStr i "t" with
            | "none" => pure .pyNone
            | "int" => pure (.int (← getInt i "v"))
            | "true" => pure (.int 1)
            | "bytes" => pure (.bytes (← getSeq i "s"))
            | "wrong" => pure (.wrong "float")
            | "lookuperr" => pure (.raises (.indexError "x") false)
            | "raise" => pure (.raises (.valueError "boom") false)
            | "exc" =>
              match excOfKind (← getStr i "e") with
              | some (e, l) => pure (.raises e l)
              | none => throw "bad exc kind"
            | t => throw s!"bad item {t}"
          return (← pair[0]!.getNat?, item)
        pure (some (.map fun c => (items.lookup c).getD .missing))
    match ← getStr j "api" with
    | "capi" => return encPy toJson (asCharmapString (.str s) mp nameOf cbFuel)
    | "capi_nonstr" => return encPy toJson (asCharmapString .nonStr mp nameOf cbFuel)
    | _ => return encPy toJson (charmapEncodeC s mp (← getEHX j) nameOf cbFuel)
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "l1_" || fn.startsWith "cm_" then some (run fn j) else none

end PyLean.UnicodeObj.L1CmDiff
