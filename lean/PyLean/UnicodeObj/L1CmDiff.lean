import PyLean.UnicodeObj.Utf8EncDiff
import PyLean.UnicodeObj.CodecUcs1Thm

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
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "l1_" || fn.startsWith "cm_" then some (run fn j) else none

end PyLean.UnicodeObj.L1CmDiff
