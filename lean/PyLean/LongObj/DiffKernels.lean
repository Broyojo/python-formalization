import PyLean.DiffCore
import PyLean.LongObj.FormatEntry
import PyLean.LongObj.IntFormat
import PyLean.LongObj.XKernels
import PyLean.LongObj.CApiInfo

/-!
Differential-testing cases (`difftest/longobj_diff.py`) for the C formatting entry points,
`int.__format__`, `x_mul`/`x_divrem` with their failure-aware models, `long_alloc`
(`_PyLong_New`), the small-int cache, `bit_length_digit`, `PyLong_GetInfo`, the compact API
and `PyLong_Export`. The allocator of the tests is one with a freelist whose
`PyObject_Malloc` fails from 2**40 bytes on (the pod's memory).
-/

namespace PyLean.LongObj

open Lean PyLean PyLean.Diff PyLean.MathInt

def podEnv : AllocEnv := ⟨true, fun n => decide (n < 2 ^ 40)⟩

def getFmtArg (j : Json) : Except String FmtArg := do
  match ← getStr j "kind" with
  | "null" => return .null
  | "other" => return .other (← getStr j "tp")
  | "int" => return .int (← getInt j "v")
  | _ => throw "bad kind"

def encStrChars (s : List Char) : Json := toJson (String.ofList s)

def okPrep : Nat → Py Unit := fun _ => .ok ()

def runKernels (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "fmt_c" => some do
    let lim ← getNat j "lim"
    return encPy encStrChars (pyLongFormatR (pylReal lim) okPrep lim (← getFmtArg j) (← getNat j "base"))
  | "fmt_w" => some do
    let lim ← getNat j "lim"
    let pre := (← getStr j "pre").toList
    return encPy encStrChars (pyLongFormatWriterR (pylReal lim) okPrep lim pre (.int (← getInt j "v"))
      (← getNat j "base") (← getBool j "alt"))
  | "fmt_b" => some do
    let lim ← getNat j "lim"
    let pre := (← getStr j "pre").toList.map Char.toNat
    return encPy (fun p => toJson p.1)
      (pyLongFormatBytesWriterR (pylReal lim) okPrep lim pre (.int (← getInt j "v"))
        (← getNat j "base") (← getBool j "alt"))
  | "int_format" => some do
    let v ← getInt j "v"
    let isBool ← getBool j "bool"
    let strObj : Py UnicodeObj.Str :=
      .ok ((if isBool then (if v = 0 then "False" else "True") else toString v).toList.map Char.toNat)
    let spec := (← getStr j "spec").toList.map Char.toNat
    return encPy (fun s => toJson (String.ofList (s.map Char.ofNat)))
      (intFormatR (if isBool then "bool" else "int") (!isBool) strObj (.error .modelFuel) v (.ok ()) spec)
  | "xmul" => some do
    let a ← getNat j "a"
    let same ← getBool j "same"
    let b ← if same then pure a else getNat j "b"
    return encPy (fun ds => toJson (val ds)) (xMulS podEnv (fun _ => none) same (digitsOf a) (digitsOf b))
  | "xdivrem" => some do
    let a ← getNat j "a"
    let b ← getNat j "b"
    return encPy (fun p => Json.arr #[toJson (val p.1), toJson (val p.2)])
      (xDivremS podEnv (fun _ => none) (digitsOf a) (digitsOf b))
  | "pylong_new" => some do
    let n ← getNat j "n"
    -- `_PyLong_New(0)` is the int 0; larger sizes are only compared on failure.
    return encPy (fun r => toJson (if r.tag &&& 3 = 1 then (0 : Int) else -1)) (pyLongNewR podEnv n)
  | "small" => some do
    let k ← getInt j "k"
    return encPy (fun r => Json.arr #[toJson r.value, toJson (match r with | .static _ => true | .heap _ => false)])
      (maybeSmallLong (.ok (Long.ofInt k)))
  | "bitlen_d" => some do
    return encPy toJson (.ok (bitLengthDigitC (← getNat j "d")) : Py Nat)
  | "get_info" => some do
    return encPy (fun l => Json.arr (l.map (fun p => Json.arr #[toJson p.1, toJson p.2])).toArray)
      (pyLongGetInfoR (.ok ()) podEnv)
  | "compact_api" => some do
    let v ← getInt j "v"
    let o := longValueOf v (isSmallInt v) 0
    let c := isCompactC o
    return encPy id (.ok (Json.arr #[toJson (if c then (1 : Int) else 0), toJson (if c then compactValueC o else -1)]))
  | "export" => some do
    let arg : ExportArg ← match ← getStr j "kind" with
      | "int" => pure (.int (← getInt j "v"))
      | _ => pure (.other (← getStr j "tp"))
    let (r, out) := pyLongExportR arg
    return encPy id (r.map fun _ =>
      match out.digits with
      | none => Json.arr #[toJson "v", toJson out.value]
      | some ds => Json.arr #[toJson "d", toJson out.negative, toJson ds, toJson out.ndigits])
  | _ => none

end PyLean.LongObj
