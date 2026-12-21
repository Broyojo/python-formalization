import PyLean.DiffCore
import PyLean.LongObj.NativeBytes

/-!
Differential-testing cases for `PyLong_AsNativeBytes`, `PyLong_FromNativeBytes`,
`PyLong_FromUnsignedNativeBytes`, `PyLong_AsInt32/64`, `PyLong_AsUInt32/64` and
`_PyLong_AsByteArray` (`difftest/longobj_native_diff.py`). A C outcome travels as
`["ok", value, buffer]` or `["exc", class, message, buffer]`.
-/

namespace PyLean.LongObj

open Lean PyLean PyLean.Diff

def getCArg (j : Json) : Except String CArg := do
  let o ← field j "obj"
  match ← getStr o "kind" with
  | "int" => return .int (← getInt o "a")
  | "other" =>
    let idx ← field o "idx"
    let nb : Option (Py IdxRet) ← match idx with
      | .null => pure none
      | v => do
        match ← getStr v "k" with
        | "raise" => pure (some (.error (.valueError (← getStr v "msg"))))
        | "int" => pure (some (.ok (.int (← getInt v "a") (← getBool v "exact") (← getStr v "fq"))))
        | "other" => pure (some (.ok (.other (← getStr v "fq"))))
        | _ => throw "bad idx"
    return .other ⟨← getStr o "tp", ← getStr o "fq", nb⟩
  | _ => throw "bad obj"

def encCOut {α : Type} (enc : α → Json) (r : Py α) (extra : Json) : Json :=
  match r with
  | .ok v => Json.arr #[toJson "ok", enc v, extra]
  | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message, extra]

def runNative (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "nb_as_native" => some do
    let vv ← getCArg j
    let buf ← (← (← field j "buf").getArr?).toList.mapM (fun v => v.getNat?)
    let r := asNativeBytes (← getBool j "warn_err") vv buf (← getInt j "n") (← getInt j "flags")
    return encPy id (.ok (encCOut toJson r.1 (toJson r.2)))
  | "nb_fixed" => some do
    let vv ← getCArg j
    let junk := List.replicate (← getNat j "size") 0xA5
    let w ← getBool j "warn_err"
    let r0 ← getInt j "result"
    let r := match (← getNat j "size"), (← getBool j "unsigned") with
      | 4, false => asInt32C w vv junk r0
      | 8, false => asInt64C w vv junk r0
      | 4, true => asUInt32C w vv junk r0
      | _, _ => asUInt64C w vv junk r0
    return encPy id (.ok (encCOut (fun (_ : Unit) => toJson 0) r.1 (toJson r.2)))
  | "nb_from_native" => some do
    let bs : Option (List Nat) ← match ← field j "bs" with
      | .null => pure none
      | v => do pure (some (← (← v.getArr?).toList.mapM (fun x => x.getNat?)))
    let flags ← getInt j "flags"
    let r := if ← getBool j "unsigned" then fromUnsignedNativeBytesC bs flags
      else fromNativeBytesC bs flags
    return encPy id (.ok (encCOut toJson r Json.null))
  | "nb_byte_array" => some do
    let init ← (← (← field j "buf").getArr?).toList.mapM (fun v => v.getNat?)
    let r := asByteArrayBuf (Long.ofInt (← getInt j "a")) init (← getBool j "little")
      (← getBool j "signed") (← getBool j "with_exc")
    let ret : Json := match r.1 with
      | .ok () => toJson 0
      | .error none => toJson (-1 : Int)
      | .error (some e) => Json.arr #[toJson e.className, toJson e.message]
    return encPy id (.ok (Json.arr #[ret, toJson r.2]))
  | _ => none

end PyLean.LongObj
