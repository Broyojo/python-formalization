import PyLean.DiffCore
import PyLean.LongObj.NativeBytes
import PyLean.LongObj.IntIdentity

/-!
Differential-testing cases for `PyLong_AsNativeBytes`, `PyLong_FromNativeBytes`,
`PyLong_FromUnsignedNativeBytes`, `PyLong_AsInt32/64`, `PyLong_AsUInt32/64` and
`_PyLong_AsByteArray` (`difftest/longobj_native_diff.py`). A C outcome travels as
`["ok", value, buffer]` or `["exc", class, message, buffer]`.
-/

namespace PyLean.LongObj

open Lean PyLean PyLean.Diff

/-- The argument; `none` is NULL (`"kind": "null"`). -/
def getCArgO (j : Json) : Except String (Option CArg) := do
  let o ← field j "obj"
  match ← getStr o "kind" with
  | "null" => return none
  | "int" => return some (.int (← getInt o "a"))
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
    return some (.other ⟨← getStr o "tp", ← getStr o "fq", nb⟩)
  | _ => throw "bad obj"

def getCArg (j : Json) : Except String CArg := do
  match ← getCArgO j with
  | some a => return a
  | none => throw "NULL argument not expected here"

/-- The class layouts of the case, `[[name, tp_basicsize, tp_itemsize], ...]`, as a
`TypeLayout` (`int` is named "int", a subclass by its name). -/
def getLayout (j : Json) : Except String TypeLayout := do
  let rows ← (← field j "layout").getArr?
  let tbl ← rows.toList.mapM fun row => do
    return ((← (← row.getArrVal? 0).getStr?), (← (← row.getArrVal? 1).getNat?),
      (← (← row.getArrVal? 2).getNat?))
  let name : TypeRef → String := fun | .int => "int" | .sub n => n
  return fun t => ((tbl.find? (·.1 = name t)).map (·.2)).getD (0, 0)

def encCOut {α : Type} (enc : α → Json) (r : Py α) (extra : Json) : Json :=
  match r with
  | .ok v => Json.arr #[toJson "ok", enc v, extra]
  | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message, extra]

/-- An `IntRef` as the object it names. The difftest builds an exact-int receiver with
`int(str(v))`, which for a small value is the cached object itself, so there `.self` and
`.small v` are one object and both print as the cached one. -/
def encRef (r : IntRecv) : IntRef → Json
  | .self => if r.cls = .int ∧ isSmallInt r.val then Json.arr #[toJson "small", toJson r.val]
      else toJson ["self"]
  | .small v => Json.arr #[toJson "small", toJson v]
  | .fresh .int v => Json.arr #[toJson "fresh", toJson "int", toJson v]
  | .fresh (.sub n) v => Json.arr #[toJson "fresh", toJson n, toJson v]

def runNative (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "int_ident" => some do
    let cls ← getStr j "cls"
    let r : IntRecv := ⟨if cls = "int" then .int else .sub cls, ← getInt j "a"⟩
    let out : Json ← match ← getStr j "meth" with
      | "int" => pure (encRef r (longLongR r))
      | "trunc" => pure (encRef r (longLongMethR r))
      | "real" => pure (encRef r (longLongGetterR r))
      | "getnewargs" => pure (Json.arr ((getNewArgsR r).map (encRef r)).toArray)
      | "ratio" => pure (Json.arr #[encRef r (asIntegerRatioR r).1, encRef r (asIntegerRatioR r).2])
      | "sizeof" => do pure (toJson (sizeofR (← getLayout j) r))
      | m => throw s!"unknown meth {m}"
    return encPy id (.ok out)
  | "nb_as_native" => some do
    let vv ← getCArgO j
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
