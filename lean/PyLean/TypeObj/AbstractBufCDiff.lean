import PyLean.DiffCore
import PyLean.TypeObj.AbstractBufC

/-! Differential-testing cases for the `Py_buffer` C API and the sequence slice functions
(`bufc_*` cases of `difftest/typeobj_abstract_diff.py`), which CPython runs through `ctypes`.

The objects of a case are fixtures: `bytes` and `bytearray` with their exporters
(`bytesGetbuffer`, `bytearrayGetbuffer`, `bytearrayReleasebuffer`), types without buffer or
mapping slots by name, and classes whose `__buffer__`, `__release_buffer__`, `__getitem__`,
`__setitem__` and `__delitem__` log and return or raise. The state is `(ob_exports, log)`. The
object of a case has id 1, and the data pointer of a `bytes` or `bytearray` is `dataAddr`, which
renders as `"data"`. -/

namespace PyLean.TypeObj.BufC.Diff

open Lean PyLean PyLean.Diff

/-- The stand-in for the data pointer of the case's `bytes` or `bytearray`. -/
def dataAddr : Int := -1

def errJson (e : PyExc) : Json := Json.arr #[Json.str e.className, Json.str e.message]

def ptrJson : Ptr → Json
  | .null => .null
  | .lenField => "len"
  | .itemsizeField => "itemsize"
  | .arr _ => "other"

def objJson : Option Nat → Json
  | none => .null
  | some 1 => "self"
  | some _ => "other"

def bufJson (b : Int) : Json := if b = dataAddr then "data" else toJson b

def viewJson (v : View) : Json :=
  Json.mkObj [("buf", bufJson v.buf), ("obj", objJson v.obj), ("len", toJson v.len),
    ("itemsize", toJson v.itemsize), ("readonly", toJson v.readonly), ("ndim", toJson v.ndim),
    ("format", match v.format with | none => .null | some f => toJson f),
    ("shape", ptrJson v.shape), ("strides", ptrJson v.strides),
    ("suboffsets", ptrJson v.suboffsets),
    ("internal", match v.internal with | none => .null | some _ => "other")]

def ints (j : Json) (k : String) : Except String (List Int) := do
  (← (← field j k).getArr?).toList.mapM (·.getInt?)

def nats (j : Json) (k : String) : Except String (List Nat) := do
  (← (← field j k).getArr?).toList.mapM (·.getNat?)

/-- The state of a case: `ob_exports` of the case's `bytearray` and the call log. -/
abbrev St := Int × List String

def logged (s : St) (e : String) : St := (s.1, s.2 ++ [e])

/-- The buffer slots of the case's object (`gen_bufobj`). -/
def bufObj (o : Json) : Except String (Option (BufSlots St)) := do
  let k ← getStr o "kind"
  match k with
  | "null" => pure none
  | "bytes" =>
    let d ← nats o "data"
    pure (some ⟨"bytes", some (bytesGetbuffer 1 dataAddr d.length)⟩)
  | "bytearray" =>
    let d ← nats o "data"
    pure (some ⟨"bytearray", some fun flags s =>
      let (r, e) := bytearrayGetbuffer 1 dataAddr d.length flags s.1
      (r, (e, s.2))⟩)
  | "str" => pure (some ⟨"str", none⟩)
  | "int" => pure (some ⟨"int", none⟩)
  | "none" => pure (some ⟨"NoneType", none⟩)
  | "cls" => pure (some ⟨← getStr o "name", none⟩)
  | "raise" =>
    let exc ← getStr o "exc"
    pure (some ⟨← getStr o "name", some fun flags s =>
      (.error (.named exc "boom"), logged s s!"buffer {flags}")⟩)
  | k => throw s!"bad bufobj {k}"

/-- `bf_releasebuffer` of the case's object: `bytearray_releasebuffer` on the counter for a
`bytearray`, nothing else for the other fixtures of `bufc_get`/`bufc_write`. -/
def relOfKind (k : String) : Nat → Option (View → St → St) := fun o =>
  if o == 1 && k == "bytearray" then some fun v s => (bytearrayReleasebuffer v s.1, s.2)
  else none

def exportsJson (k : String) (s : St) : Json := if k == "bytearray" then toJson s.1 else .null

def resultObj (err : Option PyExc) (fields : List (String × Json)) : Json :=
  Json.mkObj ((("err", match err with | none => .null | some e => errJson e)) :: fields)

def optStr : Option Int → String
  | none => "None"
  | some i => toString i

/-- The `repr` of a fixture value: an int, a str without quotes or backslashes, or `None`. -/
def reprOf : Json → Except String String
  | .null => pure "None"
  | .str s => pure s!"'{s}'"
  | j => do pure (toString (← j.getInt?))

/-- A logging dunder of `gen_act`: `{"ret": v}` or `{"raise": cls}`. -/
def actRun {α : Type} (a : Json) (ok : String → α) (s : List String) :
    Except String (Py α × List String) := do
  match a.getObjVal? "raise" with
  | .ok (.str c) => pure (.error (.named c "boom"), s)
  | _ => pure (.ok (ok (← reprOf (← field a "ret"))), s)

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "bufc_fill" =>
    let vnull ← getBool j "view_null"
    let obj ← getStr j "obj"
    let r := fillInfo (if vnull then none else some default) (if obj == "x" then some 1 else none)
      (← getInt j "buf") (← getInt j "len") (← getInt j "ro") (← getInt j "flags")
    pure <| match r with
      | .error e => resultObj (some e) [("view", .null)]
      | .ok v => resultObj none [("view", viewJson v)]
  | "bufc_get" =>
    let o ← field j "obj"
    let k ← getStr o "kind"
    let some t ← bufObj o | throw "null object"
    let (r, s) := getBuffer t (← getInt j "flags") (0, [])
    pure <| match r with
      | .error e => resultObj (some e) [("view", .null), ("exports", exportsJson k s),
          ("log", toJson s.2)]
      | .ok v => resultObj none [("view", viewJson v), ("exports", exportsJson k s),
          ("log", toJson s.2)]
  | "bufc_write" =>
    let o ← field j "obj"
    let k ← getStr o "kind"
    let t ← bufObj o
    let (r, s) := asWriteBuffer none t (← getBool j "outs") (relOfKind k) (0, [])
    pure <| match r with
      | .error e => resultObj (some e) [("res", .null), ("exports", exportsJson k s),
          ("log", toJson s.2)]
      | .ok (b, n) => resultObj none [("res", Json.arr #[bufJson b, toJson n]),
          ("exports", exportsJson k s), ("log", toJson s.2)]
  | "bufc_release" =>
    let setup ← getStr j "setup"
    let via ← getStr j "via"
    let times ← getNat j "times"
    let flags ← getInt j "flags"
    let arena : Int := 4096
    -- The view and the state after the case's setup, and the exporter's bf_releasebuffer.
    let (v, s, rel) : View × St × Option (View → St → St) ← match setup with
      | "ba" =>
        let (r, e) := bytearrayGetbuffer 1 dataAddr 3 flags 0
        match r with
        | .ok v => pure (v, (e, []), some fun v s => (bytearrayReleasebuffer v s.1, s.2))
        | .error _ => throw "setup failed"
      | "bytes" =>
        match (bytesGetbuffer (σ := St) 1 dataAddr 3 flags (0, [])).1 with
        | .ok v => pure (v, (0, []), none)
        | .error _ => throw "setup failed"
      | _ =>
        let obj := if setup == "null" then none else some 1
        let rel : Option (View → St → St) := match setup with
          | "rlog" => some fun v s => logged s s!"rel {v.len}"
          | "rraise" => some fun _ s =>
              logged (logged s "rel2")
                "unraisable IndexError: Exception ignored in __release_buffer__ of R2"
          | _ => none
        match fillInfo (some default) obj arena (← getInt j "len") (← getInt j "ro") flags with
        | .ok v => pure (v, (0, []), rel)
        | .error _ => throw "setup failed"
    let relOf : Nat → Option (View → St → St) := fun o => if o == 1 then rel else none
    let exportsOut (s : St) : Json := if setup == "ba" then toJson s.1 else .null
    let mut cur := (v, s)
    let mut steps : Array Json := #[]
    for _ in [0:times] do
      let (rc, v', s', objOut) : Json × View × St × Json := match via with
        | "direct" =>
          let (v', s') := bufferRelease relOf cur.1 cur.2
          (.null, v', s', objJson v'.obj)
        | "interp" =>
          match releaseInInterpreter 0 0 false relOf cur.1 cur.2 with
          | (rc, .ran v' s' _) => (toJson rc, v', s', objJson v'.obj)
          | (rc, .queued ..) => (toJson rc, cur.1, cur.2, "queued")
        | _ =>
          match releaseInInterpreterAndRawFree 0 0 false relOf cur.1 cur.2 with
          | (rc, .ran v' s' _) => (toJson rc, v', s', .null)
          | (rc, .queued ..) => (toJson rc, cur.1, cur.2, "queued")
      cur := (v', s')
      steps := steps.push (Json.mkObj [("rc", rc), ("obj", objOut), ("exports", exportsOut s'),
        ("log", toJson s'.2)])
    pure (Json.mkObj [("steps", Json.arr steps)])
  | "bufc_ptr" =>
    let cells ← (← (← field j "cells").getArr?).toList.mapM fun c => do
      let a ← c.getArr?
      pure ((← (a.getD 0 .null).getInt?), (← (a.getD 1 .null).getInt?))
    let mem : Int → Int := fun a => match cells.find? (·.1 == a) with
      | some (_, t) => t
      | none => 0
    let subs ← match j.getObjVal? "subs" with
      | .ok .null | .error _ => pure Ptr.null
      | .ok _ => Ptr.arr <$> ints j "subs"
    let v : View := { buf := ← getInt j "buf", ndim := ← getInt j "ndim",
                      strides := .arr (← ints j "strides"), suboffsets := subs }
    pure (Json.mkObj [("off", toJson (getPointerC mem v (← ints j "indices")))])
  | "bufc_fromc" =>
    let init ← nats j "init"
    let shape ← ints j "shape"
    let strides ← match j.getObjVal? "strides" with
      | .ok .null | .error _ => pure Ptr.null
      | .ok _ => Ptr.arr <$> ints j "strides"
    let subs ← match j.getObjVal? "subs" with
      | .ok .null | .error _ => pure Ptr.null
      | .ok _ => Ptr.arr <$> ints j "subs"
    let v : View := { buf := ← getInt j "buf", len := ← getInt j "vlen",
                      itemsize := ← getInt j "itemsize", ndim := shape.length,
                      shape := .arr shape, strides := strides, suboffsets := subs }
    let m : Mem := fun a => if 0 ≤ a ∧ a < init.length then init.getD a.toNat 0 else 0
    let order := ((← getStr j "order").toList.headD ' ')
    pure <| match fromContiguous false v (← nats j "src") (← getInt j "len") order m with
      | .error e => resultObj (some e) [("arena", .null)]
      | .ok m' => resultObj none
          [("arena", toJson ((List.range init.length).map fun (i : Nat) => m' (i : Int)))]
  | "bufc_size" =>
    let fmt := (← nats j "fmt").takeWhile (· ≠ 0)
    let imp : Py (String → Py CalcRes) ← match ← getStr j "imp" with
      | "real" => pure (.ok realCalcsize)
      | "none" => pure (.error (.named "ModuleNotFoundError"
          "import of struct halted; None in sys.modules"))
      | "noattr" => pure (.error (.named "AttributeError"
          "module 'struct' has no attribute 'calcsize'"))
      | _ =>
        let c ← field j "cust"
        match ← getStr c "kind" with
        | "ret" => let v ← getInt c "v"; pure (.ok fun _ => .ok (.int v))
        | "float" => pure (.ok fun _ => .ok .other)
        | "len" => pure (.ok fun s => .ok (.int s.length))
        | "ord0" => pure (.ok fun s => .ok (.int (if s.isEmpty then -7 else
            (s.toList.headD ' ').toNat)))
        | _ => let e ← getStr c "exc"; pure (.ok fun _ => .error (.named e "boom"))
    pure <| match sizeFromFormat imp fmt with
      | .error e => resultObj (some e) [("res", .null)]
      | .ok n => resultObj none [("res", toJson n)]
  | "bufc_slice" =>
    let op ← getStr j "op"
    let o ← field j "obj"
    let i1 ← getInt j "i1"
    let i2 ← getInt j "i2"
    let k ← getStr o "kind"
    let key (sl : SliceObj) : String := s!"{optStr sl.start} {optStr sl.stop} {optStr sl.step}"
    let slots : Option (MpSlots (List String) String) ← match k with
      | "null" => pure none
      | "int" => pure (some ⟨"int", none, none⟩)
      | "none" => pure (some ⟨"NoneType", none, none⟩)
      | "tuple" | "str" =>
        if op == "get" then throw "get on tuple/str" else pure (some ⟨k, none, none⟩)
      | _ =>
        let act (m : String) : Option Json := match o.getObjVal? m with
          | .ok .null | .error _ => none
          | .ok a => some a
        -- Each fixture is checked while parsing, so the slot functions below are total.
        let chk (m : String) : Except String Unit := do
          match act m with
          | some a => let _ ← actRun (α := Unit) a (fun _ => ()) []; pure ()
          | none => pure ()
        chk "get"; chk "set"; chk "del"
        let runAct {α : Type} (a : Json) (ok : String → α) (s : List String) :
            Py α × List String :=
          match actRun a ok s with
          | .ok r => r
          | .error _ => (.error .modelFuel, s)
        let sub : Option (SliceObj → SPy (List String) String) := (act "get").map fun a sl s =>
          runAct a id (s ++ [s!"get {key sl}"])
        let hasAss := (act "set").isSome || (act "del").isSome
        let ass : Option (SliceObj → Option String → SPy (List String) Unit) :=
          if !hasAss then none else some fun sl v s =>
            match v with
            | some val => match act "set" with
              | some a => runAct a (fun _ => ()) (s ++ [s!"set {key sl} {val}"])
              | none => (.error (.named "AttributeError" "__setitem__"), s)
            | none => match act "del" with
              | some a => runAct a (fun _ => ()) (s ++ [s!"del {key sl}"])
              | none => (.error (.named "AttributeError" "__delitem__"), s)
        pure (some ⟨← getStr o "name", sub, ass⟩)
    let out : Py Json × List String ← match op with
      | "get" =>
        let (r, s) := getSlice none slots false i1 i2 []
        pure (r.map (fun x => Json.str x), s)
      | "set" =>
        let v ← if (← getBool j "valnull") then pure none
          else some <$> reprOf (← field j "val")
        let (r, s) := setSlice none slots false i1 i2 v []
        pure (r.map (fun _ => toJson (0 : Int)), s)
      | _ =>
        let (r, s) := delSlice none slots false i1 i2 []
        pure (r.map (fun _ => toJson (0 : Int)), s)
    pure <| match out with
      | (.error e, s) => resultObj (some e) [("res", .null), ("log", toJson s)]
      | (.ok r, s) => resultObj none [("res", r), ("log", toJson s)]
  | _ => throw s!"unknown fn {fn}"

end PyLean.TypeObj.BufC.Diff
