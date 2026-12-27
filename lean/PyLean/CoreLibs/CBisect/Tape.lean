import PyLean.CoreLibs.CBisect.Model

/-!
A concrete world for `Model.lean`: that of `Accel/BisectObjTape.lean`, whose scripted objects write a line to a log for each call and take
its outcome from a tape, with `NotImplemented` (`.ref 3`), an empty `dict` (`.ref 4`), `__index__` and the slots of the C code.
difftest/corelibs_cbisect_diff.py runs `_bisect` on objects with the same scripts; `Wrong.lean` runs wrong functions here.
-/

namespace PyLean.CoreLibs.CBisect.Tape

open PyLean PyLean.Accel.BisectObj PyLean.Accel.BisectObj.Tape
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

def dict' : Obj := .ref 4

def typeOfC (s : TS) : Obj → String
  | .ref 3 => "NotImplementedType"
  | .ref 4 => "dict"
  | o => typeOf s o

def special (o : Obj) : Bool := o = notImpl || o = dict'

/-- `b.__gt__(a)`, the second half of `a < b`. -/
def reflected (a b : Obj) : EM TS Obj := fun s =>
  let no := .error (.typeError s!"'<' not supported between instances of '{typeOfC s a}' and '{typeOfC s b}'")
  match scrOf s b with
  | some (r, v) => (do
    let o ← scripted s!"gt {r} {nameOf s a}" (boolObj (decide (v > valOf s a)))
    if o = notImpl then fun s => (no, s) else pure o : EM TS Obj) s
  | none => (no, s)

/-- `long_richcompare`, `float_richcompare`, `PyUnicode_RichCompare`, or `NotImplemented`. -/
def plainLt (s : TS) (a b : Obj) : Obj :=
  match numOf s a, numOf s b, strOf s a, strOf s b with
  | some p, some q, _, _ => boolObj (match p, q with | some p, some q => decide (p < q) | _, _ => false)
  | _, _, some p, some q => boolObj (decide (p < q))
  | _, _, _, _ => notImpl

/-- `type(a).__lt__(a, b)`. -/
def slotLt (a b : Obj) : EM TS Obj := fun s =>
  match scrOf s a with
  | some (r, v) => scripted s!"lt {r} {nameOf s b}" (boolObj (decide (v < valOf s b))) s
  | none => (.ok (plainLt s a b), s)

def pyWorld : World TS where
  truth r s :=
    if r = 3 then (.error (.typeError "NotImplemented should not be used in a boolean context"), s)
    else if r = 4 then (.ok false, s) else world.truth r s
  lt a b := do
    let o ← slotLt a b
    if o = notImpl then reflected a b else pure o
  add := world.add
  half := world.half
  len a s := if a = dict' then (.ok (.int 0), s) else world.len a s
  getitem := world.getitem
  call f v s := if special f then (.error (.typeError s!"'{typeOfC s f}' object is not callable"), s) else world.call f v s
  getInsert a s := if special a then (.error (.named "AttributeError" s!"'{typeOfC s a}' object has no attribute 'insert'"), s)
    else world.getInsert a s
  callInsert f i x s := if special f then (.error (.typeError s!"'{typeOfC s f}' object is not callable"), s) else world.callInsert f i x s

def cworld : CWorld TS := { pyWorld with
  index := fun r s => match s.kind r, r with
    | some (.scr v), _ => (do
      match ← call s!"index {r}" with
      | some (.int n) => pure n
      | _ => pure v : EM TS Int) s
    | _, 1 => (.ok 1, s)
    | _, 2 => (.ok 0, s)
    | _, _ => (.error (.typeError s!"'{typeOfC s (.ref r)}' object cannot be interpreted as an integer"), s)
  isIndex := fun r s => r = 1 || r = 2 || (scrOf s (.ref r)).isSome
  tpName := fun o s => typeOfC s o
  size := fun o s =>
    if o = dict' then (.error (.typeError "dict is not a sequence"), s)
    else if o = notImpl then (.error (.typeError s!"object of type '{typeOfC s o}' has no len()"), s)
    else match world.len o s with
      | (.ok (.int n), s) => (.ok n.toNat, s)
      | (.ok _, s) => (.ok 0, s)
      | (.error e, s) => (.error e, s)
  sqItem := fun o s => match o with
    | .int _ => none
    | .ref r => match s.kind r with
      | some (.list _) => some 1
      | some (.str _) => some 2
      | some (.scr _) => some 3
      | _ => none
  hasSubscript := fun o _ => o = dict'
  item := fun _ o i => world.getitem o (.int i)
  tp := fun o s => match o with
    | .int _ => 1
    | .ref r => if r = 0 then 7 else if r < 3 then 2 else if r < 10 then r + 5 else match s.kind r with
      | some (.flt _) | some .nan => 3
      | some (.str _) => 4
      | some (.scr _) => 5
      | some (.list _) => 6
      | _ => 10
  richcompare := fun t _ => some t
  compare := fun _ a b => slotLt a b
  callable := fun o s => (scrOf s o).isSome || (match o with
    | .int _ => false
    | .ref r => match s.kind r with | some (.ins _) => true | _ => false)
  isList := fun o s => match o with
    | .int _ => false
    | .ref r => match s.kind r with | some (.list _) => true | _ => false
  listInsert := fun o i x s => match o with
    | .int _ => (.ok (), s)
    | .ref r => match s.kind r with
      | some (.list l) => (.ok (), { s with objs := s.objs.set (r - 10) (.list (l.insertIdx (min i.toNat l.length) x)) })
      | _ => (.ok (), s) }

/-! ### Difftest -/

open Lean PyLean.Diff

def run (j : Json) : Except String Json := do
  let kinds ← (← (← field j "objs").getArr?).toList.mapM decKind
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let args ← (← (← field j "args").getArr?).toList.mapM decObj
  let x (i : Nat) : Obj := args.getD i none'
  let s : TS := ⟨tape, [], kinds⟩
  let enc (r : Py Obj × TS) : Json :=
    let out := match r.1 with
      | .ok o => Json.mkObj [("ok", nameOf r.2 o)]
      | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
    let lists := (r.2.objs.take kinds.length).map fun k => match k with
      | .list l => toJson (l.map (nameOf r.2))
      | _ => .null
    Json.mkObj [("ok", Json.arr #[out, toJson r.2.log.reverse, toJson lists])]
  let unit (m : EM TS Unit) : EM TS Obj := do m; pure none'
  match ← (← field j "op").getStr? with
  | "bisect_right" => return enc (bisectC cworld .right (x 0) (x 1) (x 2) (x 3) (x 4) s)
  | "bisect_left" => return enc (bisectC cworld .left (x 0) (x 1) (x 2) (x 3) (x 4) s)
  | "insort_right" => return enc (unit (insortC cworld .right (x 0) (x 1) (x 2) (x 3) (x 4)) s)
  | "insort_left" => return enc (unit (insortC cworld .left (x 0) (x 1) (x 2) (x 3) (x 4)) s)
  | o => throw s!"unknown op {o}"

end PyLean.CoreLibs.CBisect.Tape
