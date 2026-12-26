import PyLean.DiffCore
import PyLean.RangeSlice.SliceEff

/-!
A concrete world for `SliceEff.lean`: every call of user code writes a line to a log and takes its outcome from a tape.
difftest/rangeslice_eff.py builds Python objects with the same scripts and compares outcomes and logs;
`SliceEffWrong.lean` runs wrong functions in it.
-/

namespace PyLean.RangeSlice.SliceEff.Tape

open PyLean PyLean.BytesObj.Seq
open PyLean.CoreLibs.Functools.Eff (Ref EM)

/-- What a call of user code gives: an `int`, one of a subclass, a `bool`, a `str`, or an exception. -/
inductive Out where
  | int (v : Int)
  | sub (v : Int)
  | bool (b : Bool)
  | str
  | exc (e : PyExc)
  deriving DecidableEq, Repr

inductive Kind where
  | none
  | int (v : Int)
  /-- an instance of a subclass of `int` -/
  | sub (v : Int)
  /-- an object with `__index__`, `__hash__` and all six comparisons -/
  | obj
  /-- the same without `__index__` -/
  | plain
  | slice (s : SliceOf Ref)
  deriving DecidableEq, Repr

structure TS where
  tape : List Out
  log : List String
  deriving DecidableEq, Repr

def call (line : String) : TS → Out × TS := fun s =>
  match s.tape with
  | [] => (.int 1, { s with log := line :: s.log })
  | x :: t => (x, { tape := t, log := line :: s.log })

def kindOf (kinds : List Kind) (o : Ref) : Kind := if o = 0 then .none else kinds.getD (o - 1) .plain

def Kind.int? : Kind → Option Int
  | .int v | .sub v => some v
  | _ => Option.none

def Kind.typeName : Kind → String
  | .none => "NoneType"
  | .int _ => "int"
  | .sub _ => "IntSub"
  | .obj => "Obj"
  | .plain => "Plain"
  | .slice _ => "slice"

def Kind.user : Kind → Bool
  | .obj | .plain => true
  | _ => false

def Op.name : Op → String
  | .lt => "lt" | .le => "le" | .eq => "eq" | .ne => "ne" | .gt => "gt" | .ge => "ge"

def Op.sym : Op → String
  | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!=" | .gt => ">" | .ge => ">="

def Op.swapped : Op → Op
  | .lt => .gt | .le => .ge | .eq => .eq | .ne => .ne | .gt => .lt | .ge => .le

def Op.onInt : Op → Int → Int → Bool
  | .lt, a, b => decide (a < b) | .le, a, b => decide (a ≤ b) | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b) | .gt, a, b => decide (a > b) | .ge, a, b => decide (a ≥ b)

def truRef : Ref := 900000
def flsRef : Ref := 900001
def niRef : Ref := 900002
/-- The `k`-th object that comparisons give, with a `__bool__` of its own. -/
def resRef (k : Nat) : Ref := 1000000 + k
def boolRef (b : Bool) : Ref := if b then truRef else flsRef

/-- `hash` of an `int`, Objects/longobject.c: modulo `2 ** 61 - 1` with the sign kept, and -2 for -1. -/
def intHash (n : Int) : Int :=
  let h := if 0 ≤ n then n % (2 ^ 61 - 1) else -((-n) % (2 ^ 61 - 1))
  if h = -1 then -2 else h

theorem intHash_range (n : Int) : -(2 ^ 63) ≤ intHash n ∧ intHash n < 2 ^ 63 ∧ intHash n ≠ -1 := by
  unfold intHash
  simp only
  split <;> split <;> omega

/-- The hash of an object whose `__hash__` returns `n`: `slot_tp_hash`, Objects/typeobject.c. -/
def slotHash (n : Int) : Int :=
  if -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 then (if n = -1 then -2 else n) else intHash n

theorem slotHash_range (n : Int) : -(2 ^ 63) ≤ slotHash n ∧ slotHash n < 2 ^ 63 ∧ slotHash n ≠ -1 := by
  have := intHash_range n
  unfold slotHash
  split
  · split <;> omega
  · exact this

def richT (kinds : List Kind) (op : Op) (x y : Ref) : EM TS Ref := fun s =>
  let user (line : String) : Py Ref × TS :=
    match call line s with
    | (.exc e, s) => (.error e, s)
    | (.bool b, s) => (.ok (boolRef b), s)
    | (.int k, s) | (.sub k, s) => (.ok (resRef k.natAbs), s)
    | (.str, s) => (.ok (resRef 0), s)
  let a := kindOf kinds x
  let b := kindOf kinds y
  let other := if a.user && b.user then toString y else "-"
  if a.user then user s!"{Op.name op} {x} {other}"
  else if b.user then user s!"{Op.name (Op.swapped op)} {y} {other}"
  else
    match a.int?, b.int? with
    | some m, some n => (.ok (boolRef (Op.onInt op m n)), s)
    | m, n =>
      match op with
      | .eq => (.ok (boolRef (decide (m = none ∧ n = none))), s)
      | .ne => (.ok (boolRef (decide (¬(m = none ∧ n = none)))), s)
      | op => (.error (.typeError
          s!"'{Op.sym op}' not supported between instances of '{a.typeName}' and '{b.typeName}'"), s)

def world (kinds : List Kind) (werr : Bool) : World TS where
  none := 0
  tru := truRef
  fls := flsRef
  notImplemented := niRef
  slice? o := match kindOf kinds o with | .slice s => some s | _ => none
  int? o := (kindOf kinds o).int?
  hasIndex o _ := match kindOf kinds o with | .int _ | .sub _ | .obj => true | _ => false
  typeName o _ := (kindOf kinds o).typeName
  index o s :=
    match call s!"index {o}" s with
    | (.exc e, s) => (.error e, s)
    | (.int v, s) => (.ok (.exact v), s)
    | (.sub v, s) => (.ok (.sub v "IntSub"), s)
    | (.bool b, s) => (.ok (.sub (if b then 1 else 0) "bool"), s)
    | (.str, s) => (.ok (.other "str"), s)
  warn text s :=
    if werr then (.error (.named "DeprecationWarning" text), s)
    else
      match call s!"warn {text}" s with
      | (.exc e, s) => (.error e, s)
      | (_, s) => (.ok (), s)
  rich := richT kinds
  truth o s :=
    if o = truRef then (.ok true, s)
    else if o = flsRef then (.ok false, s)
    else
      match call s!"bool {o - 1000000}" s with
      | (.exc e, s) => (.error e, s)
      | (.bool b, s) => (.ok b, s)
      | (.int v, s) => (.ok (decide (v ≠ 0)), s)
      | (_, s) => (.ok true, s)
  hash o s :=
    match kindOf kinds o with
    | .none => (.ok 4238894112, s)
    | .int v | .sub v => (.ok (intHash v), s)
    | _ =>
      match call s!"hash {o}" s with
      | (.exc e, s) => (.error e, s)
      | (.int v, s) | (.sub v, s) => (.ok (slotHash v), s)
      | (.bool b, s) => (.ok (if b then 1 else 0), s)
      | (.str, s) => (.ok 7, s)
  int_none := rfl
  int_index := by
    intro o v _ h
    cases hk : kindOf kinds o <;> simp only [hk, Kind.int?] at h <;> first | rfl | cases h
  truth_tru _ := rfl
  truth_fls _ := rfl
  hash_range := by
    intro o s v s' h
    split at h
    · cases h; decide
    · cases h; exact intHash_range _
    · cases h; exact intHash_range _
    · split at h
      · cases h
      · cases h; exact slotHash_range _
      · cases h; exact slotHash_range _
      · rename_i b _ _; cases h; cases b <;> decide
      · cases h; decide

/-! ### Difftest -/

open Lean PyLean.Diff

def decOut (j : Json) : Except String Out := do
  let a ← j.getArr?
  let v := a.getD 1 .null
  match ← (a.getD 0 .null).getStr? with
  | "v" => return .int (← v.getInt?)
  | "s" => return .sub (← v.getInt?)
  | "b" => return .bool (← v.getBool?)
  | "o" => return .str
  | c =>
    let m ← v.getStr?
    return .exc (match c with
      | "ValueError" => .valueError m
      | "TypeError" => .typeError m
      | c => .named c m)

def decKind (j : Json) : Except String Kind := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "int" => return .int (← (a.getD 1 .null).getInt?)
  | "sub" => return .sub (← (a.getD 1 .null).getInt?)
  | "obj" => return .obj
  | "plain" => return .plain
  | k => throw s!"unknown kind {k}"

def refs (j : Json) (key : String) : Except String (SliceOf Ref) := do
  let a ← (← field j key).getArr?
  return ⟨← (a.getD 0 .null).getNat?, ← (a.getD 1 .null).getNat?, ← (a.getD 2 .null).getNat?⟩

def encRef (o : Ref) : Json :=
  if o = truRef then toJson true else if o = flsRef then toJson false
  else if o = niRef then toJson "NotImplemented" else Json.arr #["res", toJson (o - 1000000)]

def encO : Option Int → Json
  | none => .null
  | some v => toJson v

def decOp : String → Op
  | "lt" => .lt | "le" => .le | "eq" => .eq | "ne" => .ne | "gt" => .gt | _ => .ge

def runEff (j : Json) : Except String Json := do
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let kinds ← (← (← field j "kinds").getArr?).toList.mapM decKind
  let a ← refs j "s"
  let kinds := kinds ++ [.slice a]
  let v := kinds.length
  let out {α : Type} (enc : α → Json) (f : World TS → EM TS α) (kinds : List Kind := kinds) : Except String Json := do
    let r := f (world kinds (← getBool j "werr")) ⟨tape, []⟩
    return Json.mkObj [("ok", Json.arr #[encPy enc r.1, toJson r.2.log.reverse])]
  match ← getStr j "op" with
  | "indices" =>
    let len ← getNat j "len"
    out (fun t : Int × Int × Int => Json.arr #[toJson t.1, toJson t.2.1, toJson t.2.2]) fun W => indicesE W a len
  | "hash" => out toJson fun W => hashE W a
  | "getindices" =>
    let r := getIndicesC (world kinds false) a (← getInt j "n")
    return Json.mkObj [("ok", Json.arr #[toJson r.ret, (match r.exc with
      | none => .null
      | some e => toJson [e.className, e.message]), encO r.start, encO r.stop, encO r.step])]
  | "rich" =>
    let op := decOp (← getStr j "cmp")
    match ← getStr j "how" with
    | "same" => out encRef fun W => richcompareE W v v op
    | "other" =>
      let w ← getNat j "w"
      out encRef fun W => richcompareE W v w op
    | _ =>
      let b ← refs j "t"
      out encRef (fun W => richcompareE W v (v + 1) op) (kinds ++ [.slice b])
  | o => throw s!"unknown op {o}"

end PyLean.RangeSlice.SliceEff.Tape
