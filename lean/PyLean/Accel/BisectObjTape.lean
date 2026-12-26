import PyLean.DiffCore
import PyLean.Accel.BisectObj

/-!
A concrete world for `BisectObj.lean`: every call of a method of a scripted object writes a line to a log and takes from a tape some
changes of lists to make, and an outcome. difftest/accel_bisect_eff.py runs Lib/bisect.py on objects with the same scripts and
compares outcomes, log and lists; `BisectObjWrong.lean` runs wrong functions in it.
-/

namespace PyLean.Accel.BisectObj.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

/-- The objects `.ref (10 + i)`; `.ref 0`, `1` and `2` are `None`, `True` and `False`. -/
inductive Kind where
  /-- A `float` of value `q / 2`, and one that is NaN. -/
  | flt (q : Int)
  | nan
  | str (s : String)
  /-- An object of value `v` whose methods are all scripted; by default it compares and adds as `v` does. -/
  | scr (v : Int)
  | list (l : List Obj)
  /-- The `insert` of the list or scripted object `r`. -/
  | ins (r : Ref)
  deriving DecidableEq, Repr

inductive Cmd where
  | append (r : Ref) (o : Obj)
  | pop (r : Ref)
  | clear (r : Ref)
  | set (r : Ref) (i : Nat) (o : Obj)
  deriving DecidableEq, Repr

inductive Res where
  | dflt
  | obj (o : Obj)
  | exc (e : PyExc)
  deriving DecidableEq, Repr

structure Out where
  cmds : List Cmd
  res : Res
  deriving DecidableEq, Repr

structure TS where
  tape : List Out
  log : List String
  objs : List Kind
  deriving DecidableEq, Repr

def TS.kind (s : TS) (r : Ref) : Option Kind := if r < 10 then none else s.objs[r - 10]?

def runCmd (s : TS) (c : Cmd) : TS :=
  let on (r : Ref) (f : List Obj → List Obj) : TS := match s.kind r with
    | some (.list l) => { s with objs := s.objs.set (r - 10) (.list (f l)) }
    | _ => s
  match c with
  | .append r o => on r (· ++ [o])
  | .pop r => on r List.dropLast
  | .clear r => on r fun _ => []
  | .set r i o => on r (·.set i o)

/-- A call of user code; `none` is the default outcome. -/
def call (line : String) : EM TS (Option Obj) := fun s =>
  let s := { s with log := line :: s.log }
  match s.tape with
  | [] => (.ok none, s)
  | o :: t =>
    let s := o.cmds.foldl runCmd { s with tape := t }
    match o.res with
    | .dflt => (.ok none, s)
    | .obj o => (.ok (some o), s)
    | .exc e => (.error e, s)

def alloc (k : Kind) : EM TS Obj := fun s => (.ok (.ref (10 + s.objs.length)), { s with objs := s.objs ++ [k] })
def boolObj (b : Bool) : Obj := if b then .ref 1 else .ref 2

def nameOf (s : TS) : Obj → String
  | .int n => toString n
  | .ref 0 => "None" | .ref 1 => "True" | .ref 2 => "False"
  | .ref r => match s.kind r with
    | some (.flt q) => s!"f{q}"
    | some .nan => "nan"
    | some (.str t) => "'" ++ t ++ "'"
    | _ => s!"#{r}"

def typeOf (s : TS) : Obj → String
  | .int _ => "int"
  | .ref 0 => "NoneType" | .ref 1 => "bool" | .ref 2 => "bool"
  | .ref r => match s.kind r with
    | some (.flt _) | some .nan => "float"
    | some (.str _) => "str"
    | some (.scr _) => "S"
    | some (.list _) => "list"
    | _ => "method"

/-- An `int` or a `bool`. -/
def intOf : Obj → Option Int
  | .int n => some n
  | .ref 1 => some 1
  | .ref 2 => some 0
  | _ => none

/-- Twice the value of a number; `none` in it is NaN. -/
def numOf (s : TS) (o : Obj) : Option (Option Int) :=
  match intOf o, o with
  | some n, _ => some (some (2 * n))
  | none, .ref r => match s.kind r with
    | some (.flt q) => some (some q)
    | some .nan => some none
    | _ => none
  | none, _ => none

def scrOf (s : TS) : Obj → Option (Ref × Int)
  | .ref r => match s.kind r with | some (.scr v) => some (r, v) | _ => none
  | _ => none

/-- What a scripted object takes another one for. -/
def valOf (s : TS) (o : Obj) : Int :=
  match o with
  | .int n => n
  | .ref 1 => 1
  | .ref r => match s.kind r with | some (.scr v) => v | some (.flt q) => q | _ => 0

def strOf (s : TS) : Obj → Option String
  | .ref r => match s.kind r with | some (.str t) => some t | _ => none
  | _ => none

/-- A scripted method with this line in the log and this default. -/
def scripted (line : String) (d : Obj) : EM TS Obj := do let r ← call line; pure (r.getD d)

def indexErr : PyExc := .indexError "cannot fit 'int' into an index-sized integer"

/-- The place of the index `i` among `n` items. -/
def place (what : String) (n : Nat) (i : Int) : Py Nat :=
  if i > ssizeMax ∨ i < ssizeMin then .error indexErr
  else
    let j := if i < 0 then i + n else i
    if 0 ≤ j ∧ j < n then .ok j.toNat else .error (.indexError (what ++ " index out of range"))

def world : World TS where
  truth r s := match s.kind r with
    | some (.scr v) => (do
        let o ← call s!"bool {r}"
        pure (if o = some (.ref 1) then true else if o = some (.ref 2) then false else decide (v ≠ 0)) : EM TS Bool) s
    | some (.flt q) => (.ok (decide (q ≠ 0)), s)
    | some (.str t) => (.ok (decide (t ≠ "")), s)
    | _ => (.ok (decide (r ≠ 0 ∧ r ≠ 2)), s)
  lt a b s := match scrOf s a, scrOf s b with
    | some (r, v), _ => scripted s!"lt {r} {nameOf s b}" (boolObj (decide (v < valOf s b))) s
    | none, some (r, v) => scripted s!"gt {r} {nameOf s a}" (boolObj (decide (v > valOf s a))) s
    | none, none => match numOf s a, numOf s b, strOf s a, strOf s b with
      | some p, some q, _, _ => (.ok (boolObj (match p, q with | some p, some q => decide (p < q) | _, _ => false)), s)
      | _, _, some p, some q => (.ok (boolObj (decide (p < q))), s)
      | _, _, _, _ => (.error (.typeError s!"'<' not supported between instances of '{typeOf s a}' and '{typeOf s b}'"), s)
  add a b s := match scrOf s a, scrOf s b with
    | some (r, v), _ => scripted s!"add {r} {nameOf s b}" (.int (v + valOf s b)) s
    | none, some (r, v) => scripted s!"radd {r} {nameOf s a}" (.int (valOf s a + v)) s
    | none, none => match intOf a, intOf b with
      | some p, some q => (.ok (.int (p + q)), s)
      | _, _ => match numOf s a, numOf s b, strOf s a, strOf s b with
        | some p, some q, _, _ => alloc (match p, q with | some p, some q => .flt (p + q) | _, _ => .nan) s
        | _, _, some p, some q => alloc (.str (p ++ q)) s
        | _, _, some _, none => (.error (.typeError s!"can only concatenate str (not \"{typeOf s b}\") to str"), s)
        | _, _, _, _ => (.error (.typeError s!"unsupported operand type(s) for +: '{typeOf s a}' and '{typeOf s b}'"), s)
  half r s := match s.kind r, intOf (.ref r) with
    | _, some n => (.ok (.int (n / 2)), s)
    | some (.scr v), _ => scripted s!"half {r}" (.int (v / 2)) s
    | some (.flt q), _ => alloc (.flt (2 * (q / 4))) s
    | some .nan, _ => alloc .nan s
    | _, _ => (.error (.typeError s!"unsupported operand type(s) for //: '{typeOf s (.ref r)}' and 'int'"), s)
  len a s := match a with
    | .int _ => (.error (.typeError "object of type 'int' has no len()"), s)
    | .ref r => match s.kind r with
      | some (.list l) => (.ok (.int l.length), s)
      | some (.str t) => (.ok (.int t.length), s)
      | some (.scr _) => (do
        match ← call s!"len {r}" with
        | some (.int n) => pure (.int (if 0 ≤ n ∧ n < 1000 then n else 3))
        | _ => pure (.int 3) : EM TS Obj) s
      | _ => (.error (.typeError s!"object of type '{typeOf s a}' has no len()"), s)
  getitem a i s :=
    let bad := .error (.typeError s!"'{typeOf s a}' object is not subscriptable")
    match a with
    | .int _ => (bad, s)
    | .ref r => match s.kind r, intOf i with
      | some (.list l), some n => (place "list" l.length n |>.map fun j => l.getD j none', s)
      | some (.list _), none => (.error (.typeError s!"list indices must be integers or slices, not {typeOf s i}"), s)
      | some (.str t), some n => match place "string" t.length n with
        | .ok j => alloc (.str (String.singleton (t.toList.getD j ' '))) s
        | .error e => (.error e, s)
      | some (.str _), none => (.error (.typeError s!"string indices must be integers, not '{typeOf s i}'"), s)
      | some (.scr _), _ => scripted s!"item {r} {nameOf s i}" i s
      | _, _ => (bad, s)
  call f v s := match scrOf s f with
    | some (r, _) => scripted s!"call {r} {nameOf s v}" v s
    | none => (.error (.typeError s!"'{typeOf s f}' object is not callable"), s)
  getInsert a s := match a with
    | .int _ => (.error (.named "AttributeError" "'int' object has no attribute 'insert'"), s)
    | .ref r => match s.kind r with
      | some (.list _) => alloc (.ins r) s
      | some (.scr _) => (do
        match ← call s!"insert {r}" with
        | some o => pure o
        | none => alloc (.ins r) : EM TS Obj) s
      | _ => (.error (.named "AttributeError" s!"'{typeOf s a}' object has no attribute 'insert'"), s)
  callInsert f i x s :=
    let bad := .error (.typeError s!"'{typeOf s f}' object is not callable")
    match f with
    | .int _ => (bad, s)
    | .ref q => match s.kind q with
      | some (.scr _) => scripted s!"call2 {q} {nameOf s i} {nameOf s x}" none' s
      | some (.ins r) => match s.kind r, intOf i with
        | some (.list l), some n =>
          if n > ssizeMax ∨ n < ssizeMin then (.error (.overflowError "Python int too large to convert to C ssize_t"), s)
          else
            let j := if n < 0 then max (n + l.length) 0 else min n l.length
            (.ok none', { s with objs := s.objs.set (r - 10) (.list (l.insertIdx j.toNat x)) })
        | some (.list _), none => (.error (.typeError s!"'{typeOf s i}' object cannot be interpreted as an integer"), s)
        | _, _ => scripted s!"inserts {r} {nameOf s i} {nameOf s x}" none' s
      | _ => (bad, s)

/-! ### Difftest -/

open Lean PyLean.Diff

/-- A number is an `int`; `["r", n]` is a `.ref`. -/
def decObj (j : Json) : Except String Obj :=
  match j with
  | .arr #[_, r] => Obj.ref <$> r.getNat?
  | j => Obj.int <$> j.getInt?

def decKind (j : Json) : Except String Kind := do
  let a ← j.getArr?
  let x := a.getD 1 .null
  match ← (a.getD 0 .null).getStr? with
  | "flt" => .flt <$> x.getInt?
  | "nan" => return .nan
  | "str" => .str <$> x.getStr?
  | "scr" => .scr <$> x.getInt?
  | "list" => return .list (← (← x.getArr?).toList.mapM decObj)
  | k => throw s!"unknown kind {k}"

def excOf (c m : String) : PyExc :=
  match c with
  | "ValueError" => .valueError m
  | "TypeError" => .typeError m
  | "IndexError" => .indexError m
  | "StopIteration" => .stopIteration
  | c => .named c m

def decOut (j : Json) : Except String Out := do
  let a ← j.getArr?
  let cmds ← (← (a.getD 0 .null).getArr?).toList.mapM fun c => do
    let c ← c.getArr?
    let r ← (c.getD 1 .null).getNat?
    match ← (c.getD 0 .null).getStr? with
    | "append" => return Cmd.append r (← decObj (c.getD 2 .null))
    | "pop" => return Cmd.pop r
    | "clear" => return Cmd.clear r
    | _ => return Cmd.set r (← (c.getD 2 .null).getNat?) (← decObj (c.getD 3 .null))
  let r ← (a.getD 1 .null).getArr?
  let v := r.getD 1 .null
  let res ← match ← (r.getD 0 .null).getStr? with
    | "d" => pure Res.dflt
    | "o" => Res.obj <$> decObj v
    | c => do pure (.exc (excOf c (← v.getStr?)))
  return ⟨cmds, res⟩

def runEff (j : Json) : Except String Json := do
  let kinds ← (← (← field j "objs").getArr?).toList.mapM decKind
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let args ← (← (← field j "args").getArr?).toList.mapM decObj
  let x (i : Nat) : Obj := args.getD i none'
  let s : TS := ⟨tape, [], kinds⟩
  let fuel := 1000
  let enc (r : Py Obj × TS) : Json :=
    let out := match r.1 with
      | .ok o => Json.mkObj [("ok", nameOf r.2 o)]
      | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
    let lists := (r.2.objs.take kinds.length).map fun k => match k with
      | .list l => toJson (l.map (nameOf r.2))
      | _ => .null
    Json.mkObj [("ok", Json.arr #[out, toJson r.2.log.reverse, toJson lists])]
  let unit (m : EM TS Unit) : EM TS Obj := do m; pure none'
  let run (f : World TS → Nat → Obj → Obj → Obj → Obj → Obj → EM TS Obj) : Json :=
    enc (f world fuel (x 0) (x 1) (x 2) (x 3) (x 4) s)
  match ← (← field j "op").getStr? with
  | "bisect_right" => return run bisectRightE
  | "bisect_left" => return run bisectLeftE
  | "insort_right" => return run fun W n a x lo hi key => unit (insortRightE W n a x lo hi key)
  | "insort_left" => return run fun W n a x lo hi key => unit (insortLeftE W n a x lo hi key)
  | o => throw s!"unknown op {o}"

end PyLean.Accel.BisectObj.Tape
