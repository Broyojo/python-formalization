import PyLean.PyIO.StringStateProps
import PyLean.PyIO.IOProto

/-!
The C `io.StringIO` (`Modules/_io/stringio.c`, CPython 3.15.2) called with arbitrary objects: the argument converters of `read`,
`seek` and `truncate`, the two arguments of `__init__`, `write` of an object that is no `str`, `__next__` of a subclass with a
`readline` of its own, `readable`, `writable`, `seekable`, and the pickling pair with the instance dict.

The stream itself is `SX.St` (`PyIO/StringState.lean`): the accumulating and realized states, the capacity, the `ok` flag and the
allocation oracle. Python code that a call runs (an `__index__`, an overriding `readline`) is a list of the actions `SX.HOp` that it
performs on the same stream, each in its own `try`/`except Exception`, and then what it returns or raises. What it does to other
objects is not modelled, and it uses no other method of the stream: a stated limit.

`SLY` below is what these calls are said to do, on a list of code points with a position.
-/

namespace PyLean.PyIO

open PyLean

namespace SXY

open SX
open IOProto (cut200)

/-! ## Arguments -/

/-- What `__index__` does in the end. -/
inductive IRetY where
  | val (v : Int)
  | raise (e : PyExc)
  /-- a result that is no `int`, with its `%T` name -/
  | nonInt (typeT : String)
  deriving Repr, DecidableEq

/-- An argument given to a converter; `tp` is `tp_name` and `typeT` the `%T` name of its type. An `__index__` that returns an instance
of a strict subclass of `int` (a `DeprecationWarning`, Objects/abstract.c:1439-1447) is left out, as in `SX.SArg`. -/
inductive IArg where
  | none
  /-- an `int`, or an instance of a subclass, `bool` included -/
  | int (tp : String) (v : Int)
  | noIndex (tp : String)
  | index (tp typeT : String) (hook : List HOp) (ret : IRetY)
  deriving Repr, DecidableEq

/-- An instance dict: which object it is, and its items with the keys and values as numbers. 0 is the dict that the stream makes. -/
structure Dict where
  id : Nat
  items : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- An object where a `str` is wanted, or an item of a state tuple. `fail = some (n, e)`: `PyDict_Update` from this dict raises `e`
(an `__eq__` of a key does) when `n` items are in. -/
inductive Itm where
  | none
  | str (s : List Nat)
  | int (tp : String) (v : Int)
  | dict (tp : String) (d : Dict) (fail : Option (Nat × PyExc))
  | other (tp : String)
  deriving Repr, DecidableEq

/-- The text of a `str`. -/
def Itm.text : Itm → List Nat
  | .str s => s
  | _ => []

def Itm.tp : Itm → String
  | .none => "NoneType"
  | .str _ => "str"
  | .int t _ | .dict t _ _ | .other t => t

/-- The argument of `__setstate__`: an instance of `tuple` or of a subclass, or anything else. -/
inductive StateArg where
  | tuple (tp : String) (items : List Itm)
  | obj (tp : String)
  deriving Repr, DecidableEq

def StateArg.tp : StateArg → String
  | .tuple t _ | .obj t => t

/-- What a `readline` that is not the built-in one does after its actions. -/
inductive LRet where
  /-- it returns a `str` (a subclass included) -/
  | str (s : List Nat)
  /-- it returns `super().readline()`, or raises what that raises -/
  | super
  | raise (e : PyExc)
  /-- it returns an object of another type -/
  | other (tp : String)
  deriving Repr, DecidableEq

inductive YOp where
  /-- the operations of `PyIO/StringState.lean`; its `.next` finds the built-in `readline` -/
  | base (o : XOp)
  /-- `__init__(value, newline)`; `none` is an argument left out -/
  | init (value newline : Option Itm)
  | read (size : IArg)
  | seek (pos : IArg) (whence : Option IArg)
  | truncate (pos : IArg)
  /-- `write` of an object that is no `str` -/
  | writeObj (tp : String)
  /-- `__next__` where looking up `readline` on the instance finds something else than the built-in method -/
  | next (hook : List HOp) (ret : LRet)
  | readable | writable | seekable
  /-- `s.k = v` for an attribute that only the instance dict can hold -/
  | setattr (k v : Nat)
  /-- `s.__dict__` -/
  | vars
  | getstate
  | setstate (state : StateArg)
  deriving Repr, DecidableEq

/-- A result: a value, the 4-tuple of `__getstate__`, or a dict. -/
inductive YVal where
  | val (v : Val)
  | state (text : List Nat) (newline : Option (List Nat)) (pos : Int) (dict : Option (List (Nat × Nat)))
  | dict (d : Dict)
  deriving Repr, DecidableEq

/-- `*d = PyDict_SetItem(d, k, v)`: a key keeps its place. -/
def setItem (l : List (Nat × Nat)) (kv : Nat × Nat) : List (Nat × Nat) :=
  match l with
  | [] => [kv]
  | (k, v) :: r => if k = kv.1 then (k, kv.2) :: r else (k, v) :: setItem r kv

/-- `PyDict_Update(self->dict, dict)`: nothing for the same dict; else the items in order, up to the one that raises. -/
def dictUpdate (d new : Dict) (fail : Option (Nat × PyExc)) : Dict × Py Unit :=
  if d.id = new.id then (d, .ok ()) else
  match fail with
  | some (n, e) =>
    if n < new.items.length then ({ d with items := (new.items.take n).foldl setItem d.items }, .error e)
    else ({ d with items := new.items.foldl setItem d.items }, .ok ())
  | none => ({ d with items := new.items.foldl setItem d.items }, .ok ())

/-! ## The C side -/

/-- A `stringio` with the name of its type (`Py_TYPE(self)->tp_name`) and `self->dict`. -/
structure Y where
  x : St
  tp : String
  dict : Option Dict

/-- `_PyNumber_Index`, Objects/abstract.c:1410-1449. -/
def numberIndex (A : Alloc) (x : St) : IArg → St × Py Int
  | .int _ v => (x, .ok v)
  | .none => (x, .error (.typeError "'NoneType' object cannot be interpreted as an integer"))
  | .noIndex t => (x, .error (.typeError s!"'{cut200 t}' object cannot be interpreted as an integer"))
  | .index _ tt hook ret =>
    let x := runHook A x hook
    match ret with
    | .raise e => (x, .error e)
    | .nonInt r => (x, .error (.typeError s!"{tt}.__index__() must return an int, not {r}"))
    | .val v => (x, .ok v)

/-- A converter: `_PyNumber_Index`, then a range test on the exact `int`. -/
def convert (conv : Int → Py Int) (A : Alloc) (x : St) (a : IArg) : St × Py Int :=
  match numberIndex A x a with
  | (x, .error e) => (x, .error e)
  | (x, .ok v) => (x, conv v)

/-- The message of `PyNumber_AsSsize_t(obj, PyExc_OverflowError)` names the type of the argument, abstract.c:1505-1509. -/
def fitSsize (tp : String) (v : Int) : Py Int :=
  if InSsize v then .ok v else .error (.overflowError s!"cannot fit '{cut200 tp}' into an index-sized integer")

/-- `_Py_convert_optional_to_ssize_t`, Python/modsupport.c:15-35, on a variable that holds -1. -/
def convOpt (A : Alloc) (x : St) : IArg → St × Py Int
  | .none => (x, .ok (-1))
  | .noIndex t => (x, .error (.typeError s!"argument should be integer or None, not '{cut200 t}'"))
  | .int t v => convert (fitSsize t) A x (.int t v)
  | .index t tt hook ret => convert (fitSsize t) A x (.index t tt hook ret)

/-- `_io_StringIO___init___impl`, stringio.c:684-792, on any two objects: the type of `newline` (:696-702), its text
(:703-705, :708-715), the type of `value` (:716-721), and only then the stream is touched (:723-791, `SX.init`, whose own
tests of the text of `newline` pass again). A `newline` left out is `"\n"` (:688), a `value` left out is none (:763-766). -/
def initY (A : Alloc) (x : St) (value newline : Option Itm) : St × Py Val :=
  let body (nl : Option (List Nat)) : St × Py Val :=
    match newlineCStr nl with
    | .error e => (x, .error e)
    | .ok cstr =>
      if badNewline cstr then (x, .error (illegalNewline (nl.getD []))) else
      match value with
      | .none | some .none => SX.init A x .none nl
      | some (.str s) => SX.init A x (some s) nl
      | some v => (x, .error (.typeError s!"initial_value must be str or None, not {cut200 v.tp}"))
  match newline with
  | .none => body (some [10])
  | some .none => body .none
  | some (.str s) => body (some s)
  | some v => (x, .error (.typeError s!"newline must be str or None, not {cut200 v.tp}"))

/-- `CHECK_INITIALIZED` and `CHECK_CLOSED`, stringio.c:57-69. -/
def checked {α : Type} (x : St) (k : St × Py α) : St × Py α :=
  if !x.ok then (x, .error uninitErr) else if x.closed then (x, .error SC.closedErr) else k

/-- `_io_StringIO_truncate_impl` from the size on, stringio.c:476-490. -/
def truncRest (A : Alloc) (x : St) (size : Int) : St × Py Val :=
  if size < 0 then (x, .error (.valueError s!"negative pos value {size}")) else
  if size < x.size then
    match realize A x with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) =>
      match resizeBuffer A x size.toNat with
      | (x, .error e) => (x, .error e)
      | (x, .ok ()) => ({ x with size := size.toNat }, .ok (.int size))
  else (x, .ok (.int size))

/-- `_io_StringIO_truncate_impl`, stringio.c:461-491: the checks (:464-465) come before the conversion (:472), and nothing looks at
the flags again. -/
def truncateY (A : Alloc) (x : St) (a : IArg) : St × Py Val :=
  checked x <|
    match a with
    | .none => truncRest A x x.pos
    | a =>
      match convert asLong A x a with
      | (x, .error e) => (x, .error e)
      | (x, .ok size) => truncRest A x size

/-- The end of `stringio_iternext`, stringio.c:435-444. -/
def endOfNext (x : St) : Py Val → St × Py Val
  | .error e => (x, .error e)
  | .ok v => if v.strOf = [] then (x, .error .stopIteration) else (x, .ok v)

/-- `stringio_iternext`, stringio.c:410-445, where `readline` is overridden: the exact type never looks (:419-421), any other type
calls what it finds (:425), on the realized stream. -/
def nextY (A : Alloc) (x : St) (hook : List HOp) (ret : LRet) : St × Py Val :=
  checked x <|
    match realize A x with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) =>
      if x.exact then
        let r := readlineRaw A x (-1)
        endOfNext r.1 r.2
      else
        let x := runHook A x hook
        match ret with
        | .str s => endOfNext x (.ok (.str s))
        | .super =>
          let r := SX.readline (runHook A) A x .none
          endOfNext r.1 r.2
        | .raise e => endOfNext x (.error e)
        -- :426-432
        | .other t => (x, .error (osError s!"readline() should have returned a str object, not '{cut200 t}'"))

/-- `_io_StringIO___getstate___impl`, stringio.c:863-888: `getvalue` with its two checks (:866-871), a copy of the dict or `None`
(:872-881), the tuple (:883-885). -/
def getstateY (A : Alloc) (y : Y) : Y × Py YVal :=
  match SX.step A y.x .getvalue with
  | (x, .error e) => ({ y with x := x }, .error e)
  | (x, .ok v) =>
    if A .obj then ({ y with x := x }, .error memoryError) else
    ({ y with x := x }, .ok (.state v.strOf x.cfg.readnl x.pos (y.dict.map (·.items))))

/-- The dict part of `__setstate__`, stringio.c:978-996. -/
def setDictY (y : Y) : Itm → Y × Py YVal
  | .none => (y, .ok (.val .none))
  | .dict _ d fail =>
    match y.dict with
    | some old =>
      match dictUpdate old d fail with
      | (d, .error e) => ({ y with dict := some d }, .error e)
      | (d, .ok ()) => ({ y with dict := some d }, .ok (.val .none))
    | .none => ({ y with dict := some d }, .ok (.val .none))
  | v => (y, .error (.typeError s!"fourth item of state should be a dict, got a {cut200 v.tp}"))

/-- The text of the state in place of the one that `__init__` wrote, stringio.c:936-956: a copy of the `str` (:939), the resize (:944),
`memcpy` and the size (:948-950), or size 0 (:954). -/
def replaceText (A : Alloc) (x : St) : Itm → St × Py Unit
  | .str s =>
    if A (.buf ((s.length + 1) * 4)) then (x, .error memoryError) else
    match resizeBuffer A x s.length with
    | (x, .error e) => (x, .error e)
    | (x, .ok ()) => ({ x with buf := fun i => if i < s.length then s[i]? else x.buf i, size := s.length }, .ok ())
  | _ => ({ x with size := 0 }, .ok ())

/-- `_io_StringIO___setstate___impl`, stringio.c:899-999. No `CHECK_INITIALIZED`. -/
def setstateY (A : Alloc) (y : Y) (s : StateArg) : Y × Py YVal :=
  -- :908
  if y.x.closed then (y, .error SC.closedErr) else
  let bad : Y × Py YVal :=
    (y, .error (.typeError s!"{cut200 y.tp}.__setstate__ argument should be 4-tuple, got {cut200 s.tp}"))
  match s with
  | .tuple _ (i0 :: i1 :: i2 :: i3 :: _) =>
    -- :921-928
    match initY A y.x (some i0) (some i1) with
    | (x, .error e) => ({ y with x := x }, .error e)
    | (x, .ok _) =>
      match replaceText A x i0 with
      | (x, .error e) => ({ y with x := x }, .error e)
      | (x, .ok ()) =>
        -- :962-976
        match i2 with
        | .int _ v =>
          match argSsize v with
          | .error e => ({ y with x := x }, .error e)
          | .ok p =>
            if p < 0 then ({ y with x := x }, .error (.valueError "position value cannot be negative"))
            else setDictY { y with x := { x with pos := p.toNat } } i3
        | v => ({ y with x := x }, .error (.typeError s!"third item of state must be an integer, got {cut200 v.tp}"))
  | _ => bad

def liftX (y : Y) (r : St × Py Val) : Y × Py YVal := ({ y with x := r.1 }, r.2.map .val)

/-- One call. `read` and `seek` (stringio.c:327-355, :511-546) run after their converters (clinic/stringio.c.h:88, :205-223), on the
stream as these left it. -/
def step (A : Alloc) (y : Y) : YOp → Y × Py YVal
  | .base o => liftX y (SX.step A y.x o)
  | .init v nl => liftX y (initY A y.x v nl)
  | .read a =>
    liftX y (match convOpt A y.x a with
      | (x, .error e) => (x, .error e)
      | (x, .ok n) => SX.step A x (.read (some n)))
  | .seek p w =>
    liftX y (match convert argSsize A y.x p with
      | (x, .error e) => (x, .error e)
      | (x, .ok p) =>
        match w with
        | none => SX.step A x (.seek p 0)
        | some w =>
          match convert argCInt A x w with
          | (x, .error e) => (x, .error e)
          | (x, .ok w) => SX.step A x (.seek p w))
  | .truncate a => liftX y (truncateY A y.x a)
  | .writeObj t =>
    -- :566-571; the closed check of :572 is not reached
    liftX y (if !y.x.ok then (y.x, .error uninitErr)
      else (y.x, .error (.typeError s!"string argument expected, got '{t}'")))
  | .next hook ret => liftX y (nextY A y.x hook ret)
  -- :807-809, :823-825, :839-841
  | .readable | .writable | .seekable => liftX y (checked y.x (y.x, .ok (.bool true)))
  | .setattr k v =>
    let d := y.dict.getD ⟨0, []⟩
    ({ y with dict := some { d with items := setItem d.items (k, v) } }, .ok (.val .none))
  | .vars =>
    let d := y.dict.getD ⟨0, []⟩
    ({ y with dict := some d }, .ok (.dict d))
  | .getstate => getstateY A y
  | .setstate s => setstateY A y s

def runOps (st : Y → YOp → Y × Py YVal) : Y → List YOp → List (Py YVal)
  | _, [] => []
  | y, o :: os => (st y o).2 :: runOps st (st y o).1 os

/-- `cls.__new__(cls)`, then the calls. -/
def run (st : Y → YOp → Y × Py YVal) (A : Alloc) (tp : String) (exact : Bool) (ops : List YOp) : Py (List (Py YVal)) :=
  match SX.new A exact with
  | .error e => .error e
  | .ok x => .ok (runOps st ⟨x, tp, none⟩ ops)

end SXY

/-! ## What the calls do, on a list with a position -/

namespace SLY

open SX SL SXY
open IOProto (cut200)

structure LY where
  a : L
  tp : String
  dict : Option Dict

/-- An index: its value, or why there is none. An `__index__` acts first, and what it did stays whatever comes of it. -/
def index (a : L) : IArg → L × Py Int
  | .int _ v => (a, .ok v)
  | .none => (a, .error (.typeError "'NoneType' object cannot be interpreted as an integer"))
  | .noIndex t => (a, .error (.typeError ("'" ++ cut200 t ++ "' object cannot be interpreted as an integer")))
  | .index _ _ hook (.raise e) => (runHookL a hook, .error e)
  | .index _ tt hook (.nonInt r) => (runHookL a hook, .error (.typeError (tt ++ ".__index__() must return an int, not " ++ r)))
  | .index _ _ hook (.val v) => (runHookL a hook, .ok v)

/-- An index in `[lo, hi]`, or an `OverflowError` with the text `msg`. -/
def ranged (lo hi : Int) (msg : String) (r : L × Py Int) : L × Py Int :=
  match r with
  | (a, .ok v) => (a, if lo ≤ v ∧ v ≤ hi then .ok v else .error (.overflowError msg))
  | r => r

/-- The size of `read`: -1 for `None`; the text for an object with no index differs from that of `index`. -/
def size (a : L) : IArg → L × Py Int
  | .none => (a, .ok (-1))
  | .noIndex t => (a, .error (.typeError ("argument should be integer or None, not '" ++ cut200 t ++ "'")))
  | .int t v => ranged ssizeMin ssizeMax ("cannot fit '" ++ cut200 t ++ "' into an index-sized integer") (index a (.int t v))
  | .index t tt h r =>
    ranged ssizeMin ssizeMax ("cannot fit '" ++ cut200 t ++ "' into an index-sized integer") (index a (.index t tt h r))

/-- Not initialized, then closed, then `k`. -/
def whenOpen {α β : Type} (a : β) (ok closed : Bool) (k : β × Py α) : β × Py α :=
  match ok, closed with
  | false, _ => (a, .error (.valueError "I/O operation on uninitialized object"))
  | true, true => (a, .error (.valueError "I/O operation on closed file"))
  | true, false => k

/-- The text of an argument that must be `str` or `None`, `dflt` where it was left out, or its type. -/
def strOrNone (dflt : Option (List Nat)) : Option Itm → Except String (Option (List Nat))
  | none => .ok dflt
  | some .none => .ok none
  | some (.str s) => .ok (some s)
  | some v => .error v.tp

/-- `__init__`: a `newline` of a wrong type, a `newline` with an illegal text, a value of a wrong type, in this order, change
nothing; else the stream starts again. -/
def init (a : L) (value newline : Option Itm) : L × Py Val :=
  match strOrNone (some [10]) newline with
  | .error t => (a, .error (.typeError ("newline must be str or None, not " ++ cut200 t)))
  | .ok nl =>
    match newlineCStr nl, strOrNone none value with
    | .error e, _ => (a, .error e)
    | .ok c, .error t =>
      if badNewline c then (a, .error (illegalNewline (nl.getD [])))
      else (a, .error (.typeError ("initial_value must be str or None, not " ++ cut200 t)))
    | .ok _, .ok v => SL.step a (.init v nl)

/-- The size for `truncate`. -/
def truncSize (a : L) : IArg → L × Py Int
  | .none => (a, .ok (a.pos : Int))
  | p => ranged ssizeMin ssizeMax "Python int too large to convert to C long" (index a p)

/-- `truncate`: the flags are read once, before the argument; the size is that of the argument, or the position. -/
def truncate (a : L) (p : IArg) : L × Py Val :=
  whenOpen a a.ok a.closed <|
    match truncSize a p with
    | (a, .error e) => (a, .error e)
    | (a, .ok n) =>
      if n < 0 then (a, .error (.valueError ("negative pos value " ++ toString n)))
      else ({ a with text := a.text.take n.toNat }, .ok (.int n))

/-- A line that ends the iteration when it is empty. -/
def orStop (r : L × Py Val) : L × Py Val :=
  match r with
  | (a, .ok v) => (a, if v.strOf = [] then .error .stopIteration else .ok v)
  | r => r

/-- `__next__` with an overridden `readline`: `io.StringIO` itself does not see it. -/
def next (a : L) (hook : List HOp) (ret : LRet) : L × Py Val :=
  whenOpen a a.ok a.closed <|
    if a.exact then orStop (readlineL a (-1))
    else
      let a := runHookL a hook
      match ret with
      | .str [] => (a, .error .stopIteration)
      | .str s => (a, .ok (.str s))
      | .super => orStop (SL.step a (.readline .none))
      | .raise e => (a, .error e)
      | .other t => (a, .error (osError ("readline() should have returned a str object, not '" ++ cut200 t ++ "'")))

/-- The fourth item of a state. -/
def setDict (l : LY) : Itm → LY × Py YVal
  | .none => (l, .ok (.val .none))
  | .dict _ d fail =>
    match l.dict with
    | none => ({ l with dict := some d }, .ok (.val .none))
    | some old => ({ l with dict := some (dictUpdate old d fail).1 }, (dictUpdate old d fail).2.map fun _ => .val .none)
  | v => (l, .error (.typeError ("fourth item of state should be a dict, got a " ++ cut200 v.tp)))

/-- `__setstate__`: closed; the shape; `__init__(state[0], state[1])`; then the text is `state[0]` as it is, at 0; then the position;
then the dict. Each refusal leaves what the steps before it did. -/
def setstate (l : LY) (s : StateArg) : LY × Py YVal :=
  if l.a.closed then (l, .error (.valueError "I/O operation on closed file")) else
  match s with
  | .tuple _ (i0 :: i1 :: i2 :: i3 :: _) =>
    match init l.a (some i0) (some i1) with
    | (a, .error e) => ({ l with a := a }, .error e)
    | (a, .ok _) =>
      let l := { l with a := { a with text := i0.text } }
      match i2 with
      | .int _ v =>
        if v < ssizeMin ∨ ssizeMax < v then (l, .error (.overflowError "Python int too large to convert to C ssize_t"))
        else if v < 0 then (l, .error (.valueError "position value cannot be negative"))
        else setDict { l with a := { l.a with pos := v.toNat } } i3
      | v => (l, .error (.typeError ("third item of state must be an integer, got " ++ cut200 v.tp)))
  | s => (l, .error (.typeError (cut200 l.tp ++ ".__setstate__ argument should be 4-tuple, got " ++ cut200 s.tp)))

def liftL (l : LY) (r : L × Py Val) : LY × Py YVal := ({ l with a := r.1 }, r.2.map .val)

def step (l : LY) : YOp → LY × Py YVal
  | .base o => liftL l (SL.step l.a o)
  | .init v nl => liftL l (init l.a v nl)
  | .read s =>
    liftL l (match size l.a s with
      | (a, .error e) => (a, .error e)
      | (a, .ok n) => whenOpen a a.ok a.closed
        (let m := if n < 0 then a.text.length - a.pos else min n.toNat (a.text.length - a.pos)
         ({ a with pos := a.pos + m }, .ok (.str (slice a.text a.pos m)))))
  | .seek p w =>
    liftL l (match ranged ssizeMin ssizeMax "Python int too large to convert to C ssize_t" (index l.a p) with
      | (a, .error e) => (a, .error e)
      | (a, .ok p) =>
        match ranged intMin intMax "Python int too large to convert to C int" (index a (w.getD (.int "int" 0))) with
        | (a, .error e) => (a, .error e)
        | (a, .ok w) => SL.step a (.seek p w))
  | .truncate p => liftL l (truncate l.a p)
  | .writeObj t =>
    if l.a.ok then (l, .error (.typeError ("string argument expected, got '" ++ t ++ "'")))
    else (l, .error (.valueError "I/O operation on uninitialized object"))
  | .next hook ret => liftL l (next l.a hook ret)
  | .readable | .writable | .seekable => whenOpen l l.a.ok l.a.closed (l, .ok (.val (.bool true)))
  | .setattr k v =>
    let d := l.dict.getD ⟨0, []⟩
    ({ l with dict := some { d with items := setItem d.items (k, v) } }, .ok (.val .none))
  | .vars => ({ l with dict := some (l.dict.getD ⟨0, []⟩) }, .ok (.dict (l.dict.getD ⟨0, []⟩)))
  | .getstate =>
    whenOpen l l.a.ok l.a.closed (l, .ok (.state l.a.text l.a.cfg.readnl l.a.pos (l.dict.map (·.items))))
  | .setstate s => setstate l s

def runOps : LY → List YOp → List (Py YVal)
  | _, [] => []
  | l, o :: os => (step l o).2 :: runOps (step l o).1 os

def LY.new (tp : String) (exact : Bool) : LY := ⟨L.new exact, tp, none⟩

/-- The actions of an argument stay below `2 ^ 53` code points. -/
def ArgFits (a : L) : IArg → Prop
  | .index _ _ hook _ => HookFits a hook
  | _ => True

/-- One call stays below `2 ^ 53` code points, with what its arguments do and with the two texts of `__setstate__`; and the `__index__` of `truncate` leaves the stream
initialized and open: `pyio-stringio-truncate-no-crash` and `TruncateClosed` have the other case. -/
def Small (l : LY) : YOp → Prop
  | .base o => SL.Small l.a o
  | .read a => l.a.text.length < 2 ^ 53 ∧ ArgFits l.a a
  | .seek p w => l.a.text.length < 2 ^ 53 ∧ ArgFits l.a p ∧ ∀ w', w = some w' → ArgFits (index l.a p).1 w'
  | .truncate a => l.a.text.length < 2 ^ 53 ∧ ArgFits l.a a ∧
      (l.a.ok = true → l.a.closed = false → (index l.a a).1.ok = true ∧ (index l.a a).1.closed = false)
  | .next hook _ => l.a.text.length < 2 ^ 53 ∧ HookFits l.a hook
  | .setstate (.tuple _ (i0 :: i1 :: _)) =>
    (init l.a (some i0) (some i1)).1.text.length < 2 ^ 53 ∧ i0.text.length < 2 ^ 53
  | _ => l.a.text.length < 2 ^ 53

def Fits : LY → List YOp → Prop
  | _, [] => True
  | l, o :: os => Small l o ∧ Fits (step l o).1 os

end SLY

end PyLean.PyIO
