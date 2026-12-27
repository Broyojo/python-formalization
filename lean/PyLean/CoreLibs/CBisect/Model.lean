import PyLean.Accel.BisectObjWrong

/-!
`Modules/_bisectmodule.c`, CPython 3.15.2, on arbitrary objects.

The objects, the operations of Python code and `EM σ` are those of `Accel/BisectObj.lean`, the model of `Lib/bisect.py`. `CWorld` adds what
the C code reads and calls itself: slots of types and conversions. A slot is a number, the pointer that the C code keeps; what a call of it
does, and every type, name and slot, may change with the state, so user code can change them between two steps.

`right` and `left` are the two copies of the search in the file. They differ in the name in the text of a `RecursionError`, in the order of
the operands of `<` and in the branch that its truth takes, and in nothing else. Out of scope: `RecursionError` and `MemoryError`.
-/

namespace PyLean.CoreLibs.CBisect

open PyLean PyLean.Accel.BisectObj
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

def true' : Obj := .ref 1
def false' : Obj := .ref 2
def notImpl : Obj := .ref 3

structure CWorld (σ : Type) extends World σ where
  /-- `_PyNumber_Index(o)` for a `.ref`, and whether its type has `nb_index`. -/
  index : Ref → EM σ Int
  isIndex : Ref → σ → Bool
  /-- `Py_TYPE(o)->tp_name` as `%.200s` shows it. -/
  tpName : Obj → σ → String
  /-- `PySequence_Size(o)`. -/
  size : Obj → EM σ Nat
  /-- `tp_as_sequence->sq_item`, and whether there is a `tp_as_mapping->mp_subscript`. -/
  sqItem : Obj → σ → Option Nat
  hasSubscript : Obj → σ → Bool
  /-- A call `sq_item(o, i)`. -/
  item : Nat → Obj → Int → EM σ Obj
  /-- `Py_TYPE(o)`, `tp->tp_richcompare`, and a call `compare(a, b, Py_LT)`. -/
  tp : Obj → σ → Nat
  richcompare : Nat → σ → Option Nat
  compare : Nat → Obj → Obj → EM σ Obj
  /-- `PyCallable_Check(o)`. -/
  callable : Obj → σ → Bool
  /-- `PyList_CheckExact(o)` and `PyList_Insert(o, i, x)`. -/
  isList : Obj → σ → Bool
  listInsert : Obj → Int → Obj → EM σ Unit

section
variable {σ : Type} (W : CWorld σ)

/-- A look at the state that runs no code. -/
def look {α : Type} (f : σ → α) : EM σ α := fun s => (.ok (f s), s)

def indexE : Obj → EM σ Int
  | .int n => pure n
  | .ref r => W.index r

/-- `_PyIndex_Check(o)`. -/
def isIndexE : Obj → σ → Bool
  | .int _, _ => true
  | .ref r, s => W.isIndex r s

def loNegErr : PyExc := .valueError "lo cannot be negative"
def tooLargeErr : PyExc := .overflowError "Python int too large to convert to C ssize_t"
def fitErr (name : String) : PyExc := .overflowError ("cannot fit '" ++ name ++ "' into an index-sized integer")
def hiTypeErr (name : String) : PyExc := .typeError ("argument should be integer or None, not '" ++ name ++ "'")
def mappingErr (name : String) : PyExc := .typeError (name ++ " is not a sequence")
def notCallableErr (name : String) : PyExc := .typeError ("attribute of type '" ++ name ++ "' is not callable")
def noIndexErr (name : String) : PyExc := .typeError ("'" ++ name ++ "' object does not support indexing")

/-- `lo: Py_ssize_t(allow_negative=False)`, Modules/clinic/_bisectmodule.c.h:84-101. -/
def convLo (o : Obj) : EM σ Int := do
  let ival ← indexE W o
  if ival < ssizeMin ∨ ival > ssizeMax then raise tooLargeErr
  else if ival < 0 then raise loNegErr
  else pure ival

/-- `hi: Py_ssize_t(c_default='-1', accept={int, NoneType})`, `_Py_convert_optional_to_ssize_t`, Python/modsupport.c:15-35. -/
def convHi (o : Obj) : EM σ Int := do
  if o = none' then pure (-1)
  else if ← look (isIndexE W o) then
    let limit ← indexE W o
    if limit < ssizeMin ∨ limit > ssizeMax then raise (fitErr (← look (W.tpName o)))
    else pure limit
  else raise (hiTypeErr (← look (W.tpName o)))

/-- `get_sq_item(s)`, :33-50. -/
def getSqItem (o : Obj) : EM σ Nat := do
  match ← look (W.sqItem o) with
  | some f => pure f
  | none =>
    if ← look (W.hasSubscript o) then raise (mappingErr (← look (W.tpName o)))
    else raise (noIndexErr (← look (W.tpName o)))

/-- Which of the two copies. -/
inductive Side where
  | right | left
  deriving DecidableEq

/-- `item < litem`, :100, or `litem < item`, :280. -/
def Side.lhs (d : Side) (item litem : Obj) : Obj := match d with | .right => item | .left => litem
def Side.rhs (d : Side) (item litem : Obj) : Obj := match d with | .right => litem | .left => item
/-- Whether this truth of the comparison goes on below: `hi = mid`. -/
def Side.below (d : Side) (res : Bool) : Bool := match d with | .right => res | .left => !res

/-- The comparison of a probe, :98-132 and :278-312: its truth, and what `compare` is after it. -/
def lessC (tp : Nat) (compare : Option Nat) (litem a b : Obj) : EM σ (Bool × Option Nat) := do
  let same ← look fun s => decide (W.tp litem s = tp)
  match compare, same with
  | some c, true =>
    let res ← W.compare c a b
    if res = true' then pure (true, compare)
    else if res = false' then pure (false, compare)
    else if res = notImpl then
      let res ← ltE W.toWorld a b
      pure (res, none)
    else
      let res ← truthE W.toWorld res
      pure (res, compare)
  | _, _ =>
    let res ← ltE W.toWorld a b
    pure (res, compare)

/-- `while (lo < hi)`, :74-138 and :254-318; `keyedE` calls `key` if it is not `None`, :86-92 and :266-272. A pass makes `hi - lo` smaller, so that many are enough. -/
def loopC (d : Side) (list item key : Obj) (sqItem tp : Nat) : Nat → Option Nat → Int → Int → EM σ Int
  | 0, _, lo, hi => if lo < hi then raise .modelFuel else pure lo
  | n + 1, compare, lo, hi =>
    if lo < hi then do
      let mid := (lo + hi) / 2
      let litem ← W.item sqItem list mid
      let litem ← keyedE W.toWorld key litem
      let (res, compare) ← lessC W tp compare litem (d.lhs item litem) (d.rhs item litem)
      if d.below res then loopC d list item key sqItem tp n compare lo mid
      else loopC d list item key sqItem tp n compare (mid + 1) hi
    else pure lo

/-- `internal_bisect_right`, :53-145, and `internal_bisect_left`, :233-325. -/
def internal (d : Side) (list item : Obj) (lo hi : Int) (key : Obj) : EM σ Int := do
  let hi ← if hi = -1 then (do let n ← W.size list; pure (n : Int)) else pure hi
  let sqItem ← getSqItem W list
  let tp ← look (W.tp item)
  let compare ← look (W.richcompare tp)
  loopC W d list item key sqItem tp (hi - lo).toNat compare lo hi

/-- `bisect_right(a, x, lo, hi, key=key)`, Modules/clinic/_bisectmodule.c.h:84-121 and :170-175; `bisect_left`, :351-356. -/
def bisectC (d : Side) (a x lo hi key : Obj) : EM σ Obj := do
  let lo ← convLo W lo
  let hi ← convHi W hi
  let i ← internal W d a x lo hi key
  pure (.int i)

/-- The insertion, :217-227 and :399-408: `PyList_Insert` for an exact list, else `_PyObject_CallMethod` with `insert`, which
tests that it can be called (`callmethod`, Objects/call.c). -/
def insertC (a : Obj) (index : Int) (x : Obj) : EM σ Unit := do
  if ← look (W.isList a) then W.listInsert a index x
  else
    let insert ← W.getInsert a
    if ← look (W.callable insert) then
      let _ ← W.callInsert insert (.int index) x
      pure ()
    else raise (notCallableErr (← look (W.tpName insert)))

/-- `insort_right(a, x, lo, hi, key=key)`, :198-230, and `insort_left`, :380-411, after the same conversions. -/
def insortC (d : Side) (a x lo hi key : Obj) : EM σ Unit := do
  let lo ← convLo W lo
  let hi ← convHi W hi
  let index ← if key = none' then internal W d a x lo hi key
    else do
      let keyX ← W.call key x
      internal W d a keyX lo hi key
  insertC W a index x

end

end PyLean.CoreLibs.CBisect
