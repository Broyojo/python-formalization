import PyLean.CoreLibs.Functools.Model

/-!
`_functools_reduce_impl`, Modules/_functoolsmodule.c:1088-1155, and its twin `reduce`, Lib/functools.py:237-265, with a
fallible iterator, a function that can raise, take items from the iterator itself and keep its argument tuple, and the
`initial` argument as an object, which may be `functools._initial_missing` passed explicitly.

C reuses one argument tuple for every call while nobody else holds it, :1112-1116, and writes the two arguments into it in
place, :1130-1131, before the call at :1132. The tuples live in a heap, so that a tuple the function kept can be seen to keep its contents.
-/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- What the `n`-th call of the iterator's `__next__` does. -/
inductive IStep (α : Type) where
  | item (a : α)
  | stop
  | raise (e : PyExc)
  deriving Repr, DecidableEq

/-- The second argument of `reduce`. `iter(seq)` raises `e` (`isType`: an instance of `TypeError`) or gives an iterator,
whose `n`-th `__next__` is `step n`. `selfIter` is `iter(it)` on that iterator, which a `for` loop runs: `none` when it
returns the iterator itself, as every iterator's `__iter__` should, or the exception it raises. -/
structure RSeq (α : Type) where
  getIter : Option (PyExc × Bool)
  step : Nat → IStep α
  selfIter : Option PyExc

/-- The third argument: absent, an object, or the object `functools._initial_missing` (`s`) passed explicitly. -/
inductive RInit (α : Type) where
  | missing
  | given (a : α)
  | sentinel (s : α)
  deriving Repr, DecidableEq

/-- `function(value, element)`, called when the iterator has had `pos` calls of `__next__`: its outcome, the number of
`__next__` calls after it (it may call `next(it)` itself), and whether it kept a reference to its argument tuple, by
storing it or by returning it. -/
structure RFunc (α : Type) where
  call : α → α → Nat → Py α × Nat × Bool

/-- The C state: the heap of argument tuples (`none`: allocated, never written), the next free tuple, the current `args`,
whether someone else holds it, and the tuples the function kept. -/
structure RHeap (α : Type) where
  heap : Nat → Option (α × α)
  next : Nat
  args : Nat
  shared : Bool
  kept : List Nat

def RHeap.write {α : Type} (h : RHeap α) (v : α × α) : RHeap α :=
  { h with heap := fun i => if i = h.args then some v else h.heap i }

/-- The `for (;;)` loop of `_functools_reduce_impl`, Modules/_functoolsmodule.c:1109-1139: a fresh tuple when the old one
is shared, :1112-1116; `PyIter_Next`, :1118-1123; the first item becomes `result` when there is none, :1125-1126; otherwise
the tuple takes `(result, op2)` in place and `func` is called with it, :1127-1138. One unit of fuel per `__next__`. -/
def reduceCLoop {α : Type} (f : RFunc α) (step : Nat → IStep α) :
    Nat → Nat → Option α → RHeap α → Py (Option α) × Nat × RHeap α
  | 0, pos, _, h => (.error .modelFuel, pos, h)
  | fuel + 1, pos, result, h =>
    let h := if h.shared then { h with heap := h.heap, next := h.next + 1, args := h.next, shared := false } else h
    match step pos with
    | .raise e => (.error e, pos + 1, h)
    | .stop => (.ok result, pos + 1, h)
    | .item op2 =>
      match result with
      | none => reduceCLoop f step fuel (pos + 1) (some op2) h
      | some r =>
        let h := h.write (r, op2)
        match f.call r op2 (pos + 1) with
        | (.error e, pos', keep) =>
          (.error e, pos', { h with kept := if keep then h.kept ++ [h.args] else h.kept })
        | (.ok v, pos', keep) =>
          reduceCLoop f step fuel pos' (some v)
            { h with shared := keep, kept := if keep then h.kept ++ [h.args] else h.kept }

/-- What is observable after a call: the outcome, the number of `__next__` calls, and the contents of every tuple the
function kept, in the order it kept them. -/
abbrev ROut (α : Type) := Py α × Nat × List (Option (α × α))

/-- After the loop, Modules/_functoolsmodule.c:1141-1148: no result is the empty-iterable error. -/
def reduceFinish {α : Type} : Py (Option α) × Nat × RHeap α → ROut α
  | (r, pos, h) =>
    let kept := h.kept.map h.heap
    match r with
    | .error e => (.error e, pos, kept)
    | .ok none => (.error emptyReduce, pos, kept)
    | .ok (some v) => (.ok v, pos, kept)

/-- `_functools_reduce_impl`, Modules/_functoolsmodule.c:1088-1155. A `TypeError` from `PyObject_GetIter` becomes "reduce()
arg 2 must support iteration", :1097-1104. `initial` passed explicitly, `functools._initial_missing` too, is the first
`result`, :1094-1095: only a missing argument is `NULL`. After the loop, no result is the empty-iterable error, :1143-1145. -/
def reduceC {α : Type} (fuel : Nat) (f : RFunc α) (seq : RSeq α) (init : RInit α) : ROut α :=
  match seq.getIter with
  | some (e, isType) => (.error (if isType then .typeError "reduce() arg 2 must support iteration" else e), 0, [])
  | none =>
    let result : Option α := match init with
      | .missing => none
      | .given a => some a
      | .sentinel s => some s
    reduceFinish (reduceCLoop f seq.step fuel 0 result ⟨fun _ => none, 1, 0, false, []⟩)

/-- `for element in it: value = function(value, element)`, Lib/functools.py:262-263, after `iter(it)`: each call gets a
tuple of its own, so a kept tuple holds its call's arguments. -/
def reducePyLoop {α : Type} (f : RFunc α) (step : Nat → IStep α) :
    Nat → Nat → α → List (Option (α × α)) → ROut α
  | 0, pos, _, kept => (.error .modelFuel, pos, kept)
  | fuel + 1, pos, value, kept =>
    match step pos with
    | .raise e => (.error e, pos + 1, kept)
    | .stop => (.ok value, pos + 1, kept)
    | .item x =>
      match f.call value x (pos + 1) with
      | (.error e, pos', keep) => (.error e, pos', if keep then kept ++ [some (value, x)] else kept)
      | (.ok v, pos', keep) => reducePyLoop f step fuel pos' v (if keep then kept ++ [some (value, x)] else kept)

/-- `reduce`, Lib/functools.py:237-265: `iter(sequence)`, then `initial is _initial_missing` decides whether `next(it)`
gives the first value, whose `StopIteration` becomes the empty-iterable error, :253-258; then the `for` loop, which first
runs `iter(it)`. One unit of fuel per `__next__`. -/
def reducePy {α : Type} (fuel : Nat) (f : RFunc α) (seq : RSeq α) (init : RInit α) : ROut α :=
  match seq.getIter with
  | some (e, _) => (.error e, 0, [])
  | none =>
    let forLoop : Nat → Nat → α → ROut α := fun fuel pos v =>
      match seq.selfIter with
      | some e => (.error e, pos, [])
      | none => reducePyLoop f seq.step fuel pos v []
    match init with
    | .given a => forLoop fuel 0 a
    | .missing | .sentinel _ =>
      match fuel with
      | 0 => (.error .modelFuel, 0, [])
      | fuel + 1 =>
        match seq.step 0 with
        | .raise e => (.error e, 1, [])
        | .stop => (.error emptyReduce, 1, [])
        | .item a => forLoop fuel 1 a

end PyLean.CoreLibs.Functools.CRow
