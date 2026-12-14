import PyLean.DiffCore
import PyLean.TextLibs.DifflibClose

/-! Pieces of the `difflib.close` difftest cases (`difftest/textlibs_diff.py`): `list.sort` below 64
items (binary insertion sort after `count_run`, as `Accel/SelectDiff.lean` runs it, over any world), the
`str` possibilities of `get_close_matches`, and the possibility objects of the generic case. -/

namespace PyLean.TextLibs.Difflib.CloseDiff

open PyLean PyLean.Accel.Heapq

variable {W : Type}

def revSlice {β : Type} (l : List β) (lo hi : Nat) : List β :=
  l.take lo ++ ((l.drop lo).take (hi - lo)).reverse ++ l.drop hi

def ltAt {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (l : List β) (i j : Nat) :
    Eff W PyExc Bool := lt (l.getD i default) (l.getD j default)

def ascScan {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (l : List β) (nrem : Nat) :
    Nat → Nat → Eff W PyExc Nat
  | 0, n => pure n
  | f + 1, n =>
    if n < nrem then do
      let c ← ltAt lt l n (n - 1)
      if c then pure n else ascScan lt l nrem f (n + 1)
    else pure n

def descScan {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (nrem : Nat) :
    Nat → List β → Nat → Nat → Eff W PyExc (List β × Nat × Nat)
  | 0, l, n, neq => pure (l, n, neq)
  | f + 1, l, n, neq =>
    if n < nrem then do
      let c ← ltAt lt l n (n - 1)
      if c then
        let l := if neq ≠ 0 then revSlice l (n - (neq + 1)) n else l
        descScan lt nrem f l (n + 1) 0
      else do
        let c2 ← ltAt lt l (n - 1) n
        if c2 then pure (l, n, neq)
        else descScan lt nrem f l (n + 1) (neq + 1)
    else pure (l, n, neq)

def countRun {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (l : List β) :
    Eff W PyExc (List β × Nat) := do
  let nrem := l.length
  let n ← ascScan lt l nrem nrem 1
  if n = nrem then return (l, n)
  if n > 1 then
    let c ← ltAt lt l 0 (n - 1)
    if c then return (l, n)
  let l := if n > 1 then revSlice l 0 n else l
  let (l, n, neq) ← descScan lt nrem nrem l (n + 1) 0
  let l := if neq ≠ 0 then revSlice l (n - (neq + 1)) n else l
  let l := revSlice l 0 n
  let n ← ascScan lt l nrem nrem n
  return (l, n)

def bisect {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (l : List β) (pivot : β) :
    Nat → Nat → Nat → Eff W PyExc Nat
  | 0, lo, _ => pure lo
  | f + 1, lo, hi =>
    if lo < hi then do
      let m := (lo + hi) / 2
      let c ← lt pivot (l.getD m default)
      if c then bisect lt l pivot f lo m else bisect lt l pivot f (m + 1) hi
    else pure lo

def binSort {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (n : Nat) :
    Nat → List β → Nat → Eff W PyExc (List β)
  | 0, l, _ => pure l
  | f + 1, l, ok =>
    if ok < n then do
      let pivot := l.getD ok default
      let pos ← bisect lt l pivot (ok + 1) 0 ok
      let l := (l.take ok).insertIdx pos pivot ++ l.drop (ok + 1)
      binSort lt n f l (ok + 1)
    else pure l

def smallSort {β : Type} [Inhabited β] (lt : β → β → Eff W PyExc Bool) (rev : Bool) (l : List β) :
    Eff W PyExc (List β) :=
  if l.length < 2 then pure l
  else do
    let l := if rev then l.reverse else l
    let (l, n) ← countRun lt l
    let l ← if n < l.length then binSort lt l.length l.length l (max n 1) else pure l
    pure (if rev then l.reverse else l)

/-- `list.sort` for lists below 64 items (the difftest's). -/
def sorter : Sorter W where
  sort {β} lt rev l :=
    match l with
    | [] => pure []
    | x :: xs => @smallSort W β ⟨x⟩ lt rev (x :: xs)

/-- `str` possibilities: `==` and `<`/`>` by code points, never raising. `x is y` holds for the empty
string (a singleton); for other strings it changes nothing observable (`set_seq1` of an equal string
and `is` before `==` in a tuple give the same results), so it is taken as false. -/
def strPoss : PossOps Str Nat where
  elems x := x
  same x y := x.isEmpty && y.isEmpty
  isEmptyStr x := x.isEmpty
  eq x y := .ok (x == y)
  lt x y := .ok (decide (x < y))
  gt x y := .ok (decide (y < x))

/-- A possibility object of the generic case: a list subclass with its elements (indices into the
element table), a key, and which of its `__eq__`, `__lt__`, `__gt__` raise. It is its index in the
possibility table, so `is` is equality of indices. -/
structure PO where
  elems : List Nat
  k : Int
  eqb : Bool
  ltb : Bool
  gtb : Bool

instance : Inhabited PO := ⟨⟨[], 0, false, false, false⟩⟩

def poOps (t : Array PO) : PossOps Nat Nat where
  elems i := (t.getD i default).elems
  same i j := i == j
  isEmptyStr _ := false
  eq i j := if (t.getD i default).eqb then .error (.valueError s!"peq {i} {j}")
    else .ok ((t.getD i default).k == (t.getD j default).k)
  lt i j := if (t.getD i default).ltb then .error (.valueError s!"plt {i} {j}")
    else .ok (decide ((t.getD i default).k < (t.getD j default).k))
  gt i j := if (t.getD i default).gtb then .error (.valueError s!"pgt {i} {j}")
    else .ok (decide ((t.getD j default).k < (t.getD i default).k))

end PyLean.TextLibs.Difflib.CloseDiff
