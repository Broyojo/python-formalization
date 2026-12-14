import PyLean.TextLibs.DifflibHtml
import PyLean.Accel.HeapqSelect
import PyLean.Binary64.Dtoa

/-!
`get_close_matches(word, possibilities, n, cutoff)`, `Lib/difflib.py:667-715` (CPython 3.15.2), over any
sequence element type and any possibility objects.

* The elements of `word` and of each possibility are objects whose `__hash__` and `__eq__` are `Ops`
  (the `SequenceMatcher` model of `DifflibObj.lean`, failures included).
* A possibility `x` is an object of `PossOps`: its elements (`len` and `[]` over them do not raise),
  `is`, whether it is the empty-string singleton `''` (the matcher starts with `a = ''`), and its `==`,
  `<` and `>` against another possibility, each the whole Python operation with the truth test of its
  result, and each free to raise.
* `word` is its elements and whether it is the very object the matcher holds as `b` (`''`), which makes
  `set_seq2` return at once.
* `n` is an int and `cutoff` a float or an int (scope limits: other numeric types).
* `heapq.nlargest` is the reviewed model `nSelect` of `Accel/HeapqSelect.lean` with the C heap functions
  (`_heapq` is built into CPython), over the result list: its items are the `(ratio, x)` tuples, by
  identity, compared as tuples compare (`tuplerichcompare`, Objects/tupleobject.c, and
  `unsafe_tuple_compare` in `list.sort`, Objects/listobject.c:2905-2935): the ratios first, by value (no
  ratio is NaN), then the possibilities, with `is` and then `==` before `<` or `>`. `list.sort` is the
  parameter `So`, as in that model.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

/-- A possibility object of `get_close_matches`. -/
structure PossOps (X β : Type) where
  /-- Its elements, as `len(x)` and `x[i]` (or iteration) give them. -/
  elems : X → List β
  /-- `x is y`. -/
  same : X → X → Bool
  /-- `x is ''`, the string the matcher holds before the first `set_seq1`. -/
  isEmptyStr : X → Bool
  /-- `bool(x == y)`. -/
  eq : X → X → Py Bool
  /-- `bool(x < y)`. -/
  lt : X → X → Py Bool
  /-- `bool(x > y)`. -/
  gt : X → X → Py Bool

/-- The `cutoff`: a float, or an int (`bool` included). -/
inductive Cutoff where
  | float (x : F64)
  | int (k : Int)

/-- `not 0.0 <= cutoff <= 1.0`, `Lib/difflib.py:697`: `float_richcompare` compares a float with an int
exactly. -/
def Cutoff.outOfRange : Cutoff → Bool
  | .float x => !(F64.le (F64.zero false) x && F64.le x F64.one)
  | .int k => !(decide (0 ≤ k) && decide (k ≤ 1))

/-- `ratio < cutoff`, for a ratio in `[0, 1]` and a cutoff that passed the range check (an int cutoff is
then `0` or `1`, which `F64.ofInt` gives exactly). -/
def Cutoff.gtR (c : Cutoff) (r : F64) : Bool :=
  match c with
  | .float x => F64.lt r x
  | .int k => F64.lt r (F64.ofInt k)

/-- `ratio >= cutoff`. -/
def Cutoff.leR (c : Cutoff) (r : F64) : Bool :=
  match c with
  | .float x => F64.le x r
  | .int k => F64.le (F64.ofInt k) r

/-- `%r` of the cutoff: `float_repr` (whose fuel never runs out), or the int's digits (`ValueError` past
the `str` limit). -/
def Cutoff.repr : Cutoff → Py Str
  | .float x => match float_repr x with
    | some s => .ok s
    | none => .error .modelFuel
  | .int k => intStr k

def strOfS (s : Str) : String := String.ofList (s.map Char.ofNat)

/-- `x is self.a`, the test of `set_seq1` (`Lib/difflib.py:219-220`), with `self.a` the previous
possibility, or `''` before the first. -/
def sameAs {β X : Type} (P : PossOps X β) (prev : Option X) (x : X) : Bool :=
  match prev with
  | none => P.isEmptyStr x
  | some p => P.same x p

/-- The `for x in possibilities` of `Lib/difflib.py:701-708`, with the matcher `s` and the object it holds
as `a` (`none` for the initial `''`). -/
def closeLoopG {β X : Type} (o : Ops β) (P : PossOps X β) (cutoff : Cutoff) :
    SMO β → Option X → List X → List (F64 × X) → Py (List (F64 × X))
  | _, _, [], acc => .ok acc
  | s, prev, x :: r, acc =>
    -- `s.set_seq1(x)`: `if a is self.a: return`
    let s := setSeq1O s (P.elems x) (sameAs P prev x)
    -- `s.real_quick_ratio() < cutoff`
    let la := s.a.length
    let lb := s.b.length
    if cutoff.gtR (calcRatio (min la lb) (la + lb)) then closeLoopG o P cutoff s (some x) r acc
    else
      -- `or s.quick_ratio() < cutoff`
      match quickPairO o s with
      | (_, .error e) => .error e
      | (s, .ok (m, l)) =>
        if cutoff.gtR (calcRatio m l) then closeLoopG o P cutoff s (some x) r acc
        else
          -- `ratio = s.ratio()`; `if ratio >= cutoff: result.append((ratio, x))`
          match ratioPairO o s with
          | .error e => .error e
          | .ok (s, m, l) =>
            let ratio := calcRatio m l
            closeLoopG o P cutoff s (some x) r (if cutoff.leR ratio then acc ++ [(ratio, x)] else acc)

/-- The iterable `result` (a list) and its iterator. -/
inductive CO where
  | src
  | it
  deriving DecidableEq

instance : Inhabited CO := ⟨.src⟩

/-- Python code that runs no other code and leaves the iterator where it is. -/
def liftE (r : Py Bool) : PyLean.Accel.Heapq.Eff Nat PyExc Bool := ⟨fun w => (r, w)⟩

/-- `(r1, x1) < (r2, x2)` (`op = <`) or `>` on two result tuples: `r1 == r2` (floats, by value), then
`x1 is x2` or `x1 == x2`; equal tuples are neither; the first unequal items decide, the floats by value,
the possibilities by their `op`. -/
def tupCmp {β X : Type} (P : PossOps X β) (op : X → X → Py Bool) (fop : F64 → F64 → Bool)
    (a b : F64 × X) : Py Bool :=
  if F64.eq a.1 b.1 then
    if P.same a.2 b.2 then .ok false
    else
      match P.eq a.2 b.2 with
      | .error e => .error e
      | .ok true => .ok false
      | .ok false => op a.2 b.2
  else .ok (fop a.1 b.1)

/-- `(r1, x1) == (r2, x2)`. -/
def tupEq {β X : Type} (P : PossOps X β) (a b : F64 × X) : Py Bool :=
  if F64.eq a.1 b.1 then (if P.same a.2 b.2 then .ok true else P.eq a.2 b.2) else .ok false

/-- Item `i` of the result list against item `j`, through `f`. -/
def onItems {X : Type} (R : List (F64 × X)) (f : F64 × X → F64 × X → Py Bool) (i j : Nat) :
    PyLean.Accel.Heapq.Eff Nat PyExc Bool :=
  liftE (match R[i]?, R[j]? with
    | some a, some b => f a b
    | _, _ => .ok false)

/-- What `heapq.nlargest(n, result)` calls: the items of the list `result` (by their index, which is
their identity: each is a tuple of its own), compared as tuples; `iter(result)` starts a list iterator,
`iter` of the iterator is itself, `next` walks the list, `len(result)` is its length, `list(result)` its
items. -/
def closeEnv {β X : Type} (P : PossOps X β) (R : List (F64 × X)) : PyLean.Accel.Heapq.SEnv Nat Nat CO where
  lt := onItems R (tupCmp P P.lt F64.lt)
  gt := onItems R (tupCmp P P.gt F64.gt)
  eq := onItems R (tupEq P)
  iter o := match o with
    | .src => ⟨fun _ => (.ok .it, 0)⟩
    | .it => ⟨fun w => (.ok .it, w)⟩
  next o := match o with
    | .src => ⟨fun w => (.error (.typeError "'list' object is not an iterator"), w)⟩
    | .it => ⟨fun p => if p < R.length then (.ok p, p + 1) else (.error .stopIteration, p)⟩
  len o := match o with
    | .src => ⟨fun w => (.ok R.length, w)⟩
    | .it => ⟨fun w => (.error (.typeError "object of type 'list_iterator' has no len()"), w)⟩
  toList o := match o with
    | .src => ⟨fun w => (.ok (List.range R.length), w)⟩
    | .it => ⟨fun p => (.ok (List.range' p (R.length - p)), R.length)⟩
  selfOf o := ⟨fun w => (.ok o, w)⟩
  hier := PyLean.Accel.Heapq.builtinHier

/-- `get_close_matches(word, possibilities, n, cutoff)`, `Lib/difflib.py:667-715`. `So` is `list.sort`. -/
def closeMatchesG {β X : Type} (o : Ops β) (P : PossOps X β) (So : PyLean.Accel.Heapq.Sorter Nat)
    (word : List β) (wordSame : Bool) (poss : List X) (n : Int) (cutoff : Cutoff) : Py (List X) :=
  -- `if not n > 0: raise ValueError("n must be > 0: %r" % (n,))`
  if !(decide (n > 0)) then
    match intStr n with
    | .error e => .error e
    | .ok s => .error (.valueError ("n must be > 0: " ++ strOfS s))
  -- `if not 0.0 <= cutoff <= 1.0: raise ValueError(...)`
  else if cutoff.outOfRange then
    match cutoff.repr with
    | .error e => .error e
    | .ok s => .error (.valueError ("cutoff must be in [0.0, 1.0]: " ++ strOfS s))
  else
    -- `s = SequenceMatcher()`
    match makeO o none [] [] true with
    | .error e => .error e
    | .ok s =>
      -- `s.set_seq2(word)`
      match setSeq2O o s word wordSame with
      | (_, .error e) => .error e
      | (s, .ok ()) =>
        match closeLoopG o P cutoff s none poss [] with
        | .error e => .error e
        | .ok result =>
          -- `result = _nlargest(n, result)`
          match ((PyLean.Accel.Heapq.nSelect (closeEnv P result) So true true (result.length + 1) n .src
              none).run 0).1 with
          | .error e => .error e
          -- `return [x for score, x in result]`
          | .ok tags => .ok (tags.filterMap fun i => (result[i]?).map (·.2))

end PyLean.TextLibs.Difflib
