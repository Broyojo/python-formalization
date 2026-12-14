import PyLean.PyGrammar.AstLib.Compare

/-!
# What `compare` does (`Lib/ast.py:436-515`)

For every pair of objects and every `compare_attributes`. The leaf tests `a == b` (`:475`) and
`a_attr != b_attr` (`:504`) run the rich-comparison protocol (`Objects/object.c:1049-1094`) with
the user's `__eq__`/`__ne__`, and the `if` around them takes `bool()` of what they return.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- `bool(type(s).__eq__(s, o))`, `none` for `NotImplemented`: the user's `__eq__` (its result's
truth value, which can raise), else `object.__eq__` (`True` only for the same object); a builtin
`s` declines an instance of a user class. -/
def eqM (h : Heap) (s o : Ref) : Except Exn (Option Bool) :=
  match h.get s with
  | .obj c _ _ _ =>
    match (h.cls c).eq with
    | some d =>
      match d.call s o with
      | .ret r => match truth h r with
        | .ok t => .ok (some t)
        | .error e => .error e
      | .notImpl => .ok none
      | .raise e => .error e
    | none => .ok (if s == o then some true else none)
  | _ => .ok none

/-- `bool(type(s).__ne__(s, o))`, `none` for `NotImplemented`: the user's `__ne__`, else
`object.__ne__`, the negated truth of `__eq__` unless that declines. -/
def neM (h : Heap) (s o : Ref) : Except Exn (Option Bool) :=
  match h.get s with
  | .obj c _ _ _ =>
    match (h.cls c).ne with
    | some d =>
      match d.call s o with
      | .ret r => match truth h r with
        | .ok t => .ok (some t)
        | .error e => .error e
      | .notImpl => .ok none
      | .raise e => .error e
    | none =>
      match eqM h s o with
      | .ok (some t) => .ok (some !t)
      | r => r
  | _ => .ok none

/-- The order of `do_richcompare`: the reflected method first when `type(b)` is a proper subtype
of `type(a)`, else `a`'s first; the first answer that is not `NotImplemented` wins; `dflt` when
both decline. -/
def protocol (m : Heap → Ref → Ref → Except Exn (Option Bool)) (h : Heap) (a b : Ref) (dflt : Bool) :
    Except Exn Bool :=
  let try2 (x y : Ref) : Except Exn Bool :=
    match m h x y with
    | .error e => .error e
    | .ok (some t) => .ok t
    | .ok none =>
      match m h y x with
      | .error e => .error e
      | .ok (some t) => .ok t
      | .ok none => .ok dflt
  if !h.sameType a b && h.subtype b a then try2 b a else try2 a b

def Heap.isObj (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .obj _ _ _ _ => true
  | _ => false

/-- `compare(a, b, compare_attributes=ca)`, `Lib/ast.py:436-515`: `False` when `type(a) is not
type(b)`; else the fields: unequal `_fields` lists give `False`, and each field is read on both
nodes with a sentinel (both absent: skip; one absent: `False`) and compared by `_compare` (a node
recursively; a `list` by `len(b)` and then pairwise over `zip(a, b)`, so `b` may be any sized
iterable; anything else by `type(a) is type(b) and a == b`), stopping at the first `False`; only
then is `bool(compare_attributes)` taken, and when true the `_attributes` compared the same way
with `!=` and no type test. Each exception (`_fields`, a getter, `len`, `==`, `!=`, `bool`)
propagates.

The leaves (last two clauses): with an instance of a user class on either side, `a == b` and
`a != b` (then `bool()`) follow `do_richcompare`: when `type(b)` is a proper subtype of `type(a)`
`b`'s reflected method first, else `a`'s, then the other; a `NotImplemented` passes on, anything
else is the answer once `bool()` of it is taken (and that can raise, as for a numpy array); when
both decline, `==` is identity and `!=` its negation. `__ne__` not defined by the class is
`object.__ne__`: the negated truth value of `__eq__`, unless `NotImplemented`. -/
def CompareSpec : Prop :=
  (∀ (f : Nat) (h : Heap) (a b ca : Ref),
    compare (f + 1) h a b ca =
      if !h.sameType a b then .ok false
      else match cmpFields f h ca a b with
        | .error e => .error e
        | .ok false => .ok false
        | .ok true =>
          match truth h ca with
          | .error e => .error e
          | .ok false => .ok true
          | .ok true => cmpAttrs f h a b) ∧
  (∀ (f : Nat) (h : Heap) (ca a b : Ref),
    cmpVal (f + 1) h ca a b =
      if h.isAst a then cmpNodes f h ca a b
      else if h.isList a then
        match pyLen h b with
        | .error e => .error e
        | .ok lb =>
          if (listItems h a).length != lb then .ok false
          else match iterItems h b with
            | .error e => .error e
            | .ok (h', bs) => cmpItems f h' ca (listItems h a) bs
      else if !h.sameType a b then .ok false
      else pyEq h f a b) ∧
  (∀ (f : Nat) (h : Heap) (ca a b : Ref),
    cmpFields (f + 1) h ca a b =
      match h.fieldsOf a with
      | .error e => .error e
      | .ok fa =>
        match h.fieldsOf b with
        | .error e => .error e
        | .ok fb => if fa != fb then .ok false else cmpFieldList f h ca a b fa) ∧
  (∀ (f : Nat) (h : Heap) (ca a b : Ref) (fld : String) (rest : List String),
    cmpFieldList (f + 1) h ca a b (fld :: rest) =
      match h.getattrD a fld with
      | .error e => .error e
      | .ok x =>
        match h.getattrD b fld with
        | .error e => .error e
        | .ok y =>
          match x, y with
          | none, none => cmpFieldList f h ca a b rest
          | some x, some y =>
            match cmpVal f h ca x y with
            | .error e => .error e
            | .ok true => cmpFieldList f h ca a b rest
            | .ok false => .ok false
          | _, _ => .ok false) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (nm : String) (rest : List String),
    cmpAttrList (f + 1) h a b (nm :: rest) =
      match h.getattrD a nm with
      | .error e => .error e
      | .ok x =>
        match h.getattrD b nm with
        | .error e => .error e
        | .ok y =>
          match x, y with
          | none, none => cmpAttrList f h a b rest
          | some x, some y =>
            match pyNe h f x y with
            | .error e => .error e
            | .ok true => .ok false
            | .ok false => cmpAttrList f h a b rest
          | _, _ => .ok false) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref), h.isObj a || h.isObj b →
    pyEq h (f + 1) a b = protocol eqM h a b (a == b)) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref), h.isObj a || h.isObj b →
    pyNe h f a b = protocol neM h a b (a != b))

theorem slotCmp_eq (h : Heap) (s o : Ref) :
    ((slotCmp h .eq s o).bind fun r => match r with
      | none => .ok none
      | some r => (cmpTruth h r).map some) = eqM h s o := by
  unfold slotCmp eqM
  cases hg : h.get s <;> try rfl
  rename_i c x rp tr
  simp only
  cases hq : (h.cls c).eq with
  | some d =>
    simp only
    cases d.call s o with
    | ret r => simp only [CmpOut.run, Except.bind, cmpTruth]; cases truth h r <;> rfl
    | notImpl => rfl
    | raise e => rfl
  | none => simp only; split <;> rfl

theorem slotCmp_ne (h : Heap) (s o : Ref) :
    ((slotCmp h .ne s o).bind fun r => match r with
      | none => .ok none
      | some r => (cmpTruth h r).map some) = neM h s o := by
  unfold slotCmp neM eqM
  cases hg : h.get s <;> try rfl
  rename_i c x rp tr
  simp only
  cases hn : (h.cls c).ne with
  | some d =>
    simp only
    cases d.call s o with
    | ret r => simp only [CmpOut.run, Except.bind, cmpTruth]; cases truth h r <;> rfl
    | notImpl => rfl
    | raise e => rfl
  | none =>
    simp only
    cases hq : (h.cls c).eq with
    | some d =>
      simp only
      cases d.call s o with
      | ret r => simp only [CmpOut.run, Except.bind, cmpTruth]; cases truth h r <;> rfl
      | notImpl => rfl
      | raise e => rfl
    | none =>
      simp only
      by_cases hs : (s == o) = true <;>
        simp only [hs, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-- `richObj` then `bool()` is the protocol over the truth-taking methods. -/
theorem richObj_truth (h : Heap) (op : CmpOp) (m : Heap → Ref → Ref → Except Exn (Option Bool))
    (hm : ∀ s o, ((slotCmp h op s o).bind fun r => match r with
      | none => .ok none
      | some r => (cmpTruth h r).map some) = m h s o)
    (a b : Ref) :
    ((richObj h op a b).bind (cmpTruth h)) =
      protocol m h a b (match op with | .eq => a == b | .ne => a != b) := by
  have hab := hm a b
  have hba := hm b a
  unfold richObj protocol
  simp only
  by_cases hr : (!h.sameType a b && h.subtype b a) = true
  · simp only [hr, ite_true]
    rw [← hba]
    cases slotCmp h op b a with
    | error e => rfl
    | ok r =>
      cases r with
      | some r => simp only [Except.bind]; cases cmpTruth h r <;> rfl
      | none =>
        simp only [Except.bind]
        rw [← hab]
        cases slotCmp h op a b with
        | error e => rfl
        | ok r =>
          cases r with
          | some r => simp only [Except.bind]; cases cmpTruth h r <;> rfl
          | none => cases op <;> rfl
  · simp only [Bool.not_eq_true] at hr
    simp only [hr, Bool.false_eq_true, ite_false]
    rw [← hab]
    cases slotCmp h op a b with
    | error e => rfl
    | ok r =>
      cases r with
      | some r => simp only [Except.bind]; cases cmpTruth h r <;> rfl
      | none =>
        simp only [Except.bind]
        rw [← hba]
        cases slotCmp h op b a with
        | error e => rfl
        | ok r =>
          cases r with
          | some r => simp only [Except.bind]; cases cmpTruth h r <;> rfl
          | none => cases op <;> rfl

theorem pyEq_obj (f : Nat) (h : Heap) (a b : Ref) (hab : (h.isObj a || h.isObj b) = true) :
    pyEq h (f + 1) a b = ((richObj h .eq a b).bind (cmpTruth h)) := by
  rw [pyEq]
  unfold Heap.isObj at hab
  cases ha : h.get a <;> cases hb : h.get b <;> simp only [ha, hb] at hab <;>
    simp [numOf] <;> (try contradiction) <;> (cases richObj h .eq a b <;> rfl)

theorem pyNe_obj (f : Nat) (h : Heap) (a b : Ref) (hab : (h.isObj a || h.isObj b) = true) :
    pyNe h f a b = ((richObj h .ne a b).bind (cmpTruth h)) := by
  unfold pyNe
  unfold Heap.isObj at hab
  cases ha : h.get a <;> cases hb : h.get b <;> simp only [ha, hb] at hab <;>
    simp <;> (try contradiction) <;> (cases richObj h .ne a b <;> rfl)

theorem compareSpec_proven : CompareSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h a b ca
    simp only [compare]; rw [cmpNodes]
    split
    · rfl
    · cases cmpFields f h ca a b with
      | error e => rfl
      | ok r =>
        cases r
        · rfl
        · simp only
          cases truth h ca with
          | error e => rfl
          | ok t => cases t <;> simp only <;> cases cmpAttrs f h a b <;> rfl
  · intro f h ca a b
    rw [cmpVal]
    split
    · rfl
    · split
      · simp only [bind, Except.bind]
        cases pyLen h b with
        | error e => rfl
        | ok lb =>
          simp only
          split
          · rfl
          · cases iterItems h b <;> rfl
      · rfl
  · intro f h ca a b
    rw [cmpFields]
    simp only [bind, Except.bind]
    cases h.fieldsOf a with
    | error e => rfl
    | ok fa =>
      simp only
      cases h.fieldsOf b with
      | error e => rfl
      | ok fb =>
        simp only
        split <;> rfl
  · intro f h ca a b fld rest
    rw [cmpFieldList]
    simp only [bind, Except.bind]
    cases h.getattrD a fld with
    | error e => rfl
    | ok x =>
      cases h.getattrD b fld with
      | error e => rfl
      | ok y =>
        cases x <;> cases y <;> try rfl
        rename_i x y
        simp only
        cases cmpVal f h ca x y with
        | error e => rfl
        | ok r => cases r <;> rfl
  · intro f h a b nm rest
    rw [cmpAttrList]
    simp only [bind, Except.bind]
    cases h.getattrD a nm with
    | error e => rfl
    | ok x =>
      cases h.getattrD b nm with
      | error e => rfl
      | ok y =>
        cases x <;> cases y <;> try rfl
        rename_i x y
        simp only
        cases pyNe h f x y with
        | error e => rfl
        | ok r => cases r <;> rfl
  · intro f h a b hab
    rw [pyEq_obj f h a b hab]
    exact richObj_truth h .eq eqM (slotCmp_eq h) a b
  · intro f h a b hab
    rw [pyNe_obj f h a b hab]
    exact richObj_truth h .ne neM (slotCmp_ne h) a b

/-! ## Instances, run on CPython 3.15.2 first

`Constant` nodes whose values are instances of `A`, whose `__eq__` returns an `Arr` whose
`__bool__` raises `ValueError('ambiguous')` (a numpy array): `compare` raises it. With `__eq__`
returning a true object it is `True` although the values are distinct objects (so `is` is wrong);
`Name` nodes whose `lineno` are a `P` and a `Q(P)`: `Q.__ne__` runs first (reflected, subclass
priority) and answers `True`, so `compare(..., compare_attributes=True)` is `False` although
`P.__ne__` would answer `False`. -/

def wConst : Cls :=
  { name := "Constant", mro := ["Constant", "expr", "AST", "object"],
    fields := some ["value", "kind"], attributes := some ["lineno"], fieldTypes := none,
    clsAttrs := [], props := [] }
def wA (r : Ref) : Cls :=
  { name := "A", mro := ["A", "object"], fields := none, attributes := none,
    fieldTypes := none, clsAttrs := [], props := [], eq := some ⟨[], .ret r⟩, unhash := true }
def wArr : Cls :=
  { name := "Arr", mro := ["Arr", "object"], fields := none, attributes := none,
    fieldTypes := none, clsAttrs := [], props := [] }
def wP : Cls :=
  { name := "P", mro := ["P", "object"], fields := none, attributes := none,
    fieldTypes := none, clsAttrs := [], props := [], ne := some ⟨[], .ret 6⟩ }
def wQ : Cls :=
  { name := "Q", mro := ["Q", "P", "object"], fields := none, attributes := none,
    fieldTypes := none, clsAttrs := [], props := [], ne := some ⟨[], .ret 7⟩ }

attribute [local instance] exceptDecEq

def ambiguous : Exn := excOf "ValueError" "ambiguous"

/-- Cells: two `Constant`s (0, 1) over two `A`s (2, 3); 4 the `Arr`; 5 `None`; 6 `False`; 7 `True`;
8, 9 a `P` and a `Q`; 10, 11 two `Constant`s with `lineno` 8 and 9 and the same value 5. -/
def wHeap (r : Ref) : Heap :=
  { classes := [wConst, wA r, wArr, wP, wQ],
    cells := [.obj 0 [("value", 2), ("kind", 5)] (.ok []) (.ok true),
              .obj 0 [("value", 3), ("kind", 5)] (.ok []) (.ok true),
              .obj 1 [] (.ok []) (.ok true), .obj 1 [] (.ok []) (.ok true),
              .obj 2 [] (.ok []) (.err ambiguous), .none, .bool false, .bool true,
              .obj 3 [] (.ok []) (.ok true), .obj 4 [] (.ok []) (.ok true),
              .obj 0 [("value", 5), ("kind", 5), ("lineno", 8)] (.ok []) (.ok true),
              .obj 0 [("value", 5), ("kind", 5), ("lineno", 9)] (.ok []) (.ok true)] }

theorem compare_examples :
    compare 20 (wHeap 4) 0 1 6 = .error ambiguous ∧
    compare 20 (wHeap 7) 0 1 6 = .ok true ∧
    compare 20 (wHeap 6) 0 1 6 = .ok false ∧
    compare 20 (wHeap 4) 10 11 6 = .ok true ∧
    compare 20 (wHeap 4) 10 11 7 = .ok false ∧
    compare 20 (wHeap 4) 11 10 7 = .ok false := by
  decide +kernel

end PyLean.PyGrammar.AstLib
