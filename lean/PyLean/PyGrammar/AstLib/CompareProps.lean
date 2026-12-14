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
`object.__ne__`: the negated truth value of `__eq__`, unless `NotImplemented`.

The builtin leaves (the remaining clauses). Numbers compare exactly across `bool`/`int`/`float`/
`complex` (a NaN is unequal even to itself), `str` and `bytes` by content, `None` and `...` equal
to themselves, other pairs of different builtin types unequal. A `list` is unequal to one of another
length, then compared item by item; a `tuple` item by item over the common prefix, then by length;
each item pair by `PyObject_RichCompareBool` (the same object is equal without a call). A `dict`:
unequal lengths are `False`; else each entry `(k, v)` of `a`, in order, is looked up in the table of
`b` (`dictTable`: the reviewed `DcHashTab` insertion, entry order) with `k`'s stored hash: the probe
sequence from `hash & mask` checks each index met (`dictDoLookupE`) and ends "not found" at an empty
one; an entry matches when its key is `k`, or (an exact `str` key in a unicode table) has the same
stored hash and text, or else has the same stored hash and `bool(stored == k)` is true, the stored
key on the left (`pyEq h f sk k`, which can run user code and raise); not found is `False`, an
exception propagates, and a found value is compared with `v` by `PyObject_RichCompareBool`. A `set`:
unequal sizes are `False`; else each element of `a`, in iteration order, is looked up in the table
of `b` built from the order its elements were added (`setTable`, `Heap.setIns`): blocks of
`linearProbes` slots along the probe sequence, an empty slot "not found", and a slot compared only on
an equal stored hash: the same object, two exact `str`s with the same text, or `bool(stored == x)`
(stored left, fallible). -/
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
    pyNe h f a b = protocol neM h a b (a != b)) ∧
  -- builtin leaves
  (∀ (f : Nat) (h : Heap) (a b : Ref) (x y : Num), numOf (h.get a) = some x → numOf (h.get b) = some y →
    pyEq h (f + 1) a b = .ok (numEq x y)) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (x y : List Nat),
    (h.get a = .str x ∧ h.get b = .str y) ∨ (h.get a = .bytes x ∧ h.get b = .bytes y) →
    pyEq h (f + 1) a b = .ok (x == y)) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (xs ys : List Ref), h.get a = .list xs → h.get b = .list ys →
    pyEq h (f + 1) a b = if xs.length != ys.length then .ok false else eqItems h f xs ys) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (xs ys : List Ref), h.get a = .tuple xs → h.get b = .tuple ys →
    pyEq h (f + 1) a b = eqItems h f xs ys) ∧
  (∀ (f : Nat) (h : Heap) (x y : Ref) (xs ys : List Ref),
    eqItems h (f + 1) (x :: xs) (y :: ys) =
      match (if x == y then .ok true else pyEq h f x y) with
      | .error e => .error e
      | .ok true => eqItems h f xs ys
      | .ok false => .ok false) ∧
  (∀ (f : Nat) (h : Heap), eqItems h (f + 1) [] [] = .ok true ∧
    ∀ (x : Ref) (xs : List Ref), eqItems h (f + 1) (x :: xs) [] = .ok false ∧
      eqItems h (f + 1) [] (x :: xs) = .ok false) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (xs ys : List (Ref × Ref)), h.get a = .dict xs → h.get b = .dict ys →
    pyEq h (f + 1) a b =
      if xs.length != ys.length then .ok false
      else match dictTable h.strText h.hashOf ys with
        | none => .error fuelExn
        | some d => dictEqE h f d xs) ∧
  (∀ (f : Nat) (h : Heap) (d : HDict') (k v : Ref) (r : List (Ref × Ref)),
    dictEqE h (f + 1) d ((k, v) :: r) =
      match dictLookupE h.strText (fun s k => pyEq h f s k) d k (h.hashOf k) with
      | .error e => .error e
      | .ok none => .ok false
      | .ok (some bv) =>
        match (if v == bv then .ok true else pyEq h f v bv) with
        | .error e => .error e
        | .ok false => .ok false
        | .ok true => dictEqE h f d r) ∧
  (∀ (f : Nat) (h : Heap) (d : HDict'), dictEqE h (f + 1) d [] = .ok true) ∧
  (∀ (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool) (t : CoreLibs.EnumDC.DTab Nat)
      (key : Nat) (hk : Int) (f i perturb : Nat),
    dictDoLookupE text eqB t key hk (f + 1) i perturb =
      match t.idx.getD i none with
      | none => .ok none
      | some ix =>
        match t.ents[ix]? with
        | none => .error fuelExn
        | some (sk, eh, _) =>
          match (if t.unicode then
                   if (text key).isSome then .ok (sk == key || (decide (eh = hk) && strEq text sk key))
                   else if eh = hk then eqB sk key
                   else .ok false
                 else if sk == key then .ok true
                 else if eh = hk then eqB sk key
                 else .ok false) with
          | .error e => .error e
          | .ok true => .ok (some ix)
          | .ok false =>
            dictDoLookupE text eqB t key hk f (DictSet.probeStep t.mask i perturb).1
              (DictSet.probeStep t.mask i perturb).2) ∧
  (∀ (f : Nat) (h : Heap) (a b : Ref) (xs ys : List Ref), h.get a = .set xs → h.get b = .set ys →
    pyEq h (f + 1) a b =
      if xs.length != ys.length then .ok false
      else match setTable h.hashOf (h.setOrder b ys) with
        | none => .error fuelExn
        | some t => setSubE h f t xs) ∧
  (∀ (f : Nat) (h : Heap) (t : CoreLibs.EnumDC.STab Ref) (x : Ref) (r : List Ref),
    setSubE h (f + 1) t (x :: r) =
      match setContainsE h.strText (fun s k => pyEq h f s k) t x (h.hashOf x) with
      | .error e => .error e
      | .ok false => .ok false
      | .ok true => setSubE h f t r) ∧
  (∀ (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool) (key : Nat) (hk : Int)
      (sk : Nat) (eh : Int),
    setCmpE text eqB key hk none = .ok .empty ∧
    setCmpE text eqB key hk (some (sk, eh)) =
      if eh = hk then
        if sk == key then .ok .found
        else if strEq text sk key then .ok .found
        else match eqB sk key with
          | .error e => .error e
          | .ok true => .ok .found
          | .ok false => .ok .noMatch
      else .ok .noMatch)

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro f h a b x y hx hy
    rw [pyEq]; simp only [hx, hy]
  · intro f h a b x y hxy
    rw [pyEq]
    rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [ha, hb, numOf]
  · intro f h a b xs ys ha hb
    rw [pyEq]; simp only [ha, hb, numOf]
  · intro f h a b xs ys ha hb
    rw [pyEq]; simp only [ha, hb, numOf]
  · intro f h x y xs ys
    rw [eqItems]
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · rfl
    · cases pyEq h f x y with
      | error e => rfl
      | ok b => cases b <;> rfl
  · intro f h
    refine ⟨rfl, fun x xs => ⟨rfl, rfl⟩⟩
  · intro f h a b xs ys ha hb
    rw [pyEq]; simp only [ha, hb, numOf]; try rfl
  · intro f h d k v r
    rw [dictEqE]; rfl
  · intro f h d
    rw [dictEqE]
  · intro text eqB t key hk f i perturb
    rw [dictDoLookupE]
    cases t.idx.getD i none with
    | none => rfl
    | some ix =>
      simp only [dictCheckE]
      cases t.ents[ix]? with
      | none => rfl
      | some e =>
        obtain ⟨sk, eh, _⟩ := e
        rfl
  · intro f h a b xs ys ha hb
    rw [pyEq]; simp only [ha, hb, numOf]; try rfl
  · intro f h t x r
    rw [setSubE]; rfl
  · intro text eqB key hk sk eh
    exact ⟨rfl, rfl⟩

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

/-! ## Builtin leaves, run on CPython 3.15.2 first

`A` has `__eq__` always `True` and `object.__hash__` (distinct hashes, here 1000 and 2000):
`compare(Constant({a1: 0}), Constant({a2: 0}))` and `compare(Constant({a1}), Constant({a2}))` are
`False` (no comparison runs), and become `True` when the two hashes are equal. `K1.__eq__` is
always `False`, `K2.__eq__` always `True`, both hash to 5: `{k1: 0}` vs `{k2: 0}` is `True` (the
stored `k2` is the left operand). `R.__eq__` raises `ValueError('r')`, hash 5: `{r1}` vs `{r2}`
raises. A NaN `n`: `Constant((n,))` vs `Constant((n,))` is `True` (identity inside the tuple),
`Constant(n)` vs `Constant(n)` is `False`. `B1`, `B2`, `X` hash to 5, `Z` to 6; `w` got `b1` then
`b2` (it iterates `b2`, `b1`), `v` is `{x, z}`; `B1.__eq__(x)` raises `ValueError('b1')`,
`B2.__eq__(x)` is `True`: `compare(Constant(v), Constant(w))` raises, because the probe meets `b1`
first; were `w` built in its iteration order, `b2` would answer first and the result be `False`. -/

def cls0 (name : String) (eq : Option CmpDef) : Cls :=
  { name, mro := [name, "object"], fields := none, attributes := none, fieldTypes := none,
    clsAttrs := [], props := [], eq }

def nanF : Binary64.F64 := Binary64.F64.ofBits 0x7FF8000000000000

/-- Classes: 0 `Constant`, 1 `A`, 2 `K1`, 3 `K2`, 4 `R`, 5 `B1`, 6 `B2`, 7 `X`, 8 `Z`. Cells: 0
`None`, 1 `False`, 2 `True`, 3 `0`; 4, 5 `a1`, `a2`; 6, 7 `{a1: 0}`, `{a2: 0}`; 8, 9 their
`Constant`s; 10, 11 `k1`, `k2`; 12, 13 `{k1: 0}`, `{k2: 0}`; 14, 15 their `Constant`s; 16, 17
`{a1}`, `{a2}`; 18, 19 their `Constant`s; 20, 21 `r1`, `r2`; 22, 23 `{r1}`, `{r2}`; 24, 25 their
`Constant`s; 26 a NaN; 27, 28 `(n,)` twice; 29, 30 their `Constant`s; 31, 32 `Constant(n)` twice;
33..36 `b1`, `b2`, `x`, `z`; 37 `v`, 38 `w`; 39, 40 their `Constant`s. -/
def lHeap (ha2 : Int) : Heap :=
  { classes := [wConst, cls0 "A" (some ⟨[], .ret 2⟩), cls0 "K1" (some ⟨[], .ret 1⟩),
      cls0 "K2" (some ⟨[], .ret 2⟩), cls0 "R" (some ⟨[], .raise (excOf "ValueError" "r")⟩),
      cls0 "B1" (some ⟨[((33, 35), .raise (excOf "ValueError" "b1"))], .ret 1⟩),
      cls0 "B2" (some ⟨[((34, 35), .ret 2)], .ret 1⟩), cls0 "X" none, cls0 "Z" none],
    cells := [.none, .bool false, .bool true, .int 0,
      .obj 1 [] (.ok []) (.ok true), .obj 1 [] (.ok []) (.ok true),
      .dict [(4, 3)], .dict [(5, 3)],
      .obj 0 [("value", 6), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 7), ("kind", 0)] (.ok []) (.ok true),
      .obj 2 [] (.ok []) (.ok true), .obj 3 [] (.ok []) (.ok true),
      .dict [(10, 3)], .dict [(11, 3)],
      .obj 0 [("value", 12), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 13), ("kind", 0)] (.ok []) (.ok true),
      .set [4], .set [5],
      .obj 0 [("value", 16), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 17), ("kind", 0)] (.ok []) (.ok true),
      .obj 4 [] (.ok []) (.ok true), .obj 4 [] (.ok []) (.ok true),
      .set [20], .set [21],
      .obj 0 [("value", 22), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 23), ("kind", 0)] (.ok []) (.ok true),
      .float nanF, .tuple [26], .tuple [26],
      .obj 0 [("value", 27), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 28), ("kind", 0)] (.ok []) (.ok true),
      .obj 0 [("value", 26), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 26), ("kind", 0)] (.ok []) (.ok true),
      .obj 5 [] (.ok []) (.ok true), .obj 6 [] (.ok []) (.ok true), .obj 7 [] (.ok []) (.ok true),
      .obj 8 [] (.ok []) (.ok true),
      .set [35, 36], .set [34, 33],
      .obj 0 [("value", 37), ("kind", 0)] (.ok []) (.ok true), .obj 0 [("value", 38), ("kind", 0)] (.ok []) (.ok true)],
    hashes := [(4, 1000), (5, ha2), (10, 5), (11, 5), (20, 5), (21, 5), (33, 5), (34, 5), (35, 5), (36, 6)],
    setIns := [(38, [33, 34])] }

theorem compare_leaf_examples :
    compare 30 (lHeap 2000) 8 9 1 = .ok false ∧
    compare 30 (lHeap 1000) 8 9 1 = .ok true ∧
    compare 30 (lHeap 2000) 14 15 1 = .ok true ∧
    compare 30 (lHeap 2000) 18 19 1 = .ok false ∧
    compare 30 (lHeap 1000) 18 19 1 = .ok true ∧
    compare 30 (lHeap 2000) 24 25 1 = .error (excOf "ValueError" "r") ∧
    compare 30 (lHeap 2000) 29 30 1 = .ok true ∧
    compare 30 (lHeap 2000) 31 32 1 = .ok false ∧
    compare 30 (lHeap 2000) 39 40 1 = .error (excOf "ValueError" "b1") ∧
    compare 30 { lHeap 2000 with setIns := [] } 39 40 1 = .ok false := by
  decide +kernel

end PyLean.PyGrammar.AstLib
