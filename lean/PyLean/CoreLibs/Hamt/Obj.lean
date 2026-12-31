import PyLean.CoreLibs.Hamt.Iter
import PyLean.CoreLibs.Blt.World

/-! The objects of Python/hamt.c, CPython 3.15.2: hamt, its three iterators, and the functions on them (:2212-2811) -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}

inductive Kind | items | keys | values
  deriving DecidableEq
/-- PyHamtIterator: hi_obj (NULL after tp_clear()), hi_iter, and hi_yield, which the kind stands for -/
structure ItObj (O : Type) where
  obj : Option O
  st : ItState O
  kind : Kind

/-- What the functions of the file ask the rest of the interpreter for, and the fields of their objects -/
structure World (O E S : Type) extends Keys O E S where
  /-- h_root and h_count; `Py_IS_TYPE(x, &_PyHamt_Type)`, which is false for an object that is not there yet; hamt_alloc() with the two fields filled -/
  tree : O → S → Node O × Int
  isHamt : O → S → Bool
  newTree : Node O → Int → S → O × S
  /-- the hamt_empty of the interpreter -/
  empty : O
  /-- the fields of an iterator, and whether the object is an iterator that is there -/
  iter : O → S → ItObj O
  isIter : O → S → Bool
  putIter : O → ItObj O → S → S
  newIter : ItObj O → S → O × S
  /-- a new tuple of two, and the items of a tuple of two that is there -/
  pair : O → O → S → O × S
  tuple : O → S → Option (O × O)
  none : O
  notImpl : O
  ofBool : Bool → O
  /-- PyErr_SetObject(): the exception of a class that it makes of an object -/
  setObject : String → O → S → E × S
  /-- `h_weakreflist != NULL`, PyObject_ClearWeakRefs(), and the memory freed -/
  weak : O → S → Bool
  clearWeak : O → S → S
  free : O → S → S

def lift (p : M E S α) : L E S α := ⟨fun _ s => some (p s), fun _ h => h⟩
def make (f : S → α × S) : L E S α := ⟨fun _ s => some (.ok (f s).1, (f s).2), fun _ h => h⟩
def raiseObj (W : World O E S) (cls : String) (o : O) : L E S α := ⟨fun _ s => some (.error (.out (W.setObject cls o s).1), (W.setObject cls o s).2), fun _ h => h⟩

variable [DecidableEq O]
/-- _PyHamt_Assoc() (:2213-2247) -/
def assoc_ (W : World O E S) (o key val : O) : L E S O := do
  let key_hash ← lift (hash_ W.toKeys key)
  withS fun s => do
    let r ← lift (nodeAssoc W.toKeys maxDepth (W.tree o s).1 0 key_hash key val false)
    match r.1 with
    | none => return o
    | some root => make fun s => W.newTree root (if r.2 = true then (W.tree o s).2 + 1 else (W.tree o s).2) s
/-- _PyHamt_Without() (:2250-2288) -/
def without_ (W : World O E S) (o key : O) : L E S O := do
  let key_hash ← lift (hash_ W.toKeys key)
  withS fun s => do
    match ← lift (nodeWithout W.toKeys maxDepth (W.tree o s).1 0 key_hash key) with
    | .empty => return W.empty
    | .notFound => return o
    | .new root => make fun s => W.newTree root ((W.tree o s).2 - 1) s
/-- hamt_find() (:2291-2304) and _PyHamt_Find() (:2307-2321): `none` for F_NOT_FOUND and 0, a value for F_FOUND and 1 -/
def find_ (W : World O E S) (o key : O) : L E S (Option O) := withS fun s =>
  if (W.tree o s).2 = 0 then return none
  else do
    let key_hash ← lift (hash_ W.toKeys key)
    withS fun s => lift (nodeFind W.toKeys maxDepth (W.tree o s).1 0 key_hash key)
/-- hamt_iterator_next() as a step of a program -/
def walk (st : ItState O) : L E S (Nx O × ItState O) := ⟨fun n s => (iterNext n st).map fun r => (.ok r, s), fun {n m s y} l h => by
  cases e : iterNext n st with
  | none => rw [e] at h; cases h
  | some r => rw [e] at h; rw [next_more l e]; exact h⟩
/-- _PyHamt_Eq() (:2324-2385) -/
def eq_ (W : World O E S) (v w : O) : L E S Bool :=
  if v = w then return true
  else withS fun s => if (W.tree v s).2 ≠ (W.tree w s).2 then return false
    else loop (fun st => do
      let r ← walk st
      match r.1 with
      | .never => lift never
      | .ended => return .inr true
      | .item (k, x) => do
        match ← find_ W w k with
        | none => return .inr false
        | some y => do let cmp ← lift (same_ W.toKeys x y); if cmp = true then return .inl r.2 else return .inr false) (iterInit_ (W.tree v s).1)
/-- _PyHamt_Len() (:2388-2391), hamt_tp_len() (:2722-2726) -/
def len_ (W : World O E S) (o : O) : L E S Int := withS fun s => return (W.tree o s).2
/-- _PyHamt_New() (:2412-2418), and hamt_tp_new() (:2626-2629), which does not look at its arguments -/
def new_ (W : World O E S) : L E S O := return W.empty
def tpNew_ (W : World O E S) (_type : O) (_args : List O) (_kwds : List (String × O)) : L E S O := new_ W

/-- hamt_baseiter_new() (:2516-2532) -/
def baseiterNew_ (W : World O E S) (kind : Kind) (o : O) : L E S O := make fun s => W.newIter ⟨some o, iterInit_ (W.tree o s).1, kind⟩ s
/-- _PyHamt_NewIterItems(), _PyHamt_NewIterKeys(), _PyHamt_NewIterValues() (:2561-2566, :2584-2589, :2607-2612); the methods items(), keys() and values() (:2785-2803) and hamt_tp_iter() (:2729-2733) call them. -/
def newIterItems_ (W : World O E S) (o : O) : L E S O := baseiterNew_ W .items o
def newIterKeys_ (W : World O E S) (o : O) : L E S O := baseiterNew_ W .keys o
def newIterValues_ (W : World O E S) (o : O) : L E S O := baseiterNew_ W .values o
/-- hamt_iter_yield_items(), hamt_iter_yield_keys(), hamt_iter_yield_values() (:2555-2558, :2578-2581, :2601-2604) -/
def yield_ (W : World O E S) : Kind → O → O → L E S O
  | .items, k, v => make (W.pair k v)
  | .keys, k, _ => return k
  | .values, _, v => return v
/-- hamt_baseiter_tp_iternext() (:2478-2498); StopIteration has no argument. -/
def iternext_ (W : World O E S) (i : O) : L E S O := withS fun s => do
  let r ← walk (W.iter i s).st
  let _ ← make fun s => ((), W.putIter i { W.iter i s with st := r.2 } s)
  match r.1 with
  | .never => lift never
  | .ended => fail "StopIteration" ""
  | .item (k, v) => withS fun s => yield_ W (W.iter i s).kind k v
/-- hamt_baseiter_tp_len() (:2501-2509) -/
def iterLen_ (W : World O E S) (i : O) : L E S Int := withS fun s => match (W.iter i s).obj with | none => return 0 | some o => return (W.tree o s).2
/-- hamt_baseiter_tp_clear() (:2450-2459) -/
def iterClear_ (W : World O E S) (i : O) : L E S Unit := make fun s => ((), W.putIter i { W.iter i s with obj := none, st := { (W.iter i s).st with level := -1 } } s)

inductive Cmp | lt | le | eq | ne | gt | ge
  deriving DecidableEq
/-- hamt_tp_richcompare() (:2671-2692) -/
def compare_ (W : World O E S) (v w : O) (op : Cmp) : L E S O := withS fun s =>
  if ¬W.isHamt v s = true ∨ ¬W.isHamt w s = true ∨ (op ≠ .eq ∧ op ≠ .ne) then return W.notImpl
  else do let res ← eq_ W v w; return W.ofBool (if op = .ne then !res else res)
/-- hamt_tp_contains() (:2695-2700) -/
def contains_ (W : World O E S) (o key : O) : L E S Bool := do let r ← find_ W o key; return r.isSome
/-- hamt_tp_subscript() (:2703-2719) -/
def subscript_ (W : World O E S) (o key : O) : L E S O := do
  match ← find_ W o key with | some v => return v | none => raiseObj W "KeyError" key
/-- hamt_py_set() (:2736-2747), hamt_py_get() (:2750-2775), hamt_py_delete() (:2778-2782) -/
def pySet_ (W : World O E S) (o : O) (args : List O) : L E S O := do
  checkArgs "set" args.length 2 2
  match args with | [key, val] => assoc_ W o key val | _ => lift never
def pyGet_ (W : World O E S) (o : O) (args : List O) : L E S O := do
  checkArgs "get" args.length 1 2
  match args with
  | key :: rest => do match ← find_ W o key with | some v => return v | none => return rest.headD W.none
  | [] => lift never
def pyDelete_ (W : World O E S) (o key : O) : L E S O := without_ W o key
/-- hamt_tp_dealloc() (:2649-2668) -/
def dealloc_ (W : World O E S) (o : O) : L E S Unit := if o = W.empty then return () else make fun s =>
  let s := if W.weak o s = true then W.clearWeak o s else s
  ((), W.free o s)

/-! ### The laws -/
/-- Each hamt that is there stays one and has the same tree. -/
def Keeps (W : World O E S) (s s' : S) : Prop := ∀ o, W.isHamt o s = true → W.isHamt o s' = true ∧ W.tree o s' = W.tree o s
/-- What a step leaves as it is: the hamts, the iterators and the tuples of two that are there -/
structure Same (W : World O E S) (s s' : S) : Prop where
  hamt : Keeps W s s'
  iter : ∀ i, W.isIter i s = true → W.isIter i s' = true ∧ W.iter i s' = W.iter i s
  tuple : ∀ t p, W.tuple t s = some p → W.tuple t s' = some p
/-- No step of the outside changes the fields of a hamt, of an iterator or of a tuple, but putIter those of its iterator; a new object was not there before. -/
structure Frozen (W : World O E S) : Prop where
  hash : ∀ k s, Same W s (W.hash k s).2
  eq : ∀ a b s, Same W s (W.eq a b s).2
  new : ∀ t c s, W.isHamt (W.newTree t c s).1 s = false ∧ W.isHamt (W.newTree t c s).1 (W.newTree t c s).2 = true ∧ W.tree (W.newTree t c s).1 (W.newTree t c s).2 = (t, c) ∧ Same W s (W.newTree t c s).2
  empty : ∀ s, W.isHamt W.empty s = true ∧ W.tree W.empty s = (emptyNode, 0)
  iter : ∀ x s, W.isIter (W.newIter x s).1 s = false ∧ W.isIter (W.newIter x s).1 (W.newIter x s).2 = true ∧ W.iter (W.newIter x s).1 (W.newIter x s).2 = x ∧ Same W s (W.newIter x s).2
  putIter : ∀ i x s, W.isIter i s = true → W.isIter i (W.putIter i x s) = true ∧ W.iter i (W.putIter i x s) = x ∧ Keeps W s (W.putIter i x s) ∧
    (∀ j, j ≠ i → W.isIter j s = true → W.isIter j (W.putIter i x s) = true ∧ W.iter j (W.putIter i x s) = W.iter j s) ∧ ∀ t p, W.tuple t s = some p → W.tuple t (W.putIter i x s) = some p
  pair : ∀ a b s, W.tuple (W.pair a b s).1 s = none ∧ W.tuple (W.pair a b s).1 (W.pair a b s).2 = some (a, b) ∧ Same W s (W.pair a b s).2
/-- The keys (K) behave: each answer of hash() folds to h, each answer of `==` is the one of q, which is symmetric and transitive and holds only for keys of the same hash. They can raise. -/
structure Good (W : World O E S) (h : O → H32) (q : O → O → Bool) (K : O → Prop) : Prop where
  hash : ∀ k s i s', K k → W.hash k s = (.ok i, s') → fold32 i = h k
  eq : ∀ a b s r s', K a → K b → W.eq a b s = (.ok r, s') → r = q a b
  respects : ∀ a b, K a → K b → q a b = true → h a = h b
  symm : ∀ a b, K a → K b → q a b = q b a
  trans : ∀ a b c, K a → K b → K c → Like q a b → Like q b c → Like q a c
/-- The pairs of a hamt, in the order of the tree -/
def items (W : World O E S) (o : O) (s : S) : List (O × O) := (W.tree o s).1.pairs
/-- A hamt as the functions of the file make it: a well-formed tree, whose keys are of K and no two of them alike, and h_count is their number. -/
structure Wf (W : World O E S) (h : O → H32) (q : O → O → Bool) (K : O → Prop) (o : O) (s : S) : Prop where
  is : W.isHamt o s = true
  shape : Shape h maxDepth 0 0#32 (W.tree o s).1
  count : (W.tree o s).2 = ((items W o s).length : Nat)
  apart : (items W o s).Pairwise fun a b => ¬Like q a.1 b.1
  keys : ∀ p ∈ items W o s, K p.1
/-- What is asked for a key k: its hash and those of the stored keys, and `==` of k with stored keys -/
def AskH (k : O) (l : List (O × O)) (a : O) : Prop := a = k ∨ ∃ p ∈ l, p.1 = a
def AskE (k : O) (l : List (O × O)) (a b : O) : Prop := a = k ∧ ∃ p ∈ l, p.1 = b
/-- For without() the stored key can stand on the left too (:1021). -/
def AskW (k : O) (l : List (O × O)) (a b : O) : Prop := AskE k l a b ∨ AskE k l b a
/-- The result is the exception of the hash or `==` that was asked last. -/
def Fails (W : World O E S) (H : O → Prop) (A : O → O → Prop) (s : S) (y : Res E S β) : Prop :=
  ∃ e s0 s', y = (.error (.out e), s') ∧ Asks W.toKeys H A s s0 ∧ Raised W.toKeys H A e s0 s'
def FindAt (W : World O E S) (q : O → O → Bool) (o k : O) (s : S) (y : Res E S (Option O)) : Prop :=
  (items W o s = [] → y = (.ok none, s)) ∧
  (items W o s ≠ [] → Fails W (· = k) (AskE k (items W o s)) s y ∨ ∃ r s', y = (.ok r, s') ∧ Asks W.toKeys (· = k) (AskE k (items W o s)) s s' ∧
    match r with | none => ∀ p ∈ items W o s, ¬Like q k p.1 | some v => ∃ k0, (k0, v) ∈ items W o s ∧ Like q k k0)
def AssocAt (W : World O E S) (h : O → H32) (q : O → O → Bool) (K : O → Prop) (o k v : O) (s : S) (y : Res E S O) : Prop :=
  Fails W (AskH k (items W o s)) (AskE k (items W o s)) s y ∨ ∃ o' s1 s', y = (.ok o', s') ∧ Asks W.toKeys (AskH k (items W o s)) (AskE k (items W o s)) s s1 ∧ Keeps W s s' ∧ Wf W h q K o' s' ∧
    ((o' = o ∧ s' = s1 ∧ (∃ k0, (k0, v) ∈ items W o s ∧ Like q k k0) ∧ onPath maxDepth (W.tree o s).1 0 (h k) = false) ∨
     ((∃ t c, (o', s') = W.newTree t c s1) ∧ W.isHamt o' s = false ∧ ∃ A k0 v0 B, items W o s = A ++ (k0, v0) :: B ∧ items W o' s' = A ++ (k0, v) :: B ∧ Like q k k0 ∧ (v0 = v → onPath maxDepth (W.tree o s).1 0 (h k) = true)) ∨
     ((∃ t c, (o', s') = W.newTree t c s1) ∧ W.isHamt o' s = false ∧ (∃ A B, items W o s = A ++ B ∧ items W o' s' = A ++ (k, v) :: B) ∧ ∀ p ∈ items W o s, ¬Like q k p.1))
def WithoutAt (W : World O E S) (h : O → H32) (q : O → O → Bool) (K : O → Prop) (o k : O) (s : S) (y : Res E S O) : Prop :=
  Fails W (· = k) (AskW k (items W o s)) s y ∨ ∃ o' s1 s', y = (.ok o', s') ∧ Asks W.toKeys (· = k) (AskW k (items W o s)) s s1 ∧ Keeps W s s' ∧ Wf W h q K o' s' ∧
    ((o' = o ∧ s' = s1 ∧ ∀ p ∈ items W o s, ¬Like q k p.1) ∨
     (o' = W.empty ∧ s' = s1 ∧ ∃ p, items W o s = [p] ∧ Like q k p.1) ∨
     ((∃ t c, (o', s') = W.newTree t c s1) ∧ W.isHamt o' s = false ∧ ∃ A p B, items W o s = A ++ p :: B ∧ items W o' s' = A ++ B ∧ A ++ B ≠ [] ∧ Like q k p.1))
/-- `==` of the pairs that are left with those of w: each key is looked up in w, then the two values are compared, and the first difference or exception ends it. -/
def EqAt (W : World O E S) (q : O → O → Bool) (w : O) : List (O × O) → S → Res E S Bool → Prop
  | [], s, y => y = (.ok true, s)
  | (k, x) :: l, s, y => ∃ r, FindAt W q w k s r ∧ On r y fun o s => (o = none → y = (.ok false, s)) ∧ ∀ x', o = some x' →
      (x = x' → EqAt W q w l s y) ∧ (x ≠ x' → Ask (W.eq x x' s) y fun b s => (b = true → EqAt W q w l s y) ∧ (¬b = true → y = (.ok false, s)))
def SameAt (W : World O E S) (q : O → O → Bool) (v w : O) (s : S) (y : Res E S Bool) : Prop :=
  (v = w → y = (.ok true, s)) ∧ (v ≠ w → ((items W v s).length ≠ (items W w s).length → y = (.ok false, s)) ∧ ((items W v s).length = (items W w s).length → EqAt W q w (items W v s) s y))
/-- An iterator has still these pairs to give. -/
def Has (W : World O E S) (i : O) (l : List (O × O)) (s : S) : Prop := W.isIter i s = true ∧ ∃ m, m ≤ maxDepth ∧ Open (W.iter i s).st m ∧ rest (W.iter i s).st m = l
def NewIterAt (W : World O E S) (kind : Kind) (o : O) (s : S) (y : Res E S O) : Prop :=
  ∃ i s', y = (.ok i, s') ∧ W.isIter i s = false ∧ Same W s s' ∧ Has W i (items W o s) s' ∧ (W.iter i s').obj = some o ∧ (W.iter i s').kind = kind
def NextAt (W : World O E S) (i : O) (l : List (O × O)) (s : S) (y : Res E S O) : Prop :=
  ∃ s1, Keeps W s s1 ∧ ((∀ j, j ≠ i → W.isIter j s = true → W.isIter j s1 = true ∧ W.iter j s1 = W.iter j s) ∧ ∀ t p, W.tuple t s = some p → W.tuple t s1 = some p) ∧ (W.iter i s1).obj = (W.iter i s).obj ∧ (W.iter i s1).kind = (W.iter i s).kind ∧
    (l = [] → Has W i [] s1 ∧ (W.iter i s1).st.level < 0 ∧ y = (.error (.new "StopIteration" ""), s1)) ∧
    ∀ k v l', l = (k, v) :: l' → Has W i l' s1 ∧ y = match (W.iter i s).kind with
      | .items => (.ok (W.pair k v s1).1, (W.pair k v s1).2)
      | .keys => (.ok k, s1)
      | .values => (.ok v, s1)
/-- Each pair of l once and in this order, by one call of next() after the other, then StopIteration each time. Between two calls anything may happen that leaves this iterator as it is. A tuple is a new one, with this key and this value. -/
def GivesAll (W : World O E S) (nx : O → L E S O) (i : O) (kind : Kind) : List (O × O) → S → Prop
  | [], s => ∃ s', Gives (nx i) s (.error (.new "StopIteration" ""), s') ∧ ∀ s2, W.iter i s2 = W.iter i s' → Gives (nx i) s2 (.error (.new "StopIteration" ""), W.putIter i (W.iter i s2) s2)
  | (k, v) :: l, s => ∃ x s', Gives (nx i) s (.ok x, s') ∧ (match kind with
      | .items => W.tuple x s = none ∧ W.tuple x s' = some (k, v)
      | .keys => x = k
      | .values => x = v) ∧ ∀ s2, W.isIter i s2 = true → W.iter i s2 = W.iter i s' → GivesAll W nx i kind l s2
/-- p ends with a result for which Q holds. -/
def Does (p : L E S α) (s : S) (Q : Res E S α → Prop) : Prop := ∃ y, Gives p s y ∧ Q y

theorem does_one {p : L E S α} {s Q y} (h : Does p s Q) (g : Gives p s y) : Q y := by obtain ⟨z, a, b⟩ := h; rw [gives_one g a]; exact b
theorem does_run {p : L E S α} {s Q y} (h : ∀ n, p.run n s = some y) (q : Q y) : Does p s Q := ⟨y, ⟨0, h 0⟩, q⟩
theorem does_bind {p : L E S α} {k : α → L E S β} {s} {P : Res E S α → Prop} {Q : Res E S β → Prop} (h : Does p s P) (g : ∀ y, P y → match y with | (.ok a, s) => Does (k a) s Q | (.error e, s) => Q (.error e, s)) : Does (p >>= k) s Q := by
  obtain ⟨y, a, b⟩ := h
  have := g y b
  rcases y with ⟨e | x, s'⟩
  · exact ⟨(.error e, s'), gives_bind.2 ⟨_, a, rfl⟩, this⟩
  · obtain ⟨z, c, d⟩ := this; exact ⟨z, gives_bind.2 ⟨_, a, c⟩, d⟩
theorem does_lift {p : M E S α} {k : α → L E S β} {s} {Q : Res E S β → Prop} (g : match p s with | (.ok a, s) => Does (k a) s Q | (.error e, s) => Q (.error e, s)) : Does (lift p >>= k) s Q :=
  does_bind (P := fun y => y = p s) ⟨p s, ⟨0, rfl⟩, rfl⟩ fun y e => by rw [e]; exact g

omit [DecidableEq O] in
theorem hash_keeps {W : World O E S} (f : Frozen W) {k s r s'} (e : W.hash k s = (r, s')) : Keeps W s s' := by have := (f.hash k s).hamt; rw [e] at this; exact this
omit [DecidableEq O] in
theorem eq_keeps {W : World O E S} (f : Frozen W) {a b s r s'} (e : W.eq a b s = (r, s')) : Keeps W s s' := by have := (f.eq a b s).hamt; rw [e] at this; exact this
omit [DecidableEq O] in
theorem asks_keeps {W : World O E S} (f : Frozen W) {H A s s'} (a : Asks W.toKeys H A s s') : Keeps W s s' := by
  induction a with
  | refl => exact fun o e => ⟨e, rfl⟩
  | hash _ _ e ih => intro o i; obtain ⟨a, b⟩ := ih o i; have := hash_keeps f e o a; exact ⟨this.1, this.2.trans b⟩
  | eq _ _ e ih => intro o i; obtain ⟨a, b⟩ := ih o i; have := eq_keeps f e o a; exact ⟨this.1, this.2.trans b⟩
omit [DecidableEq O] in
theorem Keeps.trans {W : World O E S} {s s' s''} (a : Keeps W s s') (b : Keeps W s' s'') : Keeps W s s'' := fun o i => by
  obtain ⟨c, d⟩ := a o i; obtain ⟨e, g⟩ := b o c; exact ⟨e, g.trans d⟩
theorem agree0 {a b : H32} : Agree 0 a b := fun _ l => absurd l (Nat.not_lt_zero _)
theorem good_steady {W : World O E S} {h q K} (g : Good W h q K) {H : O → Prop} {A : O → O → Prop} (a : ∀ k, H k → K k) (b : ∀ x y, A x y → K x ∧ K y) : Steady W.toKeys h q H A where
  hash k s i s' hk e := g.hash k s i s' (a k hk) e
  eq x y s r s' hk e := g.eq x y s r s' (b _ _ hk).1 (b _ _ hk).2 e
  respects x y hk e := g.respects x y (b _ _ hk).1 (b _ _ hk).2 e
omit [DecidableEq O] in
theorem fails_first {W : World O E S} {H : O → Prop} {A : O → O → Prop} {s s1 : S} {y : Res E S β} (a : Asks W.toKeys H A s s1) (f : Fails W H A s1 y) : Fails W H A s y := by
  obtain ⟨e, s0, s', b, c, d⟩ := f; exact ⟨e, s0, s', b, a.trans c, d⟩
omit [DecidableEq O] in
theorem fails_map {W : World O E S} {H : O → Prop} {A : O → O → Prop} {s : S} {e s'} (f : Fails W H A s (β := α) (.error e, s')) : Fails W H A s (β := β) (.error e, s') := by
  obtain ⟨e', s0, s'', b, c, d⟩ := f; cases b; exact ⟨_, s0, _, rfl, c, d⟩

section
variable {W : World O E S} {h : O → H32} {q : O → O → Bool} {K : O → Prop}
theorem len_zero {o s} (w : Wf W h q K o s) : (W.tree o s).2 = 0 ↔ items W o s = [] := by
  rw [w.count]; constructor
  · intro e; exact List.length_eq_zero_iff.1 (Int.ofNat.inj e)
  · intro e; rw [e]; rfl
omit [DecidableEq O] in
/-- A step of the tree program under a program with one more step -/
theorem does_tri {H A} {p : M E S α} {P : α → Prop} {k : α → L E S β} {s s1} {Q : Res E S β → Prop} (a0 : Asks W.toKeys H A s s1) (t : Tri W.toKeys H A p P) (f : ∀ y, Fails W H A s y → Q y)
    (g : ∀ a s2, Asks W.toKeys H A s s2 → P a → Does (k a) s2 Q) : Does (lift p >>= k) s1 Q := by
  refine does_lift ?_
  rcases t s1 with ⟨a, s2, e, pa, r⟩ | ⟨e, s0, s2, r, x, z⟩
  · rw [e]; exact g a s2 (a0.trans r) pa
  · rw [r]; exact f _ ⟨e, s0, s2, rfl, a0.trans x, z⟩

theorem find_does (g : Good W h q K) (f : Frozen W) {o k s} (w : Wf W h q K o s) (hk : K k) : Does (find_ W o k) s (FindAt W q o k s) := by
  unfold find_
  show Does (if (W.tree o s).2 = 0 then _ else _ : L E S (Option O)) s _
  by_cases c : (W.tree o s).2 = 0
  · rw [ite_eq_left c]; exact ⟨_, gives_pure.1 rfl, fun _ => rfl, fun n => absurd ((len_zero w).1 c) n⟩
  · rw [ite_eq_right c]
    have ne : items W o s ≠ [] := fun e => c ((len_zero w).2 e)
    have st : Steady W.toKeys h q (· = k) (AskE k (items W o s)) := good_steady g (fun _ e => by rw [e]; exact hk) fun x y ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact hk, by rw [← e2]; exact w.keys p m⟩
    refine does_tri .refl (tri_hash st rfl) (fun y z => ⟨fun e => absurd e ne, fun _ => .inl z⟩) fun a s1 r e => ?_
    subst e
    have kp := asks_keeps f r o w.is
    show Does (lift (nodeFind W.toKeys maxDepth (W.tree o s1).1 0 (h k) k)) s1 _
    rw [kp.2]
    rcases find_tri (H := (· = k)) st (n := maxDepth) (s := 0) rfl (by decide) (W.tree o s).1 0#32 k w.shape agree0 (fun p m => ⟨rfl, p, m, rfl⟩) s1 with ⟨a, s2, e, pa, r'⟩ | ⟨e, s0, s2, e', x, z⟩
    · refine does_run (y := (.ok a, s2)) (fun _ => congrArg some e) ⟨fun e => absurd e ne, fun _ => .inr ⟨a, s2, rfl, r.trans r', ?_⟩⟩
      cases a <;> exact pa
    · exact does_run (y := (.error (.out e), s2)) (fun _ => congrArg some e') ⟨fun e => absurd e ne, fun _ => .inl ⟨e, s0, s2, rfl, r.trans x, z⟩⟩

theorem new_wf (f : Frozen W) {t} {c : Int} {s} (sh : Shape h maxDepth 0 0#32 t) (e : c = (t.pairs.length : Nat)) (a : t.pairs.Pairwise fun a b => ¬Like q a.1 b.1) (ks : ∀ p ∈ t.pairs, K p.1) :
    Wf W h q K (W.newTree t c s).1 (W.newTree t c s).2 ∧ items W (W.newTree t c s).1 (W.newTree t c s).2 = t.pairs := by
  obtain ⟨_, b, d, _⟩ := f.new t c s
  have i : items W (W.newTree t c s).1 (W.newTree t c s).2 = t.pairs := by unfold items; rw [d]
  exact ⟨⟨b, by rw [d]; exact sh, by rw [i, d]; exact e, by rw [i]; exact a, by rw [i]; exact ks⟩, i⟩
theorem wf_keeps {o s s'} (w : Wf W h q K o s) (k : Keeps W s s') : Wf W h q K o s' ∧ items W o s' = items W o s := by
  obtain ⟨a, b⟩ := k o w.is
  have i : items W o s' = items W o s := by unfold items; rw [b]
  exact ⟨⟨a, by rw [b]; exact w.shape, by rw [i, b]; exact w.count, by rw [i]; exact w.apart, by rw [i]; exact w.keys⟩, i⟩
theorem not_like (g : Good W h q K) {a b c : O} (ka : K a) (kb : K b) (kc : K c) (l : Like q a b) : Like q a c ↔ Like q b c :=
  ⟨fun m => g.trans b a c kb ka kc ((like_sym (g.symm a b ka kb)).1 l) m, fun m => g.trans a b c ka kb kc l m⟩

theorem assoc_does (g : Good W h q K) (f : Frozen W) {o k v s} (w : Wf W h q K o s) (hk : K k) : Does (assoc_ W o k v) s (AssocAt W h q K o k v s) := by
  unfold assoc_
  have st : Steady W.toKeys h q (AskH k (items W o s)) (AskE k (items W o s)) := good_steady g (fun a e => by
    rcases e with e | ⟨p, m, e⟩
    · rw [e]; exact hk
    · rw [← e]; exact w.keys p m) fun x y ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact hk, by rw [← e2]; exact w.keys p m⟩
  refine does_tri .refl (tri_hash st (.inl rfl)) (fun y z => .inl z) fun a s1 r e => ?_
  subst e
  have kp := asks_keeps f r o w.is
  show Does (lift (nodeAssoc W.toKeys maxDepth (W.tree o s1).1 0 (h k) k v false) >>= _) s1 _
  rw [kp.2]
  refine does_tri r (assoc_tri st (n := maxDepth) (s := 0) rfl (by decide) (W.tree o s).1 0#32 k v false w.shape agree0 (.inl rfl) (fun p m => .inr ⟨p, m, rfl⟩) fun p m => ⟨rfl, p, m, rfl⟩) (fun y z => .inl z) fun a s2 r2 pa => ?_
  have k2 := asks_keeps f r2
  have ap := w.apart
  have ks := w.keys
  unfold AsPost at pa
  rcases pa with ⟨e, pt, A, k0, B, e1, lk⟩ | ⟨t', e, sh, pa⟩
  · rw [e]; exact ⟨_, gives_pure.1 rfl, .inr ⟨o, s2, s2, rfl, r2, k2, (wf_keeps w k2).1, .inl ⟨rfl, rfl, ⟨k0, by show _ ∈ (W.tree o s).1.pairs; rw [e1]; simp, lk⟩, pt⟩⟩⟩
  · rw [e]
    have ct : (W.tree o s2).2 = ((items W o s).length : Nat) := by rw [(k2 o w.is).2]; exact w.count
    refine ⟨_, ⟨0, rfl⟩, .inr ⟨_, s2, _, rfl, r2, ?_⟩⟩
    have kn : ∀ c, Keeps W s (W.newTree t' c s2).2 := fun c => k2.trans (f.new t' c s2).2.2.2.hamt
    have fr : ∀ c, W.isHamt (W.newTree t' c s2).1 s = false := fun c => by
      cases z : W.isHamt (W.newTree t' c s2).1 s with
      | false => rfl
      | true => have := (k2 _ z).1; rw [(f.new t' c s2).1] at this; cases this
    dsimp only
    rcases pa with ⟨e2, A, k0, v0, B, e1, e3, lk, pt⟩ | ⟨e2, ⟨A, B, e1, e3⟩, no⟩
    · rw [ite_eq_right (by rw [e2]; decide)]
      have e1 : items W o s = A ++ (k0, v0) :: B := e1
      rw [e1] at ap ks
      have := new_wf (W := W) (q := q) (K := K) f (s := s2) (c := (W.tree o s2).2) sh (by rw [ct, e1, e3]; simp)
        (by rw [e3]; rw [List.pairwise_append, List.pairwise_cons] at ap ⊢; exact ⟨ap.1, ⟨ap.2.1.1, ap.2.1.2⟩, fun a m b n => by
            rcases List.mem_cons.1 n with n | n
            · rw [n]; exact ap.2.2 a m (k0, v0) (.head _)
            · exact ap.2.2 a m b (.tail _ n)⟩)
        (by rw [e3]; intro p m; rcases List.mem_append.1 m with m | m
            · exact ks p (List.mem_append_left _ m)
            · rcases List.mem_cons.1 m with m | m
              · rw [m]; exact ks (k0, v0) (by simp)
              · exact ks p (List.mem_append_right _ (.tail _ m)))
      exact ⟨kn _, this.1, .inr (.inl ⟨⟨_, _, rfl⟩, fr _, A, k0, v0, B, e1, by rw [this.2, e3], lk, pt⟩)⟩
    · rw [ite_eq_left e2]
      have no : ∀ p ∈ items W o s, ¬Like q k p.1 := fun p m l => no p m (by rw [like_hash st ⟨rfl, p, m, rfl⟩ l]) l
      have e1 : items W o s = A ++ B := e1
      rw [e1] at ap ks no
      have := new_wf (W := W) (q := q) (K := K) f (s := s2) (c := (W.tree o s2).2 + 1) sh (by rw [ct, e1, e3]; simp; omega)
        (by rw [e3]; rw [List.pairwise_append] at ap; rw [List.pairwise_append, List.pairwise_cons]; exact ⟨ap.1, ⟨fun b m => no b (List.mem_append_right _ m), ap.2.1⟩, fun a m b n => by
            rcases List.mem_cons.1 n with n | n
            · rw [n]; exact fun l => no a (List.mem_append_left _ m) ((like_sym (g.symm _ _ (ks a (List.mem_append_left _ m)) hk)).1 l)
            · exact ap.2.2 a m b n⟩)
        (by rw [e3]; intro p m; rcases List.mem_append.1 m with m | m
            · exact ks p (List.mem_append_left _ m)
            · rcases List.mem_cons.1 m with m | m
              · rw [m]; exact hk
              · exact ks p (List.mem_append_right _ m))
      exact ⟨kn _, this.1, .inr (.inr ⟨⟨_, _, rfl⟩, fr _, ⟨A, B, e1, by rw [this.2, e3]⟩, by rw [e1]; exact no⟩)⟩

theorem empty_wf (f : Frozen W) (s : S) : Wf W h q K W.empty s := by
  obtain ⟨a, b⟩ := f.empty s
  have i : items W W.empty s = [] := by unfold items; rw [b]; exact pairs_empty
  exact ⟨a, by rw [b]; exact empty_shape (by decide) (by decide), by rw [b, i]; rfl, by rw [i]; exact .nil, by rw [i]; nofun⟩
theorem without_does (g : Good W h q K) (f : Frozen W) {o k s} (w : Wf W h q K o s) (hk : K k) : Does (without_ W o k) s (WithoutAt W h q K o k s) := by
  unfold without_
  have both : ∀ x y, AskW k (items W o s) x y → K x ∧ K y := fun x y e => by
    rcases e with ⟨e, p, m, e2⟩ | ⟨e, p, m, e2⟩ <;> rw [e, ← e2]
    · exact ⟨hk, w.keys p m⟩
    · exact ⟨w.keys p m, hk⟩
  have st : Steady W.toKeys h q (· = k) (AskW k (items W o s)) := good_steady g (fun a e => by rw [e]; exact hk) both
  refine does_tri .refl (tri_hash st rfl) (fun y z => .inl z) fun a s1 r e => ?_
  subst e
  have kp := asks_keeps f r o w.is
  show Does (lift (nodeWithout W.toKeys maxDepth (W.tree o s1).1 0 (h k) k) >>= _) s1 _
  rw [kp.2]
  refine does_tri r (without_tri st (fun a b m => g.symm a b (both a b m).1 (both a b m).2) (n := maxDepth) (s := 0) rfl (by decide) (by decide) (W.tree o s).1 0#32 k w.shape agree0 fun p m => ⟨.inl ⟨rfl, p, m, rfl⟩, .inr ⟨rfl, p, m, rfl⟩⟩) (fun y z => .inl z) fun a s2 r2 pa => ?_
  have k2 := asks_keeps f r2
  cases a with
  | notFound => exact ⟨_, gives_pure.1 rfl, .inr ⟨o, s2, s2, rfl, r2, k2, (wf_keeps w k2).1, .inl ⟨rfl, rfl, pa⟩⟩⟩
  | empty => exact ⟨_, gives_pure.1 rfl, .inr ⟨_, s2, s2, rfl, r2, k2, empty_wf f s2, .inr (.inl ⟨rfl, rfl, pa⟩)⟩⟩
  | new t' =>
    obtain ⟨⟨A, p, B, e1, e3, lk⟩, ne, sh⟩ := pa
    have sh : Shape h maxDepth 0 0#32 t' := by
      rcases sh with sh | ⟨z, _⟩
      · exact sh
      · cases z
    have ct : (W.tree o s2).2 = ((items W o s).length : Nat) := by rw [(k2 o w.is).2]; exact w.count
    have e1 : items W o s = A ++ p :: B := e1
    have ap := w.apart; have ks := w.keys
    rw [e1] at ap ks
    have sub : (A ++ B).Sublist (A ++ p :: B) := List.Sublist.append (List.Sublist.refl A) (List.sublist_cons_self p B)
    have := new_wf (W := W) (q := q) (K := K) f (s := s2) (c := (W.tree o s2).2 - 1) sh (by rw [ct, e1, e3]; simp; omega) (by rw [e3]; exact ap.sublist sub) (by rw [e3]; exact fun p m => ks p (sub.subset m))
    refine ⟨_, ⟨0, rfl⟩, .inr ⟨_, s2, _, rfl, r2, k2.trans (f.new _ _ s2).2.2.2.hamt, this.1, .inr (.inr ⟨⟨_, _, rfl⟩, ?_, A, p, B, e1, by rw [this.2, e3], by rw [← e3]; exact ne, lk⟩)⟩⟩
    cases z : W.isHamt (W.newTree t' ((W.tree o s2).2 - 1) s2).1 s with
    | false => rfl
    | true => have := (k2 _ z).1; rw [(f.new t' _ s2).1] at this; cases this

omit [DecidableEq O] in
theorem init_open {t : Node O} (sh : Shape h maxDepth 0 0#32 t) : Open (iterInit_ t) 1 ∧ rest (iterInit_ t) 1 = t.pairs := by
  refine ⟨⟨rfl, fun i l => ?_⟩, ?_⟩
  · have : i = 0 := by omega
    subst this; exact .inl ⟨rfl, t, rfl, shape_deep sh⟩
  · show restNode t 0 ++ [] = _
    rw [List.append_nil]
    cases t with
    | bitmap _ _ => rw [pairs_bitmap]; rfl
    | array _ _ => rw [pairs_array]; rfl
    | collision _ _ => rw [pairs_collision]; rfl
omit [DecidableEq O] in
theorem walk_does {st : ItState O} {m} (o : Open st m) (l : m ≤ 8) {s : S} : Does (walk st : L E S _) s fun y => ∃ r st' m', y = (.ok (r, st'), s) ∧ Open st' m' ∧ m' ≤ 8 ∧
    match rest st m with | [] => r = .ended ∧ m' = 0 | p :: l => r = .item p ∧ rest st' m' = l := by
  obtain ⟨r, st', m', e, a⟩ := next_ok (turns st m + 1) st m o (Nat.lt_succ_self _) l
  exact ⟨(.ok (r, st'), s), ⟨_, by show (iterNext _ st).map _ = _; rw [e]; rfl⟩, r, st', m', rfl, a⟩
theorem newIter_does (f : Frozen W) {kind o s} (w : Wf W h q K o s) : Does (baseiterNew_ W kind o) s (NewIterAt W kind o s) := by
  obtain ⟨a0, a1, a, b⟩ := f.iter ⟨some o, iterInit_ (W.tree o s).1, kind⟩ s
  obtain ⟨c, d⟩ := init_open w.shape
  exact ⟨_, ⟨0, rfl⟩, _, _, rfl, a0, b, ⟨a1, 1, by decide, by rw [a]; exact c, by rw [a]; exact d⟩, by rw [a], by rw [a]⟩
omit [DecidableEq O] in
theorem yield_gives {kd : Kind} {k v : O} {s : S} : Gives (yield_ W kd k v) s (match kd with
    | .items => (.ok (W.pair k v s).1, (W.pair k v s).2) | .keys => (.ok k, s) | .values => (.ok v, s)) := by cases kd <;> exact ⟨0, rfl⟩
omit [DecidableEq O] in
theorem next_does (f : Frozen W) {i l s} (hs : Has W i l s) : Does (iternext_ W i) s (NextAt W i l s) := by
  obtain ⟨is, m, m8, o, e⟩ := hs
  unfold iternext_
  refine does_bind (walk_does o m8) ?_
  rintro y ⟨r, st', m', rfl, o', m8', a⟩
  dsimp only
  obtain ⟨p0, p1, p2, p3⟩ := f.putIter i { W.iter i s with st := st' } s is
  refine does_bind (P := fun y => y = (.ok (), W.putIter i { W.iter i s with st := st' } s)) ⟨_, ⟨0, rfl⟩, rfl⟩ ?_
  rintro y rfl
  dsimp only
  rw [e] at a
  cases l with
  | nil =>
    obtain ⟨a1, a2⟩ := a; subst a1 a2
    exact ⟨_, gives_fail.1 rfl, _, p2, p3, by rw [p1], by rw [p1], fun _ => ⟨⟨p0, 0, by decide, by rw [p1]; exact o', by rw [p1]; rfl⟩, by rw [p1]; show st'.level < 0; have := o'.1; omega, rfl⟩, nofun⟩
  | cons p l =>
    obtain ⟨k, v⟩ := p
    obtain ⟨a1, a2⟩ := a; subst a1
    have hs : Has W i l (W.putIter i { W.iter i s with st := st' } s) := ⟨p0, m', m8', by rw [p1]; exact o', by rw [p1]; exact a2⟩
    show Does (yield_ W (W.iter i (W.putIter i { W.iter i s with st := st' } s)).kind k v) _ _
    rw [p1]; dsimp only
    refine ⟨match (W.iter i s).kind with
      | .items => (.ok (W.pair k v (W.putIter i { W.iter i s with st := st' } s)).1, (W.pair k v (W.putIter i { W.iter i s with st := st' } s)).2)
      | .keys => (.ok k, W.putIter i { W.iter i s with st := st' } s)
      | .values => (.ok v, W.putIter i { W.iter i s with st := st' } s), ?_, _, p2, p3, by rw [p1], by rw [p1], nofun, fun k' v' l' e => by cases e; exact ⟨hs, rfl⟩⟩
    exact yield_gives

omit [DecidableEq O] in
theorem fails_keeps (f : Frozen W) {H A s} {e : Exc E} {s'} (x : Fails W H A s (β := β) (.error e, s')) : Keeps W s s' := by
  obtain ⟨e', s0, s'', a, b, c⟩ := x; cases a
  refine (asks_keeps f b).trans ?_
  rcases c with ⟨k, _, c⟩ | ⟨a, b, _, c⟩
  · have := (f.hash k s0).hamt; rw [c] at this; exact this
  · have := (f.eq a b s0).hamt; rw [c] at this; exact this
theorem find_keeps (f : Frozen W) {o k s y s'} (a : FindAt W q o k s (y, s')) : Keeps W s s' := by
  by_cases e : items W o s = []
  · have := a.1 e; cases this; exact fun o e => ⟨e, rfl⟩
  · rcases a.2 e with a | ⟨r, s'', a, b, _⟩
    · obtain ⟨_, _, _, a', _⟩ := id a; cases a'; exact fails_keeps f a
    · cases a; exact asks_keeps f b
theorem eq_loop (g : Good W h q K) (f : Frozen W) {w : O} {step : ItState O → L E S (ItState O ⊕ Bool)} (hs : step = fun st => do
      let r ← walk st
      match r.1 with
      | .never => lift never
      | .ended => return .inr true
      | .item (k, x) => do
        match ← find_ W w k with
        | none => return .inr false
        | some y => do let cmp ← lift (same_ W.toKeys x y); if cmp = true then return .inl r.2 else return .inr false) :
    ∀ (l : List (O × O)) (st : ItState O) (m : Nat) (s : S), Open st m → m ≤ 8 → rest st m = l → Wf W h q K w s → (∀ p ∈ l, K p.1) → Does (loop step st) s (EqAt W q w l s) := by
  have ln : ∀ st s r, Gives (step st) s r → ∀ {Q : Res E S Bool → Prop}, (match r with | (.error e, s') => Q (.error e, s') | (.ok (.inr b), s') => Q (.ok b, s') | (.ok (.inl st'), s') => Does (loop step st') s' Q) → Does (loop step st) s Q := by
    intro st s r a Q b
    have li : ∀ {a s y}, Runs (fun a s x => Gives (step a) s x) a s y ↔ Gives (loop step a) s y := loop_iff fun _ _ _ => Iff.rfl
    rcases r with ⟨e | st' | c, s'⟩
    · exact ⟨_, li.1 (.fails a), b⟩
    · obtain ⟨y, c, d⟩ := b; exact ⟨y, li.1 (.goes a (li.2 c)), d⟩
    · exact ⟨_, li.1 (.ends a), b⟩
  intro l; induction l with
  | nil =>
    intro st m s o m8 e _ _
    obtain ⟨y, a, r, st', m', rfl, _, _, b⟩ := walk_does (E := E) o m8 (s := s)
    rw [e] at b; obtain ⟨rfl, _⟩ := b
    refine ln st s (.ok (.inr true), s) ?_ rfl
    rw [hs]; exact gives_bind.2 ⟨_, a, gives_pure.1 rfl⟩
  | cons p l ih =>
    obtain ⟨k, x⟩ := p
    intro st m s o m8 e wf ks
    obtain ⟨y, a, r, st', m', rfl, o', m8', b⟩ := walk_does (E := E) o m8 (s := s)
    rw [e] at b; obtain ⟨rfl, b⟩ := b
    obtain ⟨y, c, d⟩ := find_does g f wf (ks _ (.head _))
    have go : ∀ {z}, Gives (find_ W w k >>= fun r => (match r with
        | none => return .inr false
        | some y => do let cmp ← lift (same_ W.toKeys x y); if cmp = true then return .inl st' else return .inr false : L E S (ItState O ⊕ Bool))) s z → Gives (step st) s z := fun z => by
      rw [hs]; exact gives_bind.2 ⟨_, a, z⟩
    rcases y with ⟨er | r, s1⟩
    · exact ln st s _ (go (gives_bind.2 ⟨_, c, rfl⟩)) ⟨_, d, rfl⟩
    · have kp := find_keeps f d
      cases r with
      | none => exact ln st s (.ok (.inr false), s1) (go (gives_bind.2 ⟨_, c, gives_pure.1 rfl⟩)) ⟨_, d, fun _ => rfl, nofun⟩
      | some x' =>
        by_cases xe : x = x'
        · have sm : same_ W.toKeys x x' s1 = (.ok true, s1) := by unfold same_; rw [ite_eq_left xe]; rfl
          refine ln st s (.ok (.inl st'), s1) (go (gives_bind.2 ⟨_, c, gives_bind.2 ⟨_, ⟨0, congrArg some sm⟩, gives_pure.1 rfl⟩⟩)) ?_
          obtain ⟨y, u1, u2⟩ := ih st' m' s1 o' m8' b (wf_keeps wf kp).1 fun p z => ks p (.tail _ z)
          exact ⟨y, u1, _, d, nofun, fun _ z => by cases z; exact ⟨fun _ => u2, fun n => absurd xe n⟩⟩
        · rcases ev : W.eq x x' s1 with ⟨er | t, s2⟩
          · have sm : same_ W.toKeys x x' s1 = (.error (.out er), s2) := by unfold same_; rw [ite_eq_right xe]; exact ask_error ev
            exact ln st s (.error (.out er), s2) (go (gives_bind.2 ⟨_, c, gives_bind.2 ⟨_, ⟨0, congrArg some sm⟩, rfl⟩⟩)) ⟨_, d, nofun, fun _ z => by cases z; exact ⟨fun n => absurd n xe, fun _ => by rw [ev]; rfl⟩⟩
          · have sm : same_ W.toKeys x x' s1 = (.ok t, s2) := by unfold same_; rw [ite_eq_right xe]; exact ask_ok ev
            have k2 : Keeps W s1 s2 := by have := (f.eq x x' s1).hamt; rw [ev] at this; exact this
            cases t with
            | false => exact ln st s (.ok (.inr false), s2) (go (gives_bind.2 ⟨_, c, gives_bind.2 ⟨_, ⟨0, congrArg some sm⟩, gives_pure.1 rfl⟩⟩)) ⟨_, d, nofun, fun _ z => by cases z; exact ⟨fun n => absurd n xe, fun _ => by rw [ev]; exact ⟨nofun, fun _ => rfl⟩⟩⟩
            | true =>
              refine ln st s (.ok (.inl st'), s2) (go (gives_bind.2 ⟨_, c, gives_bind.2 ⟨_, ⟨0, congrArg some sm⟩, gives_pure.1 rfl⟩⟩)) ?_
              obtain ⟨y, u1, u2⟩ := ih st' m' s2 o' m8' b (wf_keeps wf (kp.trans k2)).1 fun p z => ks p (.tail _ z)
              exact ⟨y, u1, _, d, nofun, fun _ z => by cases z; exact ⟨fun n => absurd n xe, fun _ => by rw [ev]; exact ⟨fun _ => u2, fun n => absurd rfl n⟩⟩⟩
theorem eq_does (g : Good W h q K) (f : Frozen W) {v w s} (wv : Wf W h q K v s) (ww : Wf W h q K w s) : Does (eq_ W v w) s (SameAt W q v w s) := by
  unfold eq_
  by_cases e : v = w
  · rw [ite_eq_left e]; exact ⟨_, gives_pure.1 rfl, fun _ => rfl, fun n => absurd e n⟩
  · rw [ite_eq_right e]
    show Does (if (W.tree v s).2 ≠ (W.tree w s).2 then _ else _ : L E S Bool) s _
    by_cases c : (W.tree v s).2 = (W.tree w s).2
    · rw [ite_eq_right (not_not_intro c)]
      have ce : (items W v s).length = (items W w s).length := by rw [wv.count, ww.count] at c; exact Int.ofNat.inj c
      obtain ⟨a, b⟩ := init_open wv.shape
      obtain ⟨y, y1, y2⟩ := eq_loop g f (w := w) rfl (items W v s) (iterInit_ (W.tree v s).1) 1 s a (by decide) b ww wv.keys
      exact ⟨y, y1, fun n => absurd n e, fun _ => ⟨fun n => absurd ce n, fun _ => y2⟩⟩
    · rw [ite_eq_left c]
      have ce : (items W v s).length ≠ (items W w s).length := fun z => c (by rw [wv.count, ww.count, z])
      exact ⟨_, gives_pure.1 rfl, fun n => absurd n e, fun _ => ⟨fun _ => rfl, fun n => absurd n ce⟩⟩
end
end PyLean.CoreLibs.Hamt
