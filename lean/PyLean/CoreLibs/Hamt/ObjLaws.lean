import PyLean.CoreLibs.Hamt.NodeProofs

/-! What the functions of Python/hamt.c on hamt objects and their iterators give (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

abbrev Step (O : Type) := ItState O → Option (Nx O × ItState O)
/-- The functions on iterators and objects -/
structure OFns where
  iterInit : ∀ {O : Type}, Node O → ItState O
  bitmapNext : ∀ {O : Type}, Step O → ItState O → Nat → List (Slot O) → Option (Nx O × ItState O)
  collisionNext : ∀ {O : Type}, Step O → ItState O → Nat → List (O × O) → Option (Nx O × ItState O)
  arrayNext : ∀ {O : Type}, Step O → ItState O → Nat → List (Option (Node O)) → Option (Nx O × ItState O)
  next : ∀ {O : Type}, Nat → Step O
  assoc : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → O → L E S O
  without : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  hamtFind : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S (Option O)
  find : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S (Option O)
  eq : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Bool
  len : ∀ {O E S : Type}, World O E S → O → L E S Int
  new : ∀ {O E S : Type}, World O E S → L E S O
  iterClear : ∀ {O E S : Type}, World O E S → O → L E S Unit
  iternext : ∀ {O E S : Type}, World O E S → O → L E S O
  iterLen : ∀ {O E S : Type}, World O E S → O → L E S Int
  baseiterNew : ∀ {O E S : Type}, World O E S → Kind → O → L E S O
  yieldItems : ∀ {O E S : Type}, World O E S → O → O → L E S O
  yieldKeys : ∀ {O E S : Type}, World O E S → O → O → L E S O
  yieldValues : ∀ {O E S : Type}, World O E S → O → O → L E S O
  newIterItems : ∀ {O E S : Type}, World O E S → O → L E S O
  newIterKeys : ∀ {O E S : Type}, World O E S → O → L E S O
  newIterValues : ∀ {O E S : Type}, World O E S → O → L E S O
  tpNew : ∀ {O E S : Type}, World O E S → O → List O → List (String × O) → L E S O
  dealloc : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  compare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  contains : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Bool
  subscript : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  tpLen : ∀ {O E S : Type}, World O E S → O → L E S Int
  tpIter : ∀ {O E S : Type}, World O E S → O → L E S O
  pySet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → L E S O
  pyGet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → L E S O
  pyDelete : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  pyItems : ∀ {O E S : Type}, World O E S → O → L E S O
  pyValues : ∀ {O E S : Type}, World O E S → O → L E S O
  pyKeys : ∀ {O E S : Type}, World O E S → O → L E S O
def oFns : OFns where
  iterInit := iterInit_
  bitmapNext := bitmapNext_
  collisionNext := collisionNext_
  arrayNext := arrayNext_
  next := iterNext
  assoc := fun W => assoc_ W
  without := fun W => without_ W
  hamtFind := fun W => find_ W
  find := fun W => find_ W
  eq := fun W => eq_ W
  len := len_
  new := new_
  iterClear := iterClear_
  iternext := iternext_
  iterLen := iterLen_
  baseiterNew := baseiterNew_
  yieldItems := fun W => yield_ W .items
  yieldKeys := fun W => yield_ W .keys
  yieldValues := fun W => yield_ W .values
  newIterItems := newIterItems_
  newIterKeys := newIterKeys_
  newIterValues := newIterValues_
  tpNew := tpNew_
  dealloc := fun W => dealloc_ W
  compare := fun W => compare_ W
  contains := fun W => contains_ W
  subscript := fun W => subscript_ W
  tpLen := len_
  tpIter := newIterKeys_
  pySet := fun W => pySet_ W
  pyGet := fun W => pyGet_ W
  pyDelete := fun W => pyDelete_ W
  pyItems := newIterItems_
  pyValues := newIterValues_
  pyKeys := newIterKeys_

section
variable {O E S : Type} [DecidableEq O]
/-- For each world: the hash of the key, then the search in the tree, whose answer is `none` for the same tree; a new object has the new tree and a count that is higher by one when a pair was added. -/
def AssocX (W : World O E S) (o k v : O) (s : S) (y : Res E S O) : Prop := HashAt W.toKeys k s y fun h s =>
  On (nodeAssoc W.toKeys maxDepth (W.tree o s).1 0 h k v false s) y fun r s' => (r.1 = none → y = (.ok o, s')) ∧
    ∀ t, r.1 = some t → y = (.ok (W.newTree t ((W.tree o s').2 + if r.2 = true then 1 else 0) s').1, (W.newTree t ((W.tree o s').2 + if r.2 = true then 1 else 0) s').2)
def WithoutX (W : World O E S) (o k : O) (s : S) (y : Res E S O) : Prop := HashAt W.toKeys k s y fun h s =>
  On (nodeWithout W.toKeys maxDepth (W.tree o s).1 0 h k s) y fun r s' => (r = .notFound → y = (.ok o, s')) ∧ (r = .empty → y = (.ok W.empty, s')) ∧
    ∀ t, r = .new t → y = (.ok (W.newTree t ((W.tree o s').2 - 1) s').1, (W.newTree t ((W.tree o s').2 - 1) s').2)
/-- An empty hamt does not ask for the hash. -/
def FindX (W : World O E S) (o k : O) (s : S) (y : Res E S (Option O)) : Prop :=
  ((W.tree o s).2 = 0 → y = (.ok none, s)) ∧ ((W.tree o s).2 ≠ 0 → HashAt W.toKeys k s y fun h s => y = nodeFind W.toKeys maxDepth (W.tree o s).1 0 h k s)
/-- One turn of _PyHamt_Eq(): the next pair of v, its key looked up in w, and `value of v == value of w` -/
def EqTurn (W : World O E S) (w : O) (st : ItState O) (s : S) (x : Res E S (ItState O ⊕ Bool)) : Prop := ∃ n r st', iterNext n st = some (r, st') ∧
  (r = .never → x = (.error (.new "NOT REACHED" ""), s)) ∧ (r = .ended → x = (.ok (.inr true), s)) ∧ ∀ k v, r = .item (k, v) → Behind (FindX W w k s) x fun o s =>
    (o = none → x = (.ok (.inr false), s)) ∧ ∀ v', o = some v' → SameK W.toKeys v v' s x fun b s => (b = true → x = (.ok (.inl st'), s)) ∧ (b = false → x = (.ok (.inr false), s))
/-- The value of the first pair whose key is k or equal to it -/
def valueOf (q : O → O → Bool) (k : O) (l : List (O × O)) : Option O := (l.find? fun p => decide (Like q k p.1)).map (·.2)
def NewIterX (W : World O E S) (kind : Kind) (o : O) (s : S) (y : Res E S O) : Prop :=
  y = (.ok (W.newIter ⟨some o, ⟨fun i => if i = 0 then some (W.tree o s).1 else none, fun _ => 0, 0⟩, kind⟩ s).1, (W.newIter ⟨some o, ⟨fun i => if i = 0 then some (W.tree o s).1 else none, fun _ => 0, 0⟩, kind⟩ s).2)
end

/-- One field or more for each function. Frozen, Good and Wf name what a world, its keys and a hamt have to be. -/
structure OLaw (F : OFns) : Prop where
  iterInit : ∀ {O : Type} (t : Node O), (F.iterInit t).level = 0 ∧ (F.iterInit t).nodes 0 = some t ∧ ∀ i, (F.iterInit t).pos i = 0 ∧ (i ≠ 0 → (F.iterInit t).nodes i = none)
  /-- i pairs or children of the level l were given. -/
  bitmapNext : ∀ {O : Type} (rec : Step O) it l i (slots : List (Slot O)), it.pos l = 2 * i → l < 7 → (slots.length ≤ i → F.bitmapNext rec it l slots = rec { it with level := it.level - 1 }) ∧
    ∀ (C : List (Slot O)) x D, slots = C ++ x :: D → C.length = i → (∀ p, x = .inl p → F.bitmapNext rec it l slots = some (.item p, { it with pos := fun j => if j = l then 2 * i + 2 else it.pos j })) ∧
      ∀ n, x = .inr n → F.bitmapNext rec it l slots = rec ⟨fun j => if j = l + 1 then some n else it.nodes j, fun j => if j = l + 1 then 0 else if j = l then 2 * i + 2 else it.pos j, (l + 1 : Nat)⟩
  collisionNext : ∀ {O : Type} (rec : Step O) it l i (ps : List (O × O)), it.pos l = 2 * i → (ps.length ≤ i → F.collisionNext rec it l ps = rec { it with level := it.level - 1 }) ∧
    ∀ (C : List (O × O)) x D, ps = C ++ x :: D → C.length = i → F.collisionNext rec it l ps = some (.item x, { it with pos := fun j => if j = l then 2 * i + 2 else it.pos j })
  /-- C has only empty places. -/
  arrayNext : ∀ {O : Type} (rec : Step O) it l (ks : List (Option (Node O))), ks.length = 32 → l < 7 → ((∀ c, some c ∉ ks.drop (it.pos l)) → F.arrayNext rec it l ks = rec { it with level := it.level - 1 }) ∧
    ∀ (C : List (Option (Node O))) c D, ks.drop (it.pos l) = C ++ some c :: D → (∀ c, some c ∉ C) → F.arrayNext rec it l ks =
      rec ⟨fun j => if j = l + 1 then some c else it.nodes j, fun j => if j = l + 1 then 0 else if j = l then it.pos l + C.length + 1 else it.pos j, (l + 1 : Nat)⟩
  next : ∀ {O : Type} n (it : ItState O), (it.level < 0 → F.next (n + 1) it = some (.ended, it)) ∧ ∀ l : Nat, it.level = l →
    (∀ b sl, it.nodes l = some (.bitmap b sl) → F.next (n + 1) it = F.bitmapNext (F.next n) it l sl) ∧ (∀ c ks, it.nodes l = some (.array c ks) → F.next (n + 1) it = F.arrayNext (F.next n) it l ks) ∧
    ∀ c ps, it.nodes l = some (.collision c ps) → F.next (n + 1) it = F.collisionNext (F.next n) it l ps
  nextDeep : ∀ {O : Type} (it : ItState O) m, Open it m → m ≤ 8 → ∃ n r it' m', F.next n it = some (r, it') ∧ Open it' m' ∧ m' ≤ 8 ∧
    match rest it m with | [] => r = .ended ∧ m' = 0 | p :: l => r = .item p ∧ rest it' m' = l
  assoc : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k v s y, AssocX W o k v s y ↔ Gives (F.assoc W o k v) s y
  assocDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K o k v s, Frozen W → Good W h q K → Wf W h q K o s → K k → Does (F.assoc W o k v) s (AssocAt W h q K o k v s)
  assocFind : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K o k v s o' s', Frozen W → Good W h q K → Wf W h q K o s → K k → Gives (F.assoc W o k v) s (.ok o', s') →
    items W o s' = items W o s ∧ (∀ k', K k' → valueOf q k' (items W o' s') = if Like q k k' then some v else valueOf q k' (items W o s)) ∧
    (items W o' s').length = (items W o s).length + if valueOf q k (items W o s) = none then 1 else 0
  without : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, WithoutX W o k s y ↔ Gives (F.without W o k) s y
  withoutDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K o k s, Frozen W → Good W h q K → Wf W h q K o s → K k → Does (F.without W o k) s (WithoutAt W h q K o k s)
  withoutFind : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K o k s o' s', Frozen W → Good W h q K → Wf W h q K o s → K k → Gives (F.without W o k) s (.ok o', s') →
    items W o s' = items W o s ∧ (∀ k', K k' → valueOf q k' (items W o' s') = if Like q k k' then none else valueOf q k' (items W o s)) ∧
    (items W o' s').length + (if valueOf q k (items W o s) = none then 0 else 1) = (items W o s).length
  hamtFind : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, FindX W o k s y ↔ Gives (F.hamtFind W o k) s y
  find : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, FindX W o k s y ↔ Gives (F.find W o k) s y
  findDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K o k s, Frozen W → Good W h q K → Wf W h q K o s → K k → Does (F.find W o k) s fun y => FindAt W q o k s y ∧ ∀ r s', y = (.ok r, s') → r = valueOf q k (items W o s)
  eq : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v w s, (v = w → ∀ y, y = (.ok true, s) ↔ Gives (F.eq W v w) s y) ∧ (v ≠ w → (W.tree v s).2 ≠ (W.tree w s).2 → ∀ y, y = (.ok false, s) ↔ Gives (F.eq W v w) s y)
  eqX : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v w s, v ≠ w → (W.tree v s).2 = (W.tree w s).2 →
    ∀ y, Runs (EqTurn W w) ⟨fun i => if i = 0 then some (W.tree v s).1 else none, fun _ => 0, 0⟩ s y ↔ Gives (F.eq W v w) s y
  eqDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K v w s, Frozen W → Good W h q K → Wf W h q K v s → Wf W h q K w s → Does (F.eq W v w) s (SameAt W q v w s)
  newDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K s, Frozen W → Does (F.new W) s fun y => ∃ o, y = (.ok o, s) ∧ Wf W h q K o s
  /-- e says what `==` of two values answers. -/
  eqPairs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K e v w s r s', Frozen W → Good W h q K → Wf W h q K v s → Wf W h q K w s → (∀ x x' s1 b s2, (∃ k, (k, x) ∈ items W v s) → W.eq x x' s1 = (.ok b, s2) → b = e x x') →
    Gives (F.eq W v w) s (.ok r, s') → v ≠ w → (r = true ↔ (items W v s).length = (items W w s).length ∧ ∀ p ∈ items W v s, ∃ x, valueOf q p.1 (items W w s) = some x ∧ Like e p.2 x)
  len : ∀ {O E S : Type} (W : World O E S) o s y, y = (.ok (W.tree o s).2, s) ↔ Gives (F.len W o) s y
  new : ∀ {O E S : Type} (W : World O E S) s y, y = (.ok W.empty, s) ↔ Gives (F.new W) s y
  iterClear : ∀ {O E S : Type} (W : World O E S) i s y, y = (.ok (), W.putIter i ⟨none, ⟨(W.iter i s).st.nodes, (W.iter i s).st.pos, -1⟩, (W.iter i s).kind⟩ s) ↔ Gives (F.iterClear W i) s y
  iternext : ∀ {O E S : Type} (W : World O E S) i l s, Frozen W → Has W i l s → Does (F.iternext W i) s (NextAt W i l s)
  /-- For each iterator: one step of the walk, whose place is kept, then StopIteration without an argument, or what the function of the iterator makes of the pair -/
  iternextX : ∀ {O E S : Type} (W : World O E S) i s n r it, iterNext n (W.iter i s).st = some (r, it) → ∀ y,
    ((r = .never → y = (.error (.new "NOT REACHED" ""), W.putIter i { W.iter i s with st := it } s)) ∧
     (r = .ended → y = (.error (.new "StopIteration" ""), W.putIter i { W.iter i s with st := it } s)) ∧ ∀ k v, r = .item (k, v) → y = match (W.iter i (W.putIter i { W.iter i s with st := it } s)).kind with
      | .items => (.ok (W.pair k v (W.putIter i { W.iter i s with st := it } s)).1, (W.pair k v (W.putIter i { W.iter i s with st := it } s)).2)
      | .keys => (.ok k, W.putIter i { W.iter i s with st := it } s)
      | .values => (.ok v, W.putIter i { W.iter i s with st := it } s)) ↔ Gives (F.iternext W i) s y
  /-- After tp_clear(), and after the last pair, it ends each time. -/
  iternextEnd : ∀ {O E S : Type} (W : World O E S) i s, Frozen W → (W.iter i s).st.level < 0 → ∀ y, y = (.error (.new "StopIteration" ""), W.putIter i (W.iter i s) s) ↔ Gives (F.iternext W i) s y
  iterLen : ∀ {O E S : Type} (W : World O E S) i s y, Opt (W.iter i s).obj (y = (.ok 0, s)) (fun o => y = (.ok (W.tree o s).2, s)) ↔ Gives (F.iterLen W i) s y
  baseiterNew : ∀ {O E S : Type} (W : World O E S) kind o s y, NewIterX W kind o s y ↔ Gives (F.baseiterNew W kind o) s y
  /-- It has all pairs of the hamt to give, in the order of the tree. -/
  baseiterNewDeep : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K kind o s, Frozen W → Wf W h q K o s → Does (F.baseiterNew W kind o) s (NewIterAt W kind o s)
  /-- A new iterator, which gives each pair of the hamt exactly once, for the items, the keys and the values -/
  iterAll : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h q K kind o s, Frozen W → Wf W h q K o s → Does (F.baseiterNew W kind o) s fun y => ∃ i s', y = (.ok i, s') ∧ W.isIter i s = false ∧
    ∀ s2, W.isIter i s2 = true → W.iter i s2 = W.iter i s' → GivesAll W (F.iternext W) i kind (items W o s) s2
  yieldItems : ∀ {O E S : Type} (W : World O E S) k v s y, y = (.ok (W.pair k v s).1, (W.pair k v s).2) ↔ Gives (F.yieldItems W k v) s y
  yieldKeys : ∀ {O E S : Type} (W : World O E S) k v s y, y = (.ok k, s) ↔ Gives (F.yieldKeys W k v) s y
  yieldValues : ∀ {O E S : Type} (W : World O E S) k v s y, y = (.ok v, s) ↔ Gives (F.yieldValues W k v) s y
  newIterItems : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .items o s y ↔ Gives (F.newIterItems W o) s y
  newIterKeys : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .keys o s y ↔ Gives (F.newIterKeys W o) s y
  newIterValues : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .values o s y ↔ Gives (F.newIterValues W o) s y
  tpNew : ∀ {O E S : Type} (W : World O E S) t a k s y, y = (.ok W.empty, s) ↔ Gives (F.tpNew W t a k) s y
  dealloc : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o s y, ((o = W.empty → y = (.ok (), s)) ∧ (o ≠ W.empty →
    (W.weak o s = true → y = (.ok (), W.free o (W.clearWeak o s))) ∧ (W.weak o s = false → y = (.ok (), W.free o s)))) ↔ Gives (F.dealloc W o) s y
  compare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v w c s y, ((W.isHamt v s = true ∧ W.isHamt w s = true ∧ (c = .eq ∨ c = .ne) → Behind (Gives (F.eq W v w) s) y fun r s => (c = .eq → y = (.ok (W.ofBool r), s)) ∧ (c = .ne → y = (.ok (W.ofBool (!r)), s))) ∧
    (¬(W.isHamt v s = true ∧ W.isHamt w s = true ∧ (c = .eq ∨ c = .ne)) → y = (.ok W.notImpl, s))) ↔ Gives (F.compare W v w c) s y
  contains : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, (Behind (FindX W o k s) y fun r s => (r = none → y = (.ok false, s)) ∧ ∀ v, r = some v → y = (.ok true, s)) ↔ Gives (F.contains W o k) s y
  /-- KeyError with the key as its argument -/
  subscript : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, (Behind (FindX W o k s) y fun r s => (r = none → y = (.error (.out (W.setObject "KeyError" k s).1), (W.setObject "KeyError" k s).2)) ∧ ∀ v, r = some v → y = (.ok v, s)) ↔ Gives (F.subscript W o k) s y
  tpLen : ∀ {O E S : Type} (W : World O E S) o s y, y = (.ok (W.tree o s).2, s) ↔ Gives (F.tpLen W o) s y
  tpIter : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .keys o s y ↔ Gives (F.tpIter W o) s y
  pySet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a s y, ((∀ k v, a = [k, v] → AssocX W o k v s y) ∧ (a.length ≠ 2 → y = (.error (.new "TypeError" s!"set expected 2 arguments, got {a.length}"), s))) ↔ Gives (F.pySet W o a) s y
  /-- None is the default. -/
  pyGet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a s y, ((a = [] → y = (.error (.new "TypeError" "get expected at least 1 argument, got 0"), s)) ∧
    (∀ k, a = [k] → Behind (FindX W o k s) y fun r s => (r = none → y = (.ok W.none, s)) ∧ ∀ v, r = some v → y = (.ok v, s)) ∧
    (∀ k d, a = [k, d] → Behind (FindX W o k s) y fun r s => (r = none → y = (.ok d, s)) ∧ ∀ v, r = some v → y = (.ok v, s)) ∧
    (2 < a.length → y = (.error (.new "TypeError" s!"get expected at most 2 arguments, got {a.length}"), s))) ↔ Gives (F.pyGet W o a) s y
  pyDelete : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o k s y, WithoutX W o k s y ↔ Gives (F.pyDelete W o k) s y
  pyItems : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .items o s y ↔ Gives (F.pyItems W o) s y
  pyValues : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .values o s y ↔ Gives (F.pyValues W o) s y
  pyKeys : ∀ {O E S : Type} (W : World O E S) o s y, NewIterX W .keys o s y ↔ Gives (F.pyKeys W o) s y
end PyLean.CoreLibs.Hamt
