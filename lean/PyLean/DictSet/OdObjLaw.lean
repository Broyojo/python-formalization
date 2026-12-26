import PyLean.DictSet.OdObj

/-!
The functions of OdObj.lean on a list of nodes and a dict: what `popitem`, `pop` and an iterator do to the pairs of an
`OrderedDict`.

The dict is its table of entries, in the order of `dk_entries`, a deleted one being `none`. A lookup follows the slots of the
index table: `probe hash` are the entries that they name, in the order in which a lookup of this hash meets them, one perhaps
twice. It compares the key with those of the same hash, the identical key without a call of `__eq__`. No function here moves an
entry, so `probe` is the same before and after.
`dictW` runs `__eq__` and `__hash__` of the keys as functions of a state of their own, which can raise. No key changes the od.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- An `_ODictNode`; `id` is its address. -/
structure Nd (O : Type) where
  id : Nat
  key : O
  hash : Int
  deriving DecidableEq

/-- An od, an iterator over it, and the state of the keys. -/
structure OdS (τ O : Type) where
  /-- `dk_entries`: key, hash and value. -/
  ents : List (Option (O × Int × O))
  /-- From `od_first` to `od_last`. -/
  nodes : List (Nd O)
  fast : List (Option (Nd O))
  st : Nat := 0
  it : It O := ⟨false, none, 0, 0⟩
  w : τ
  deriving DecidableEq

/-- `stored == key`, and `hash(key)`. -/
structure Keys (τ O : Type) where
  eq : O → O → JM τ O Bool
  hash : O → JM τ O Int

section
variable {τ O : Type} [DecidableEq O]

/-- A computation on the state of the keys. -/
def inner {α : Type} (m : JM τ O α) : JM (OdS τ O) O α := fun s => ((m s.w).1, { s with w := (m s.w).2 })

/-- `_Py_dict_lookup` along the entries that the slots name. -/
def scan (E : Keys τ O) (ents : List (Option (O × Int × O))) (k : O) (h : Int) : List Nat → JM τ O (Option Nat)
  | [] => pure none
  | i :: t => match ents[i]?.join with
    | none => scan E ents k h t
    | some (k', h', _) =>
      if h' = h then
        if k' = k then pure (some i)
        else do if ← E.eq k' k then pure (some i) else scan E ents k h t
      else scan E ents k h t

def lookupD (E : Keys τ O) (probe : Int → List Nat) (k : O) (h : Int) : JM (OdS τ O) O (Option Nat) :=
  fun s => inner (scan E s.ents k h (probe h)) s

/-- The entries that are there. -/
def used (s : OdS τ O) : Nat := s.ents.countP (·.isSome)

/-- The node after the one with this address. -/
def after (id : Nat) : List (Nd O) → Option (Nd O)
  | a :: b :: t => if a.id = id then some b else after id (b :: t)
  | _ => none

def valueAt (s : OdS τ O) (i : Nat) : Option O := (s.ents[i]?.join).map fun x => x.2.2

/-- The world of an od that is in step with the keys object of its dict, so `_odict_get_index` needs no resize. `tuple` makes a
pair and `keyErr` the `KeyError` of a key. -/
def dictW (E : Keys τ O) (probe : Int → List Nat) (tuple : O → O → O) (keyErr : Option O → Exn O) : OdWorld (OdS τ O) O (Nd O) Unit where
  keyError := keyErr
  lookup := lookupD E probe
  keys _ := ()
  nentries _ s := s.ents.length
  getIndex k h := do
    match ← lookupD E probe k h with
    | none => read fun s => s.ents.length
    | some i => pure i
  fastAt i s := (s.fast[i]?).join
  first s := s.nodes.head?
  last s := s.nodes.getLast?
  next n s := after n.id s.nodes
  prev n s := after n.id s.nodes.reverse
  key n _ := n.key
  hashOf n _ := n.hash
  odState := (·.st)
  size := used
  hash k := inner (E.hash k)
  clearNode n k h := do
    if (← read fun s => s.nodes).isEmpty then return ()
    let i ← match ← lookupD E probe k h with
      | none => read fun s => s.ents.length
      | some i => pure i
    change fun s => { s with fast := s.fast.set i none, nodes := s.nodes.filter fun m => m.id ≠ n.id, st := s.st + 1 }
  dictPop k h := do
    match ← lookupD E probe k h with
    | none => pure none
    | some i =>
      let v ← read fun s => valueAt s i
      change fun s => { s with ents := s.ents.set i none }
      return v
  newRefNull := raise .fuel
  getItemRef k := do
    let h ← inner (E.hash k)
    match ← lookupD E probe k h with
    | none => pure none
    | some i => read fun s => valueAt s i
  it := (·.it)
  setIt i s := { s with it := i }
  resultFree _ := false
  recycle k v := pure (tuple k v)
  newPair k v := pure (tuple k v)

/-! ### The invariant and the pairs -/

/-- The keys are well behaved: `==` is the equivalence `e` and `hash` the function `h`, which agrees with it, without an effect on
the state. This is what the documentation asks of the keys of a dict. -/
structure Plain (E : Keys τ O) (e : O → O → Bool) (h : O → Int) : Prop where
  eq : ∀ a b t, E.eq a b t = (.ok (e a b), t)
  hash : ∀ a t, E.hash a t = (.ok (h a), t)
  refl : ∀ a, e a a = true
  symm : ∀ a b, e a b = true → e b a = true
  trans : ∀ a b c, e a b = true → e b c = true → e a c = true
  agree : ∀ a b, e a b = true → h a = h b

/-- The list, the table and the dict of an od are in step: every node is in the table at the index of an entry with its key and
hash, every entry has a node there, no two nodes are one, no two entries have equal keys, a hash is that of the key, and the
place after the entries is free, and a lookup of the hash of an entry meets it. An empty od is so (`inStep_empty`), a new key keeps it (`inStep_add`), and so do `pop` and
`popitem` (the laws below); a method of `dict` called on the od does not. -/
structure InStep (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat) (s : OdS τ O) : Prop where
  node : ∀ n ∈ s.nodes, ∃ (i : Nat) (v : O), s.ents[i]? = some (some (n.key, n.hash, v)) ∧ s.fast[i]? = some (some n)
  entry : ∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → ∃ n ∈ s.nodes, s.fast[i]? = some (some n) ∧ n.key = x.1 ∧ n.hash = x.2.1
  ids : s.nodes.Pairwise fun a b => a.id ≠ b.id
  keys : ∀ (i j : Nat) (x y : O × Int × O), s.ents[i]? = some (some x) → s.ents[j]? = some (some y) → e x.1 y.1 = true → i = j
  hash : ∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → x.2.1 = h x.1
  free : (s.fast[s.ents.length]?).join = none
  reach : ∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → i ∈ probe x.2.1

omit [DecidableEq O] in
theorem inStep_empty (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat) (w : τ) : InStep e h probe (⟨[], [], .replicate 8 none, 0, ⟨false, none, 0, 0⟩, w⟩ : OdS τ O) :=
  ⟨by simp, by simp, .nil, by simp, by simp, rfl, by simp⟩

/-- `od[k] = v` for a key that is not there, with room in the keys object; `probe'` has the new entry too. -/
def add (h : O → Int) (s : OdS τ O) (id : Nat) (k v : O) : OdS τ O :=
  { s with ents := s.ents ++ [some (k, h k, v)], nodes := s.nodes ++ [⟨id, k, h k⟩],
           fast := s.fast.set s.ents.length (some ⟨id, k, h k⟩), st := s.st + 1 }

omit [DecidableEq O] in
theorem inStep_add {e : O → O → Bool} {h : O → Int} {probe probe' : Int → List Nat} {s : OdS τ O} (I : InStep e h probe s) (id : Nat) (k v : O)
    (hsymm : ∀ a b, e a b = true → e b a = true) (hid : ∀ n ∈ s.nodes, n.id ≠ id)
    (hk : ∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → e x.1 k = false)
    (room : s.ents.length < s.fast.length) (hold : ∀ i a, i ∈ probe a → i ∈ probe' a)
    (hnew : s.ents.length ∈ probe' (h k)) (hfree : (s.fast[s.ents.length + 1]?).join = none) : InStep e h probe' (add h s id k v) := by
  have ent {i : Nat} {x : O × Int × O} (hi : (s.ents ++ [some (k, h k, v)])[i]? = some (some x)) :
      s.ents[i]? = some (some x) ∨ (i = s.ents.length ∧ x = (k, h k, v)) := by
    rcases Nat.lt_trichotomy i s.ents.length with hl | hl | hl
    · rw [List.getElem?_append_left hl] at hi; exact .inl hi
    · subst hl; simp at hi; exact .inr ⟨rfl, hi.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  have lt {i : Nat} {x : O × Int × O} (hi : s.ents[i]? = some (some x)) : i < s.ents.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨fun n hn => ?_, fun i x hi => ?_, ?_, fun i j x y hi hj he => ?_, fun i x hi => ?_, ?_, fun i x hi => ?_⟩
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨i, w, h1, h2⟩ := I.node n hn
      have := lt h1
      exact ⟨i, w, by simp only [add, List.getElem?_append_left this, h1], by
        simp only [add, List.getElem?_set_ne (show s.ents.length ≠ i by omega), h2]⟩
    · rw [List.mem_singleton] at hn; subst hn
      exact ⟨s.ents.length, v, by simp [add], by simp [add, room]⟩
  · rcases ent hi with hi | ⟨rfl, rfl⟩
    · obtain ⟨n, hn, h1, h2⟩ := I.entry i x hi
      have := lt hi
      exact ⟨n, List.mem_append_left _ hn, by simp only [add, List.getElem?_set_ne (show s.ents.length ≠ i by omega), h1], h2⟩
    · exact ⟨⟨id, k, h k⟩, by simp [add], by simp [add, room], rfl, rfl⟩
  · refine List.pairwise_append.2 ⟨I.ids, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; exact hid a ha
  · rcases ent hi with hi | ⟨rfl, rfl⟩ <;> rcases ent hj with hj | ⟨rfl, rfl⟩
    · exact I.keys i j x y hi hj he
    · rw [hk i x hi] at he; cases he
    · exact absurd (hsymm _ _ he) (by rw [hk j y hj]; simp)
    · rfl
  · rcases ent hi with hi | ⟨_, rfl⟩
    · exact I.hash i x hi
    · rfl
  · have : (s.ents ++ [some (k, h k, v)]).length = s.ents.length + 1 := by simp
    simp only [add, this, List.getElem?_set_ne (show s.ents.length ≠ s.ents.length + 1 by omega), hfree]
  · rcases ent hi with hi | ⟨rfl, rfl⟩
    · exact hold _ _ (I.reach i x hi)
    · exact hnew

/-- The value of the entry with this key and hash. -/
def valueOf (l : List (Option (O × Int × O))) (n : Nd O) : Option O :=
  l.findSome? fun x => match x with
    | some (k, h, v) => if k = n.key ∧ h = n.hash then some v else none
    | none => none

/-- The pairs of the od, in order. -/
def items (s : OdS τ O) : List (O × Option O) := s.nodes.map fun n => (n.key, valueOf s.ents n)

/-! ### Lookups in an od that is in step -/

variable {E : Keys τ O} {e : O → O → Bool} {h : O → Int} {probe : Int → List Nat}

/-- Does the entry `i` have this key? -/
def isKey (e : O → O → Bool) (ents : List (Option (O × Int × O))) (k : O) (i : Nat) : Bool := match ents[i]?.join with
  | some y => e y.1 k
  | none => false

theorem scan_plain (P : Plain E e h) (ents : List (Option (O × Int × O))) (k : O) (t : τ)
    (hl : ∀ (i : Nat) x, ents[i]? = some (some x) → x.2.1 = h x.1) : ∀ l : List Nat,
    scan E ents k (h k) l t = (.ok (l.find? (isKey e ents k)), t)
  | [] => rfl
  | i :: l => by
    have ih := scan_plain P ents k t hl l
    simp only [scan, List.find?_cons, isKey]
    cases hx : ents[i]?.join with
    | none => exact ih
    | some y =>
      obtain ⟨k', h', v⟩ := y
      have hh : h' = h k' := hl i (k', h', v) (Option.join_eq_some_iff.1 hx)
      by_cases he : e k' k = true
      · simp only [hh, P.agree _ _ he, he, ite_true]
        split
        · rfl
        · simp only [bind_run, P.eq, he]; rfl
      · have hne : k' ≠ k := fun hk => he (by rw [hk]; exact P.refl _)
        have he' : e k' k = false := by simpa using he
        simp only [hne, he', ite_false]
        refine Eq.trans ?_ ih
        split
        · simp only [bind_run, P.eq, he']; rfl
        · rfl

/-- The key of an entry is found at its index. -/
theorem lookup_hit (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {i : Nat} {x : O × Int × O}
    (hx : s.ents[i]? = some (some x)) {k : O} (hk : e x.1 k = true) : lookupD E probe k (h k) s = (.ok (some i), s) := by
  have hi : isKey e s.ents k i = true := by simp only [isKey, hx, Option.join_some, hk]
  have hf : (probe (h k)).find? (isKey e s.ents k) = some i := by
    cases hj : (probe (h k)).find? (isKey e s.ents k) with
    | none =>
      have hm := I.reach i x hx
      rw [I.hash i x hx, P.agree _ _ hk] at hm
      exact absurd hi (List.find?_eq_none.1 hj i hm)
    | some j =>
      have hy := List.find?_some hj
      simp only [isKey] at hy
      cases hc : s.ents[j]?.join with
      | none => rw [hc] at hy; cases hy
      | some y =>
        rw [hc] at hy
        exact congrArg some (I.keys j i y x (Option.join_eq_some_iff.1 hc) hx (P.trans _ _ _ hy (P.symm _ _ hk)))
  simp only [lookupD, inner, scan_plain P s.ents k s.w I.hash, hf]

/-- A key that is equal to no entry is not found. -/
theorem lookup_miss (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {k : O}
    (hk : ∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → e x.1 k = false) :
    lookupD E probe k (h k) s = (.ok none, s) := by
  have hf : (probe (h k)).find? (isKey e s.ents k) = none := by
    refine List.find?_eq_none.2 fun j _ => ?_
    simp only [isKey]
    cases hc : s.ents[j]?.join with
    | none => simp
    | some y => simp [hk j y (Option.join_eq_some_iff.1 hc)]
  simp only [lookupD, inner, scan_plain P s.ents k s.w I.hash, hf]

theorem valueOf_eq {s : OdS τ O} (P : Plain E e h) (I : InStep e h probe s) {n : Nd O} {i : Nat} {v : O}
    (hi : s.ents[i]? = some (some (n.key, n.hash, v))) : valueOf s.ents n = some v := by
  unfold valueOf
  cases hf : s.ents.findSome? (fun x => match x with
      | some (k, h, v) => if k = n.key ∧ h = n.hash then some v else none
      | none => none) with
  | none =>
    rw [List.findSome?_eq_none_iff] at hf
    have := hf _ (List.mem_of_getElem? hi)
    simp at this
  | some w =>
    obtain ⟨x, hx, hw⟩ := List.exists_of_findSome?_eq_some hf
    cases x with
    | none => cases hw
    | some y =>
      obtain ⟨k', h', v'⟩ := y
      simp only at hw
      split at hw
      · rename_i hc
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
        have hij : j = i := I.keys j i _ _ hj hi (by rw [hc.1]; exact P.refl _)
        subst hij
        rw [hj] at hi
        cases hw
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        exact congrArg some hi.2.2
      · cases hw

/-! ### Removing one key -/

/-- The od without the entry `i` and its node `n`. -/
def without (s : OdS τ O) (i : Nat) (n : Nd O) : OdS τ O :=
  { s with fast := s.fast.set i none, nodes := s.nodes.filter fun m => m.id ≠ n.id, st := s.st + 1, ents := s.ents.set i none }

omit [DecidableEq O] in
/-- Two nodes with one address are one. -/
theorem same_id {s : OdS τ O} (I : InStep e h probe s) {a b : Nd O} (ha : a ∈ s.nodes) (hb : b ∈ s.nodes) (hid : a.id = b.id) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  have := List.pairwise_iff_getElem.1 I.ids
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · exact absurd hid (this i j hi hj hl)
  · rfl
  · exact absurd hid.symm (this j i hj hi hl)

omit [DecidableEq O] in
theorem without_step (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {i : Nat} {n : Nd O} (hn : n ∈ s.nodes)
    (hf : s.fast[i]? = some (some n)) (hi : ∃ v, s.ents[i]? = some (some (n.key, n.hash, v))) : InStep e h probe (without s i n) := by
  have ent {j : Nat} {x : O × Int × O} (hj : (s.ents.set i none)[j]? = some (some x)) : j ≠ i ∧ s.ents[j]? = some (some x) := by
    rw [List.getElem?_set] at hj
    split at hj
    · split at hj <;> cases hj
    · rename_i hne; exact ⟨fun h => hne h.symm, hj⟩
  refine ⟨fun m hm => ?_, fun j x hj => ?_, I.ids.filter _, fun a b x y ha hb he => ?_, fun j x hj => ?_, ?_,
    fun j x hj => I.reach j x (ent hj).2⟩
  · obtain ⟨hm, hid⟩ := List.mem_filter.1 hm
    obtain ⟨j, v, h1, h2⟩ := I.node m hm
    have hne : i ≠ j := by
      rintro rfl
      rw [hf] at h2; cases h2; simp at hid
    exact ⟨j, v, by simp only [without, List.getElem?_set_ne hne, h1], by simp only [without, List.getElem?_set_ne hne, h2]⟩
  · obtain ⟨hne, hj'⟩ := ent hj
    obtain ⟨m, hm, h1, h2⟩ := I.entry j x hj'
    refine ⟨m, List.mem_filter.2 ⟨hm, ?_⟩, by simp only [without, List.getElem?_set_ne (Ne.symm hne), h1], h2⟩
    simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    intro hid
    have := same_id I hm hn hid
    subst this
    obtain ⟨v, hv⟩ := hi
    exact hne (I.keys j i _ _ hj' hv (by rw [← h2.1]; exact P.refl _))
  · exact I.keys a b x y (ent ha).2 (ent hb).2 he
  · exact I.hash j x (ent hj).2
  · simp only [without, List.length_set, List.getElem?_set]
    split
    · split <;> rfl
    · exact I.free

omit [DecidableEq O] in
theorem without_used {s : OdS τ O} {i : Nat} {n : Nd O} {x : O × Int × O} (hi : s.ents[i]? = some (some x)) :
    used (without s i n) + 1 = used s := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [used, without]
  rw [List.countP_set hlt, hget]
  have : 0 < s.ents.countP (·.isSome) := List.countP_pos_iff.2 ⟨_, List.getElem_mem hlt, by rw [hget]; rfl⟩
  simp
  omega

/-- The other pairs stay. -/
theorem without_items (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {i : Nat} {n : Nd O} (hn : n ∈ s.nodes)
    (hf : s.fast[i]? = some (some n)) (hi : ∃ v, s.ents[i]? = some (some (n.key, n.hash, v))) :
    items (without s i n) = (s.nodes.filter fun m => m.id ≠ n.id).map fun m => (m.key, valueOf s.ents m) := by
  unfold items
  refine List.map_congr_left fun m hm => ?_
  have I' := without_step P I hn hf hi
  obtain ⟨j, v, h1, _⟩ := I'.node m hm
  rw [valueOf_eq P I' h1]
  have : s.ents[j]? = some (some (m.key, m.hash, v)) := by
    simp only [without, List.getElem?_set] at h1
    split at h1
    · split at h1 <;> cases h1
    · exact h1
  rw [valueOf_eq P I this]

section
variable {tuple : O → O → O} {keyErr : Option O → Exn O}

theorem popkey_hit (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {n : Nd O} (hn : n ∈ s.nodes) {k : O}
    (hk : e n.key k = true) (failobj : Option O) :
    ∃ i v, s.ents[i]? = some (some (n.key, n.hash, v)) ∧ s.fast[i]? = some (some n) ∧
      popkeyP (dictW E probe tuple keyErr) k failobj (h k) s = (.ok v, without s i n) := by
  obtain ⟨i, v, h1, h2⟩ := I.node n hn
  refine ⟨i, v, h1, h2, ?_⟩
  have L1 := lookup_hit P I h1 hk
  let s' : OdS τ O := { s with fast := s.fast.set i none, nodes := s.nodes.filter fun m => m.id ≠ n.id, st := s.st + 1 }
  have L2 : lookupD E probe k (h k) s' = (.ok (some i), s') := by
    have := L1
    simp only [lookupD, inner, Prod.mk.injEq] at this ⊢
    refine ⟨this.1, ?_⟩
    have hw : (scan E s.ents k (h k) (probe (h k)) s.w).2 = s.w := congrArg OdS.w this.2
    exact congrArg (fun w => { s' with w := w }) hw
  have hne : s.nodes ≠ [] := List.ne_nil_of_mem hn
  have hhead : ∃ a, s.nodes.head? = some a := by cases hs : s.nodes with
    | nil => exact absurd hs hne
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hhead
  have hv : valueAt s' i = some v := by simp only [valueAt, s', h1, Option.join_some, Option.map_some]
  have F : findHashP (dictW E probe tuple keyErr) k (h k) s = (.ok (some n), s) := by
    simp only [findHashP, dictW, bind_run, read, ha, Option.isNone_some, Bool.false_eq_true, ite_false, L1, pure_run, h2,
      Option.join_some]
  have C : (dictW E probe tuple keyErr).clearNode n k (h k) s = (.ok (), s') := by
    have : s.nodes.isEmpty = false := by simpa using hne
    simp only [dictW, bind_run, read, this, Bool.false_eq_true, ite_false, L1, pure_run, change, s']
  have D : (dictW E probe tuple keyErr).dictPop k (h k) s' = (.ok (some v), without s i n) := by
    simp only [dictW, bind_run, L2, read, hv, change, pure_run, without, s']
  simp only [popkeyP, bind_run, F, C, D, pure_run]

theorem popkey_miss (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {k : O} (hk : ∀ n ∈ s.nodes, e n.key k = false)
    (failobj : Option O) : popkeyP (dictW E probe tuple keyErr) k failobj (h k) s =
      ((match failobj with | some f => .ok f | none => .error (keyErr (some k))), s) := by
  have L := lookup_miss P I fun i x hx => by
    obtain ⟨n, hn, _, h1, _⟩ := I.entry i x hx
    rw [← h1]; exact hk n hn
  have F : findHashP (dictW E probe tuple keyErr) k (h k) s = (.ok none, s) := by
    simp only [findHashP, dictW, bind_run, read, ite_run, L, pure_run, I.free]
    split <;> rfl
  simp only [popkeyP, bind_run, F]
  cases failobj <;> rfl

/-- The lookups in an od that is in step, for a key `k` and its hash. If the entry `i` has an equal key, `_odict_get_index_raw`
gives `i`, and `_odict_find_node_hash` and `_odict_find_node` give the node of that key. Without such an entry they give the number
of entries, deleted ones too, and NULL. Nothing changes. -/
def LookupLaw : Prop :=
  ∀ (τ O : Type) [DecidableEq O] (E : Keys τ O) (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat)
    (tuple : O → O → O) (keyErr : Option O → Exn O) (s : OdS τ O) (k : O), Plain E e h → InStep e h probe s →
    let W := dictW E probe tuple keyErr
    (∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → e x.1 k = true →
      indexRawP W k (h k) s = (.ok i, s) ∧
      ∃ n ∈ s.nodes, n.key = x.1 ∧ findHashP W k (h k) s = (.ok (some n), s) ∧ findP W k s = (.ok (some n), s)) ∧
    ((∀ (i : Nat) (x : O × Int × O), s.ents[i]? = some (some x) → e x.1 k = false) →
      indexRawP W k (h k) s = (.ok s.ents.length, s) ∧
      findHashP W k (h k) s = (.ok none, s) ∧ findP W k s = (.ok none, s))

theorem lookupLaw_proven : LookupLaw := by
  intro τ O _ E e h probe tuple keyErr s k P I
  have H (s : OdS τ O) : inner (E.hash k) s = (.ok (h k), s) := by simp only [inner, P.hash]
  refine ⟨fun i x hx hk => ?_, fun hk => ?_⟩
  · have L := lookup_hit P I hx hk
    obtain ⟨n, hn, h1, h2, _⟩ := I.entry i x hx
    obtain ⟨f, hf⟩ : ∃ f, s.nodes.head? = some f := by
      cases hc : s.nodes with
      | nil => rw [hc] at hn; cases hn
      | cons f t => exact ⟨f, rfl⟩
    refine ⟨by simp only [indexRawP, dictW, bind_run, read, L, pure_run], n, hn, h2, ?_, ?_⟩
    · simp only [findHashP, dictW, bind_run, read, hf, Option.isNone_some, Bool.false_eq_true, ite_false, L, pure_run, h1,
        Option.join_some]
    · simp only [findP, dictW, bind_run, read, hf, Option.isNone_some, Bool.false_eq_true, ite_false, H, L, pure_run, h1,
        Option.join_some]
  · have L := lookup_miss P I hk
    refine ⟨by simp only [indexRawP, dictW, bind_run, read, L], ?_, ?_⟩
    · simp only [findHashP, dictW, bind_run, read, ite_run, L, pure_run, I.free]
      split <;> rfl
    · simp only [findP, dictW, bind_run, read, ite_run, H, L, pure_run, I.free]
      split <;> rfl

/-- `od.pop(k)` and `od.pop(k, failobj)` on an od that is in step, after `hash(k)`. If the od has a pair with a key equal to `k`,
its value is the result and exactly this pair is gone; else the result is `failobj`, or `KeyError(k)` without one, and nothing
changes. The od stays in step, and one pair less is in the dict too. -/
def PopkeyLaw : Prop :=
  ∀ (τ O : Type) [DecidableEq O] (E : Keys τ O) (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat)
    (tuple : O → O → O) (keyErr : Option O → Exn O)
    (s : OdS τ O) (k : O) (failobj : Option O), Plain E e h → InStep e h probe s →
    let R := popkeyP (dictW E probe tuple keyErr) k failobj (h k) s
    (∀ l r p v, items s = l ++ (p, v) :: r → e p k = true →
      ∃ s' x, v = some x ∧ R = (.ok x, s') ∧ items s' = l ++ r ∧ InStep e h probe s' ∧ used s' + 1 = used s ∧ s'.it = s.it ∧ s'.w = s.w) ∧
    ((∀ p ∈ items s, e p.1 k = false) → R = ((match failobj with | some f => .ok f | none => .error (keyErr (some k))), s))

omit [DecidableEq O] in
theorem filter_one {l r : List (Nd O)} {n : Nd O} (hp : (l ++ n :: r).Pairwise fun a b => a.id ≠ b.id) :
    ((l ++ n :: r).filter fun m => m.id ≠ n.id) = l ++ r := by
  rw [List.pairwise_append] at hp
  obtain ⟨_, h2, h3⟩ := hp
  rw [List.pairwise_cons] at h2
  have fl : l.filter (fun m => m.id ≠ n.id) = l := List.filter_eq_self.2 fun a ha => by simpa using h3 a ha n List.mem_cons_self
  have fr : r.filter (fun m => m.id ≠ n.id) = r := List.filter_eq_self.2 fun a ha => by simpa using Ne.symm (h2.1 a ha)
  rw [List.filter_append, List.filter_cons, fl, fr]
  simp

theorem popkey_split (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) {l r : List (Nd O)} {n : Nd O}
    (hs : s.nodes = l ++ n :: r) {k : O} (hk : e n.key k = true) (failobj : Option O) :
    ∃ s' x, valueOf s.ents n = some x ∧ popkeyP (dictW E probe tuple keyErr) k failobj (h k) s = (.ok x, s') ∧
      items s' = (l ++ r).map (fun m => (m.key, valueOf s.ents m)) ∧ InStep e h probe s' ∧ used s' + 1 = used s ∧ s'.it = s.it ∧ s'.w = s.w := by
  have hn : n ∈ s.nodes := by rw [hs]; simp
  obtain ⟨i, v, h1, h2, h3⟩ := popkey_hit (tuple := tuple) (keyErr := keyErr) P I hn hk failobj
  refine ⟨_, v, valueOf_eq P I h1, h3, ?_, without_step P I hn h2 ⟨v, h1⟩, without_used h1, rfl, rfl⟩
  have hids := I.ids
  rw [without_items P I hn h2 ⟨v, h1⟩]
  rw [hs] at hids ⊢
  rw [filter_one hids]

theorem popkeyLaw_proven : PopkeyLaw := by
  intro τ O _ E e h probe tuple keyErr s k failobj P I
  refine ⟨fun l r p v hs hk => ?_, fun hk => ?_⟩
  · unfold items at hs
    obtain ⟨l', t, h1, h2, h3⟩ := List.map_eq_append_iff.1 hs
    obtain ⟨n, r', h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
    subst h4
    simp only [Prod.mk.injEq] at h5
    obtain ⟨s', x, a1, a2, a3, a4⟩ := popkey_split (tuple := tuple) (keyErr := keyErr) P I h1 (by rw [h5.1]; exact hk) failobj
    exact ⟨s', x, by rw [← h5.2, a1], a2, by rw [a3, List.map_append, h2, h6], a4⟩
  · exact popkey_miss P I (fun n hn => hk (n.key, valueOf s.ents n) (List.mem_map.2 ⟨n, hn, rfl⟩)) failobj

/-- `od.popitem(last)` on an od that is in step: `KeyError('dictionary is empty')` if it has no pair, with no change; else the
last pair, or the first one for a false `last`, and exactly this pair is gone from the list and from the dict. -/
def PopitemLaw : Prop :=
  ∀ (τ O : Type) [DecidableEq O] (E : Keys τ O) (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat)
    (tuple : O → O → O) (keyErr : Option O → Exn O)
    (s : OdS τ O) (last : Bool), Plain E e h → InStep e h probe s →
    let R := popitemP (dictW E probe tuple keyErr) last s
    (items s = [] → R = (.error (.py (.keyError "'dictionary is empty'")), s)) ∧
    ∀ l k v, items s = (if last then l ++ [(k, v)] else (k, v) :: l) →
      ∃ s' x, v = some x ∧ R = (.ok (k, x), s') ∧ items s' = l ∧ InStep e h probe s' ∧ used s' + 1 = used s ∧ s'.it = s.it ∧ s'.w = s.w

omit [DecidableEq O] in
theorem hash_node {s : OdS τ O} (I : InStep e h probe s) {n : Nd O} (hn : n ∈ s.nodes) : n.hash = h n.key := by
  obtain ⟨i, v, h1, _⟩ := I.node n hn
  exact I.hash i _ h1

theorem popitemLaw_proven : PopitemLaw := by
  intro τ O _ E e h probe tuple keyErr s last P I
  refine ⟨fun hs => ?_, fun l k v hs => ?_⟩
  · have : s.nodes = [] := List.map_eq_nil_iff.1 hs
    simp only [popitemP, bind_run, read, dictW, this, List.head?_nil]; rfl
  · -- the node that goes, between the others
    obtain ⟨a, b, n, h1, h2, h3, h4⟩ : ∃ a b n, s.nodes = a ++ n :: b ∧ n.key = k ∧ valueOf s.ents n = v ∧
        (a ++ b).map (fun m => (m.key, valueOf s.ents m)) = l ∧ (if last then b = [] else a = []) := by
      cases last with
      | true =>
        simp only [ite_true] at hs
        obtain ⟨a, t, h1, h2, h3⟩ := List.map_eq_append_iff.1 hs
        obtain ⟨n, b, h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
        have hb := List.map_eq_nil_iff.1 h6
        subst h4 hb
        simp only [Prod.mk.injEq] at h5
        exact ⟨a, [], n, h1, h5.1, h5.2, by simpa using h2, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs
        obtain ⟨n, b, h4, h5, h6⟩ := List.map_eq_cons_iff.1 hs
        simp only [Prod.mk.injEq] at h5
        exact ⟨[], b, n, h4, h5.1, h5.2, by simpa using h6, rfl⟩
    obtain ⟨h4, hend⟩ := h4
    obtain ⟨s', x, a1, a2, a3, a4⟩ := popkey_split (tuple := tuple) (keyErr := keyErr) P I h1 (P.refl n.key) none
    refine ⟨s', x, by rw [← h3, a1], ?_, by rw [a3, h4], a4⟩
    have hn : n ∈ s.nodes := by rw [h1]; simp
    obtain ⟨f, hf⟩ : ∃ f, s.nodes.head? = some f := by rw [h1]; cases a <;> exact ⟨_, rfl⟩
    have hnode : (if last then (s.nodes.getLast?).getD f else f) = n := by
      cases last with
      | true =>
        simp only [ite_true] at hend ⊢
        subst hend
        rw [h1]; simp
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hend ⊢
        subst hend
        rw [h1] at hf; simpa using hf.symm
    have hh := hash_node I hn
    rw [← hh] at a2
    have r1 : (dictW E probe tuple keyErr).first s = some f := hf
    have r2 : (dictW E probe tuple keyErr).last s = s.nodes.getLast? := rfl
    have r3 : (dictW E probe tuple keyErr).key n s = n.key := rfl
    have r4 : (dictW E probe tuple keyErr).hashOf n s = n.hash := rfl
    simp only [popitemP, bind_run, read, r1, r2, hnode, r3, r4, a2, pure_run]
    rw [h2]

/-! ### An iterator -/

/-- `odictiter_new(od, kind)`: the first current key, `di_size` and `di_state`. -/
def startIt (kind : Kind) (s : OdS τ O) : It O :=
  ⟨true, (if kind.reversed then s.nodes.getLast? else s.nodes.head?).map (·.key), used s, s.st⟩

/-- `next(it)` up to the end, at most `n` times: what it gave. -/
def drain {σ N K : Type} (W : OdWorld σ O N K) (kind : Kind) : Nat → JM σ O (List O)
  | 0 => pure []
  | n + 1 => do
    match ← iternextP W kind with
    | none => pure []
    | some x => return x :: (← drain W kind n)

/-- What an iterator gives for a pair. -/
def shown (tuple : O → O → O) (kind : Kind) (p : O × Option O) : O :=
  if kind.values then if kind.keys then tuple p.1 (p.2.getD p.1) else p.2.getD p.1 else p.1

/-- A new iterator over an od that is in step, which nothing changes: every pair has a value, and the iterator gives the keys,
the values or the pairs `(key, value)`, each once, in the order of the od, or backwards for `reversed()`; then it is at its end,
where it lets the od go. -/
def IterLaw : Prop :=
  ∀ (τ O : Type) [DecidableEq O] (E : Keys τ O) (e : O → O → Bool) (h : O → Int) (probe : Int → List Nat)
    (tuple : O → O → O) (keyErr : Option O → Exn O)
    (s : OdS τ O) (kind : Kind) (n : Nat), Plain E e h → InStep e h probe s → s.nodes.length < n →
    (∀ p ∈ items s, p.2.isSome) ∧
    drain (dictW E probe tuple keyErr) kind n { s with it := startIt kind s } =
      (.ok ((if kind.reversed then (items s).reverse else items s).map (shown tuple kind)),
        { s with it := { startIt kind s with od := false, cur := none } })

omit [DecidableEq O] in
theorem after_split (n : Nd O) (b : List (Nd O)) : ∀ a : List (Nd O), (a ++ n :: b).Pairwise (fun a b => a.id ≠ b.id) →
    after n.id (a ++ n :: b) = b.head?
  | [], _ => by cases b <;> simp [after]
  | x :: a, hp => by
    rw [List.cons_append, List.pairwise_cons] at hp
    have hx : x.id ≠ n.id := hp.1 n (by simp)
    have ih := after_split n b a hp.2
    cases a with
    | nil => simp only [List.nil_append, List.cons_append, after, hx, ite_false] at ih ⊢; exact ih
    | cons y a => simp only [List.cons_append, after, hx, ite_false] at ih ⊢; exact ih

omit [DecidableEq O] in
/-- The od is in step whatever the iterator. -/
theorem inStep_it {s : OdS τ O} (I : InStep e h probe s) (i : It O) : InStep e h probe { s with it := i } :=
  ⟨I.node, I.entry, I.ids, I.keys, I.hash, I.free, I.reach⟩

/-- One step in the middle. -/
theorem iter_step (P : Plain E e h) {s : OdS τ O} (I : InStep e h probe s) (kind : Kind) {a b : List (Nd O)} {n : Nd O}
    (hs : (if kind.reversed then s.nodes.reverse else s.nodes) = a ++ n :: b)
    (hi : s.it = ⟨true, some n.key, used s, s.st⟩) :
    iternextP (dictW E probe tuple keyErr) kind s = (.ok (some (shown tuple kind (n.key, valueOf s.ents n))),
      { s with it := ⟨true, b.head?.map (·.key), used s, s.st⟩ }) := by
  have hn : n ∈ s.nodes := by
    have : n ∈ (if kind.reversed then s.nodes.reverse else s.nodes) := by rw [hs]; simp
    split at this
    · exact List.mem_reverse.1 this
    · exact this
  obtain ⟨i, v, h1, h2⟩ := I.node n hn
  have hv := valueOf_eq P I h1
  have L := lookup_hit P I h1 (P.refl n.key)
  obtain ⟨f, hf⟩ : ∃ f, s.nodes.head? = some f := by
    cases hc : s.nodes with
    | nil => rw [hc] at hn; cases hn
    | cons f t => exact ⟨f, rfl⟩
  have H (s : OdS τ O) : inner (E.hash n.key) s = (.ok (h n.key), s) := by simp only [inner, P.hash]
  have F : findP (dictW E probe tuple keyErr) n.key s = (.ok (some n), s) := by
    simp only [findP, dictW, bind_run, read, hf, Option.isNone_some, Bool.false_eq_true, ite_false, H, L, pure_run, h2,
      Option.join_some]
  have A : (if kind.reversed then after n.id s.nodes.reverse else after n.id s.nodes) = b.head? := by
    split at hs
    · rename_i hr
      rw [if_pos hr, hs]
      refine after_split n b a ?_
      rw [← hs]
      exact List.pairwise_reverse.2 (I.ids.imp Ne.symm)
    · rename_i hr
      rw [if_neg hr, hs]
      refine after_split n b a ?_
      rw [← hs]; exact I.ids
  let s' : OdS τ O := { s with it := ⟨true, b.head?.map (·.key), used s, s.st⟩ }
  have K : nextkeyP (dictW E probe tuple keyErr) kind.reversed s = (.ok (some n.key), s') := by
    have w1 : (dictW E probe tuple keyErr).it s = s.it := rfl
    have w2 : (dictW E probe tuple keyErr).odState s = s.st := rfl
    have w3 : (dictW E probe tuple keyErr).size s = used s := rfl
    simp only [nextkeyP, bind_run, read, w1, w2, w3, hi, Bool.true_eq_false, ite_false, ne_eq, not_true_eq_false, orElse, F,
      change, pure_run]
    refine congrArg (Prod.mk _) ?_
    show { s with it := _ } = s'
    simp only [s', OdS.mk.injEq, It.mk.injEq, true_and, and_true]
    exact congrArg (Option.map _) A
  have L' : lookupD E probe n.key (h n.key) s' = (.ok (some i), s') :=
    lookup_hit (s := s') P (inStep_it I _) h1 (P.refl n.key)
  have G : (dictW E probe tuple keyErr).getItemRef n.key s' = (.ok (some v), s') := by
    simp only [dictW, bind_run, H, L', read, valueAt, s', h1, Option.join_some, Option.map_some]
  simp only [iternextP, bind_run, K, hv, shown, Option.getD_some]
  cases hk : kind.values with
  | false => simp only [ite_true, pure_run, Bool.false_eq_true, ite_false]; rfl
  | true =>
    simp only [Bool.true_eq_false, ite_false, bind_run, orElse, G, ite_true]
    cases kind.keys <;> rfl

theorem drain_from (P : Plain E e h) (kind : Kind) : ∀ (b : List (Nd O)) (a : List (Nd O)) (s : OdS τ O) (n : Nat), InStep e h probe s →
    (if kind.reversed then s.nodes.reverse else s.nodes) = a ++ b → b.length < n →
    s.it = ⟨true, b.head?.map (·.key), used s, s.st⟩ →
    drain (dictW E probe tuple keyErr) kind n s = (.ok (b.map fun m => shown tuple kind (m.key, valueOf s.ents m)),
      { s with it := ⟨false, none, used s, s.st⟩ })
  | b, a, s, 0, _, _, hl, _ => absurd hl (Nat.not_lt_zero _)
  | [], a, s, n + 1, I, hs, _, hi => by
    have w1 : (dictW E probe tuple keyErr).it s = s.it := rfl
    have K : iternextP (dictW E probe tuple keyErr) kind s = (.ok none, { s with it := ⟨false, none, used s, s.st⟩ }) := by
      simp only [iternextP, nextkeyP, bind_run, read, w1, hi, Bool.true_eq_false, ite_false, List.head?_nil, Option.map_none,
        change, dropOd, pure_run]
      rfl
    simp only [drain, bind_run, K]; rfl
  | m :: b, a, s, n + 1, I, hs, hl, hi => by
    have K := iter_step (tuple := tuple) (keyErr := keyErr) P I kind hs hi
    have ih := drain_from P kind b (a ++ [m]) { s with it := ⟨true, b.head?.map (·.key), used s, s.st⟩ } n (inStep_it I _)
      (by simpa using hs) (by simpa using hl) rfl
    simp only [drain, bind_run, K]
    rw [ih]; rfl

theorem iterLaw_proven : IterLaw := by
  intro τ O _ E e h probe tuple keyErr s kind n P I hl
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, v, h1, _⟩ := I.node m hm
    simp only [valueOf_eq P I h1, Option.isSome_some]
  · have := drain_from (tuple := tuple) (keyErr := keyErr) P kind (if kind.reversed then s.nodes.reverse else s.nodes) []
      { s with it := startIt kind s } n (inStep_it I _) rfl (by split <;> simpa using hl)
      (by simp only [startIt]; split <;> simp [used])
    rw [this]
    refine Prod.ext (congrArg Except.ok ?_) rfl
    unfold items
    split <;> simp [List.map_reverse, Function.comp_def]

end
end
end PyLean.DictSet.OdObj
