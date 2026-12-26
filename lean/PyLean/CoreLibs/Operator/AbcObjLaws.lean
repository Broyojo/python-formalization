import PyLean.CoreLibs.Operator.AbcObjProof

/-!
What follows from the statements of `AbcObjSpec.lean` for ordinary classes: a class that was registered is a subclass from
then on, and what the copy of the collection flags does.
-/

namespace PyLean.CoreLibs.Operator.AbcObj

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β : Type}

/-! ### Registered, then checked -/

/-- `c` has weak references, and hashes and compares by identity: a class whose metaclass overrides neither `__hash__` nor
`__eq__`. -/
structure ByIdentity (W : AWorld σ) (c : Ref) : Prop where
  weakref : ∀ s, W.weakref c s = (.ok (), s)
  setHas : ∀ l s, W.setHas l c s = (.ok (decide (c ∈ l)), s)

/-- After a `register(self, c)` that did register `c` (it was no subclass, and there was no cycle), `issubclass(c, self)` is
true, also when an earlier check had put `c` in the negative cache, unless `__subclasshook__` has an opinion. `self` is an
ABC with `impl` as its `_abc_impl`; the version of a negative cache is never ahead of the counter, and the counter has not
been through 2**64 registrations. The registration may have run any code in the two `issubclass` calls. -/
def RegisterThenCheck : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (self c impl hook r : Ref) (s s1 s2 s3 : St σ),
    ByIdentity W c → (∀ s, W.isType c s = true) → (∀ s, W.getattr self (W.str "_abc_impl") s = (.ok impl, s)) →
    W.issub c self s = (.ok false, s1) → W.issub self c s1 = (.ok false, s2) →
    (s2.2.dataOf impl).version ≤ s2.2.counter → s2.2.counter + 1 < 2 ^ 64 →
    abcRegister W fuel self c s = (.ok r, s3) →
    (∀ s, W.getattr self (W.str "__subclasshook__") s = (.ok hook, s)) →
    (∀ s, W.call hook [c] [] s = (.ok W.notImplemented, s)) →
    W.notImplemented ≠ W.bool true → W.notImplemented ≠ W.bool false →
    r = c ∧ s3.2.counter = s2.2.counter + 1 ∧ c ∈ s3.2.members impl .registry ∧
      ∃ s4, abcSubclasscheck W fuel self c s3 = (.ok true, s4)

theorem dataOf_upd (h : Heap) (i : Ref) (d : Data) : (h.upd i d).dataOf i = d := by
  simp [Heap.upd, Heap.dataOf, List.lookup]

theorem isSome_upd (h : Heap) (i : Ref) (d : Data) : ((h.upd i d).data.lookup i).isSome = true := by
  simp [Heap.upd, List.lookup]

theorem get_set (d : Data) (k : Slot) (l : List Ref) : (d.set k l).get k = some l := by cases k <;> rfl

theorem members_insert (s : St σ) (i : Ref) (k : Slot) (o : Ref) :
    (insertRef s i k o).2.members i k = s.2.members i k ++ [o] := by
  simp only [insertRef, Heap.members, dataOf_upd, get_set, Option.getD_some]

theorem version_set (d : Data) (k : Slot) (l : List Ref) : (d.set k l).version = d.version := by cases k <;> rfl

theorem makeSet_facts (s : St σ) (i : Ref) (k : Slot) : (makeSet s i k).2.members i k = s.2.members i k ∧
    ((makeSet s i k).2.dataOf i).version = (s.2.dataOf i).version ∧ (makeSet s i k).2.counter = s.2.counter := by
  unfold makeSet
  rcases h : (s.2.dataOf i).get k with _ | l
  · refine ⟨?_, ?_, rfl⟩
    · simp only [Heap.members, dataOf_upd, get_set, h, Option.getD_some, Option.getD_none]
    · simp only [dataOf_upd, version_set]
  · exact ⟨rfl, rfl, rfl⟩

/-- `_add_to_weak_set` for such a class: it is a member, and the version and the counter stay. -/
theorem put_plain {W : AWorld σ} {c : Ref} (hc : ByIdentity W c) (impl : Ref) (k : Slot) (s : St σ) :
    ∃ s', addToWeakSet W impl k c s = (.ok (), s') ∧ c ∈ s'.2.members impl k ∧
      (s'.2.dataOf impl).version = (s.2.dataOf impl).version ∧ s'.2.counter = s.2.counter ∧
      (s.2.data.lookup impl).isSome ≤ (s'.2.data.lookup impl).isSome := by
  obtain ⟨h1, h2, h3⟩ := makeSet_facts s impl k
  have h4 : (s.2.data.lookup impl).isSome ≤ ((makeSet s impl k).2.data.lookup impl).isSome := by
    unfold makeSet
    rcases (s.2.dataOf impl).get k with _ | l
    · simp only [isSome_upd]; exact Bool.le_true _
    · exact Bool.le_refl _
  simp only [addToWeakSet, hc.weakref, hc.setHas]
  by_cases hm : c ∈ (makeSet s impl k).2.members impl k
  · simp only [hm, decide_true]
    exact ⟨_, rfl, hm, h2, h3, h4⟩
  · simp only [hm, decide_false]
    refine ⟨_, rfl, ?_, ?_, h3, ?_⟩
    · rw [members_insert]; simp
    · simp only [insertRef, dataOf_upd, version_set]; exact h2
    · simp only [insertRef, isSome_upd]; exact Bool.le_true _

theorem inSet_plain {W : AWorld σ} {c : Ref} (hc : ByIdentity W c) (impl : Ref) (k : Slot) (s : St σ) :
    inWeakSet W impl k c s = (.ok (decide (c ∈ s.2.members impl k)), s) := by
  unfold inWeakSet
  by_cases h : s.2.members impl k = []
  · simp [h]
  · simp only [h, ite_false, hc.weakref, hc.setHas]

/-- The check from the hook on, for a class that is in the registry and a hook without an opinion. -/
theorem hook_plain {W : AWorld σ} {fuel : Nat} {self c impl hook : Ref} (hc : ByIdentity W c)
    (h1 : ∀ s, W.getattr self (W.str "__subclasshook__") s = (.ok hook, s))
    (h2 : ∀ s, W.call hook [c] [] s = (.ok W.notImplemented, s))
    (h3 : W.notImplemented ≠ W.bool true) (h4 : W.notImplemented ≠ W.bool false) (s : St σ)
    (hm : c ∈ s.2.members impl .registry) : ∃ s', afterCaches W fuel impl self c s = (.ok true, s') := by
  have e : afterCaches W fuel impl self c s = (do
      let direct ← look fun s => W.isSubtype c self s
      if direct then do
        addToWeakSet W impl .cache c
        pure true
      else do
        let r ← checkRegistry W impl c
        if r then pure true
        else do
          let subclasses ← callMethod W self "__subclasses__" []
          if W.isList subclasses = false then raise (.typeError "__subclasses__() must return a list")
          else do
            let r ← subclassesLoop W impl c subclasses fuel 0
            if r then pure true
            else do
              addToWeakSet W impl .negative c
              pure false : AM σ Bool) s := by
    simp only [afterCaches, callMethod, bind_assoc']
    rw [bind_run, h1]
    simp only
    rw [bind_run, h2]
    simp only [h3, h4, ite_false, ne_eq, not_true_eq_false]
  rw [e, look_bind]
  cases W.isSubtype c self s
  · simp only [Bool.false_eq_true, ite_false, checkRegistry, bind_assoc']
    rw [bind_run, inSet_plain hc]
    simp only [hm, decide_true, ite_true]
    exact ⟨_, rfl⟩
  · simp only [ite_true]
    obtain ⟨s', h, _⟩ := put_plain hc impl .cache s
    rw [bind_run, h]
    exact ⟨_, rfl⟩

theorem members_flags (s : St σ) (fl : List (Ref × Nat)) (n : Nat) (i : Ref) (k : Slot) :
    Heap.members { s.2 with flags := fl, counter := n } i k = s.2.members i k := rfl

theorem registerThenCheck_proven : RegisterThenCheck := by
  intro σ W fuel self c impl hook r s s1 s2 s3 hc ht hi hs1 hs2 hv hn hR hh1 hh2 hni1 hni2
  have h := (register_is σ W fuel self c s).2 (ht s)
  dsimp only at h
  rw [hR] at h
  replace h := (((h.2 _ _ hs1).2 rfl).2 _ _ hs2).2 rfl
  obtain ⟨_, h⟩ := h
  replace h := h _ _ (hi s2)
  have hsome : (s2.2.data.lookup impl).isSome = true := by
    cases hx : (s2.2.data.lookup impl).isSome
    · exact nomatch congrArg Prod.fst (h.2 hx)
    · rfl
  replace h := h.1 hsome
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5⟩ := put_plain hc impl .registry s2
  -- the outcome of `PutThen` at the state `t`
  have key : CopyFlagsThen W fuel self c ((.ok r, s3) : Py Ref × St σ)
      (t.1, { t.2 with counter := (t.2.counter + 1) % 2 ^ 64 }) fun s => ((.ok r, s3) : Py Ref × St σ) = (.ok c, s) := by
    have h1 := h.2 _ _ (hc.weakref _)
    have h2 := h1.2 _ _ (hc.setHas _ _)
    simp only [addToWeakSet, hc.weakref, hc.setHas] at ht1
    by_cases hm : c ∈ (makeSet s2 impl .registry).2.members impl .registry
    · simp only [hm, decide_true] at ht1
      have := h2.1 (by simp [hm])
      cases ht1; exact this
    · simp only [hm, decide_false] at ht1
      have := h2.2 (by simp [hm])
      cases ht1; exact this
  have hcount : (t.2.counter + 1) % 2 ^ 64 = s2.2.counter + 1 := by rw [ht4, Nat.mod_eq_of_lt hn]
  rw [hcount] at key
  have fin : r = c ∧ ∃ fl, s3 = (t.1, { t.2 with counter := s2.2.counter + 1, flags := fl }) := by
    by_cases hx : W.isType self (t.1, { t.2 with counter := s2.2.counter + 1 }) = false ∨
        Heap.flagsOf { t.2 with counter := s2.2.counter + 1 } self = 0
    · have := key.1 hx
      cases this
      exact ⟨rfl, _, rfl⟩
    · simp only [not_or, Bool.not_eq_false] at hx
      obtain ⟨k1, k2⟩ := key.2 hx.1 hx.2
      cases hf : spreadFlags W.immutable (fun c => W.children c (t.1, { t.2 with counter := s2.2.counter + 1 }))
        (Heap.flagsOf { t.2 with counter := s2.2.counter + 1 } self) fuel c t.2.flags with
      | none => exact nomatch congrArg Prod.fst (k1 hf)
      | some l =>
        have := k2 l hf
        cases this
        exact ⟨rfl, _, rfl⟩
  obtain ⟨rfl, fl, rfl⟩ := fin
  refine ⟨rfl, rfl, ht2, ?_⟩
  have hsome' : (t.2.data.lookup impl).isSome = true := by
    rw [hsome] at ht5; cases hx : (t.2.data.lookup impl).isSome
    · rw [hx] at ht5; exact absurd ht5 (by decide)
    · rfl
  unfold abcSubclasscheck
  rw [look_bind, ht]
  simp only [Bool.true_eq_false, ite_false, getImpl, bind_assoc']
  rw [bind_run, hi]
  simp only
  rw [bind_run]
  simp only [needData, hsome', ite_true]
  rw [bind_run, inSet_plain hc]
  simp only
  by_cases hm : r ∈ Heap.members { t.2 with counter := s2.2.counter + 1, flags := fl } impl .cache
  · simp only [hm, decide_true, ite_true]; exact ⟨_, rfl⟩
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
    rw [look_bind]
    have : (Heap.dataOf { t.2 with counter := s2.2.counter + 1, flags := fl } impl).version < s2.2.counter + 1 := by
      show (t.2.dataOf impl).version < _
      omega
    simp only [this, decide_true, ite_true]
    rw [change_bind]
    refine hook_plain hc hh1 hh2 hni1 hni2 _ ?_
    simp only [refresh, Heap.members, dataOf_upd]
    exact ht2

/-! ### The collection flags -/

/-- `d` is `c` or a subclass of it, through classes that are not immutable. -/
inductive Below (imm : Ref → Bool) (kids : Ref → List Ref) : Ref → Ref → Prop
  | self (c : Ref) : imm c = false → Below imm kids c c
  | child (c d e : Ref) : imm c = false → d ∈ kids c → Below imm kids d e → Below imm kids c e

/-- `_PyType_SetFlagsRecursive(c, COLLECTION_FLAGS, flag)`, when the recursion ends: a class keeps its collection flags, or it
is below `c` and has exactly `flag`; one that had `flag` keeps it; `c` has `flag` unless it is immutable; and when `c` did
not have it, so have its direct subclasses that are not immutable. -/
def SpreadFlags : Prop :=
  ∀ (imm : Ref → Bool) (kids : Ref → List Ref) (flag fuel : Nat) (c : Ref) (fl fl' : List (Ref × Nat)),
    spreadFlags imm kids flag fuel c fl = some fl' →
    (∀ d, flagsIn fl' d = flagsIn fl d ∨ (flagsIn fl' d = flag ∧ Below imm kids c d)) ∧
    (∀ d, flagsIn fl d = flag → flagsIn fl' d = flag) ∧
    (imm c = false → flagsIn fl' c = flag) ∧
    (imm c = false → flagsIn fl c ≠ flag → ∀ d ∈ kids c, imm d = false → flagsIn fl' d = flag)

theorem flagsIn_set (fl : List (Ref × Nat)) (c d : Ref) (v : Nat) :
    flagsIn (setFlagsIn fl c v) d = if d = c then v else flagsIn fl d := by
  unfold flagsIn setFlagsIn
  by_cases h : d = c
  · simp [List.lookup, h]
  · have h' : (d == c) = false := by simpa using h
    simp only [List.lookup, h', h, ite_false]
    congr 1
    induction fl with
    | nil => rfl
    | cons p l ih =>
      by_cases hp : p.1 = c
      · obtain ⟨a, b⟩ := p
        simp only at hp
        subst hp
        simp only [List.filter, ne_eq, not_true_eq_false, decide_false, List.lookup, h']
        exact ih
      · obtain ⟨a, b⟩ := p
        simp only at hp
        simp only [List.filter, hp, ne_eq, not_false_eq_true, decide_true, List.lookup]
        rw [ih]

theorem spreadFlags_proven : SpreadFlags := by
  intro imm kids flag fuel
  induction fuel with
  | zero => intro c fl fl' h; exact nomatch h
  | succ n ih =>
    intro c fl fl' h
    simp only [spreadFlags] at h
    split at h
    · rename_i hc
      cases h
      refine ⟨fun d => .inl rfl, fun d h => h, fun hi => ?_, fun hi hf => ?_⟩ <;> rcases hc with hc | hc
      · rw [hc] at hi; exact nomatch hi
      · exact hc
      · rw [hc] at hi; exact nomatch hi
      · exact absurd hc hf
    · rename_i hc
      simp only [not_or, Bool.not_eq_true] at hc
      obtain ⟨hi, hf⟩ := hc
      have loop : ∀ (l : List Ref), (∀ d ∈ l, d ∈ kids c) → ∀ (a b : List (Ref × Nat)),
          l.foldlM (fun fl d => spreadFlags imm kids flag n d fl) a = some b →
          (∀ d, flagsIn b d = flagsIn a d ∨ (flagsIn b d = flag ∧ Below imm kids c d)) ∧
          (∀ d, flagsIn a d = flag → flagsIn b d = flag) ∧ (∀ d ∈ l, imm d = false → flagsIn b d = flag) := by
        intro l
        induction l with
        | nil => intro _ a b h; cases h; exact ⟨fun _ => .inl rfl, fun _ h => h, fun _ h => nomatch h⟩
        | cons x l il =>
          intro hl a b h
          rw [List.foldlM_cons] at h
          rcases hx : spreadFlags imm kids flag n x a with _ | m
          · rw [hx] at h; exact nomatch h
          rw [hx] at h
          obtain ⟨p1, p2, p3, _⟩ := ih x a m hx
          obtain ⟨q1, q2, q3⟩ := il (fun d hd => hl d (by simp [hd])) m b h
          refine ⟨fun d => ?_, fun d hd => q2 d (p2 d hd), fun d hd hi' => ?_⟩
          · rcases q1 d with q | q
            · rcases p1 d with p | p
              · exact .inl (q.trans p)
              · exact .inr ⟨q.trans p.1, .child c x d hi (hl x (by simp)) p.2⟩
            · exact .inr q
          · rcases List.mem_cons.1 hd with rfl | hd
            · exact q2 d (p3 hi')
            · exact q3 d hd hi'
      obtain ⟨p1, p2, p3⟩ := loop (kids c) (fun _ h => h) _ _ h
      refine ⟨fun d => ?_, fun d hd => p2 d ?_, fun _ => p2 c ?_, fun _ _ => p3⟩
      · rcases p1 d with p | p
        · rw [flagsIn_set] at p
          by_cases hd : d = c
          · subst hd; exact .inr ⟨by simpa using p, .self d hi⟩
          · exact .inl (by simpa [hd] using p)
        · exact .inr p
      · rw [flagsIn_set]; split
        · rfl
        · exact hd
      · rw [flagsIn_set]; simp

end

end PyLean.CoreLibs.Operator.AbcObj
