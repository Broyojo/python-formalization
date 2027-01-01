import PyLean.CoreLibs.Ixc.Laws

namespace PyLean.CoreLibs.Ixc
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type}
theorem entry_first (t : Table O) (k : List Nat) : First t k (entry t k) := by
  induction t with
  | nil => exact ⟨fun _ => rfl, fun front v back h => by simp at h⟩
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : k = a
    · subst h
      refine ⟨fun g => absurd rfl (g (k, b) (by simp)), fun front v back g n => ?_⟩
      cases front with
      | nil => simp at g; simp [entry, compare_, g.1]
      | cons x f => simp at g; exact absurd (by rw [← g.1]) (n x (by simp))
    · refine ⟨fun g => ?_, fun front v back g n => ?_⟩
      · simp only [entry, compare_, h]; exact ih.1 fun x m => g x (by simp [m])
      · cases front with
        | nil => simp at g; exact absurd g.1.1.symm h
        | cons x f => simp at g; simp only [entry, compare_, h]; exact ih.2 f v back g.2 fun y m => n y (by simp [m])
theorem first_det {t : Table O} {k : List Nat} {e f : Option (Option (Val O))} (a : First t k e) (b : First t k f) : e = f := by
  by_cases h : ∀ x ∈ t, x.1 ≠ k
  · rw [a.1 h, b.1 h]
  · have : ∃ front v back, t = front ++ (k, v) :: back ∧ ∀ x ∈ front, x.1 ≠ k := by
      clear a b
      induction t with
      | nil => simp at h
      | cons x t ih =>
        by_cases g : x.1 = k
        · exact ⟨[], x.2, t, by simp [← g], by simp⟩
        · obtain ⟨f, v, b, p, q⟩ := ih (fun n => h (by simpa [g] using n))
          exact ⟨x :: f, v, b, by simp [p], by simpa [g] using q⟩
    obtain ⟨f, v, c, p, q⟩ := this
    rw [a.2 f v c p q, b.2 f v c p q]
theorem store_changed (t : Table O) (k : List Nat) (v : Option (Val O)) : Changed t k v (store v t k) := by
  induction t with
  | nil => exact ⟨fun _ => rfl, fun front w back h => by simp at h⟩
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : k = a
    · subst h
      refine ⟨fun g => absurd rfl (g (k, b) (by simp)), fun front w back g n => ?_⟩
      cases front with
      | nil => simp at g; simp [store, compare_, g.2]
      | cons x f => simp at g; exact absurd (by rw [← g.1]) (n x (by simp))
    · refine ⟨fun g => ?_, fun front w back g n => ?_⟩
      · simp only [store, compare_, h]; simp [ih.1 fun x m => g x (by simp [m])]
      · cases front with
        | nil => simp at g; exact absurd g.1.1.symm h
        | cons x f => simp at g; simp only [store, compare_, h]; simp [ih.2 f w back g.2 fun y m => n y (by simp [m]), g.1]
theorem changed_det {t : Table O} {k : List Nat} {v : Option (Val O)} {a b : Table O} (x : Changed t k v a) (y : Changed t k v b) : a = b := by
  by_cases h : ∀ x ∈ t, x.1 ≠ k
  · rw [x.1 h, y.1 h]
  · have : ∃ front v back, t = front ++ (k, v) :: back ∧ ∀ x ∈ front, x.1 ≠ k := by
      clear x y
      induction t with
      | nil => simp at h
      | cons x t ih =>
        by_cases g : x.1 = k
        · exact ⟨[], x.2, t, by simp [← g], by simp⟩
        · obtain ⟨f, v, b, p, q⟩ := ih (fun n => h (by simpa [g] using n))
          exact ⟨x :: f, v, b, by simp [p], by simpa [g] using q⟩
    obtain ⟨f, w, c, p, q⟩ := this
    rw [x.2 f w c p q, y.2 f w c p q]
theorem rebased_iff (d : Nat) (b : Base O) (s t : St O S) : Rebased d b s t ↔ t = setBase d b s := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    cases t; cases s; simp only [setBase] at *
    subst h1 h2 h3 h4
    congr 1; funext n; by_cases h : n = d
    · simp [h, h5]
    · simp [h, h6 n h]
  · rintro rfl; refine ⟨rfl, rfl, rfl, rfl, by simp [setBase], fun n h => by simp [setBase, h]⟩
theorem setBase_twice (d : Nat) (a b : Base O) (s : St O S) : setBase d a (setBase d b s) = setBase d a s := by
  simp only [setBase]; congr 1; funext n; by_cases h : n = d <;> simp [h]
theorem key_says (W : World O S) (a b : O) (sep : Nat) (s : St O S) : KeySays W a b sep s (key_ W a b sep s) := by
  have e (p q : List Nat) : p.length + 1 + q.length + 1 = p.length + q.length + 2 := by omega
  simp only [KeySays, key_, e]
  refine ⟨?_, ?_⟩
  · rintro (h | h) <;> simp only [h]
    split <;> simp_all
  · intro p q h g
    simp only [h, g]
    exact ⟨fun m => by simp [m], fun m => by simp [m]⟩
theorem key_det (W : World O S) {a b : O} {sep : Nat} {s : St O S} {r} (h : KeySays W a b sep s r) : r = key_ W a b sep s := by
  have g := key_says W a b sep s
  cases x : (W.utf8 a s).1 with
  | none => rw [h.1 (.inl x), g.1 (.inl x)]
  | some p => cases y : (W.utf8 b (W.utf8 a s).2).1 with
    | none => rw [h.1 (.inr y), g.1 (.inr y)]
    | some q => cases m : W.memory (.key (p.length + q.length + 2)) (W.utf8 b (W.utf8 a s).2).2.out with
      | true => rw [(h.2 p q x y).1 m, (g.2 p q x y).1 m]
      | false => rw [(h.2 p q x y).2 m, (g.2 p q x y).2 m]
/-- What a look says, with the entry itself -/
theorem looks_iff (key : O → O → Nat → St O S → Option (List Nat) × St O S) (path name : O) (s : St O S) (no : St O S → Prop) (next : List Nat → Option (Option (Val O)) → St O S → Prop) :
    Looks key path name s no next ↔ match s.table with
      | none => no s
      | some t => match key path name 58 s with
        | (none, u) => no u
        | (some k, u) => next k (entry t k) u := by
  unfold Looks
  cases h : s.table with
  | none => simp
  | some t =>
    rcases hk : key path name 58 s with ⟨k, u⟩
    cases k with
    | none => simp [hk]
    | some k => simp only [hk]; constructor
                · intro g; exact (g.2 t rfl).2 k rfl _ (entry_first t k)
                · intro g; refine ⟨by simp, ?_⟩
                  rintro _ ⟨⟩; refine ⟨by simp, ?_⟩
                  rintro _ ⟨⟩ e f; rw [first_det f (entry_first t k)]; exact g
theorem ite_twice {B : Type} (d : Nat) (a b : B) (f : Nat → B) : (fun n => if n = d then a else if n = d then b else f n) = fun n => if n = d then a else f n := by funext n; by_cases h : n = d <;> simp [h]
theorem add_says (W : World O S) (found : Bool) (key : Option (List Nat)) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (old : Base O) (s : St O S) (r) :
    AddSays W found key d mInit mIndex mDict origin old s r ↔ r = add_ W found key d mInit mIndex mDict origin old s := by
  have changed {t : Table O} {k v x} : Changed t k v x ↔ x = store v t k := ⟨fun h => changed_det h (store_changed t k v), by rintro rfl; exact store_changed t k v⟩
  have del (v : Val O) (b : Base O) (s : St O S) (h : v.definition = d) : delDef_ (delDict_ v) (restore_ d b s) = setBase d { b with mCopy := none } s := by
    subst h; simp only [delDef_, delDict_, restore_, setBase_twice]; simp [setBase]
  unfold AddSays add_ alloc_
  simp only [rebased_iff, forall_eq, changed]
  cases m : W.memory .value s.out with
  | false => simp [restore_, release_]
  | true =>
    simp only [Bool.true_eq_false, false_implies, true_and, forall_const, if_true]
    cases mDict with
    | none =>
      simp only [initDict_, reduceCtorEq, false_implies, implies_true, and_true, forall_const, fixup_]
      obtain ⟨e0, tb, lk, bs, ou⟩ := s
      cases hm : W.memory .entry ou <;> cases tb <;> cases found <;> cases key <;> simp [hm, ite_twice, release_, delValue_, del, setBase, restore_, delDef_, delDict_]
    | some x =>
      rcases hc : W.copyDict x s with ⟨c, u⟩
      cases c with
      | none => simp [initDict_, hc, release_, delValue_, del]
      | some y =>
        simp only [initDict_, hc, fixup_]
        obtain ⟨e0, tb, lk, bs, ou⟩ := u
        cases hm : W.memory .entry ou <;> cases tb <;> cases found <;> cases key <;> simp [hm, hc, ite_twice, release_, delValue_, del, setBase, restore_, delDef_, delDict_]
theorem each_law (d : Nat) (t : Table O) (m : Option (Val O)) : ((∀ x ∈ t, ∀ v, x.2 = some v → v.definition ≠ d) → each_ d t m = m) ∧
    ∀ (front : Table O) k v back, t = front ++ (k, some v) :: back → (∀ x ∈ front, ∀ w, x.2 = some w → w.definition ≠ d) → v.definition = d → each_ d t m = some v := by
  have skip (e : List Nat × Option (Val O)) (t : Table O) (h : ∀ v, e.2 = some v → v.definition ≠ d) : each_ d (e :: t) m = each_ d t m := by
    obtain ⟨a, b⟩ := e; cases b with
    | none => simp [each_, nextMatch_]
    | some v => simp [each_, nextMatch_, h v rfl]
  constructor
  · intro h
    induction t with
    | nil => rfl
    | cons e t ih => rw [skip e t (h e (by simp))]; exact ih fun x g => h x (by simp [g])
  · intro front k v back e h g
    subst e
    induction front with
    | nil => simp [each_, nextMatch_, g]
    | cons e f ih => rw [List.cons_append, skip e _ (h e (by simp))]; exact ih fun x m => h x (by simp [m])
theorem clear_fold (t : Table O) (s : St O S) : let u := t.foldl (fun s e => delValue_ e.2 s) s
    u.exc = s.exc ∧ u.locked = s.locked ∧ u.out = s.out ∧ ∀ d, ((∃ x ∈ t, ∃ v, x.2 = some v ∧ v.definition = d) → u.base d = { s.base d with mCopy := none }) ∧ ((∀ x ∈ t, ∀ v, x.2 = some v → v.definition ≠ d) → u.base d = s.base d) := by
  induction t generalizing s with
  | nil => simp
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    have i := ih (delValue_ b s)
    cases b with
    | none => simpa [delValue_] using i
    | some v =>
      simp only [List.foldl_cons]
      obtain ⟨i1, i2, i3, i4⟩ := i
      refine ⟨i1, i2, i3, fun d => ?_⟩
      have base : (delValue_ (some v) s).base d = if d = v.definition then { s.base d with mCopy := none } else s.base d := by
        by_cases h : d = v.definition <;> simp [delValue_, delDef_, delDict_, setBase, h]
      constructor
      · intro h
        by_cases g : ∃ x ∈ t, ∃ v, x.2 = some v ∧ v.definition = d
        · rw [(i4 d).1 g, base]; split <;> rfl
        · rw [(i4 d).2 (fun x m w p q => g ⟨x, m, w, p, q⟩), base]
          obtain ⟨x, m, w, p, q⟩ := h
          rcases List.mem_cons.mp m with rfl | m
          · simp at p; subst p; simp [q]
          · exact absurd ⟨x, m, w, p, q⟩ g
      · intro h
        rw [(i4 d).2 fun x m => h x (by simp [m]), base, if_neg]
        exact fun e => h (a, some v) (by simp) v rfl e.symm
theorem find_iff (W : World O S) (wants : Bool) (path name : O) (s : St O S) (r : Option (Option (Val O)) × Option (List Nat) × St O S) :
    (Looks (key_ W) path name s (fun s => r = (none, none, s)) fun k e s => (wants = true → r = (e, some k, s)) ∧ (wants = false → r = (e, none, s))) ↔ r = find_ W wants path name s := by
  rw [looks_iff]; unfold find_
  cases s.table with
  | none => exact Iff.rfl
  | some t =>
    obtain ⟨k, u⟩ := key_ W path name 58 s
    cases k with
    | none => exact Iff.rfl
    | some k => cases wants <;> simp
theorem get_iff (W : World O S) (path name : O) (s : St O S) (r : Option (Val O) × St O S) :
    (Looks (key_ W) path name { s with locked := true } (fun s => r = (none, { s with locked := false })) fun _ e s =>
      (e = none ∨ e = some none → r = (none, { s with locked := false })) ∧ ∀ v, e = some (some v) → r = (some v, { s with locked := false })) ↔ r = get_ W path name s := by
  rw [looks_iff]; unfold get_ find_ acquire_ release_
  obtain ⟨e0, tb, lk, bs, ou⟩ := s
  cases tb with
  | none => exact Iff.rfl
  | some t =>
    rcases hk : key_ W path name 58 (⟨e0, some t, true, bs, ou⟩ : St O S) with ⟨k, u⟩
    cases k with
    | none => simp [hk]
    | some k => simp only [hk]; rcases entry t k with _ | _ | v <;> simp
theorem delete_iff (W : World O S) (path name : O) (s r : St O S) :
    (Looks (key_ W) path name { s with locked := true } (fun s => r = { s with locked := false }) fun k e u =>
      (e = none ∨ e = some none → r = { u with locked := false }) ∧
      ∀ v, e = some (some v) → ∀ t t', s.table = some t → Changed t k none t' → r = { delDef_ v { u with table := some t' } with locked := false }) ↔ r = delete_ W path name s := by
  have changed {t : Table O} {k v x} : Changed t k v x ↔ x = store v t k := ⟨fun h => changed_det h (store_changed t k v), by rintro rfl; exact store_changed t k v⟩
  rw [looks_iff]; unfold delete_ acquire_ release_
  obtain ⟨e0, tb, lk, bs, ou⟩ := s
  cases tb with
  | none => simp
  | some t =>
    rcases hk : key_ W path name 58 (⟨e0, some t, true, bs, ou⟩ : St O S) with ⟨k, u⟩
    cases k with
    | none => simp [hk]
    | some k => simp only [hk, changed]; rcases entry t k with _ | _ | v <;> simp [delValue_, delDef_, delDict_]
theorem set_iff (W : World O S) (path name : O) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (s : St O S) (r) :
    let old := s.base d
    let go (s : St O S) : Prop := Looks (key_ W) path name s (fun s => AddSays W false none d mInit mIndex mDict origin old s r) fun k e s =>
      (∀ v, e = some (some v) → r = some (some v, { s with locked := false })) ∧ (e = some none → AddSays W true (some k) d mInit mIndex mDict origin old s r) ∧ (e = none → AddSays W false (some k) d mInit mIndex mDict origin old s r)
    ((s.table ≠ none → go { s with locked := true }) ∧
    (s.table = none → (W.memory .table s.out = true → go { s with locked := true, table := some [] }) ∧
      (W.memory .table s.out = false → ∀ u, Rebased d old (W.noMemory { s with locked := true }) u → r = some (none, { u with locked := false })))) ↔ r = set_ W path name d mInit mIndex mDict origin s := by
  intro old go
  have main (u : St O S) (h : u.table ≠ none) : go u ↔ r = (let f := find_ W true path name u
      match f.1 with
      | some (some v) => some (some v, release_ f.2.2)
      | e => add_ W e.isSome f.2.1 d mInit mIndex mDict origin old f.2.2) := by
    simp only [go, looks_iff, add_says]; unfold find_
    cases ht : u.table with
    | none => exact absurd ht h
    | some t =>
      obtain ⟨k, w⟩ := key_ W path name 58 u
      cases k with
      | none => exact Iff.rfl
      | some k => simp only; rcases entry t k with _ | _ | v <;> simp [release_]
  unfold set_ acquire_
  cases ht : s.table with
  | none =>
    have e : ({ s with locked := true, table := none } : St O S) = { s with locked := true } := by cases s; simp_all
    cases m : W.memory .table s.out with
    | false => simp [init_, m, e, rebased_iff, restore_, release_, old]
    | true => simp [init_, m]; exact main _ (by simp)
  | some t =>
    have e : ({ s with locked := true, table := some t } : St O S) = { s with locked := true } := by cases s; simp_all
    simp only [e, reduceCtorEq, if_false, ne_eq, not_false_eq_true, forall_const, false_implies, and_true]
    exact main { s with locked := true } (by simp [ht])
end

theorem law : Law fns where
  acquire _ := rfl
  release _ := rfl
  alloc W s := by simp only [fns, alloc_]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  index _ := rfl
  fixup v s := by
    simp only [rebased_iff, fns, fixup_]
    exact ⟨fun h => by simp [h], fun c i h => by simp [h]⟩
  restore _ _ _ := by simp only [rebased_iff, fns, restore_]
  delDef _ _ := by simp only [rebased_iff, fns, delDef_]
  initDict W v s := by
    refine ⟨rfl, fun d => ?_⟩
    simp only [fns, initDict_]
    obtain ⟨c, u⟩ := W.copyDict d s
    cases c <;> simp
  delDict _ := rfl
  core W name path s := by simp only [fns, core_]; refine ⟨fun h g => by simp [h, g], fun h g k => by simp [h, g, k], ?_⟩; rintro (h | ⟨h, g⟩) <;> simp [h, *]
  isCore W name path := by simp only [fns, isCore_]; refine ⟨?_, ?_⟩; · rintro ⟨h, g | g⟩ <;> simp [h, g]
                           · rintro (h | ⟨h, g⟩) <;> simp [h, *]
  getDict W v name path s := by simp only [fns, getDict_]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  delValue s := ⟨rfl, fun v => by simp [fns, delValue_, delDef_, delDict_]⟩
  kind W check s := by
    refine ⟨rfl, fun d => ?_⟩
    simp only [fns, kind_]
    refine ⟨fun h => by simp [h], fun h => ⟨?_, ?_⟩⟩
    · simp only [h]; intro g; grind
    · simp only [h]; intro a b; grind
  key := key_says
  hash _ _ := rfl
  compare' a b := by simp only [fns, compare_]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  nextMatch d m := ⟨rfl, fun v => by simp only [fns, nextMatch_]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
  findDef _ t := each_law 0 t none
  init W s := by simp only [fns, init_]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  find W wants path name s := (find_iff W wants path name s _).2 rfl
  get W path name s := (get_iff W path name s _).2 rfl
  set W path name d mInit mIndex mDict origin s := (set_iff W path name d mInit mIndex mDict origin s _).2 rfl
  delete W path name s := (delete_iff W path name s _).2 rfl
  clearAll s := by
    simp only [fns, clearAll_]
    refine ⟨fun h => by simp [h], fun t h => ?_⟩
    simp only [h]
    exact ⟨_, rfl, rfl, clear_fold t s⟩
end PyLean.CoreLibs.Ixc
