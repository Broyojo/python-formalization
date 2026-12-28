import PyLean.Pickle.Basic

/-!
Modules/_pickle.c, CPython 3.15.2: `PyMemoTable`, the memo of the C pickler.

An object is a number, its address. A table is its slots and the count `mt_used`. Where a key is looked for (`_PyMemoTable_Lookup`) depends on addresses, so the place is any function that does what a lookup in a table with an empty slot does (`Good`): it finds the key, or an empty slot if the key is not there. `first` is one such function.
-/

namespace PyLean.Pickle.CW

abbrev Slots := List (Option (Nat × Int))
/-- `PyMemoTable`, :605-610; `mt_allocated` is the number of slots. -/
structure Table where
  slots : Slots
  used : Nat
  deriving DecidableEq, Repr
/-- The entries, in the order of the slots -/
def entries (s : Slots) : List (Nat × Int) := s.filterMap id
def keysOf (s : Slots) : List Nat := (entries s).map Prod.fst
abbrev Look := Slots → Nat → Nat
def Good (L : Look) : Prop := ∀ s k, none ∈ s → (keysOf s).Nodup → (s[L s k]? = some none ∧ k ∉ keysOf s) ∨ ∃ v, s[L s k]? = some (some (k, v))
/-- `PyMemoTable_New`, :757-777 -/
def newTable : Table := ⟨List.replicate 8 none, 0⟩
/-- `PyMemoTable_Copy`, :780-805: another table with the same slots; here the slots, the caller gives the address. -/
def copyTable (t : Table) : Table := { slots := t.slots, used := t.used }
/-- `PyMemoTable_Clear`, :814-824 -/
def clearTable (t : Table) : Table := { slots := List.replicate t.slots.length none, used := 0 }
/-- `PyMemoTable_Get`, :919-925 -/
def getTable (L : Look) (t : Table) (key : Nat) : Option Int := match t.slots[L t.slots key]? with
  | some (some (_, v)) => some v
  | _ => none
/-- `while (new_size < min_size) new_size <<= 1`, :881-883 -/
def sizeFor : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | f + 1, n, want => if n < want then sizeFor f (n * 2) want else n
/-- Copying the entries into the new table, :902-912 -/
def refill (L : Look) (s : Slots) (l : List (Nat × Int)) : Slots := l.foldl (fun s e => s.set (L s e.1) (some e)) s
/-- `_PyMemoTable_ResizeTable`, :865-916 -/
def resize (L : Look) (t : Table) (want : Nat) : Table := { t with slots := refill L (List.replicate (sizeFor want 8 want) none) (entries t.slots) }
/-- `PyMemoTable_Set`, :929-960 -/
def setTable (L : Look) (t : Table) (key : Nat) (value : Int) : Table :=
  let i := L t.slots key
  match t.slots[i]? with
  | some (some (k, _)) => { t with slots := t.slots.set i (some (k, value)) }
  | _ =>
    let t := { slots := t.slots.set i (some (key, value)), used := t.used + 1 }
    if t.used * 3 < t.slots.length * 2 then t
    else resize L t ((if t.used > 50000 then 2 else 4) * t.used)

/-! ### The laws -/

/-- The table has `k` with the value `v`. -/
def Has (t : Table) (k : Nat) (v : Int) : Prop := (k, v) ∈ entries t.slots
/-- What holds for every table: no key twice, `mt_used` counts the entries, and less than two thirds of the slots are full. -/
def Sound (t : Table) : Prop := (keysOf t.slots).Nodup ∧ t.used = (entries t.slots).length ∧ t.used * 3 < t.slots.length * 2 ∧ 8 ≤ t.slots.length
def GetLaw (f : Look → Table → Nat → Option Int) : Prop := ∀ L, Good L → ∀ t, Sound t → ∀ k, (∀ v, Has t k v → f L t k = some v) ∧ ((∀ v, ¬Has t k v) → f L t k = none)
/-- The key has the value from then on, the others keep theirs. A key that was there is not counted again. After a new key a table that is full to two thirds or more gets a new size: the smallest 8 * 2^j that is at least four times the count, two times above 50000. -/
def SetLaw (f : Look → Table → Nat → Int → Table) : Prop := ∀ L, Good L → ∀ t, Sound t → ∀ k v, let u := f L t k v
  Sound u ∧ (∀ j w, Has u j w ↔ (j = k ∧ w = v) ∨ (j ≠ k ∧ Has t j w)) ∧ ((∃ w, Has t k w) → u.used = t.used ∧ u.slots.length = t.slots.length) ∧
  ((∀ w, ¬Has t k w) → u.used = t.used + 1 ∧ ((t.used + 1) * 3 < t.slots.length * 2 → u.slots.length = t.slots.length) ∧
    (t.slots.length * 2 ≤ (t.used + 1) * 3 → ∃ want j, (t.used < 50000 → want = 4 * (t.used + 1)) ∧ (50000 ≤ t.used → want = 2 * (t.used + 1)) ∧ u.slots.length = 8 * 2 ^ j ∧ want ≤ 8 * 2 ^ j ∧ ∀ i, want ≤ 8 * 2 ^ i → j ≤ i))
/-- No key is there, and the table keeps its size. -/
def ClearLaw (f : Table → Table) : Prop := ∀ t, 8 ≤ t.slots.length → Sound (f t) ∧ (∀ k v, ¬Has (f t) k v) ∧ (f t).used = 0 ∧ (f t).slots.length = t.slots.length

theorem entries_set_none {s : Slots} {i : Nat} (h : s[i]? = some none) (e : Nat × Int) : (entries (s.set i (some e))).Perm (e :: entries s) := by
  induction s generalizing i with
  | nil => simp at h
  | cons a s ih =>
    cases i with
    | zero => simp at h; subst h; simp [entries]
    | succ i =>
      simp at h
      have := ih h
      cases a with
      | none => simpa [entries] using this
      | some a => simp only [entries, List.set_cons_succ, List.filterMap_cons, id] at *; exact (List.Perm.cons a this).trans (List.Perm.swap ..)
theorem entries_set_some {s : Slots} {i : Nat} {e : Nat × Int} (h : s[i]? = some (some e)) (e' : Nat × Int) : ∃ l, (entries s).Perm (e :: l) ∧ (entries (s.set i (some e'))).Perm (e' :: l) := by
  induction s generalizing i with
  | nil => simp at h
  | cons a s ih =>
    cases i with
    | zero => simp at h; subst h; exact ⟨entries s, by simp [entries], by simp [entries]⟩
    | succ i =>
      simp at h
      obtain ⟨l, p, q⟩ := ih h
      cases a with
      | none => exact ⟨l, by simpa [entries] using p, by simpa [entries] using q⟩
      | some a =>
        refine ⟨a :: l, ?_, ?_⟩
        · simp only [entries, List.filterMap_cons, id] at *; exact (List.Perm.cons a p).trans (List.Perm.swap ..)
        · simp only [entries, List.set_cons_succ, List.filterMap_cons, id] at *; exact (List.Perm.cons a q).trans (List.Perm.swap ..)
theorem entries_len (s : Slots) : (entries s).length ≤ s.length := List.length_filterMap_le ..
theorem none_mem {s : Slots} (h : (entries s).length < s.length) : none ∈ s := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    cases a with
    | none => simp
    | some a => simp [entries] at h; exact .tail _ (ih (by simpa [entries] using h))
theorem sound_none {t : Table} (h : Sound t) : none ∈ t.slots := none_mem (by obtain ⟨-, a, b, -⟩ := h; omega)
theorem mem_key {s : Slots} {k v} (h : (k, v) ∈ entries s) : k ∈ keysOf s := List.mem_map.2 ⟨_, h, rfl⟩
theorem slot_mem {s : Slots} {i : Nat} {e} (h : s[i]? = some (some e)) : e ∈ entries s := List.mem_filterMap.2 ⟨some e, List.mem_of_getElem? h, rfl⟩
theorem one_value {s : Slots} (hn : (keysOf s).Nodup) {k v w} (h : (k, v) ∈ entries s) (h' : (k, w) ∈ entries s) : v = w := by
  unfold keysOf at hn
  generalize entries s = l at hn h h'
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h <;> rcases List.mem_cons.1 h' with e | h'
    · cases e; rfl
    · exact (hn.1 (List.mem_map.2 ⟨(k, w), h', rfl⟩)).elim
    · subst e; rcases List.mem_cons.1 h with e | h
      · cases e; rfl
      · exact (hn.1 (List.mem_map.2 ⟨(k, v), h, rfl⟩)).elim
    · exact ih hn.2 h h'
theorem get_law : GetLaw getTable := by
  intro L hL t ht k
  rcases hL t.slots k (sound_none ht) ht.1 with ⟨a, b⟩ | ⟨v, a⟩
  · exact ⟨fun v h => absurd (mem_key h) b, fun _ => by simp only [getTable, a]⟩
  · refine ⟨fun w h => ?_, fun h => absurd (slot_mem a) (h v)⟩
    simp only [getTable, a, one_value ht.1 h (slot_mem a)]
theorem refill_spec (L : Look) (hL : Good L) (l : List (Nat × Int)) (s : Slots) (hn : ((entries s ++ l).map Prod.fst).Nodup) (hl : (entries s).length + l.length < s.length) :
    (refill L s l).length = s.length ∧ (entries (refill L s l)).Perm (entries s ++ l) := by
  induction l generalizing s with
  | nil => simp [refill]
  | cons e l ih =>
    have hd : (keysOf s).Nodup := by rw [List.map_append] at hn; exact (List.nodup_append.1 hn).1
    have hne : e.1 ∉ keysOf s := by
      rw [List.map_append] at hn
      intro h; exact (List.nodup_append.1 hn).2.2 _ h _ (List.mem_map.2 ⟨e, .head _, rfl⟩) rfl
    have hs : s[L s e.1]? = some none := by
      rcases hL s e.1 (none_mem (by simp at hl; omega)) hd with ⟨a, _⟩ | ⟨v, a⟩
      · exact a
      · exact absurd (mem_key (slot_mem a)) hne
    have p := entries_set_none hs e
    have q : (entries (s.set (L s e.1) (some e)) ++ l).Perm (entries s ++ e :: l) := (p.append_right l).trans (by simpa using (List.perm_middle (a := e) (l₁ := entries s) (l₂ := l)).symm)
    obtain ⟨a, b⟩ := ih (s.set (L s e.1) (some e)) ((q.map Prod.fst).nodup_iff.2 hn) (by rw [p.length_eq]; simp at hl ⊢; omega)
    exact ⟨by rw [List.length_set] at a; exact a, b.trans q⟩
theorem sizeFor_spec (f n want j : Nat) (hn : n = 8 * 2 ^ j) (hf : want ≤ n * 2 ^ f) (hj : ∀ i, want ≤ 8 * 2 ^ i → j ≤ i) : ∃ j, sizeFor f n want = 8 * 2 ^ j ∧ want ≤ 8 * 2 ^ j ∧ ∀ i, want ≤ 8 * 2 ^ i → j ≤ i := by
  induction f generalizing n j with
  | zero => exact ⟨j, hn, by rw [← hn]; simpa using hf, hj⟩
  | succ f ih =>
    unfold sizeFor
    by_cases c : n < want
    · rw [if_pos c]
      refine ih (n * 2) (j + 1) (by rw [hn, Nat.pow_succ]; omega) (by rw [Nat.pow_succ] at hf; rw [Nat.mul_assoc, Nat.mul_comm 2]; exact hf) fun i hi => ?_
      rcases Nat.lt_or_ge j i with h | h
      · exact h
      · have : 8 * 2 ^ i ≤ 8 * 2 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
        omega
    · rw [if_neg c]; exact ⟨j, hn, by omega, hj⟩
theorem set_law : SetLaw setTable := by
  intro L hL t ht k v u
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have hg := hL t.slots k (sound_none ⟨h1, h2, h3, h4⟩) h1
  rcases hg with ⟨a, b⟩ | ⟨w, a⟩
  · have p := entries_set_none a (k, v)
    have hno : ∀ w, ¬Has t k w := fun w h => b (mem_key h)
    have hnd : (keysOf (t.slots.set (L t.slots k) (some (k, v)))).Nodup := (p.map Prod.fst).nodup_iff.2 (List.nodup_cons.2 ⟨b, h1⟩)
    have hiff (l : List (Nat × Int)) (q : l.Perm ((k, v) :: entries t.slots)) (j w) : (j, w) ∈ l ↔ (j = k ∧ w = v) ∨ (j ≠ k ∧ Has t j w) := by
      rw [q.mem_iff, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · exact .inl h
        · by_cases c : j = k
          · subst c; exact absurd h (hno w)
          · exact .inr ⟨c, h⟩
      · rintro (h | h)
        · exact .inl h
        · exact .inr h.2
    by_cases c : (t.used + 1) * 3 < t.slots.length * 2
    · have e : u = ⟨t.slots.set (L t.slots k) (some (k, v)), t.used + 1⟩ := by show setTable L t k v = _; simp only [setTable, a, List.length_set, if_pos c]
      rw [e]
      refine ⟨⟨hnd, by dsimp only; rw [p.length_eq, h2]; rfl, by simpa using c, by simpa using h4⟩, fun j w => hiff _ p j w, fun ⟨w, h⟩ => absurd h (hno w), fun _ => ⟨rfl, fun _ => by simp, fun h => absurd h (by omega)⟩⟩
    · let want := (if t.used + 1 > 50000 then 2 else 4) * (t.used + 1)
      have hw : 2 * (t.used + 1) ≤ want := by show _ ≤ (if _ then _ else _) * _; split <;> omega
      have e : u = ⟨refill L (List.replicate (sizeFor want 8 want) none) (entries (t.slots.set (L t.slots k) (some (k, v)))), t.used + 1⟩ := by
        show setTable L t k v = _; simp only [setTable, a, List.length_set, if_neg c, resize]; rfl
      obtain ⟨j, s1, s2, s3⟩ := sizeFor_spec want 8 want 0 rfl (by have : want < 2 ^ want := Nat.lt_two_pow_self; omega) (fun _ _ => Nat.zero_le _)
      have he : entries (List.replicate (sizeFor want 8 want) none) = [] := by simp [entries]
      have hlen := p.length_eq
      rw [List.length_cons, ← h2] at hlen
      obtain ⟨r1, r2⟩ := refill_spec L hL (entries (t.slots.set (L t.slots k) (some (k, v)))) (List.replicate (sizeFor want 8 want) none) (by rw [he]; exact hnd) (by rw [he, hlen, List.length_replicate, s1]; simp; omega)
      rw [he, List.nil_append] at r2
      replace r1 := r1.trans (List.length_replicate.trans s1)
      have h8 : 8 ≤ 8 * 2 ^ j := by have : 0 < 2 ^ j := Nat.pow_pos (by omega); omega
      rw [e]
      refine ⟨⟨(r2.map Prod.fst).nodup_iff.2 hnd, by dsimp only; rw [r2.length_eq, hlen], by dsimp only; rw [r1]; omega, by dsimp only; rw [r1]; exact h8⟩, fun j w => hiff _ (r2.trans p) j w, fun ⟨w, h⟩ => absurd h (hno w), fun _ => ⟨rfl, fun h => absurd h c, fun _ => ⟨want, j, fun h => ?_, fun h => ?_, r1, s2, s3⟩⟩⟩
      · show (if _ then _ else _) * _ = _; rw [if_neg (by omega)]
      · show (if _ then _ else _) * _ = _; rw [if_pos (by omega)]
  · obtain ⟨l, p, q⟩ := entries_set_some a (k, v)
    have e : u = ⟨t.slots.set (L t.slots k) (some (k, v)), t.used⟩ := by show setTable L t k v = _; simp only [setTable, a]
    have hkl := (p.map Prod.fst).nodup_iff.1 h1
    rw [e]
    refine ⟨⟨(q.map Prod.fst).nodup_iff.2 hkl, by dsimp only; rw [q.length_eq, h2, p.length_eq]; rfl, by simpa using h3, by simpa using h4⟩, fun j x => ?_, fun _ => ⟨rfl, by simp⟩, fun h => absurd (slot_mem a) (h w)⟩
    show (j, x) ∈ entries _ ↔ _
    unfold Has
    rw [q.mem_iff, p.mem_iff, List.mem_cons, List.mem_cons, Prod.mk.injEq, Prod.mk.injEq]
    have hk : ∀ y, (k, y) ∉ l := fun y hy => (List.nodup_cons.1 hkl).1 (List.mem_map.2 ⟨_, hy, rfl⟩)
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨fun c => hk x (c ▸ h), .inr h⟩
    · rintro (h | ⟨h, ⟨h', _⟩ | h'⟩)
      · exact .inl h
      · exact absurd h' h
      · exact .inr h'
theorem clear_law : ClearLaw clearTable := by
  intro t h
  have he : entries (List.replicate t.slots.length none) = [] := by simp [entries]
  refine ⟨⟨by show (keysOf (List.replicate _ none)).Nodup; unfold keysOf; rw [he]; exact List.nodup_nil, by show 0 = (entries (List.replicate _ none)).length; rw [he]; rfl, by show 0 * 3 < (List.replicate _ _).length * 2; rw [List.length_replicate]; omega, by show 8 ≤ (List.replicate _ _).length; simpa using h⟩, fun k v hk => ?_, rfl, by simp [clearTable]⟩
  have : (k, v) ∈ entries (List.replicate t.slots.length none) := hk
  rw [he] at this; cases this
theorem new_sound : Sound newTable := by unfold Sound; decide

/-- The key, or else the first empty slot -/
def first : Look := fun s k => match s.findIdx? fun x => match x with | some e => e.1 == k | none => false with
  | some i => i
  | none => s.findIdx fun x => x.isNone
theorem first_good : Good first := by
  intro s k hn _
  unfold first
  split
  · rename_i i h
    right
    rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hl, hp, -⟩ := h
    rcases c : s[i] with _ | ⟨a, v⟩
    · rw [c] at hp; cases hp
    · rw [c] at hp; simp at hp; subst hp; exact ⟨v, by rw [List.getElem?_eq_getElem hl, c]⟩
  · rename_i h
    left
    rw [List.findIdx?_eq_none_iff] at h
    have hlt : s.findIdx (fun x => x.isNone) < s.length := List.findIdx_lt_length_of_exists ⟨none, hn, rfl⟩
    refine ⟨?_, fun hk => ?_⟩
    · have := List.findIdx_getElem (w := hlt)
      rw [List.getElem?_eq_getElem hlt]
      rcases c : s[s.findIdx fun x => x.isNone] with _ | e
      · exact congrArg some c
      · rw [c] at this; cases this
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
      obtain ⟨x, hx, hx'⟩ := List.mem_filterMap.1 he
      cases x with
      | none => cases hx'
      | some y => cases hx'; have := h _ hx; simp at this
end PyLean.Pickle.CW
