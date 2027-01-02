import PyLean.CoreLibs.Qsm.Laws

/-! The ring buffer holds a list: resize_ringbuf(), RingBuf_Get() and RingBuf_Put() on it. -/

namespace PyLean.CoreLibs.Qsm
variable {O S : Type}

theorem wrap {g c i : Nat} (hg : g < c) (hi : i < c) : (g + i) % c = if g + i < c then g + i else g + i - c := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

theorem Holds.facts {b : Buf O} {l : List O} (h : Holds b l) : b.num = l.length ∧ b.num ≤ b.cap ∧ b.items.length = b.cap ∧ b.get ≤ b.cap ∧ (b.cap ≠ 0 → b.get < b.cap ∧ 8 ≤ b.cap ∧ b.mem.isSome = true) ∧
    ∀ i, i < b.cap → b.items[(b.get + i) % b.cap]? = some l[i]? := by
  rcases h with ⟨h, h'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · subst h; subst h'; exact ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _, fun h => absurd rfl h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · exact ⟨h4, h5, h6, Nat.le_of_lt h2, fun _ => ⟨h2, h1, h3⟩, h7⟩

theorem Holds.slot {b : Buf O} {l : List O} (h : Holds b l) {i : Nat} (hi : i < b.cap) : slot b.items ((b.get + i) % b.cap) = l[i]? := by
  unfold Qsm.slot; rw [h.facts.2.2.2.2.2 i hi]; rfl

theorem gather (l : List O) : ∀ n, n ≤ l.length → (List.range n).filterMap (fun i => l[i]?) = l.take n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [List.range_succ, List.filterMap_append, ih (by omega), List.take_add_one]; simp [show n < l.length by omega]

theorem same_map {A B : Type} {f g : A → Option B} : ∀ {l : List A}, (∀ a, a ∈ l → f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), same_map fun b hb => h b (by simp [hb])]

theorem view_of {b : Buf O} {l : List O} (h : Holds b l) : view b = l := by
  obtain ⟨h1, h2, -, -, -, -⟩ := h.facts
  have e : view b = (List.range b.num).filterMap fun i => l[i]? := by
    unfold Qsm.view; apply same_map; intro i hi; exact h.slot (by have := List.mem_range.mp hi; omega)
  rw [e, h1, gather l _ (Nat.le_refl _), List.take_length]

theorem Good.of {b : Buf O} {l : List O} (h : Holds b l) (hp : b.cap ≠ 0 → b.put = (b.get + b.num) % b.cap) : Good b ∧ view b = l := ⟨⟨(view_of h).symm ▸ h, hp⟩, view_of h⟩
theorem good_zero : Good (Buf.zero : Buf O) ∧ view (Buf.zero : Buf O) = [] := Good.of (.inl ⟨rfl, rfl⟩) (fun h => absurd rfl h)

theorem memcpy_nil (d : List (Option O)) (a : Nat) : memcpy d a [] = d := by simp [memcpy]
theorem memcpy_if (d src : List (Option O)) (a n : Nat) (h : n = src.length) : (if n > 0 then memcpy d a src else d) = memcpy d a src := by
  split
  · rfl
  · rw [List.eq_nil_of_length_eq_zero (by omega : src.length = 0), memcpy_nil]

theorem memcpy_two (n : Nat) (A B : List (Option O)) (h : A.length + B.length ≤ n) : memcpy (memcpy (List.replicate n none) 0 A) A.length B = A ++ B ++ List.replicate (n - (A.length + B.length)) none := by
  unfold memcpy
  rw [List.take_zero, List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, List.drop_replicate]
  congr 2; omega

/-- The two parts that resize_ringbuf() copies -/
theorem copied {b : Buf O} {l : List O} (h : Holds b l) : (b.items.drop b.get).take (min b.num (b.cap - b.get)) = (l.take (min b.num (b.cap - b.get))).map some ∧
    b.items.take (b.num - min b.num (b.cap - b.get)) = (l.drop (min b.num (b.cap - b.get))).map some := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  constructor <;> apply List.ext_getElem? <;> intro i
  · by_cases hi : i < min b.num (b.cap - b.get)
    · have h7 := h6 i (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at h7
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop, h7, List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < l.length)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · by_cases hi : i < b.num - min b.num (b.cap - b.get)
    · have h7 := h6 (min b.num (b.cap - b.get) + i) (by omega)
      rw [wrap (by omega) (by omega), if_neg (by omega), show b.get + (min b.num (b.cap - b.get) + i) - b.cap = i by omega] at h7
      rw [List.getElem?_take_of_lt hi, h7, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by omega : _ < l.length)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem resized {b : Buf O} {l : List O} (h : Holds b l) {n : Nat} (hn : 8 ≤ n) (hl : b.num ≤ n) (p : O) :
    let items := List.replicate n none
    let tail := min b.num (b.cap - b.get)
    let items := if tail > 0 then memcpy items 0 ((b.items.drop b.get).take tail) else items
    let head := b.num - tail
    let items := if head > 0 then memcpy items tail (b.items.take head) else items
    Holds ⟨b.num, 0, n, b.num, some p, items⟩ l := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  obtain ⟨c1, c2⟩ := copied h
  dsimp only
  have e : ∀ t, t = min b.num (b.cap - b.get) → (if b.num - t > 0 then memcpy (if t > 0 then memcpy (List.replicate n none) 0 ((b.items.drop b.get).take t) else List.replicate n none) t (b.items.take (b.num - t))
      else if t > 0 then memcpy (List.replicate n none) 0 ((b.items.drop b.get).take t) else List.replicate n none) = l.map some ++ List.replicate (n - b.num) none := by
    intro t ht
    have l1 : ((b.items.drop b.get).take t).length = t := by simp; omega
    have l2 : (b.items.take (b.num - t)).length = b.num - t := by simp; omega
    rw [memcpy_if _ _ 0 t l1.symm, memcpy_if _ _ t _ l2.symm]
    rw [← ht] at c1 c2
    have k := memcpy_two n ((b.items.drop b.get).take t) (b.items.take (b.num - t)) (by omega)
    rw [l1] at k
    rw [k, l2, c1, c2, ← List.map_append, List.take_append_drop]
    congr 2; omega
  rw [e _ rfl]
  refine .inr ⟨hn, Nat.lt_of_lt_of_le (by decide : 0 < 8) hn, rfl, h1, hl, by simp; omega, fun i hi => ?_⟩
  dsimp only at hi ⊢
  rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
  by_cases hi2 : i < l.length
  · rw [List.getElem?_append_left (by simpa using hi2), List.getElem?_map, List.getElem?_eq_getElem hi2]; rfl
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (by omega : l.length ≤ i), List.getElem?_replicate]; rw [if_pos (by simp; omega)]

/-- An item more -/
theorem added {b : Buf O} {l : List O} (h : Holds b l) (hp : b.cap ≠ 0 → b.put = (b.get + b.num) % b.cap) (hn : b.num < b.cap) (x : O) :
    let b' : Buf O := { b with items := b.items.set b.put (some x), put := (b.put + 1) % b.cap, num := b.num + 1 }
    Good b' ∧ view b' = l ++ [x] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  have hc : b.cap ≠ 0 := by omega
  obtain ⟨g1, g2, g3⟩ := h5 hc
  have hp := hp hc
  refine Good.of (.inr ⟨g2, g1, g3, by simp; omega, hn, by simpa using h3, fun i hi => ?_⟩) (fun _ => ?_)
  · dsimp only at hi ⊢
    have w1 := wrap g1 hi; have w2 := wrap g1 hn
    by_cases e : i = b.num
    · subst e
      rw [hp, List.getElem?_set_self (by rw [h3]; exact Nat.mod_lt _ (by omega)), h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · have ne : b.put ≠ (b.get + i) % b.cap := by rw [hp, w1, w2]; split <;> split <;> omega
      rw [List.getElem?_set_ne ne, h6 i hi]
      by_cases hi2 : i < l.length
      · rw [List.getElem?_append_left hi2]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · dsimp only; rw [hp, Nat.mod_add_mod]; rfl

/-- The oldest item away -/
theorem taken {b : Buf O} {l : List O} (h : Holds b l) (hp : b.cap ≠ 0 → b.put = (b.get + b.num) % b.cap) (hn : 0 < b.num) :
    let b' : Buf O := { b with items := b.items.set b.get none, get := (b.get + 1) % b.cap, num := b.num - 1 }
    Good b' ∧ view b' = l.tail ∧ slot b.items b.get = l.head? := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  have hc : b.cap ≠ 0 := by omega
  obtain ⟨g1, g2, g3⟩ := h5 hc
  have hp := hp hc
  have s0 : slot b.items b.get = l.head? := by
    have := h.slot (i := 0) (by omega); rw [Nat.add_zero, Nat.mod_eq_of_lt g1] at this; rw [this, List.head?_eq_getElem?]
  have w := wrap g1 (show 1 < b.cap by omega)
  have g' : (b.get + 1) % b.cap < b.cap := Nat.mod_lt _ (by omega)
  have key := Good.of (b := { b with items := b.items.set b.get none, get := (b.get + 1) % b.cap, num := b.num - 1 }) (l := l.tail)
    (.inr ⟨g2, g', g3, by simp; omega, by dsimp only; omega, by simpa using h3, fun i hi => ?_⟩) (fun _ => ?_)
  · exact ⟨key.1, key.2, s0⟩
  · dsimp only at hi ⊢
    have w1 := wrap g' hi
    rw [List.getElem?_tail]
    by_cases e : i + 1 = b.cap
    · have : ((b.get + 1) % b.cap + i) % b.cap = b.get := by rw [w1, w]; split <;> split <;> omega
      rw [this, List.getElem?_set_self (by omega), List.getElem?_eq_none (by omega)]
    · have w2 := wrap g1 (show i + 1 < b.cap by omega)
      have e2 : ((b.get + 1) % b.cap + i) % b.cap = (b.get + (i + 1)) % b.cap := by rw [Nat.mod_add_mod]; congr 1; omega
      have ne : b.get ≠ (b.get + (i + 1)) % b.cap := by rw [w2]; split <;> omega
      rw [e2, List.getElem?_set_ne ne, h6 (i + 1) (by omega)]
  · dsimp only; rw [hp, Nat.mod_add_mod]; congr 1; omega

end PyLean.CoreLibs.Qsm
