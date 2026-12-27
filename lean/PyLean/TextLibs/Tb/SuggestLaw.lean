import PyLean.TextLibs.Tb.SuggestSpec

/-! The name that the search of `_compute_suggestion_error` finds, said without the loop: the closest one, and the first of those that are equally close. -/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O : Type}

/-- Names that hold still: `==` tells whether two are the same, each has a length, the distance function gives the distance `D` from the wrong name if that is not above the
limit and something above the limit if it is, and no name is empty. `σ i` is the state after `i` names. -/
structure Plain (W : World U O) (wrong it : O) (l : List O) (σ : Nat → U) (size D : O → Nat) : Prop where
  next : ∀ i, i < l.length → W.next it (σ i) = (.ok l[i]?, σ (i + 1))
  stop : W.next it (σ l.length) = (.ok none, σ l.length)
  eq : ∀ x i, W.test "_ == _" [x, wrong] (σ i) = (.ok (W.same x wrong), σ i)
  len : ∀ x i, W.num "len(_)" [x] (σ i) = (.ok (size x : Int), σ i)
  lev : ∀ x (m : Int) i, ∃ v : Int, W.num "_levenshtein_distance(_, _, _)" [wrong, x, W.int m] (σ i) = (.ok v, σ i) ∧ ((D x : Int) ≤ m → v = D x) ∧ (m < D x → m < v)
  truth_ : ∀ x ∈ l, ∀ i, W.truth x (σ i) = (.ok true, σ i)
  false_ : ∀ i, W.truth W.none (σ i) = (.ok false, σ i)
/-- A name that may be suggested: another one, whose distance is at most a third of the characters of both and 3 more, and is less than the length of the wrong name. The
distance counts 2 for a character that is there or not, or that is another, and 1 for another case. -/
def May (wrong : O) (size D : O → Nat) (x : O) : Prop := x ≠ wrong ∧ D x ≤ (size x + size wrong + 3) * 2 / 6 ∧ D x < size wrong
/-- `r` is the closest of the names that may be suggested, and those before it are not as close; None if there are none. -/
def Closest (W : World U O) (wrong : O) (l : List O) (size D : O → Nat) (r : O) : Prop :=
  (r = W.none ∧ ∀ x ∈ l, ¬May wrong size D x) ∨
  ∃ a b, l = a ++ r :: b ∧ May wrong size D r ∧ (∀ x ∈ a, May wrong size D x → D r < D x) ∧ ∀ x ∈ b, May wrong size D x → D r ≤ D x
def ClosestLaw : Prop := ∀ (U O : Type) (W : World U O) (wrong it : O) (l : List O) (σ : Nat → U) (size D : O → Nat) (n : Nat), Plain W wrong it l σ size D → l.length < n →
  ∃ (d : Int) (r : O), forX W (bestPass W wrong (size wrong)) it n (size wrong, W.none) (σ 0) = (.ok (d, r), σ l.length) ∧ Closest W wrong l size D r

variable {W : World U O} {wrong it : O} {l : List O} {σ : Nat → U} {size D : O → Nat}

/-- What is known after the names `a`. -/
def After (W : World U O) (wrong : O) (size D : O → Nat) (a : List O) (b : Int × O) : Prop :=
  (b = ((size wrong : Int), W.none) ∧ ∀ x ∈ a, ¬May wrong size D x) ∨
  ∃ p q, a = p ++ b.2 :: q ∧ b.1 = D b.2 ∧ May wrong size D b.2 ∧ (∀ x ∈ p, May wrong size D x → D b.2 < D x) ∧ ∀ x ∈ q, May wrong size D x → D b.2 ≤ D x

theorem after_skip {a : List O} {b : Int × O} (h : After W wrong size D a b) (x : O) (hx : May wrong size D x → b.1 ≤ D x) : After W wrong size D (a ++ [x]) b := by
  rcases h with ⟨h1, h2⟩ | ⟨p, q, h1, h2, h3, h4, h5⟩
  · refine .inl ⟨h1, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h2 y hy
    · rw [List.mem_singleton.1 hy]; intro hm; have := hx hm; have := hm.2.2; rw [h1] at *; dsimp only at *; omega
  · refine .inr ⟨p, q ++ [x], by simp [h1], h2, h3, h4, fun y hy hm => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h5 y hy hm
    · rw [List.mem_singleton.1 hy] at hm ⊢; have := hx hm; omega
theorem after_take {a : List O} {b : Int × O} (h : After W wrong size D a b) (x : O) (hx : May wrong size D x) (hb : (D x : Int) < b.1) : After W wrong size D (a ++ [x]) (D x, x) := by
  refine .inr ⟨a, [], rfl, rfl, hx, fun y hy hm => ?_, fun y hy => by cases hy⟩
  rcases h with ⟨h1, h2⟩ | ⟨p, q, h1, h2, h3, h4, h5⟩
  · exact absurd hm (h2 y hy)
  · dsimp only
    rw [h1] at hy
    rcases List.mem_append.1 hy with hy | hy
    · have := h4 y hy hm; omega
    · rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := h5 y hy hm; omega
theorem pass_plain (h : Plain W wrong it l σ size D) {a : List O} {b : Int × O} (ha : After W wrong size D a b) (hs : ∀ x ∈ a, x ∈ l) (x : O) (i : Nat) :
    ∃ b', bestPass W wrong (size wrong) b x (σ i) = (.ok b', σ i) ∧ After W wrong size D (a ++ [x]) b' := by
  unfold bestPass moveCost
  simp only [bind_run, h.eq]
  by_cases e : x = wrong
  · refine ⟨b, ?_, after_skip ha x fun hm => absurd e hm.1⟩
    rw [(W.same_eq x wrong).2 e]; rfl
  · have e' : W.same x wrong = false := Bool.eq_false_iff.2 fun he => e ((W.same_eq x wrong).1 he)
    simp only [e', Bool.false_eq_true, if_false, bind_run, h.len]
    obtain ⟨v, hv, h1, h2⟩ := h.lev x (min (Int.fdiv ((size x + size wrong + 3) * 2) 6) (b.1 - 1)) i
    have hd : Int.fdiv (((size x : Int) + size wrong + 3) * 2) 6 = (((size x + size wrong + 3) * 2 / 6 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; omega
    have hc : ((2 : Nat) : Int) = 2 := rfl
    simp only [hc, hv]
    rw [hd] at h1 h2 ⊢
    have ht : ∃ t, W.truth b.2 (σ i) = (.ok t, σ i) := by
      rcases ha with ⟨h1, _⟩ | ⟨p, q, h1, _⟩
      · exact ⟨false, by rw [h1]; exact h.false_ i⟩
      · exact ⟨true, h.truth_ _ (hs _ (by rw [h1]; simp)) i⟩
    have hle : b.1 ≤ size wrong := by
      rcases ha with ⟨h1, _⟩ | ⟨p, q, _, h2, h3, _⟩
      · rw [h1]; exact Int.le_refl _
      · have := h3.2.2; omega
    by_cases hm : v > min (((size x + size wrong + 3) * 2 / 6 : Nat) : Int) (b.1 - 1)
    · refine ⟨b, by simp only [hm, if_true]; rfl, after_skip ha x fun hx => ?_⟩
      have := hx.2.1
      by_cases hk : (D x : Int) ≤ min (((size x + size wrong + 3) * 2 / 6 : Nat) : Int) (b.1 - 1)
      · have := h1 hk; omega
      · omega
    · have hk : (D x : Int) ≤ min (((size x + size wrong + 3) * 2 / 6 : Nat) : Int) (b.1 - 1) := by
        apply Decidable.byContradiction; intro hk; exact hm (h2 (by omega))
      obtain ⟨t, ht⟩ := ht
      have hv := h1 hk
      have hb : v < b.1 := by omega
      refine ⟨(D x, x), by rw [hv] at hm hb ⊢; simp only [hm, if_false, bind_run, ht, hb, or_true, if_true]; rfl, after_take ha x ⟨e, by omega, by omega⟩ (by omega)⟩
theorem loop_plain (h : Plain W wrong it l σ size D) : ∀ (r a : List O) (b : Int × O) (n : Nat), l = a ++ r → After W wrong size D a b → r.length < n →
    ∃ b', forX W (bestPass W wrong (size wrong)) it n b (σ a.length) = (.ok b', σ l.length) ∧ After W wrong size D l b'
  | [], a, b, n + 1, hl, ha, _ => by
    rw [List.append_nil] at hl; subst hl
    exact ⟨b, by simp only [forX, bind_run, h.stop]; rfl, ha⟩
  | x :: r, a, b, n + 1, hl, ha, hn => by
    have hi : a.length < l.length := by rw [hl]; simp
    have hx : l[a.length]? = some x := by rw [hl]; simp
    obtain ⟨b1, h1, h2⟩ := pass_plain h ha (fun y hy => by rw [hl]; exact List.mem_append_left _ hy) x (a.length + 1)
    obtain ⟨b2, h3, h4⟩ := loop_plain h r (a ++ [x]) b1 n (by simp [hl]) h2 (by simpa using hn)
    rw [List.length_append, List.length_singleton] at h3
    exact ⟨b2, by simp only [forX, bind_run, h.next _ hi, hx, h1, h3], h4⟩
theorem closestLaw_proven : ClosestLaw := fun U O W wrong it l σ size D n h hn => by
  obtain ⟨⟨d, r⟩, h1, h2⟩ := loop_plain h l [] (size wrong, W.none) n rfl (.inl ⟨rfl, fun _ h => by cases h⟩) hn
  refine ⟨d, r, h1, ?_⟩
  rcases h2 with ⟨e, h2⟩ | ⟨p, q, h1, _, h3, h4, h5⟩
  · exact .inl ⟨congrArg Prod.snd e, h2⟩
  · exact .inr ⟨p, q, h1, h3, h4, h5⟩
end
end PyLean.TextLibs.Tb
