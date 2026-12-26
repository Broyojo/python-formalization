import PyLean.TextLibs.DifflibObjLaws

/-!
The scan of `find_longest_match` (`Lib/difflib.py:371-389`) for any table of places: `r i` is what `b2j.get(a[i], nothing)`
gives at row `i`, an increasing list of columns. The result is the longest diagonal run in the box, the first in `a` of
those, the first in `b` of those.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- `k` places down a diagonal from `(i, j)`, each in the row's list. -/
def Diag (r : Nat → List Nat) (i j k : Nat) : Prop := ∀ t, t < k → j + t ∈ r (i + t)

/-- `(i, j, k)` is the longest run of the box, and of those the first in `a`, and of those the first in `b`; `(alo, blo, 0)`
when there is none. -/
def BestRun (r : Nat → List Nat) (alo ahi blo bhi i j k : Nat) : Prop :=
  alo ≤ i ∧ i + k ≤ max alo ahi ∧ blo ≤ j ∧ (k ≠ 0 → j + k ≤ bhi) ∧ Diag r i j k ∧ (k = 0 → i = alo ∧ j = blo) ∧
  ∀ i' j' k', 1 ≤ k' → alo ≤ i' → i' + k' ≤ ahi → blo ≤ j' → j' + k' ≤ bhi → Diag r i' j' k' →
    k' < k ∨ (k' = k ∧ (i < i' ∨ (i = i' ∧ j ≤ j')))

/-- There is only one. -/
theorem bestRun_unique {r : Nat → List Nat} {alo ahi blo bhi i j k i' j' k' : Nat} (h : BestRun r alo ahi blo bhi i j k)
    (h' : BestRun r alo ahi blo bhi i' j' k') : i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'
  by_cases hk : k = 0
  · by_cases hk' : k' = 0
    · have := a6 hk; have := b6 hk'; omega
    · have := a7 i' j' k' (by omega) b1 (by omega) b3 (b4 hk') b5
      omega
  · have h1 := b7 i j k (by omega) a1 (by omega) a3 (a4 hk) a5
    have h2 := a7 i' j' k' (by omega) b1 (by omega) b3 (b4 (by omega)) b5
    omega

/-- The outer loop when each row is there. -/
def scanP (r : Nat → List Nat) (blo bhi : Nat) : (fuel : Nat) → Nat → List (Nat × Nat) → Best → Best
  | 0, _, _, best => best
  | fuel + 1, i, old, best =>
    let q := innerLoop blo bhi i old (r i) [] best
    scanP r blo bhi fuel (i + 1) q.1 q.2

variable (r : Nat → List Nat) (alo blo bhi : Nat)

/-- A run of at least one place that starts in the box and stays in its columns. -/
def Rn (i j m : Nat) : Prop := 1 ≤ m ∧ alo ≤ i ∧ blo ≤ j ∧ j + m ≤ bhi ∧ Diag r i j m

def DomP (b : Best) (i j m : Nat) : Prop := m ≤ b.2.2 ∧ (m = b.2.2 → b.1 < i ∨ (b.1 = i ∧ b.2.1 ≤ j))

/-- `j2len` before row `i`: each entry is a run that ends there, and every such run is at most the entry. -/
def RowS (i : Nat) (m : List (Nat × Nat)) : Prop :=
  ∀ j k, m.lookup j = some k → 1 ≤ k ∧ alo + k ≤ i ∧ blo + k ≤ j + 1 ∧ j < bhi ∧ Diag r (i - k) (j + 1 - k) k
def RowM (i : Nat) (m : List (Nat × Nat)) : Prop :=
  ∀ i' j' k, Rn r alo blo bhi i' j' k → i' + k = i → ∃ v, m.lookup (j' + k - 1) = some v ∧ k ≤ v

def BestS (h : Nat) (b : Best) : Prop :=
  alo ≤ b.1 ∧ b.1 + b.2.2 ≤ h ∧ blo ≤ b.2.1 ∧ (b.2.2 ≠ 0 → b.2.1 + b.2.2 ≤ bhi) ∧ Diag r b.1 b.2.1 b.2.2 ∧
    (b.2.2 = 0 → b.1 = alo ∧ b.2.1 = blo)
def BestM (h : Nat) (b : Best) : Prop := ∀ i' j' m, Rn r alo blo bhi i' j' m → i' + m ≤ h → DomP b i' j' m

variable {r alo blo bhi}

theorem diag_prefix {i j k m : Nat} (h : Diag r i j k) (hm : m ≤ k) : Diag r i j m := fun t ht => h t (by omega)

theorem diag_snoc {i j k : Nat} (h : Diag r i j k) (he : j + k ∈ r (i + k)) : Diag r i j (k + 1) := by
  intro t ht
  by_cases hk : t = k
  · subst hk; exact he
  · exact h t (by omega)

theorem diag_cons {i j k : Nat} (h : Diag r (i + 1) (j + 1) k) (he : j ∈ r i) : Diag r i j (k + 1) := by
  intro t ht
  cases t with
  | zero => exact he
  | succ t =>
    have := h t (by omega)
    have e1 : i + (t + 1) = i + 1 + t := by omega
    have e2 : j + (t + 1) = j + 1 + t := by omega
    rw [e1, e2]; exact this

theorem rn_end {i i' j' k : Nat} (h : Rn r alo blo bhi i' j' k) (he : i' + k = i + 1) : j' + k - 1 ∈ r i := by
  have h1 := h.1
  have := h.2.2.2.2 (k - 1) (by omega)
  have e1 : i' + (k - 1) = i := by omega
  have e2 : j' + (k - 1) = j' + k - 1 := by omega
  rwa [e1, e2] at this

/-- The entry that ends at `(i, j)`. -/
theorem tabCell {i j : Nat} {old : List (Nat × Nat)} (hj : j ∈ r i) (halo : alo ≤ i) (hb1 : blo ≤ j) (hold : RowS r alo blo bhi i old) :
    alo + j2get old j ≤ i ∧ blo + j2get old j ≤ j ∧ Diag r (i - j2get old j) (j - j2get old j) (j2get old j + 1) := by
  have key : ∀ g, alo + g ≤ i → blo + g ≤ j → Diag r (i - g) (j - g) g → Diag r (i - g) (j - g) (g + 1) := by
    intro g h1 h2 h3
    refine diag_snoc h3 ?_
    have e1 : i - g + g = i := by omega
    have e2 : j - g + g = j := by omega
    rw [e1, e2]; exact hj
  have base : alo + 0 ≤ i ∧ blo + 0 ≤ j ∧ Diag r (i - 0) (j - 0) (0 + 1) :=
    ⟨by omega, by omega, key 0 (by omega) (by omega) (fun t ht => by omega)⟩
  cases j with
  | zero => exact base
  | succ j =>
    simp only [j2get]
    cases hl : old.lookup j with
    | none => exact base
    | some v =>
      obtain ⟨h1, h2, h3, _, h5⟩ := hold j v hl
      simp only [Option.getD_some]
      exact ⟨h2, by omega, key v h2 (by omega) h5⟩

theorem inner_run {i : Nat} {old : List (Nat × Nat)} (halo : alo ≤ i) (hold : RowS r alo blo bhi i old)
    (hc : RowM r alo blo bhi i old) :
    ∀ (l : List Nat) (new : List (Nat × Nat)) (best : Best) (lim : Nat),
      (∀ j ∈ l, j ∈ r i) → l.Pairwise (· < ·) → (∀ j ∈ l, lim ≤ j) → (∀ e, lim ≤ e → e ∈ r i → e ∈ l) →
      RowS r alo blo bhi (i + 1) new → BestS r alo blo bhi (i + 1) best →
      (∀ i' j' k, Rn r alo blo bhi i' j' k → i' + k = i + 1 → j' + k ≤ lim →
        ∃ v, new.lookup (j' + k - 1) = some v ∧ k ≤ v) →
      (∀ i' j' m, Rn r alo blo bhi i' j' m → (i' + m ≤ i ∨ (i' + m = i + 1 ∧ j' + m ≤ lim)) → DomP best i' j' m) →
      (best.1 + best.2.2 ≤ i ∨ best.2.1 + best.2.2 ≤ lim) →
      RowS r alo blo bhi (i + 1) (innerLoop blo bhi i old l new best).1 ∧
      RowM r alo blo bhi (i + 1) (innerLoop blo bhi i old l new best).1 ∧
      BestS r alo blo bhi (i + 1) (innerLoop blo bhi i old l new best).2 ∧
      BestM r alo blo bhi (i + 1) (innerLoop blo bhi i old l new best).2 := by
  intro l
  induction l with
  | nil =>
    intro new best lim _ _ _ h4 h5 h6 h8 h9 _
    have cov : ∀ i' j' k, Rn r alo blo bhi i' j' k → i' + k = i + 1 → j' + k ≤ lim := by
      intro i' j' k hm he
      by_cases hc : j' + k ≤ lim
      · exact hc
      · have := h4 (j' + k - 1) (by omega) (rn_end hm he)
        simp at this
    refine ⟨h5, fun i' j' k hm he => h8 i' j' k hm he (cov _ _ _ hm he), h6, ?_⟩
    intro i' j' m hm he
    by_cases hr : i' + m ≤ i
    · exact h9 i' j' m hm (.inl hr)
    · exact h9 i' j' m hm (.inr ⟨by omega, cov i' j' m hm (by omega)⟩)
  | cons j q ih =>
    intro new best lim h1 h2 h3 h4 h5 h6 h8 h9 h10
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp h2
    have hj : j ∈ r i := h1 j (by simp)
    have hlimj : lim ≤ j := h3 j (by simp)
    have hr1 : ∀ y ∈ q, y ∈ r i := fun y hy => h1 y (by simp [hy])
    have hr3 : ∀ y ∈ q, j + 1 ≤ y := fun y hy => p1 y hy
    have hr4 : ∀ e, j + 1 ≤ e → e ∈ r i → e ∈ q := by
      intro e he hb
      rcases List.mem_cons.mp (h4 e (by omega) hb) with rfl | hm
      · omega
      · exact hm
    have hgap : ∀ i' j' k, Rn r alo blo bhi i' j' k → i' + k = i + 1 → j' + k ≤ j → j' + k ≤ lim := by
      intro i' j' k hm he hlt
      by_cases hc' : j' + k ≤ lim
      · exact hc'
      · have := h4 (j' + k - 1) (by omega) (rn_end hm he)
        rcases List.mem_cons.mp this with he2 | hm2
        · have := hm.1; omega
        · have := p1 _ hm2; have := hm.1; omega
    simp only [innerLoop]
    split
    · rename_i hb1
      refine ih new best (j + 1) hr1 p2 hr3 hr4 h5 h6 ?_ ?_ ?_
      · intro i' j' k hm he hl
        have := hm.2.2.1; have := hm.1
        omega
      · intro i' j' m hm he
        rcases he with he | ⟨_, hl⟩
        · exact h9 i' j' m hm (.inl he)
        · have := hm.2.2.1; have := hm.1
          omega
      · rcases h10 with h | h
        · exact .inl h
        · exact .inr (by omega)
    · rename_i hb1
      split
      · rename_i hb2
        have cov : ∀ i' j' k, Rn r alo blo bhi i' j' k → i' + k = i + 1 → j' + k ≤ lim := by
          intro i' j' k hm he
          exact hgap i' j' k hm he (by have := hm.2.2.2.1; omega)
        refine ⟨h5, fun i' j' k hm he => h8 i' j' k hm he (cov _ _ _ hm he), h6, ?_⟩
        intro i' j' m hm he
        by_cases hr : i' + m ≤ i
        · exact h9 i' j' m hm (.inl hr)
        · exact h9 i' j' m hm (.inr ⟨by omega, cov i' j' m hm (by omega)⟩)
      · rename_i hb2
        obtain ⟨g1, g2, g3⟩ := tabCell (bhi := bhi) hj halo (by omega) hold
        -- a run that ends at `(i, j)` is no longer than the new entry
        have hup : ∀ i' j' m, Rn r alo blo bhi i' j' m → i' + m = i + 1 → j' + m - 1 = j → m ≤ j2get old j + 1 := by
          intro i' j' m hm he he2
          by_cases hm1 : m = 1
          · omega
          · have hm2 : 2 ≤ m := by have := hm.1; omega
            have hsub : Rn r alo blo bhi i' j' (m - 1) :=
              ⟨by omega, hm.2.1, hm.2.2.1, by have := hm.2.2.2.1; omega, diag_prefix hm.2.2.2.2 (by omega)⟩
            obtain ⟨v, hv1, hv2⟩ := hc i' j' (m - 1) hsub (by omega)
            have hjpos : j = (j' + (m - 1) - 1) + 1 := by omega
            have : j2get old j = v := by
              rw [hjpos]
              simp only [j2get, hv1, Option.getD_some]
            omega
        have e1 : i + 1 - (j2get old j + 1) = i - j2get old j := by omega
        have e2 : j + 1 - (j2get old j + 1) = j - j2get old j := by omega
        rw [e1, e2]
        generalize j2get old j = g at g1 g2 g3 hup e1 e2 ⊢
        have hnew : RowS r alo blo bhi (i + 1) ((j, g + 1) :: new) := by
          intro y v hv
          by_cases hy : y = j
          · subst hy
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hv
            subst hv
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            rw [e1, e2]
            exact g3
          · have : (y == j) = false := by simpa using hy
            simp only [List.lookup, this] at hv
            exact h5 y v hv
        have hbest : BestS r alo blo bhi (i + 1) (if g + 1 > best.2.2 then (i - g, j - g, g + 1) else best) := by
          split
          · exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, fun _ => by simp only; omega, g3,
              fun h => by simp only at h; omega⟩
          · exact h6
        refine ih ((j, g + 1) :: new) _ (j + 1) hr1 p2 hr3 hr4 hnew hbest ?_ ?_ ?_
        · intro i' j' m hm he hl
          by_cases hend : j' + m - 1 = j
          · refine ⟨g + 1, ?_, hup i' j' m hm he hend⟩
            rw [hend]
            simp
          · have hl2 : j' + m ≤ j := by have := hm.1; omega
            obtain ⟨v, hv1, hv2⟩ := h8 i' j' m hm he (hgap i' j' m hm he hl2)
            refine ⟨v, ?_, hv2⟩
            have : ((j' + m - 1) == j) = false := by simpa using hend
            simp only [List.lookup, this]
            exact hv1
        · intro i' j' m hm he
          have hprev : (i' + m ≤ i ∨ (i' + m = i + 1 ∧ j' + m ≤ lim)) ∨ (i' + m = i + 1 ∧ j' + m - 1 = j) := by
            rcases he with he | ⟨he, hl⟩
            · exact .inl (.inl he)
            · by_cases hend : j' + m - 1 = j
              · exact .inr ⟨he, hend⟩
              · exact .inl (.inr ⟨he, hgap i' j' m hm he (by have := hm.1; omega)⟩)
          split
          · rename_i hgt
            rcases hprev with hp | ⟨he1, he2⟩
            · have h11 := (h9 i' j' m hm hp).1
              refine ⟨by simp only; omega, ?_⟩
              simp only
              intro hm3
              omega
            · have hle := hup i' j' m hm he1 he2
              refine ⟨hle, ?_⟩
              simp only
              intro hm3
              right
              exact ⟨by omega, by omega⟩
          · rename_i hnot
            rcases hprev with hp | ⟨he1, he2⟩
            · exact h9 i' j' m hm hp
            · have hle := hup i' j' m hm he1 he2
              refine ⟨by omega, ?_⟩
              intro hm3
              have hb2 := h6.2.1
              rcases h10 with h | h
              · left; omega
              · by_cases heq : best.1 = i'
                · right
                  exact ⟨heq, by omega⟩
                · left; omega
        · split
          · right
            simp only
            omega
          · rcases h10 with h | h
            · exact .inl h
            · exact .inr (by omega)

theorem scan_run (hinc : ∀ i, (r i).Pairwise (· < ·)) (ahi : Nat) : ∀ (fuel i : Nat) (old : List (Nat × Nat)) (best : Best),
    i + fuel = ahi → alo ≤ i → RowS r alo blo bhi i old → RowM r alo blo bhi i old → BestS r alo blo bhi i best →
    BestM r alo blo bhi i best →
    BestS r alo blo bhi ahi (scanP r blo bhi fuel i old best) ∧ BestM r alo blo bhi ahi (scanP r blo bhi fuel i old best) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i old best h1 _ _ _ h5 h6
    have : i = ahi := by omega
    subst this
    exact ⟨h5, h6⟩
  | succ f ih =>
    intro i old best h1 h2 h3 h4 h5 h6
    obtain ⟨m1, m2, m3, m4⟩ := inner_run h2 h3 h4 (r i) [] best 0 (fun _ h => h) (hinc i) (by simp) (fun e _ h => h)
      (by intro j k hl; simp at hl) ⟨h5.1, by have := h5.2.1; omega, h5.2.2⟩
      (by intro i' j' k hm _ hl; have := hm.1; omega)
      (by
        intro i' j' m hm he
        rcases he with he | ⟨_, hl⟩
        · exact h6 i' j' m hm he
        · have := hm.1; omega)
      (.inl h5.2.1)
    exact ih (i + 1) _ _ (by omega) (by omega) m1 m2 m3 m4

/-- The scan of a box finds its best run. -/
theorem scan_best (r : Nat → List Nat) (hinc : ∀ i, (r i).Pairwise (· < ·)) (alo ahi blo bhi : Nat) :
    let b := scanP r blo bhi (ahi - alo) alo [] (alo, blo, 0)
    BestRun r alo ahi blo bhi b.1 b.2.1 b.2.2 := by
  by_cases h : alo ≤ ahi
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, hm⟩ := scan_run (r := r) (alo := alo) (blo := blo) (bhi := bhi) hinc ahi (ahi - alo) alo []
      (alo, blo, 0) (by omega) (Nat.le_refl _) (by intro j k hl; simp at hl)
      (by intro i' j' k hm he; have := hm.1; have := hm.2.1; omega)
      ⟨Nat.le_refl _, by simp, Nat.le_refl _, by simp, fun t ht => by simp at ht, fun _ => ⟨rfl, rfl⟩⟩
      (by intro i' j' m hm he; have := hm.1; have := hm.2.1; omega)
    refine ⟨a1, by omega, a3, a4, a5, a6, ?_⟩
    intro i' j' k' h1 h2 h3 h4 h5 h6
    have := hm i' j' k' ⟨h1, h2, h4, h5, h6⟩ h3
    obtain ⟨d1, d2⟩ := this
    by_cases he : k' = (scanP r blo bhi (ahi - alo) alo [] (alo, blo, 0)).2.2
    · exact .inr ⟨he, d2 he⟩
    · exact .inl (by omega)
  · have : ahi - alo = 0 := by omega
    rw [this]
    refine ⟨Nat.le_refl _, by simp only [scanP]; omega, Nat.le_refl _, fun h => absurd rfl h, fun t ht => by simp [scanP] at ht,
      fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro i' j' k' h1 h2 h3
    omega

end PyLean.TextLibs.Difflib
