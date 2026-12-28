import PyLean.CoreLibs.Rand.Exact

/-! The choice between the two loops of `Random.sample`, Lib/random.py:434-458, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Rand.Mend

open PyLean PyLean.CoreLibs.Rand

/-- `sample(population, k)` from the check of `k` on, for a population of `n`. For `k` up to 5 the pool is
used exactly for `n ≤ 21`; for more, exactly for `n ≤ 21 + 4 ** m`, where `m` is the least with
`4 ** m ≥ 3 * k`. The set loop else. A `k` below 0 or above `n` is a ValueError before any draw. -/
def SampleOf (core : {σ α : Type} → (Nat → RM σ Nat) → Nat → SeqObj α → Nat → Int → RM σ (List α)) : Prop :=
  ∀ (σ α : Type) (below : Nat → RM σ Nat) (fuel : Nat) (pop : SeqObj α) (n : Nat),
    (∀ k : Int, (k < 0 ∨ (n : Int) < k) →
      core below fuel pop n k = RM.raise (.valueError "Sample larger than population or is negative")) ∧
    (∀ k : Nat, k ≤ n → k ≤ 5 → core below fuel pop n k =
      if n ≤ 21 then poolLoop below n k 0 (pop.toList ()) else setLoop below pop n fuel k []) ∧
    (∀ k m : Nat, k ≤ n → 5 < k → 3 * k ≤ 4 ^ m → (∀ j, j < m → 4 ^ j < 3 * k) → core below fuel pop n k =
      if n ≤ 21 + 4 ^ m then poolLoop below n k 0 (pop.toList ()) else setLoop below pop n fuel k [])

def Sample : Prop := SampleOf sampleCore

theorem ceilLog4_least (x m : Nat) (hx : 2 ≤ x) (h1 : x ≤ 4 ^ m) (h2 : ∀ j, j < m → 4 ^ j < x) : ceilLog4 x = m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at h1; omega
    · exact h
  have h3 := h2 (m - 1) (by omega)
  have p1 : (4 : Nat) ^ m = 2 ^ (2 * m) := by rw [Nat.pow_mul]
  have p2 : (4 : Nat) ^ (m - 1) = 2 ^ (2 * (m - 1)) := by rw [Nat.pow_mul]
  have hne : x - 1 ≠ 0 := by omega
  have a : Nat.log2 (x - 1) < 2 * m := (Nat.log2_lt hne).2 (by omega)
  have b : 2 * (m - 1) ≤ Nat.log2 (x - 1) := (Nat.le_log2 hne).2 (by omega)
  unfold ceilLog4
  omega

theorem sample_proven : Sample := by
  intro σ α below fuel pop n
  refine ⟨fun k h => ?_, fun k h1 h2 => ?_, fun k m h1 h2 h3 h4 => ?_⟩
  · show sampleCore below fuel pop n k = _
    unfold sampleCore; rw [if_pos (by omega)]
  · show sampleCore below fuel pop n k = _
    unfold sampleCore; rw [if_neg (by omega)]
    have : setsize k = 21 := by unfold setsize; rw [if_neg (by omega)]
    simp only [Int.toNat_natCast, this]
  · show sampleCore below fuel pop n k = _
    unfold sampleCore; rw [if_neg (by omega)]
    have : setsize k = 21 + 4 ^ m := by
      unfold setsize; rw [if_pos (by omega), ceilLog4_least (k * 3) m (by omega) (by omega)
        (fun j hj => by have := h4 j hj; omega)]
    simp only [Int.toNat_natCast, this]

/-- A draw that always gives 0 and notes what it was asked for. -/
def draw : Nat → RM (List Nat) Nat := fun n s => (.ok s.length, s ++ [n])

/-- What a call asks of `randbelow`. The pool loop asks for n, n - 1, ...; the set loop for n each time. -/
def asked (core : {σ α : Type} → (Nat → RM σ Nat) → Nat → SeqObj α → Nat → Int → RM σ (List α)) (n k : Nat) : List Nat :=
  ((core draw 9 (listSeq (List.range n)) n k) []).2

/-- The core with another size in place of `setsize`. -/
def withSize (size : Nat → Nat) {σ α : Type} (below : Nat → RM σ Nat) (fuel : Nat) (pop : SeqObj α) (n : Nat) (k : Int) :
    RM σ (List α) :=
  if ¬(0 ≤ k ∧ k ≤ (n : Int)) then RM.raise (.valueError "Sample larger than population or is negative")
  else if n ≤ size k.toNat then poolLoop below n k.toNat 0 (pop.toList ()) else setLoop below pop n fuel k.toNat []

theorem small {core : {σ α : Type} → (Nat → RM σ Nat) → Nat → SeqObj α → Nat → Int → RM σ (List α)} (h : SampleOf core)
    (n k : Nat) (h1 : k ≤ n) (h2 : k ≤ 5) : asked core n k = asked sampleCore n k := by
  unfold asked
  rw [(h _ _ draw 9 (listSeq (List.range n)) n).2.1 k h1 h2, (sample_proven _ _ draw 9 (listSeq (List.range n)) n).2.1 k h1 h2]
theorem large {core : {σ α : Type} → (Nat → RM σ Nat) → Nat → SeqObj α → Nat → Int → RM σ (List α)} (h : SampleOf core)
    (n k m : Nat) (h1 : k ≤ n) (h2 : 5 < k) (h3 : 3 * k ≤ 4 ^ m) (h4 : ∀ j, j < m → 4 ^ j < 3 * k) :
    asked core n k = asked sampleCore n k := by
  unfold asked
  rw [(h _ _ draw 9 (listSeq (List.range n)) n).2.2 k m h1 h2 h3 h4,
    (sample_proven _ _ draw 9 (listSeq (List.range n)) n).2.2 k m h1 h2 h3 h4]

/-- The threshold 21 for every k (the review's kind), 20 for a small k, `4 ** _floor(...)`, always the pool. -/
theorem always21_wrong : ¬ SampleOf (withSize fun _ => 21) :=
  fun h => absurd (large h 22 6 3 (by decide) (by decide) (by decide) (by decide)) (by decide +kernel)
theorem twenty_wrong : ¬ SampleOf (withSize fun k => if k ≤ 5 then 20 else setsize k) :=
  fun h => absurd (small h 21 2 (by decide) (by decide)) (by decide +kernel)
theorem floor_wrong : ¬ SampleOf (withSize fun k => if k ≤ 5 then 21 else 21 + 4 ^ (ceilLog4 (k * 3) - 1)) :=
  fun h => absurd (large h 50 6 3 (by decide) (by decide) (by decide) (by decide)) (by decide +kernel)
theorem pool_wrong : ¬ SampleOf (withSize fun _ => 10 ^ 9) :=
  fun h => absurd (small h 22 2 (by decide) (by decide)) (by decide +kernel)

end PyLean.CoreLibs.Rand.Mend
