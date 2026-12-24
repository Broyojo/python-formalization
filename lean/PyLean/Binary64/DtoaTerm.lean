import PyLean.Binary64.DtoaK

/-!
Termination of the digit loop of `_Py_dg_dtoa` in modes 2 and 3 (dtoa.c:2756-2766), and
with it the mode-3 call for `|x| >= 1`.

`quorem` needs `b < 10 * S` (QuoremSpec); the `k` estimate is never too small
(`dtoa_k_never_small`), so this holds before the first digit, and each later `b` is
`10 * (b mod S)`. `S` is `5 ** k * 2 ** s`, so `b * 10 ** max(k, s)` is a multiple of `S` and
the remainder is zero after at most `max(k, s)` steps.
-/

namespace PyLean.Binary64
open F64 Bigint

namespace Dt

theorem getLastD_cons_ne {a : Nat} {l : List Nat} (h : l ≠ []) : (a :: l).getLastD 0 = l.getLastD 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [List.getLastD_cons]

/-- A Bigint with 32-bit limbs and a nonzero top limb (or at most one limb) whose value is zero
passes the `!b->x[0] && b->wds <= 1` test. -/
theorem isZero_of_val0 {b : Bigint} (hl : Limbs32 b.x) (ht : b.wds ≤ 1 ∨ b.top ≠ 0)
    (h0 : b.val = 0) : b.isZero = true := by
  obtain ⟨s, x⟩ := b
  match x, hl, ht, h0 with
  | [], _, _, _ => rfl
  | [d], _, _, h0 =>
    simp [Bigint.val, limbsVal] at h0
    simp [Bigint.isZero, Bigint.x0, Bigint.wds, h0]
  | d :: e :: es, hl, ht, h0 =>
    exfalso
    have hlen : (d :: e :: es).length = (es.length + 1) + 1 := by simp
    obtain ⟨h1, -⟩ := split_top (d :: e :: es) (es.length + 1) hlen hl
    have htop : (d :: e :: es).getD (es.length + 1) 0 ≠ 0 := by
      rcases ht with h | h
      · simp [Bigint.wds] at h
      · rw [Bigint.top, getLastD_eq_getD] at h; simpa using h
    have : 0 < 2 ^ (32 * (es.length + 1)) * (d :: e :: es).getD (es.length + 1) 0 :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero htop)
    simp only [Bigint.val] at h0
    omega

theorem multaddLoop_limbs {m : Nat} (hm : m < 2 ^ 32) : ∀ (x : List Nat) (c : Nat),
    Limbs32 x → c < 2 ^ 32 → Limbs32 (multaddLoop m x c) := by
  intro x
  induction x with
  | nil =>
    intro c _ hc
    unfold multaddLoop
    split
    · intro d hd; simp at hd; omega
    · intro d hd; simp at hd
  | cons d ds ih =>
    intro c hl hc
    have hd : d < 2 ^ 32 := hl d (by simp)
    have hds : Limbs32 ds := fun a ha => hl a (by simp [ha])
    have hy : d * m ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hq : (d * m + c) / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
    have := ih _ hds hq
    intro a ha
    simp only [multaddLoop, List.mem_cons] at ha
    rcases ha with h | h
    · rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact this a h

theorem multaddLoop_ne {m : Nat} (d : Nat) (ds : List Nat) (c : Nat) : multaddLoop m (d :: ds) c ≠ [] := by
  simp [multaddLoop]

theorem multaddLoop_last {m : Nat} (hm : 1 ≤ m) : ∀ (x : List Nat) (c : Nat), x ≠ [] →
    x.getLastD 0 ≠ 0 → (multaddLoop m x c).getLastD 0 ≠ 0 := by
  intro x
  induction x with
  | nil => intro _ h; exact absurd rfl h
  | cons d ds ih =>
    intro c _ hl
    cases ds with
    | nil =>
      have hd : d ≠ 0 := by simpa using hl
      simp only [multaddLoop]
      by_cases hq : (d * m + c) / 2 ^ 32 = 0
      · simp only [hq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have : d * m + c < 2 ^ 32 := by
          have := Nat.div_add_mod (d * m + c) (2 ^ 32); rw [hq] at this; omega
        rw [Nat.mod_eq_of_lt this]
        have : d ≤ d * m := Nat.le_mul_of_pos_right d hm
        simp; omega
      · have hq' : ((d * m + c) / 2 ^ 32 != 0) = true := by simpa using hq
        simp only [hq', ↓reduceIte]
        simpa using hq
    | cons e es =>
      show (_ :: multaddLoop m (e :: es) _).getLastD 0 ≠ 0
      rw [getLastD_cons_ne (multaddLoop_ne _ _ _)]
      rw [getLastD_cons_ne (by simp)] at hl
      exact ih _ (by simp) hl

/-- `multadd(b, 10, 0)` keeps 32-bit limbs and a nonzero top limb (or a single limb). -/
theorem multadd_shape {b : Bigint} (hl : Limbs32 b.x) (ht : b.wds ≤ 1 ∨ b.top ≠ 0) :
    Limbs32 (multadd b 10 0).x ∧ ((multadd b 10 0).wds ≤ 1 ∨ (multadd b 10 0).top ≠ 0) := by
  refine ⟨multaddLoop_limbs (by decide) _ _ hl (by decide), ?_⟩
  simp only [multadd, Bigint.wds, Bigint.top]
  match hx : b.x, ht with
  | [], _ => left; simp [multaddLoop]
  | [d], _ =>
    simp only [multaddLoop]
    by_cases hq : (d * 10 + 0) / 2 ^ 32 = 0
    · left
      have : d * 10 < 2 ^ 32 := by omega
      simp [this]
    · right
      have hq' : ((d * 10 + 0) / 2 ^ 32 != 0) = true := by simpa using hq
      simp only [hq', ↓reduceIte]; simpa using hq
  | d :: e :: es, ht =>
    right
    have : (d :: e :: es).getLastD 0 ≠ 0 := by
      rcases ht with h | h
      · simp [Bigint.wds, hx] at h
      · simpa [Bigint.top, hx] using h
    exact multaddLoop_last (by decide) _ _ (by simp) this

theorem val_pos_of_top {b : Bigint} (hl : Limbs32 b.x) (h : b.top ≠ 0) : 0 < b.val := by
  have hne : b.x ≠ [] := fun hx => by simp [Bigint.top, hx] at h
  have hlen : b.x.length = (b.x.length - 1) + 1 := by
    have := List.length_pos_iff.2 hne; omega
  obtain ⟨h1, -⟩ := split_top b.x (b.x.length - 1) hlen hl
  rw [Bigint.top, getLastD_eq_getD] at h
  have : 0 < 2 ^ (32 * (b.x.length - 1)) * b.x.getD (b.x.length - 1) 0 :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero h)
  simp only [Bigint.val]; omega

/-- The digit loop of dtoa.c:2756-2787 returns within its fuel: with `S` normalized as
QuoremSpec asks, `b < 10 * S`, and `S ∣ b * 10 ** m` for some `m` below the fuel, the
remainder is zero by step `m`. -/
theorem fixedDigits_some {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ilim : Int) : ∀ (m fuel i : Nat) (b : Bigint) (s : List Nat) (k : Int), m < fuel →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → S.val ∣ b.val * 10 ^ m →
    (fixedDigits S ilim fuel i b s k).isSome = true := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  intro m
  induction m with
  | zero =>
    intro fuel i b s k hf hl ht hb hd
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨-, hv, hl1, ht1⟩ := hq
    have h0 : b1.val = 0 := by
      simp only at hv; rw [hv]; exact Nat.mod_eq_zero_of_dvd (by simpa using hd)
    simp only at hl1 ht1
    simp only [isZero_of_val0 hl1 ht1 h0, ↓reduceIte, Option.isSome_some]
  | succ m ih =>
    intro fuel i b s k hf hl ht hb hd
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨-, hv, hl1, ht1⟩ := hq
    simp only at hv hl1 ht1 ⊢
    split
    · simp
    split
    · split <;> simp
    obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
    apply ih f _ _ _ _ (by omega) sl st
    · rw [multadd_val, hv]; have := Nat.mod_lt b.val hSpos; omega
    · rw [multadd_val, hv]
      have hdm := Nat.div_add_mod b.val S.val
      have e : b.val * 10 ^ (m + 1) =
          S.val * (b.val / S.val * 10 ^ (m + 1)) + (b.val % S.val * 10 + 0) * 10 ^ m := by
        rw [Nat.pow_succ]
        conv => lhs; rw [← hdm]
        rw [Nat.add_zero]
        simp only [Nat.add_mul, Nat.mul_assoc]
        rw [Nat.mul_comm 10 (10 ^ m)]
      rw [e] at hd
      exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hd

end Dt
end PyLean.Binary64
