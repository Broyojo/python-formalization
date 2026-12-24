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

/-! ## The Bigint invariant (dtoa.c:291-294) through `lshift`, `mult`, `multadd`, `pow5mult` -/

theorem getLastD_append_ne {l1 l2 : List Nat} (h : l2 ≠ []) : (l1 ++ l2).getLastD 0 = l2.getLastD 0 := by
  induction l1 with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, getLastD_cons_ne (by simp [h]), ih]

theorem limbs_replicate (n : Nat) : Limbs32 (List.replicate n 0) := by
  intro d hd; rw [List.eq_of_mem_replicate hd]; decide

theorem limbs_append {l1 l2 : List Nat} (h1 : Limbs32 l1) (h2 : Limbs32 l2) : Limbs32 (l1 ++ l2) := by
  intro d hd; rcases List.mem_append.1 hd with h | h
  · exact h1 d h
  · exact h2 d h

theorem shl32_or {d k z : Nat} (h0 : 0 < k) (h1 : k < 32) (hz : z < 2 ^ k) :
    (shl32 d k ||| z) = 2 ^ k * (d % 2 ^ (32 - k)) + z ∧ (shl32 d k ||| z) < 2 ^ 32 := by
  rw [shl32_eq (by omega), or_add hz]
  refine ⟨rfl, ?_⟩
  have hr : d % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have : 2 ^ k * (d % 2 ^ (32 - k) + 1) ≤ 2 ^ k * 2 ^ (32 - k) := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, hp] at this; omega

theorem lshiftLoop_limbs {k : Nat} (h0 : 0 < k) (h1 : k < 32) : ∀ (x : List Nat) (z : Nat),
    Limbs32 x → z < 2 ^ k → Limbs32 (lshiftLoop k x z) := by
  intro x
  induction x with
  | nil =>
    intro z _ hz
    have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h1
    unfold lshiftLoop; split
    · intro d hd; simp at hd; omega
    · intro d hd; simp at hd
  | cons d ds ih =>
    intro z hl hz
    have hd : d < 2 ^ 32 := hl d (by simp)
    have hds : Limbs32 ds := fun a ha => hl a (by simp [ha])
    have hq : d / 2 ^ (32 - k) < 2 ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 32 - k + k = 32 by omega]; exact hd
    intro a ha
    simp only [lshiftLoop, List.mem_cons] at ha
    rcases ha with h | h
    · rw [h]; exact (shl32_or h0 h1 hz).2
    · exact ih _ hds hq a h

theorem lshiftLoop_last {k : Nat} (h0 : 0 < k) (h1 : k < 32) : ∀ (x : List Nat) (z : Nat),
    x ≠ [] → x.getLastD 0 ≠ 0 → Limbs32 x → z < 2 ^ k → (lshiftLoop k x z).getLastD 0 ≠ 0 := by
  intro x
  induction x with
  | nil => intro _ h; exact absurd rfl h
  | cons d ds ih =>
    intro z _ hl hlim hz
    have hd : d < 2 ^ 32 := hlim d (by simp)
    have hq : d / 2 ^ (32 - k) < 2 ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 32 - k + k = 32 by omega]; exact hd
    cases ds with
    | nil =>
      have hd0 : d ≠ 0 := by simpa using hl
      simp only [lshiftLoop]
      by_cases hc : d / 2 ^ (32 - k) = 0
      · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hlt : d < 2 ^ (32 - k) := by
          have := Nat.div_add_mod d (2 ^ (32 - k)); rw [hc] at this
          have := Nat.mod_lt d (Nat.two_pow_pos (32 - k)); omega
        rw [(shl32_or h0 h1 hz).1, Nat.mod_eq_of_lt hlt]
        have : 0 < 2 ^ k * d := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero hd0)
        simp; omega
      · have hc' : (d / 2 ^ (32 - k) != 0) = true := by simpa using hc
        simp only [hc', ↓reduceIte]; simpa using hc
    | cons e es =>
      show (_ :: lshiftLoop k (e :: es) _).getLastD 0 ≠ 0
      rw [getLastD_cons_ne (by simp [lshiftLoop])]
      rw [getLastD_cons_ne (by simp)] at hl
      exact ih _ (by simp) hl (fun a ha => hlim a (by simp_all)) hq

/-- A Bigint that is not zero and keeps the invariant has a nonzero top limb. -/
theorem top_ne_of_normal {b : Bigint} (hb : Normal b) (hz : b.isZero = false) : b.top ≠ 0 := by
  rcases hb.top with h | h
  · obtain ⟨s, x⟩ := b
    match x, h, hz with
    | [d], _, hz =>
      simp [Bigint.isZero, Bigint.x0, Bigint.wds] at hz
      simpa [Bigint.top] using hz
  · exact h

theorem lshift_normal {b : Bigint} (hb : Normal b) (k : Nat) : Normal (lshift b k) := by
  unfold lshift
  split
  · exact hb
  · rename_i hc
    have hz : b.isZero = false := by simp at hc; simp [hc.2]
    have ht := top_ne_of_normal hb hz
    have hne := hb.ne
    simp only
    split
    · have h0 : 0 < k % 32 := by
        rename_i h; simp at h; omega
      have h1 : k % 32 < 32 := Nat.mod_lt _ (by decide)
      have hl := lshiftLoop_limbs h0 h1 b.x 0 hb.limbs (Nat.two_pow_pos _)
      have hL : lshiftLoop (k % 32) b.x 0 ≠ [] := by
        cases hx : b.x with
        | nil => exact absurd hx hne
        | cons d ds => simp [lshiftLoop]
      refine ⟨limbs_append (limbs_replicate _) hl, by simp [hL], Or.inr ?_⟩
      simp only [Bigint.top]
      rw [getLastD_append_ne hL]
      exact lshiftLoop_last h0 h1 _ _ hne ht hb.limbs (Nat.two_pow_pos _)
    · refine ⟨limbs_append (limbs_replicate _) hb.limbs, by simp [hne], Or.inr ?_⟩
      simp only [Bigint.top]
      rw [getLastD_append_ne hne]; exact ht

theorem multInner_limbs {y : Nat} (hy : y < 2 ^ 32) : ∀ (xa cs : List Nat) (carry : Nat),
    Limbs32 xa → Limbs32 cs → carry < 2 ^ 32 → Limbs32 (multInner y xa cs carry) := by
  intro xa
  induction xa with
  | nil =>
    intro cs carry _ hc hcar
    cases cs with
    | nil => simp [multInner]; intro d hd; simp at hd
    | cons c cs =>
      simp only [multInner]
      intro d hd; simp only [List.mem_cons] at hd
      rcases hd with h | h
      · omega
      · exact hc d (by simp [h])
  | cons a as ih =>
    intro cs carry hxa hc hcar
    cases cs with
    | nil => simp [multInner]; intro d hd; simp at hd
    | cons c cs =>
      have ha : a < 2 ^ 32 := hxa a (by simp)
      have hc0 : c < 2 ^ 32 := hc c (by simp)
      have hm : a * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hq : (a * y + c + carry) / 2 ^ 32 < 2 ^ 32 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
      have := ih cs _ (fun d hd => hxa d (by simp [hd])) (fun d hd => hc d (by simp [hd])) hq
      intro d hd
      simp only [multInner, List.mem_cons] at hd
      rcases hd with h | h
      · rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact this d h

theorem multOuter_limbs (xa : List Nat) (hxa : Limbs32 xa) : ∀ (ys xc : List Nat),
    Limbs32 ys → Limbs32 xc → Limbs32 (multOuter xa ys xc) := by
  intro ys
  induction ys with
  | nil => intro xc _ h; simpa [multOuter] using h
  | cons y ys ih =>
    intro xc hys hxc
    have hy : y < 2 ^ 32 := hys y (by simp)
    have hm : Limbs32 (if y != 0 then multInner y xa xc 0 else xc) := by
      split
      · exact multInner_limbs hy _ _ _ hxa hxc (by decide)
      · exact hxc
    simp only [multOuter]
    generalize (if y != 0 then multInner y xa xc 0 else xc) = l at hm
    cases l with
    | nil => intro d hd; simp at hd
    | cons c cs =>
      intro d hd; simp only [List.mem_cons] at hd
      rcases hd with h | h
      · exact hm c (by simp) |> (h ▸ ·)
      · exact ih cs (fun d hd => hys d (by simp [hd])) (fun d hd => hm d (by simp [hd])) d h

theorem dropWhile_head_ne : ∀ (l : List Nat), l.dropWhile (· == 0) = [] ∨
    (l.dropWhile (· == 0)).headD 0 ≠ 0 := by
  intro l
  induction l with
  | nil => left; rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · simp only [List.dropWhile_cons, ha, beq_self_eq_true, ↓reduceIte]; exact ih
    · right
      have : (a == 0) = false := by simpa using ha
      simp [List.dropWhile_cons, this, ha]

theorem trimHigh_normal {x : List Nat} (hl : Limbs32 x) (hv : limbsVal x ≠ 0) :
    Normal { x := trimHigh x } := by
  have hlim : Limbs32 (trimHigh x) := fun d hd => by
    unfold trimHigh at hd
    exact hl d (List.mem_reverse.1 ((List.dropWhile_sublist _).subset (List.mem_reverse.1 hd)))
  have hne : trimHigh x ≠ [] := fun h => by
    have := trimHigh_val x; rw [h] at this; simp [limbsVal] at this; omega
  refine ⟨hlim, hne, Or.inr ?_⟩
  simp only [Bigint.top]
  unfold trimHigh at hne ⊢
  rcases dropWhile_head_ne x.reverse with h | h
  · rw [h] at hne; simp at hne
  · generalize x.reverse.dropWhile (· == 0) = l at h hne
    cases l with
    | nil => simp at hne
    | cons a l => simpa [top_eq_head] using h

theorem mult_normal {a b : Bigint} (ha : Normal a) (hb : Normal b) : Normal (mult a b) := by
  have hv := multValue_proven a b
  unfold mult at hv ⊢
  split
  · exact ⟨by intro d hd; simp at hd; omega, by simp, Or.inl rfl⟩
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    have pa := val_pos_of_top ha.limbs (top_ne_of_normal ha hc.1)
    have pb := val_pos_of_top hb.limbs (top_ne_of_normal hb hc.2)
    rw [if_neg (by simp [hc.1, hc.2])] at hv
    simp only at hv ⊢
    by_cases hw : a.wds < b.wds <;> simp only [hw, ↓reduceIte] at hv ⊢ <;>
    · apply trimHigh_normal
      · apply multOuter_limbs _ (by first | exact ha.limbs | exact hb.limbs) _ _
          (by first | exact ha.limbs | exact hb.limbs) (limbs_replicate _)
      · simp only [Bigint.val] at hv
        rw [← trimHigh_val, hv]; exact Nat.ne_of_gt (Nat.mul_pos pa pb)

theorem multadd_normal {b : Bigint} (hb : Normal b) {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 32) :
    Normal (multadd b m 0) := by
  refine ⟨multaddLoop_limbs h2 _ _ hb.limbs (by decide), ?_, ?_⟩
  · simp only [multadd]
    cases hx : b.x with
    | nil => exact absurd hx hb.ne
    | cons d ds => exact multaddLoop_ne _ _ _
  · simp only [multadd, Bigint.wds, Bigint.top]
    have ht := hb.top
    match hx : b.x, ht with
    | [], _ => exact absurd hx hb.ne
    | [d], _ =>
      simp only [multaddLoop]
      by_cases hq : (d * m + 0) / 2 ^ 32 = 0
      · left
        have : d * m < 2 ^ 32 := by omega
        simp [this]
      · right
        have hq' : ((d * m + 0) / 2 ^ 32 != 0) = true := by simpa using hq
        simp only [hq', ↓reduceIte]; simpa using hq
    | d :: e :: es, ht =>
      right
      have : (d :: e :: es).getLastD 0 ≠ 0 := by
        rcases ht with h | h
        · simp [Bigint.wds, hx] at h
        · simpa [Bigint.top, hx] using h
      exact multaddLoop_last h1 _ _ (by simp) this

theorem p5s_ok : ∀ i, i < 8 → ((p5s[i]!).x.all (· < 2 ^ 32) && (p5s[i]!).x != [] &&
    ((p5s[i]!).x.length == 1 || (p5s[i]!).x.getLastD 0 != 0)) = true := by decide +kernel

theorem p5s_normal {i : Nat} (hi : i < 8) : Normal (p5s[i]!) := by
  have h := p5s_ok i hi
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pow5Loop_normal : ∀ (fuel i k : Nat) (b : Bigint), Normal b → k < 2 ^ fuel → i + fuel ≤ 8 →
    Normal (pow5Loop fuel i k b) := by
  intro fuel
  induction fuel with
  | zero => intro i k b hb _ _; simpa [pow5Loop] using hb
  | succ n ih =>
    intro i k b hb hk hi
    have hb1 : Normal (if k &&& 1 != 0 then mult b (p5s[i]!) else b) := by
      split
      · exact mult_normal hb (p5s_normal (by omega))
      · exact hb
    unfold pow5Loop
    simp only []
    generalize (if k &&& 1 != 0 then mult b (p5s[i]!) else b) = b1 at hb1 ⊢
    split
    · exact hb1
    · exact ih _ _ _ hb1 (by rw [Nat.pow_succ] at hk; omega) (by omega)

theorem pow5mult_normal {b : Bigint} (hb : Normal b) {k : Nat} (hk : k < 1024) : Normal (pow5mult b k) := by
  unfold pow5mult
  simp only []
  have hb1 : Normal (if k &&& 3 != 0 then multadd b ([5, 25, 125].getD ((k &&& 3) - 1) 0) 0 else b) := by
    split
    · have m3 : k &&& 3 = k % 4 := Nat.and_two_pow_sub_one_eq_mod k 2
      rename_i h
      rw [m3] at h ⊢
      have : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by simp at h; omega
      rcases this with e | e | e <;> rw [e] <;> exact multadd_normal hb (by decide) (by decide)
    · exact hb
  generalize (if k &&& 3 != 0 then multadd b ([5, 25, 125].getD ((k &&& 3) - 1) 0) 0 else b) = b1 at hb1 ⊢
  split
  · exact hb1
  · exact pow5Loop_normal 8 0 (k / 4) b1 hb1 (by omega) (by omega)

theorem i2b1_normal : Normal (i2b 1) := ⟨by intro d hd; simp [i2b] at hd; omega, by simp [i2b], Or.inl rfl⟩

theorem top_mem {b : Bigint} (hb : Normal b) : b.top < 2 ^ 32 := by
  have hne := hb.ne
  simp only [Bigint.top]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]
  exact hb.limbs _ (List.getLast_mem hne)

theorem bits_unique {V A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (h1 : 2 ^ (A - 1) ≤ V) (h2 : V < 2 ^ A)
    (h3 : 2 ^ (B - 1) ≤ V) (h4 : V < 2 ^ B) : A = B := by
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt h1 h4)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt h3 h2)
  omega

/-- `S` after dtoa.c:2557-2558 (`S = pow5mult(S, s5)`) and :2616-2624 (`i = dshift(S, s2)`,
`S = lshift(S, s2)`): normal, with bit 27 the top bit of its top limb, as `quorem` needs,
and value `5 ** s5 * 2 ** s2`. -/
theorem S_norm (s5 : Nat) (hs5 : s5 < 1024) (s23 : Int) (hs23 : 0 ≤ s23) :
    Normal (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) ∧
    2 ^ 27 ≤ (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)).top ∧
    (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)).top < 2 ^ 28 ∧
    (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)).val =
      5 ^ s5 * 2 ^ (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat := by
  have hS0 : Normal (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) := by
    split
    · exact pow5mult_normal i2b1_normal hs5
    · exact i2b1_normal
  have hv0 : (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1).val = 5 ^ s5 := by
    split
    · rw [pow5multValue_proven _ _ hs5]; simp [i2b, Bigint.val, limbsVal]
    · rename_i h; have : s5 = 0 := by omega
      subst this; simp [i2b, Bigint.val, limbsVal]
  have hds := dshiftSpec_proven (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23
  generalize (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) = S0 at hS0 hv0 hds ⊢
  generalize hD : dshift S0 s23 = D at hds ⊢
  obtain ⟨hD32, hmod⟩ := hds
  have ht : (s23 + (D : Int)).toNat = s23.toNat + D := by omega
  have hS1 : Normal (if 0 < s23 + (D : Int) then lshift S0 (s23 + (D : Int)).toNat else S0) := by
    split
    · exact lshift_normal hS0 _
    · exact hS0
  have hv1 : (if 0 < s23 + (D : Int) then lshift S0 (s23 + (D : Int)).toNat else S0).val =
      5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat := by
    split
    · rw [lshiftValue_proven _ _ hS0.limbs, hv0]
    · rename_i h; have : (s23 + (D : Int)).toNat = 0 := by omega
      rw [this, hv0]; simp
  generalize (if 0 < s23 + (D : Int) then lshift S0 (s23 + (D : Int)).toNat else S0) = S1 at hS1 hv1 ⊢
  have p5 : 0 < 5 ^ s5 := Nat.pow_pos (by decide)
  have h0ne : S0.val ≠ 0 := by rw [hv0]; omega
  have h1ne : S1.val ≠ 0 := by rw [hv1]; exact Nat.ne_of_gt (Nat.mul_pos p5 (Nat.two_pow_pos _))
  obtain ⟨t0, h0lt, a1, a2⟩ := bitlen hS0 h0ne
  obtain ⟨t1, h1lt, b1, b2⟩ := bitlen hS1 h1ne
  have hw0 : 1 ≤ S0.wds := by have := hS0.ne; simp [Bigint.wds]; exact List.length_pos_iff.2 this
  have hw1 : 1 ≤ S1.wds := by have := hS1.ne; simp [Bigint.wds]; exact List.length_pos_iff.2 this
  generalize hT : (s23 + (D : Int)).toNat = T at hv1 ht
  have c1 : 2 ^ (32 * S0.wds - hi0bits S0.top + T - 1) ≤ S1.val := by
    rw [hv1, ← hv0, show 32 * S0.wds - hi0bits S0.top + T - 1 = (32 * S0.wds - hi0bits S0.top - 1) + T by omega,
      Nat.pow_add]
    exact Nat.mul_le_mul_right _ a1
  have c2 : S1.val < 2 ^ (32 * S0.wds - hi0bits S0.top + T) := by
    rw [hv1, ← hv0, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right a2 (Nat.two_pow_pos _)
  have heq := bits_unique (by omega) (by omega) b1 b2 c1 c2
  have hh : hi0bits S1.top = 4 := by
    rw [show max s23 0 = s23 by omega] at hmod
    omega
  obtain ⟨-, hspec⟩ := hi0bitsSpec_proven
  obtain ⟨-, l1, l2⟩ := hspec S1.top (Nat.pos_of_ne_zero t1) (top_mem hS1)
  rw [hh] at l1 l2
  exact ⟨hS1, by omega, by omega, hv1⟩

theorem dtoaBig_some (u : F64) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (s5 : Nat) (k0 ilim0 ilim1 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs20' : s20 ≤ 900) (hs5 : s5 ≤ 400)
    (hlt : (b0.val : Rat) * pw (b20 - s20) < 10 * ((5 ^ s5 : Nat) : Rat)) :
    (dtoaBig u 3 b0 be bbits denorm kc b20 s20 0 s5 k0 ilim0 ilim1 nd).isSome = true := by
  unfold dtoaBig
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Nat.lt_irrefl]
  have hT : ∀ T : Int × Int × Int,
      (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T →
      0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.1 - T.2.2 = b20 - s20 ∧ T.2.2 ≤ s20 := by
    intro T hT; subst hT; split <;> simp <;> omega
  generalize hTT : (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T
  obtain ⟨hb23, hs23, hd23, hs23le⟩ := hT T hTT
  obtain ⟨b23, m21, s23⟩ := T
  simp only at hb23 hs23 hd23 hs23le ⊢
  obtain ⟨hS1n, h27, h28, hS1v⟩ := S_norm s5 (by omega) s23 hs23
  generalize (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) = S1 at hS1n h27 h28 hS1v ⊢
  have hD32 := (dshiftSpec_proven (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23).1
  generalize dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 = D at hS1v hD32 ⊢
  have hb2n : Normal (if 0 < b23 + (D : Int) then lshift b0 (b23 + (D : Int)).toNat else b0) := by
    split
    · exact lshift_normal hb0 _
    · exact hb0
  have hb2v : (if 0 < b23 + (D : Int) then lshift b0 (b23 + (D : Int)).toNat else b0).val =
      b0.val * 2 ^ (b23 + (D : Int)).toNat := by
    split
    · exact lshiftValue_proven _ _ hb0.limbs
    · rename_i h; rw [show (b23 + (D : Int)).toNat = 0 by omega]; simp
  generalize (if 0 < b23 + (D : Int) then lshift b0 (b23 + (D : Int)).toNat else b0) = b2 at hb2n hb2v ⊢
  -- b < 10 * S before the first digit
  have hlt2 : b2.val < 10 * S1.val := by
    rw [hb2v, hS1v]
    have e1 : ((b0.val * 2 ^ (b23 + (D : Int)).toNat : Nat) : Rat) =
        (b0.val : Rat) * pw (b20 - s20) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    have e2 : ((10 * (5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat) : Nat) : Rat) =
        10 * ((5 ^ s5 : Nat) : Rat) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [pw_natCast]; push_cast; rw [Rat.mul_assoc]
    have := Rat.mul_lt_mul_of_pos_right hlt (pw_pos ((s23 + (D : Int)).toNat : Int))
    rw [← e1, ← e2] at this
    exact Rat.natCast_lt_natCast.1 this
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim1)
        else (b2, i2b 1, k0, ilim0)) = Q →
      Limbs32 Q.1.x ∧ (Q.1.wds ≤ 1 ∨ Q.1.top ≠ 0) ∧ Q.1.val < 10 * S1.val := by
    intro Q hQ; subst hQ
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := ((cmpSpec_proven b2 S1 hb2n hS1n).1).1 h.2
      obtain ⟨l, t⟩ := multadd_shape hb2n.limbs (by rcases hb2n.top with h | h <;> omega)
      exact ⟨l, t, by rw [multadd_val]; omega⟩
    · simp only
      exact ⟨hb2n.limbs, by rcases hb2n.top with h | h <;> omega, hlt2⟩
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim1)
        else (b2, i2b 1, k0, ilim0)) = Q
  obtain ⟨ql, qt, qv⟩ := hQ Q hQQ
  obtain ⟨b3, mh, k, ilim⟩ := Q
  simp only at ql qt qv ⊢
  split
  · rename_i r hr
    repeat' split at hr
    all_goals (first | (simp only [Option.some.injEq] at hr; subst hr; rfl) | (simp at hr))
  · have hdvd : S1.val ∣ b3.val * 10 ^ (max s5 (s23 + (D : Int)).toNat) := by
      rw [hS1v]
      apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
      rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_max_left _ _))
        (Nat.pow_dvd_pow _ (Nat.le_max_right _ _))
    exact fixedDigits_some hS1n h27 h28 _ _ _ _ _ _ _ (by omega) ql qt qv hdvd


/-- `d2b`'s exponent is at least the double's grid exponent: the odd `b` cannot be the
mantissa times a positive power of two. -/
theorem be_ge {u : F64} (hf : u.isFinite = true) (hs : u.sign = false) (hz : u.isZero = false) :
    u.lsbExp ≤ (d2b u).2.1 := by
  obtain ⟨-, hv, -⟩ := d2bSpec_proven u hf
  obtain ⟨h1, h2, -, -⟩ := hv hz
  have hu := toRat_of_finite hf
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hu
  rw [abs_of_nonneg (by rw [hu]; exact mantVal_nonneg u), hu] at h1
  apply Int.not_lt.1; intro hc
  have h5 := Dk.pw_move h1
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u.lsbExp - (d2b u).2.1 by omega)
  rw [ht, pw_natCast] at h5
  have h6 : (d2b u).1.val = u.mant * 2 ^ t := by exact_mod_cast h5
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h6
  omega

end Dt

open Dk Dt in
/-- `_Py_dg_dtoa` in mode 3 returns (the model never runs out of fuel) for every finite `x`
with `|x| >= 1` and every `ndigits`. The quick path and the small-integer loop always
return; the bignum loop needs `b < 10 * S` at its start, which is `dtoa_k_never_small`. -/
theorem dtoa_mode3_some (x : F64) (nd : Int) (hx : x.isFinite = true) (h1 : 1 ≤ Rat.abs x.toRat) :
    (_Py_dg_dtoa x 3 nd).isSome = true := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  rw [← uv] at h1
  have hb := bexp_ge_of_one_le us uf h1
  have hz : x.abs.isZero = false := by
    cases hz : x.abs.isZero
    · rfl
    · rw [isZero_eq] at hz; omega
  have hK := dtoa_k_never_small x.abs uf us hz
  have hbe := be_ge uf us hz
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, hD2, hD3, hD4⟩ := hDv hz
  have hxv := d2_val us uf (by omega)
  obtain ⟨d2f, d2a, d2b'⟩ := d2_facts (u := x.abs) us
  unfold _Py_dg_dtoa
  have hne : (x.abs.bexp != 0) = true := by simp; omega
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  simp only [sign_word, clear_sign, i0_eq us, hne, hexp, hz, ↓reduceIte, Bool.false_eq_true,
    show ((3 : Nat) == 2) = false from rfl, show ((3 : Nat) == 3) = true from rfl]
  simp only [i0_eq us, hne, ↓reduceIte] at hK
  generalize hds : F64.add (F64.add (F64.mul (F64.sub (mkWords _ _) _) _) _) (F64.mul _ _) = ds at hK ⊢
  have hdb := ds_bound d2f d2a d2b' (i := (x.abs.bexp : Int) - Bias) (by unfold Bias; omega)
    (by have := (isFinite_eq _).1 uf; have := bexp_lt x.abs; unfold Bias; omega)
  simp only [cC1, cC2, cC3, c15] at hdb
  rw [hds] at hdb
  obtain ⟨dsf, dsl, dsu⟩ := hdb
  have hlt : F64.lt ds d0 = false := by
    rw [lt_of_finite dsf d0_isFinite, d0_toRat]; simp; exact Rat.not_lt.2 dsl
  have htr := truncInt_of_nonneg (hasVal_self dsf) dsl
  simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  generalize ds.truncInt = k0 at hK htr ⊢
  have hk0 : 0 ≤ k0 ∧ k0 ≤ 309 := by
    rw [htr]; constructor
    · exact Rat.le_floor_iff.2 (by simpa using dsl)
    · have := Rat.floor_le ds.toRat
      have : ((ds.toRat.floor : Int) : Rat) ≤ ((309 : Int) : Rat) := by simp; grind
      exact Rat.intCast_le_intCast.1 this
  obtain ⟨k, kc, hKe, hk1, hk2, hk3⟩ : ∃ k kc,
      (if 0 ≤ k0 && k0 ≤ Ten_pmax then (if F64.lt x.abs (tens k0.toNat) then k0 - 1 else k0, false)
        else (k0, true) : Int × Bool) = (k, kc) ∧ 0 ≤ k ∧ k ≤ 309 ∧ (kc = true → 23 ≤ k) := by
    by_cases hc : (0 ≤ k0 && k0 ≤ Ten_pmax) = true
    · rw [if_pos hc]
      by_cases hl : F64.lt x.abs (tens k0.toNat) = true
      · rw [if_pos hl]
        refine ⟨_, _, rfl, ?_, by omega, by simp⟩
        by_cases e : k0 = 0
        · subst e
          exfalso
          have h10 : (tens (0 : Int).toNat).isFinite = true ∧ (tens (0 : Int).toNat).toRat = 1 := by
            unfold tens; decide +kernel
          rw [lt_of_finite uf h10.1, h10.2] at hl
          simp at hl
          exact absurd h1 (Rat.not_le.2 hl)
        · omega
      · rw [if_neg hl]
        exact ⟨_, _, rfl, by omega, by omega, by simp⟩
    · rw [if_neg hc]
      have hc' : 22 < k0 := by
        unfold Ten_pmax at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      exact ⟨k0, true, rfl, by omega, by omega, fun _ => by omega⟩
  rw [hKe] at hK ⊢
  simp only at hK ⊢
  generalize mode3Limits nd k = L
  obtain ⟨ilim, ilim1, n⟩ := L
  simp only
  generalize hDD : d2b x.abs = D at hD1 hD2 hD3 hD4 hDn hbe ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hD1 hD2 hD3 hD4 hDn hbe ⊢
  simp only [hk1, ↓reduceIte]
  -- the exponent of `d2b`: `be + bbits - 1 = i1`
  have hx0 : 0 ≤ x.abs.toRat := Rat.le_trans (by decide) h1
  rw [abs_of_nonneg hx0] at hD1
  have hbb : 1 ≤ bbits := by
    rcases Nat.eq_zero_or_pos bbits with h | h
    · subst h; simp at hD4; omega
    · exact h
  have hpb := pw_pos be
  have e1 : pw (((bbits - 1 : Nat) : Int) + be) ≤ x.abs.toRat := by
    rw [pw_add, pw_natCast, ← hD1]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD3) (Rat.le_of_lt hpb)
  have e2 : x.abs.toRat < pw (((bbits - 1 : Nat) : Int) + be + 1) := by
    rw [show ((bbits - 1 : Nat) : Int) + be + 1 = ((bbits : Nat) : Int) + be by omega, pw_add, pw_natCast, ← hD1]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 hD4) hpb
  have e3 : pw ((x.abs.bexp : Int) - Bias) ≤ x.abs.toRat := by
    rw [hxv]; have := pw_pos ((x.abs.bexp : Int) - Bias)
    have := Rat.mul_le_mul_of_nonneg_right d2a (Rat.le_of_lt this); simpa using this
  have e4 : x.abs.toRat < pw ((x.abs.bexp : Int) - Bias + 1) := by
    rw [hxv, pw_succ]; have := pw_pos ((x.abs.bexp : Int) - Bias)
    have := Rat.mul_lt_mul_of_pos_right d2b' this; grind
  have hbe2 := pw_unique e3 e4 e1 e2
  have hlsb : x.abs.lsbExp = (x.abs.bexp : Int) - 1075 := by unfold F64.lsbExp; omega
  have hfin := (isFinite_eq _).1 uf
  have hbl := bexp_lt x.abs
  -- the ratio `b / S` is `x / 10 ** k`, below 10
  have hBig : ∀ P : Int × Int,
      (if 0 ≤ (bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1 then (0, (bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1)
        else (-((bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1), 0)) = P →
      (dtoaBig x.abs 3 b be bbits false kc P.1 (P.2 + k) 0 k.toNat k ilim ilim1 n).isSome = true := by
    intro P hP
    have hP1 : 0 ≤ P.1 ∧ 0 ≤ P.2 ∧ P.1 - P.2 = be ∧ P.2 ≤ 52 := by
      subst hP; unfold Bias at *; split <;> simp <;> omega
    apply dtoaBig_some _ _ _ _ _ _ _ _ _ _ _ _ _ hDn hP1.1 (by omega) (by omega) (by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk1
    have hkm : k.toNat = m := by omega
    rw [hkm, show P.1 - (P.2 + k) = be + -(m : Int) by omega, pw_add, ← Rat.mul_assoc, hD1]
    rw [hm, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, z10_nat] at hK
    have h10 : ((10 ^ (m + 1) : Nat) : Rat) = 10 * ((5 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) := by
      rw [Nat.pow_succ, show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; grind
    rw [h10] at hK
    have := Rat.mul_lt_mul_of_pos_right hK (pw_pos (-(m : Int)))
    rw [Rat.mul_assoc (10 * _), ← pw_natCast, ← pw_add, show (m : Int) + -(m : Int) = 0 by omega,
      pw_zero, Rat.mul_one] at this
    exact this
  have hB := hBig _ rfl
  generalize (if 0 ≤ (bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1 then (0, (bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1)
        else (-((bbits : Int) - ((x.abs.bexp : Int) - Bias) - 1), 0)) = P at hB ⊢
  generalize dtoaBig x.abs 3 b be bbits false kc P.1 (P.2 + k) 0 k.toNat k ilim ilim1 n = R at hB ⊢
  cases R with
  | none => simp at hB
  | some r =>
    simp only
    repeat' split
    all_goals simp

/-- In mode 3, for `|x| >= 1` and every `int` `ndigits >= 0`, `_Py_dg_dtoa` returns, and its
decimal point is to the right of the first digit. -/
theorem dtoaFixedKeepsIntegerPart_proven : DtoaFixedKeepsIntegerPart := by
  intro x nd hx h1 hn0 hn1
  have hs := dtoa_mode3_some x nd hx h1
  cases h : _Py_dg_dtoa x 3 nd with
  | none => rw [h] at hs; simp at hs
  | some out => exact ⟨out, rfl, fixedKeeps_core x nd hx h1 hn0 hn1 out h⟩

end PyLean.Binary64
