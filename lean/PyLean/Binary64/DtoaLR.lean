import PyLean.Binary64.DtoaLead

/-!
The `leftright` modes 4, 5, 8 and 9 of `_Py_dg_dtoa` (dtoa.c:2220-2227): "similar to 2 and 3,
respectively, but (in round-nearest mode) with the tests of mode 0 to possibly return a
shorter string that rounds to d"; modes 8 and 9 are 4 and 5 without the floating-point quick
path (dtoa.c:2353-2357).

* `shortestDigitsG_val`: the shortest-digits loop of dtoa.c:2686-2753 with its `i == ilim`
  exit (:2735-2736) into the round-off of :2768-2787. Either a test of mode 0 accepts at a step
  `i <= ilim`, and then the result is what the mode 0 run (`ilim = -1`) returns from the same
  state, or no test accepts up to `ilim`, and then no string of at most `ilim` digits lies in
  the rounding interval and the round-off gives the half-even rounding at `ilim` digits.
* `dtoaBigLR4_val`: the bignum path of modes 4 and 5 (dtoa.c:2543-2787), with the fcvt branch
  of mode 5 (:2645-2663); `smallInt_sim`: the small-integer loop with `ilim`.
* `qdLR_val`, `tailLR`, `quickLR_sig`, `dtoaQuickRoundsLR_proven`: the Steele & White quick
  loop (dtoa.c:2453-2471) returns the half-even rounding at `ilim` digits.
* `mode4_core`, `mode5_core`: every path; `DtoaMode4`, `DtoaMode5`, `DtoaMode8`, `DtoaMode9`.
-/

namespace PyLean.Binary64
open F64

namespace DLR

open DS DF DSig

/-- What the round-off exit of the `leftright` loop returns: no last `0` (the bump or the
strip of dtoa.c:2775-2786), `Shape`, and the half-even rounding of `X` at the digit of
`10 ** (k + 1 - ilim)`. -/
def RoundOff (X : Rat) (k ilim : Int) (r : List Nat × Int) : Prop :=
  HeadOK r.1 ∧ Shape k ilim r ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (k + 1 - ilim) ∧
    IsRoundHalfEven (X * (10 : Rat) ^ (ilim - 1 - k)) M

open Dt D2 in
/-- The `leftright` loop of dtoa.c:2686-2753 for any `ilim`, entered at step `i` with the
invariants of `shortestDigits_val`. Either a test accepts at a step `<= max(ilim, i)`, and the
result is the mode 0 run's (`ilim = -1`) from the same state, in the interval, with no shorter
string in it, and at most `ilim` digits when `i <= ilim`; or the loop reaches `i == ilim` with
no test accepting (dtoa.c:2735-2736), no string of `ilim` digits or fewer lies in the interval,
and the round-off of :2768-2787 gives the half-even rounding at `ilim` digits. -/
theorem shortestDigitsG_val {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ev : Bool) {X lo hi : Rat} (hlo : 0 < lo) (hhi : 0 < hi) (k : Int) (hK : (10 : Rat) ^ k ≤ X)
    (ilim : Int) :
    ∀ (fuel n i : Nat) (b mlo mhi : Bigint) (s : List Nat), n < fuel → s.length + 1 = i →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → Normal mlo → Normal mhi →
    AllDig s →
    X = (((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ (k - s.length) →
    lo = (mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ (k - s.length) →
    hi = (mhi.val : Rat) / (S.val : Rat) * (10 : Rat) ^ (k - s.length) →
    S.val ≤ mlo.val * 10 ^ n → NoShortV X lo hi ev s.length →
    ∃ r, shortestDigitsG S ev ilim fuel i b mlo mhi s k = some r ∧ AllDig r.1 ∧
      ((shortestDigitsG S ev (-1) fuel i b mlo mhi s k = some r ∧
          InIv X lo hi ev (outVal r) ∧ NoShortV X lo hi ev (r.1.length - 1) ∧
          ((i : Int) ≤ ilim → (r.1.length : Int) ≤ ilim)) ∨
        ((i : Int) ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r)) := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  have hSR : (0 : Rat) < (S.val : Rat) := by exact_mod_cast hSpos
  intro fuel
  induction fuel with
  | zero => intro n _ _ _ _ _ hf; omega
  | succ f ih =>
    intro n i b mlo mhi s hf hsi hl ht hb hmlo hmhi hs hX hLo hHi hn hns
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold shortestDigitsG
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hq1 hv hl1 ht1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hB1 : b1.val < S.val := by rw [hv]; exact Nat.mod_lt _ hSpos
    have hdig : isDigit (q + 48) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((q + 48) :: s) = revVal s * 10 + q := by rw [revVal_cons]; omega
    generalize hu : (10 : Rat) ^ (k - s.length) = u at hX hLo hHi
    have hu0 : 0 < u := by rw [← hu]; exact t10_pos _
    have hsplit := DF.div_split b.val S.val hSpos
    rw [← hq1, ← hv] at hsplit
    have hX' : X = (((revVal s * 10 + q : Nat) : Rat) + (b1.val : Rat) / (S.val : Rat)) * u := by
      rw [hX, hsplit]; push_cast; grind
    have hmlo0 : 0 < mlo.val := Nat.pos_of_ne_zero fun h => by
      rw [h] at hLo; simp at hLo; grind
    have hWin := w_in (ev := ev) hSpos hu0 hhi hX' hLo
    have hUin := u_in (ev := ev) hSpos hu0 hlo hB1 hX' hHi
    have ov : ∀ d, outVal (d :: s, k) = ((revVal (d :: s) : Nat) : Rat) * u := by
      intro d; simp only [outVal, List.length_cons]; rw [← hu]
      congr 1; exact t10_eq (by push_cast; omega)
    have oW : outVal ((q + 48) :: s, k) = ((revVal s * 10 + q : Nat) : Rat) * u := by
      rw [ov, hrv]
    have oU : q < 9 → outVal ((q + 48 + 1) :: s, k) = (((revVal s * 10 + q : Nat) : Rat) + 1) * u := by
      intro h9; rw [ov, revVal_cons]
      have : (q + 48 + 1 - 48 : Nat) = q + 1 := by omega
      rw [this]; push_cast; grind
    have h57 : isDigit 57 = true := by decide
    have oR : q = 9 → outVal (bumpUp (57 :: s) k) = (((revVal s * 10 + q : Nat) : Rat) + 1) * u := by
      intro h9
      rw [bumpUp_val (57 :: s) k (by simp) (allDig_cons h57 hs), ← hu, revVal_cons]
      simp only [List.length_cons]
      rw [t10_eq (show k + 1 - ((s.length + 1 : Nat) : Int) = k - s.length by push_cast; omega)]
      push_cast; rw [h9]; grind
    have lR := bumpUp_ok (57 :: s) k (by simp) (allDig_cons h57 hs)
    simp only [List.length_cons] at lR
    -- an accepted result: the same in the mode 0 run
    have fin : ∀ r : List Nat × Int, AllDig r.1 → r.1.length ≤ s.length + 1 →
        InIv X lo hi ev (outVal r) →
        ∃ r', some r = some r' ∧ AllDig r'.1 ∧
          ((some r = some r' ∧ InIv X lo hi ev (outVal r') ∧ NoShortV X lo hi ev (r'.1.length - 1) ∧
              ((i : Int) ≤ ilim → (r'.1.length : Int) ≤ ilim)) ∨
            ((i : Int) ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r')) :=
      fun r h1 h2 h3 => ⟨r, rfl, h1, Or.inl ⟨rfl, h3, noShortV_mono hns (by omega), fun _ => by omega⟩⟩
    have finW : InIv X lo hi ev (((revVal s * 10 + q : Nat) : Rat) * u) →
        ∃ r', some ((q + 48) :: s, k) = some r' ∧ AllDig r'.1 ∧
          ((some ((q + 48) :: s, k) = some r' ∧ InIv X lo hi ev (outVal r') ∧
              NoShortV X lo hi ev (r'.1.length - 1) ∧ ((i : Int) ≤ ilim → (r'.1.length : Int) ≤ ilim)) ∨
            ((i : Int) ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r')) := fun h =>
      fin _ hs' (by simp) (by rw [oW]; exact h)
    have finU : q < 9 → InIv X lo hi ev ((((revVal s * 10 + q : Nat) : Rat) + 1) * u) →
        ∃ r', some ((q + 48 + 1) :: s, k) = some r' ∧ AllDig r'.1 ∧
          ((some ((q + 48 + 1) :: s, k) = some r' ∧ InIv X lo hi ev (outVal r') ∧
              NoShortV X lo hi ev (r'.1.length - 1) ∧ ((i : Int) ≤ ilim → (r'.1.length : Int) ≤ ilim)) ∨
            ((i : Int) ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r')) := fun h9 h =>
      fin _ (allDig_cons (by simp [isDigit]; omega) hs) (by simp) (by rw [oU h9]; exact h)
    have finR : q = 9 → InIv X lo hi ev ((((revVal s * 10 + q : Nat) : Rat) + 1) * u) →
        ∃ r', some (bumpUp (57 :: s) k) = some r' ∧ AllDig r'.1 ∧
          ((some (bumpUp (57 :: s) k) = some r' ∧ InIv X lo hi ev (outVal r') ∧
              NoShortV X lo hi ev (r'.1.length - 1) ∧ ((i : Int) ≤ ilim → (r'.1.length : Int) ≤ ilim)) ∨
            ((i : Int) ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r')) := fun h9 h =>
      fin _ lR.1 lR.2 (by rw [oR h9]; exact h)
    have hdl := diffValue_proven S mhi hS hmhi
    by_cases hemp : b1.x = []
    · have hj : cmp b1 mlo < 0 := cmp_empty hemp hmlo
      have hz : b1.isZero = true := by simp [Bigint.isZero, Bigint.x0, Bigint.wds, hemp]
      have hj1 : (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) ≠ 0 := by
        split
        · decide
        · rename_i hsg
          have : mhi.val ≤ S.val := by
            apply Nat.not_lt.1; intro c; exact hsg (hdl.2.2 c)
          exact Int.ne_of_lt (cmp_empty hemp (diff_normal hS hmhi this))
      have hW : InIv X lo hi ev (((revVal s * 10 + q : Nat) : Rat) * u) := hWin.2 (Or.inl (by
        have : b1.val = 0 := by unfold Bigint.val; rw [hemp]; rfl
        omega))
      generalize (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 at hj1 ⊢
      generalize cmp b1 mlo = j at hj ⊢
      have c1 : ¬ (j1 == 0 && ev) = true := by simp; intro h; exact absurd h hj1
      have c2 : (decide (j < 0) || (j == 0 && ev)) = true := by simp [hj]
      simp only [if_neg c1, if_pos c2, if_pos hz]
      exact finW hW
    · have hb1n : Normal b1 := ⟨hl1, hemp, by
        rcases ht1 with h | h
        · left; have := List.length_pos_iff.2 hemp; unfold Bigint.wds at *; omega
        · right; exact h⟩
      obtain ⟨j_lt, j_eq, j_gt⟩ := cmpSpec_proven b1 mlo hb1n hmlo
      have hJ1 : ∀ j1 : Int, (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 →
          (0 < j1 ↔ S.val < mhi.val + b1.val) ∧ (j1 = 0 ↔ S.val = mhi.val + b1.val) := by
        intro j1 hj1
        subst hj1
        split
        · rename_i hsg
          have := hdl.2.1 hsg
          refine ⟨⟨fun _ => by omega, fun _ => by decide⟩, ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
        · rename_i hsg
          have hle : mhi.val ≤ S.val := by
            apply Nat.not_lt.1; intro c; exact hsg (hdl.2.2 c)
          obtain ⟨d1, d2, d3⟩ := cmpSpec_proven b1 (diff S mhi) hb1n (diff_normal hS hmhi hle)
          have hdv : (diff S mhi).val = S.val - mhi.val := by
            have := hdl.1; rw [Nat.min_eq_right hle, Nat.max_eq_left hle] at this; omega
          rw [hdv] at d1 d2 d3
          exact ⟨⟨fun h => by have := d3.1 h; omega, fun h => d3.2 (by omega)⟩,
            ⟨fun h => by have := d2.1 h; omega, fun h => d2.2 (by omega)⟩⟩
      obtain ⟨j1_gt, j1_eq⟩ := hJ1 _ rfl
      generalize (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 at j1_gt j1_eq ⊢
      generalize cmp b1 mlo = j at j_lt j_eq j_gt ⊢
      by_cases c1 : (j1 == 0 && ev) = true
      · -- `j1 == 0` with even: the round-up is the upper endpoint
        simp only [if_pos c1]
        simp only [Bool.and_eq_true, beq_iff_eq] at c1
        have hU := hUin.2 (Or.inr ⟨j1_eq.1 c1.1, c1.2⟩)
        by_cases h9 : (q + 48 == 57) = true
        · simp only [if_pos h9]; exact finR (by simp at h9; omega) hU
        · simp only [if_neg h9]
          have h9' : q < 9 := by simp at h9; omega
          by_cases hj : 0 < j
          · simp only [if_pos hj]; exact finU h9' hU
          · simp only [if_neg hj]
            apply finW; apply hWin.2
            rcases Int.lt_or_eq_of_le (Int.not_lt.1 hj) with h | h
            · left; exact j_lt.1 h
            · right; exact ⟨j_eq.1 h, c1.2⟩
      · simp only [if_neg c1]
        by_cases c2 : (decide (j < 0) || (j == 0 && ev)) = true
        · -- the truncation is inside
          simp only [if_pos c2]
          have hW : InIv X lo hi ev (((revVal s * 10 + q : Nat) : Rat) * u) := by
            apply hWin.2
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at c2
            rcases c2 with h | ⟨h, he⟩
            · left; exact j_lt.1 h
            · right; exact ⟨j_eq.1 h, he⟩
          by_cases hz : b1.isZero = true
          · simp only [if_pos hz]; exact finW hW
          · simp only [if_neg hz]
            by_cases hj1 : 0 < j1
            · simp only [if_pos hj1]
              have hU := hUin.2 (Or.inl (j1_gt.1 hj1))
              by_cases c3 : (decide (0 < cmp (lshift b1 1) S) ||
                  (cmp (lshift b1 1) S == 0 && (q + 48) % 2 == 1)) = true
              · simp only [if_pos c3]
                by_cases h9 : (q + 48 == 57) = true
                · simp only [if_pos h9]; exact finR (by simp at h9; omega) hU
                · simp only [if_neg h9]; exact finU (by simp at h9; omega) hU
              · simp only [if_neg c3]; exact finW hW
            · simp only [if_neg hj1]; exact finW hW
        · simp only [if_neg c2]
          by_cases hj1 : 0 < j1
          · simp only [if_pos hj1]
            have hU := hUin.2 (Or.inl (j1_gt.1 hj1))
            by_cases h9 : (q + 48 == 57) = true
            · simp only [if_pos h9]; exact finR (by simp at h9; omega) hU
            · simp only [if_neg h9]; exact finU (by simp at h9; omega) hU
          · -- neither is inside
            simp only [if_neg hj1]
            simp only [Bool.and_eq_true, beq_iff_eq, not_and] at c1
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
              not_and] at c2
            have nW : ¬ InIv X lo hi ev (((revVal s * 10 + q : Nat) : Rat) * u) := by
              rw [hWin]; intro h
              rcases h with h | ⟨h, he⟩
              · exact c2.1 (j_lt.2 h)
              · exact c2.2 (j_eq.2 h) he
            have nU : ¬ InIv X lo hi ev ((((revVal s * 10 + q : Nat) : Rat) + 1) * u) := by
              rw [hUin]; intro h
              rcases h with h | ⟨h, he⟩
              · exact hj1 (j1_gt.2 h)
              · exact c1 (j1_eq.2 h) he
            have hge : mlo.val ≤ b1.val := by
              apply Nat.not_lt.1; intro h; exact c2.1 (j_lt.2 h)
            have hρ0 : (0 : Rat) ≤ (b1.val : Rat) / (S.val : Rat) := by
              rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hSR))
            have hρ1 : (b1.val : Rat) / (S.val : Rat) < 1 := by
              rw [Rat.div_lt_iff hSR, Rat.one_mul]; exact_mod_cast hB1
            have hu' : u = (10 : Rat) ^ (k + 1 - ((s.length + 1 : Nat) : Int)) := by
              rw [← hu]; exact t10_eq (by push_cast; omega)
            have hX'' := hX'
            rw [hu'] at nW nU hX''
            have hns' := noShort_step hlo hhi hρ0 hρ1 hX'' hK nW nU
            have hm1 : ((i : Int) == -1) = false := by simp only [beq_eq_false_iff_ne]; omega
            simp only [hm1, Bool.false_eq_true, ↓reduceIte]
            by_cases hil : ((i : Int) == ilim) = true
            · -- the round-off of dtoa.c:2768-2787
              simp only [if_pos hil]
              have hil' : (i : Int) = ilim := by simpa using hil
              have hnz : b1.val ≠ 0 := by omega
              have hb2n := lshift_normal hb1n 1
              have hb2v : (lshift b1 1).val = 2 * b1.val := by
                rw [lshiftValue_proven _ _ hl1]; omega
              obtain ⟨c1', c2', c3'⟩ := cmpSpec_proven (lshift b1 1) S hb2n hS
              rw [hb2v] at c1' c2' c3'
              obtain ⟨hup, hdn⟩ := rhe_step (revVal ((q + 48) :: s) : Int) b1.val S.val hSpos hB1
              have hpar : ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1 ↔ (q + 48) % 2 = 1 := by
                rw [hrv]; omega
              have hT : X * (10 : Rat) ^ (ilim - 1 - k) =
                  (((revVal ((q + 48) :: s) : Nat) : Int) : Rat) + (b1.val : Rat) / (S.val : Rat) := by
                rw [hX', hrv, ← hu]
                have : (10 : Rat) ^ (k - (s.length : Int)) * (10 : Rat) ^ (ilim - 1 - k) = 1 := by
                  rw [← t10_add, show k - (s.length : Int) + (ilim - 1 - k) = 0 by omega]; rfl
                rw [Rat.mul_assoc, this, Rat.mul_one]; push_cast; rfl
              have hlen : k + 1 - (((q + 48) :: s).length : Int) = k + 1 - ilim := by simp; omega
              have hnsI : NoShortV X lo hi ev ilim.toNat := by
                rw [show ilim.toNat = s.length + 1 by omega]; exact hns'
              have hl'' : ((((q + 48) :: s).length : Nat) : Int) ≤ ilim := by simp; omega
              by_cases c3 : (decide (0 < cmp (lshift b1 1) S) ||
                  (cmp (lshift b1 1) S == 0 && (q + 48) % 2 == 1)) = true
              · simp only [if_pos c3]
                have hc' : S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧
                    ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1) := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at c3
                  rcases c3 with hc | ⟨hc, hd⟩
                  · left; exact c3'.1 hc
                  · right; exact ⟨c2'.1 hc, hpar.2 hd⟩
                refine ⟨_, rfl, (bumpUp_ok _ k (by simp) hs').1, Or.inr ⟨by omega, hnsI,
                  bumpUp_head _ _ (ge48_of_allDig hs'), shape_bump hl'', (revVal ((q + 48) :: s) : Int) + 1, ?_, ?_⟩⟩
                · rw [bumpUp_val _ k (by simp) hs', hlen]; push_cast; rfl
                · rw [hT]; exact hup hc'
              · simp only [if_neg c3]
                have hc' : ¬ (S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧
                    ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1)) := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
                    not_and] at c3
                  intro h
                  rcases h with h | ⟨h1, h2⟩
                  · exact c3.1 (c3'.2 h)
                  · exact c3.2 (c2'.2 h1) (hpar.1 h2)
                refine ⟨_, rfl, (strip_ok _ hs').1, Or.inr ⟨by omega, hnsI,
                  strip_head _, shape_strip hl'', (revVal ((q + 48) :: s) : Int), ?_, ?_⟩⟩
                · rw [strip_val]; simp only [outVal]; rw [hlen]; push_cast; rfl
                · rw [hT]; exact hdn hc'
            · -- one more digit
              simp only [if_neg hil]
              have hil' : (i : Int) ≠ ilim := by simpa using hil
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
                rcases n with _ | n'
                · simp at hn; omega
                · exact ⟨n', rfl⟩
              obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
              have hu10 : u = 10 * (10 : Rat) ^ (k - ((q + 48) :: s).length) := by
                rw [← hu, List.length_cons, t10_succ (k - s.length)]
                exact congrArg _ (t10_eq (by push_cast; omega))
              obtain ⟨r, hr, hd, hor⟩ := ih n' (i + 1) (multadd b1 10 0) (multadd mlo 10 0) (multadd mhi 10 0)
                ((q + 48) :: s) (by omega) (by simp; omega) sl st (by rw [multadd_val]; omega)
                (multadd_normal hmlo (by decide) (by decide)) (multadd_normal hmhi (by decide) (by decide)) hs'
                (by rw [hX', hu10, multadd_val, hrv]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
                (by rw [hLo, hu10, multadd_val]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
                (by rw [hHi, hu10, multadd_val]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
                (by rw [multadd_val]; rw [Nat.pow_succ] at hn; grind)
                (by simp only [List.length_cons]; exact hns')
              refine ⟨r, hr, hd, ?_⟩
              rcases hor with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2, h3, fun h => h4 (by push_cast; omega)⟩
              · exact Or.inr ⟨by push_cast at h1; omega, h2, h3⟩

open Dt in
/-- `loop_entry` for any `ilim`: the loop entered with `b / S * 10 ** k = X`, the two half gaps,
`10 ** k <= X` and `X < 2 ** 54 * hi <= 2 ** 55 * lo` (dtoa.c:2686). -/
theorem loop_entryG {S b mlo mhi : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ev : Bool) {X lo hi : Rat} (hlo : 0 < lo) (hhi : 0 < hi) (k : Int) (hK : (10 : Rat) ^ k ≤ X)
    (hb : Normal b) (hbS : b.val < 10 * S.val) (hmlo : Normal mlo) (hmhi : Normal mhi)
    (hX : X = (b.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hL : lo = (mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hH : hi = (mhi.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hXhi : X < ((2 ^ 54 : Nat) : Rat) * hi) (hlohi : hi ≤ 2 * lo) (hXlo : lo < X) (ilim : Int) :
    ∃ r, shortestDigitsG S ev ilim 40 1 b mlo mhi [] k = some r ∧ AllDig r.1 ∧
      ((shortestDigitsG S ev (-1) 40 1 b mlo mhi [] k = some r ∧
          InIv X lo hi ev (outVal r) ∧ NoShortV X lo hi ev (r.1.length - 1) ∧
          (1 ≤ ilim → (r.1.length : Int) ≤ ilim)) ∨
        (1 ≤ ilim ∧ NoShortV X lo hi ev ilim.toNat ∧ RoundOff X k ilim r)) := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  have hSR : (0 : Rat) < (S.val : Rat) := by exact_mod_cast hSpos
  have hp := t10_pos k
  have h17 : S.val ≤ mlo.val * 10 ^ 17 := by
    have a1 : (10 : Rat) ^ k < ((10 ^ 17 : Nat) : Rat) * lo := by
      have : ((2 ^ 54 : Nat) : Rat) * hi ≤ ((2 ^ 54 : Nat) : Rat) * (2 * lo) :=
        Rat.mul_le_mul_of_nonneg_left hlohi (by decide)
      have : ((2 ^ 54 : Nat) : Rat) * (2 * lo) ≤ ((10 ^ 17 : Nat) : Rat) * lo := by
        rw [← Rat.mul_assoc]
        exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ 54 * 2 ≤ 10 ^ 17 by decide)) (Rat.le_of_lt hlo)
      grind
    rw [hL] at a1
    have e : ((10 ^ 17 : Nat) : Rat) * ((mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k) =
        ((mlo.val * 10 ^ 17 : Nat) : Rat) / (S.val : Rat) * (10 : Rat) ^ k := by
      push_cast; rw [Rat.div_def, Rat.div_def]; grind
    rw [e] at a1
    have a2 : (S.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k < ((mlo.val * 10 ^ 17 : Nat) : Rat) / (S.val : Rat) * (10 : Rat) ^ k := by
      rw [Rat.div_def (S.val : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR), Rat.one_mul]; exact a1
    have := (divmul_lt hSR hp).1 a2
    have := Rat.natCast_lt_natCast.1 this
    omega
  have hns0 : NoShortV X lo hi ev ([] : List Nat).length := by
    intro M e hM hv
    have hM0 : M = 0 := by simpa using hM
    subst hM0
    obtain ⟨hL', -⟩ := hv
    simp at hL'
    grind
  obtain ⟨r, hr, hd, hor⟩ := shortestDigitsG_val hS h27 h28 ev hlo hhi k hK ilim 40 17 1 b mlo mhi []
    (by omega) rfl hb.limbs (by rcases hb.top with h | h <;> omega) hbS hmlo hmhi (fun c hc => by simp at hc)
    (by simp [revVal]; rw [Rat.zero_add]; exact hX) (by simpa using hL) (by simpa using hH) h17 hns0
  refine ⟨r, hr, hd, ?_⟩
  rcases hor with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3, fun h => h4 (by push_cast; omega)⟩
  · exact Or.inr ⟨by push_cast at h1; omega, h2, h3⟩

open Dt D2 in
/-- `dtoaBigLR_val` in modes 4 and 5 (dtoa.c:2543-2787 with `leftright` and `ilim >= 1` after the
`k_check` fix-up of :2631-2642, so no fcvt exit): the loop runs from the same state as in mode 0
(`ilim = -1`), and either returns what the mode 0 run returns, with at most `ilim` digits, or
rounds off at `ilim` digits with no string of `ilim` digits or fewer in the interval. -/
theorem dtoaBigLR4_val (u : F64) (m : Nat) (hm : m = 4 ∨ m = 5) (b0 : Bigint) (be : Int) (bbits : Nat)
    (denorm kc : Bool) (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024) (hil01 : m = 4 → 1 ≤ ilim0 ∧ 1 ≤ ilim1)
    {X lo hi : Rat}
    (hI : ∀ i0 : Int, (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
        else 1 + (P : Int) - bbits) = i0 →
      1 ≤ i0 ∧ hi = pw (be - i0) ∧
      ∀ sc : Bool, (word1 u == 0 && (word0 u &&& Bndry_mask) == 0 &&
          (word0 u &&& (Exp_mask &&& 0xffefffff)) != 0) = sc →
        lo = pw (be - i0 - (if sc = true then 1 else 0)))
    (hsc : ((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) = pw be * (10 : Rat) ^ (-k0))
    (hX : X = (b0.val : Rat) * pw be)
    (hK1 : X < (10 : Rat) ^ (k0 + 1)) (hK0 : (10 : Rat) ^ (k0 - 1) ≤ X)
    (hKc : kc = false → (10 : Rat) ^ k0 ≤ X)
    (hXhi : X < ((2 ^ 54 : Nat) : Rat) * hi) (hlohi : hi ≤ 2 * lo) (hXlo : lo < X) :
    ∃ (r : List Nat × Int) (kk ilim : Int),
      dtoaBigG u m true b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 nd = some r ∧ AllDig r.1 ∧
      ((kk = k0 ∧ ilim = ilim0) ∨ (kk = k0 - 1 ∧ ilim = ilim1)) ∧
      (10 : Rat) ^ kk ≤ X ∧ X < (10 : Rat) ^ (kk + 1) ∧
      ((dtoaBigG u 0 true b0 be bbits denorm kc b20 s20 b5 s5 k0 (-1) (-1) 0 = some r ∧
          InIv X lo hi (word1 u % 2 == 0) (outVal r) ∧
          NoShortV X lo hi (word1 u % 2 == 0) (r.1.length - 1) ∧ (r.1.length : Int) ≤ ilim) ∨
        (NoShortV X lo hi (word1 u % 2 == 0) ilim.toNat ∧ 1 ≤ ilim ∧ RoundOff X kk ilim r) ∨
        (m = 5 ∧ ilim ≤ 0 ∧ ((r.1 = [] ∧ r.2 = -1 - nd) ∨ r = ([49], kk + 1)) ∧ HeadOK r.1 ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - ilim) ∧
          IsRoundHalfEven (X * (10 : Rat) ^ (ilim - 1 - kk)) M)) := by
  have e2 : (m != 1 && word1 u % 2 == 0) = (word1 u % 2 == 0) := by rcases hm with rfl | rfl <;> rfl
  unfold dtoaBigG
  simp only [e2, Bool.or_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_false, Nat.sub_self,
    bne_self_eq_false, show ((0 : Nat) != 1) = true from rfl,
    show ((0 : Nat) == 3 || (0 : Nat) == 5) = false from rfl]
  have hfm : (m == 3 || m == 5) = decide (m = 5) := by rcases hm with rfl | rfl <;> rfl
  rw [hfm]
  generalize hI0 : (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
    else 1 + (P : Int) - bbits) = i0
  obtain ⟨hi01, hhi, hlo⟩ := hI i0 hI0
  generalize hSC : (word1 u == 0 && (word0 u &&& Bndry_mask) == 0 &&
    (word0 u &&& (Exp_mask &&& 0xffefffff)) != 0) = sc
  have hlo' := hlo sc hSC
  clear hlo hI hI0 hSC
  have hlo0 : 0 < lo := by rw [hlo']; exact pw_pos _
  have hhi0 : 0 < hi := by rw [hhi]; exact pw_pos _
  have hT : ∀ T : Int × Int × Int, (if (decide (0 < b20) && decide (0 < s20 + i0)) = true then
        (b20 + i0 - min b20 (s20 + i0), b20 - min b20 (s20 + i0), s20 + i0 - min b20 (s20 + i0))
        else (b20 + i0, b20, s20 + i0)) = T →
      0 ≤ T.1 ∧ 0 ≤ T.2.1 ∧ 0 ≤ T.2.2 ∧ T.1 - T.2.2 = b20 - s20 ∧ T.2.1 - T.2.2 = b20 - s20 - i0 := by
    intro T h; subst h; split <;> simp <;> omega
  generalize hTT : (if (decide (0 < b20) && decide (0 < s20 + i0)) = true then
        (b20 + i0 - min b20 (s20 + i0), b20 - min b20 (s20 + i0), s20 + i0 - min b20 (s20 + i0))
        else (b20 + i0, b20, s20 + i0)) = T
  obtain ⟨t1, t2, t3, t4, t5⟩ := hT T hTT
  obtain ⟨b22, m21, s22⟩ := T
  simp only at t1 t2 t3 t4 t5
  clear hTT hT
  have hBMf : ∀ BM : Bigint × Bigint, (if 0 < b5 then
      ((if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).fst,
        (if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).snd)
      else (b0, i2b 1)) = BM →
      Normal BM.1 ∧ BM.1.val = b0.val * 5 ^ b5 ∧ Normal BM.2 ∧ BM.2.val = 5 ^ b5 := by
    intro BM h; subst h
    split
    · rename_i h5
      simp only [h5, ↓reduceIte]
      have hp5 := pow5multValue_proven (i2b 1) b5 hb5
      rw [i2b1_val, Nat.one_mul] at hp5
      refine ⟨mult_normal (pow5mult_normal i2b1_normal hb5) hb0, ?_, pow5mult_normal i2b1_normal hb5, hp5⟩
      rw [multValue_proven, hp5, Nat.mul_comm]
    · rename_i h5
      have : b5 = 0 := by omega
      subst this
      exact ⟨hb0, by simp, i2b1_normal, by simp [i2b1_val]⟩
  generalize hBM : (if 0 < b5 then
      ((if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).fst,
        (if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).snd)
      else (b0, i2b 1)) = BM
  obtain ⟨hb1n, hb1v, hm1n, hm1v⟩ := hBMf BM hBM
  obtain ⟨b1, mhi1⟩ := BM
  simp only at hb1n hb1v hm1n hm1v
  clear hBM hBMf
  have hBSf : ∀ BS : Int × Int, (if sc = true then (b22 + 1, s22 + 1) else (b22, s22)) = BS →
      0 ≤ BS.1 ∧ 0 ≤ BS.2 ∧ BS.1 - BS.2 = b22 - s22 ∧ BS.2 = s22 + (if sc = true then 1 else 0) := by
    intro BS h; subst h; cases sc <;> simp <;> omega
  generalize hBS : (if sc = true then (b22 + 1, s22 + 1) else (b22, s22)) = BS
  obtain ⟨u1, u2, u3, u4⟩ := hBSf BS hBS
  obtain ⟨b23, s23⟩ := BS
  simp only at u1 u2 u3 u4
  clear hBS hBSf
  obtain ⟨hS1n, h27, h28, hS1v⟩ := S_norm s5 (by omega) s23 u2
  generalize (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) = S1 at hS1n h27 h28 hS1v ⊢
  generalize dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 = D at hS1v ⊢
  have hb2n : Normal (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) := by
    split
    · exact lshift_normal hb1n _
    · exact hb1n
  have hb2v : (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1).val =
      b1.val * 2 ^ (b23 + (D : Int)).toNat := by
    split
    · exact lshiftValue_proven _ _ hb1n.limbs
    · rename_i h; rw [show (b23 + (D : Int)).toNat = 0 by omega]; simp
  generalize (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) = b2 at hb2n hb2v ⊢
  have hSpos : 0 < S1.val := by rw [hS1v]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  have hSR : (0 : Rat) < (S1.val : Rat) := by exact_mod_cast hSpos
  have h5pos : 0 < 5 ^ s5 := Nat.pow_pos (by decide)
  have hp10 := DF.t10_pos k0
  -- `b2 / S1 = X / 10 ** k0`
  have hX2 : (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 = X := by
    rw [hb2v, hS1v, hb1v, ratio2 _ _ _ _ (by omega) (by omega) h5pos,
      show b23 + (D : Int) - (s23 + (D : Int)) = b20 - s20 by omega, hX]
    have e : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) =
        (b0.val : Rat) * (((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat)) := by
      push_cast; rw [Rat.div_def, Rat.div_def]; grind
    rw [e, hsc]
    have : (10 : Rat) ^ (-k0) * (10 : Rat) ^ k0 = 1 := by rw [← DF.t10_add, show -k0 + k0 = (0 : Int) by omega]; simp
    grind
  have hb2lt : b2.val < 10 * S1.val := by
    have a1 : (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 < ((10 * S1.val : Nat) : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 := by
      rw [hX2]
      have e : ((10 * S1.val : Nat) : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 = (10 : Rat) ^ (k0 + 1) := by
        have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
        rw [DF.t10_add, DF.t10_one]; push_cast
        rw [Rat.div_def]; grind
      rw [e]; exact hK1
    exact Rat.natCast_lt_natCast.1 ((divmul_lt hSR hp10).1 a1)
  -- the `k_check` fix-up
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, multadd mhi1 10 0, k0 - 1, ilim1)
        else (b2, mhi1, k0, ilim0)) = Q →
      Normal Q.1 ∧ Q.1.val < 10 * S1.val ∧ Normal Q.2.1 ∧
      (Q.1.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ Q.2.2.1 = X ∧
      (Q.2.1.val : Rat) * (10 : Rat) ^ Q.2.2.1 = (mhi1.val : Rat) * (10 : Rat) ^ k0 ∧
      (10 : Rat) ^ Q.2.2.1 ≤ X ∧ X < (10 : Rat) ^ (Q.2.2.1 + 1) ∧
      ((Q.2.2.1 = k0 ∧ Q.2.2.2 = ilim0) ∨ (Q.2.2.1 = k0 - 1 ∧ Q.2.2.2 = ilim1)) := by
    intro Q hQ; subst hQ
    obtain ⟨c1, c2, c3⟩ := cmpSpec_proven b2 S1 hb2n hS1n
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt := c1.1 h.2
      refine ⟨multadd_normal hb2n (by decide) (by decide), by rw [multadd_val]; omega,
        multadd_normal hm1n (by decide) (by decide), ?_, ?_, hK0, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · rw [multadd_val, ← hX2, DF.t10_succ k0]; push_cast; rw [Rat.div_def, Rat.div_def]; grind
      · rw [multadd_val, DF.t10_succ k0]; push_cast; grind
      · rw [show k0 - 1 + 1 = k0 by omega, ← hX2]
        have := (divmul_lt hSR hp10).2 (show (b2.val : Rat) < (S1.val : Rat) by exact_mod_cast hlt)
        rw [Rat.div_def (S1.val : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR), Rat.one_mul] at this
        exact this
    · rename_i h
      refine ⟨hb2n, hb2lt, hm1n, hX2, rfl, ?_, hK1, Or.inl ⟨rfl, rfl⟩⟩
      cases hkc : kc
      · exact hKc hkc
      · rw [hkc] at h
        simp only [Bool.true_and, decide_eq_true_eq] at h
        have hge : S1.val ≤ b2.val := by
          apply Nat.not_lt.1; intro c; exact h (c1.2 c)
        rw [← hX2]
        have : (S1.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 ≤ (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 := by
          rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc]
          exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hge)
            (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 hSR) hp10))
        rw [Rat.div_def (S1.val : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR), Rat.one_mul] at this
        exact this
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, multadd mhi1 10 0, k0 - 1, ilim1)
        else (b2, mhi1, k0, ilim0)) = Q
  have hQ0 : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, multadd mhi1 10 0, k0 - 1, (-1 : Int))
        else (b2, mhi1, k0, -1)) = (Q.1, Q.2.1, Q.2.2.1, -1) := by rw [← hQQ]; split <;> rfl
  rw [hQ0]
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ Q hQQ
  obtain ⟨b3, mhi2, k, ilim⟩ := Q
  simp only at q1 q2 q3 q4 q5 q6 q7 q8 ⊢
  by_cases hneg : ilim ≤ 0
  · -- the fcvt branch of dtoa.c:2645-2663, mode 5 only
    have hm5 : m = 5 := by
      rcases hm with h | h
      · have := hil01 h; rcases q8 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      · exact h
    subst hm5
    simp only [hneg, decide_true, Bool.true_and, show decide ((5 : Nat) = 5) = true from rfl, Bool.and_true,
      ↓reduceIte]
    have hSpos' := hSpos
    have eX : X * (10 : Rat) ^ (ilim - 1 - k) = (b3.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ (ilim - 1) := by
      rw [← q4, Rat.mul_assoc, ← DF.t10_add, show k + (ilim - 1 - k) = ilim - 1 by omega]
    by_cases hn : ilim < 0
    · simp only [hn, decide_true, ↓reduceIte]
      refine ⟨_, k, ilim, rfl, fun c hc => by simp at hc, q8, q6, q7, Or.inr (Or.inr ⟨trivial, hneg, Or.inl ⟨rfl, rfl⟩, headOK_nil, 0, ?_, ?_⟩)⟩
      · rw [DF.outVal_nil]; simp
      · rw [eX]; exact DF.fcvt_neg b3.val S1.val hSpos q2 hn
    · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : ilim = 0 := by omega
      subst h0
      obtain ⟨c1, c2, c3⟩ := cmpSpec_proven b3 (multadd S1 5 0) q1 (multadd_normal hS1n (by decide) (by decide))
      rw [multadd_val] at c1 c2 c3
      obtain ⟨z0, z1⟩ := DF.fcvt_zero b3.val S1.val hSpos q2
      by_cases hc : cmp b3 (multadd S1 5 0) ≤ 0
      · have hc' : b3.val ≤ 5 * S1.val := by
          rcases Int.lt_or_eq_of_le hc with h | h
          · have := c1.1 h; omega
          · have := c2.1 h; omega
        simp only [hc, ↓reduceIte]
        refine ⟨_, k, 0, rfl, fun c hc => by simp at hc, q8, q6, q7, Or.inr (Or.inr ⟨trivial, hneg, Or.inl ⟨rfl, rfl⟩, headOK_nil, 0, ?_, ?_⟩)⟩
        · rw [DF.outVal_nil]; simp
        · rw [eX]; exact z0 hc'
      · have hc' : ¬ b3.val ≤ 5 * S1.val := by
          intro h; apply hc
          rcases Nat.lt_or_eq_of_le h with h | h
          · exact Int.le_of_lt (c1.2 (by omega))
          · exact Int.le_of_eq (c2.2 (by omega))
        simp only [hc, ↓reduceIte]
        refine ⟨_, k, 0, rfl, fun c hc => by simp at hc; subst hc; decide, q8, q6, q7,
          Or.inr (Or.inr ⟨trivial, hneg, Or.inr rfl, headOK_one, 1, ?_, ?_⟩)⟩
        · rw [DF.outVal_one]; simp
        · rw [eX]; exact z1 hc'
  · have hil : 1 ≤ ilim := by omega
    have hg : decide (ilim ≤ 0) = false := by simp only [decide_eq_false_iff_not]; omega
    simp only [hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    clear hQQ hQ
    have hm3n : Normal (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2) := by
      split
      · exact lshift_normal q3 _
      · exact q3
    have hm3v : (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2).val =
        mhi2.val * 2 ^ (m21 + (D : Int)).toNat := by
      split
      · exact lshiftValue_proven _ _ q3.limbs
      · rename_i h; rw [show (m21 + (D : Int)).toNat = 0 by omega]; simp
    generalize (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2) = mhi3 at hm3n hm3v ⊢
    have hm4n : Normal (if sc = true then lshift mhi3 1 else mhi3) := by
      split
      · exact lshift_normal hm3n _
      · exact hm3n
    have hm4v : (if sc = true then lshift mhi3 1 else mhi3).val = mhi3.val * 2 ^ (if sc = true then 1 else 0) := by
      split
      · exact lshiftValue_proven _ _ hm3n.limbs
      · simp
    generalize (if sc = true then lshift mhi3 1 else mhi3) = mhi4 at hm4n hm4v ⊢
    -- `mlo / S1 * 10 ** k` is the half gap below, `mhi / S1 * 10 ** k` the one above
    have hpw : pw (m21 - s23) = pw (b20 - s20) * pw (-i0 - (if sc = true then 1 else 0)) := by
      rw [← pw_add]; congr 1; omega
    have hLv : lo = (mhi3.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k := by
      rw [hm3v, hS1v, ratio2 _ _ _ _ (by omega) (by omega) h5pos,
        show m21 + (D : Int) - (s23 + (D : Int)) = m21 - s23 by omega, hpw, hlo']
      have e : (mhi2.val : Rat) * (pw (b20 - s20) * pw (-i0 - (if sc = true then 1 else 0))) /
          ((5 ^ s5 : Nat) : Rat) * (10 : Rat) ^ k =
          ((mhi2.val : Rat) * (10 : Rat) ^ k) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) *
            pw (-i0 - (if sc = true then 1 else 0)) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [e, q5, hm1v]
      have e2 : ((5 ^ b5 : Nat) : Rat) * (10 : Rat) ^ k0 * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) =
          (((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat)) * (10 : Rat) ^ k0 := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [e2, hsc]
      have : (10 : Rat) ^ (-k0) * (10 : Rat) ^ k0 = 1 := by rw [← DF.t10_add, show -k0 + k0 = (0 : Int) by omega]; simp
      have e3 : pw (be - i0 - (if sc = true then 1 else 0)) = pw be * pw (-i0 - (if sc = true then 1 else 0)) := by
        rw [← pw_add]; congr 1; omega
      rw [e3]; grind
    have hHv : hi = (mhi4.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k := by
      rw [hm4v, hhi]
      have e : pw (be - i0) = pw (be - i0 - (if sc = true then 1 else 0)) * ((2 ^ (if sc = true then 1 else 0) : Nat) : Rat) := by
        cases sc
        · simp
        · simp only [↓reduceIte]; rw [pw_sub1 (be - i0)]; push_cast; grind
      rw [e, ← hlo', hLv]; push_cast; rw [Rat.div_def, Rat.div_def]; grind
    obtain ⟨r, hr, hd, hor⟩ := loop_entryG hS1n h27 h28 (word1 u % 2 == 0) hlo0 hhi0 k q6 q1 q2 hm3n hm4n
      q4.symm hLv hHv hXhi hlohi hXlo ilim
    rw [hr]
    refine ⟨r, k, ilim, rfl, hd, q8, q6, q7, ?_⟩
    rcases hor with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3, h4 hil⟩
    · exact Or.inr (Or.inl ⟨h2, hil, h3⟩)

/-! ## The small-integer loop with `ilim` -/

theorem smallInt_len (ds : F64) : ∀ (fuel i : Nat) (u : F64) (s : List Nat) (k : Int), 1 ≤ i →
    s.length ≤ (smallIntDigits ds (-1) fuel i u s k).1.length := by
  intro fuel
  induction fuel with
  | zero => intro i u s k _; exact Nat.le_refl _
  | succ f ih =>
    intro i u s k hi
    unfold smallIntDigits
    simp only
    have hm1 : ((i : Int) == -1) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hm1, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · exact Nat.le_trans (by simp) (ih (i + 1) _ _ k (by omega))

theorem smallInt_len1 (ds : F64) (fuel i : Nat) (u : F64) (s : List Nat) (k : Int) (hf : 1 ≤ fuel)
    (hi : 1 ≤ i) : s.length + 1 ≤ (smallIntDigits ds (-1) fuel i u s k).1.length := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  unfold smallIntDigits
  simp only
  have hm1 : ((i : Int) == -1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hm1, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · exact Nat.le_trans (by simp) (smallInt_len ds f (i + 1) _ _ k (by omega))

/-- The small-integer loop of dtoa.c:2510-2539 returns what the mode 0 run (`ilim = -1`)
returns whenever that run stops on a zero rest (within its fuel) with at most `ilim` digits:
the `i == ilim` test never fires before the rest is zero. -/
theorem smallInt_sim (ds : F64) (ilim : Int) : ∀ (fuel i : Nat) (u : F64) (s : List Nat) (k : Int),
    1 ≤ i → ((smallIntDigits ds (-1) fuel i u s k).1.length : Int) ≤ ilim →
    (smallIntDigits ds (-1) fuel i u s k).1.length < s.length + fuel → s.length + 1 = i →
    smallIntDigits ds ilim fuel i u s k = smallIntDigits ds (-1) fuel i u s k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ f ih =>
    intro i u s k hi hlen hfl hsi
    have hlen' := hlen
    have hfl' := hfl
    unfold smallIntDigits at hlen' hfl' ⊢
    simp only at hlen' hfl' ⊢
    have hm1 : ((i : Int) == -1) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hlen' hfl' ⊢
    by_cases hz : (F64.sub u (F64.mul (F64.ofInt (F64.div u ds).truncInt) ds)).isZero = true
    · simp only [if_pos hz]
    · simp only [if_neg hz] at hlen' hfl' ⊢
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · subst h0
        simp [smallIntDigits] at hfl'
      have hge := smallInt_len1 ds f (i + 1) (F64.mul (F64.sub u (F64.mul (F64.ofInt (F64.div u ds).truncInt) ds))
        (F64.ofInt 10)) ((48 + (F64.div u ds).truncInt.toNat) :: s) k h0 (by omega)
      simp only [List.length_cons] at hge hfl'
      have hne : ((i : Int) == ilim) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) _ _ k (by omega) hlen' (by simp only [List.length_cons]; omega) (by simp; omega)

theorem fin_inj {r r' : List Nat × Int} {sg sg' : Bool}
    (h : ({ digits := r.1.reverse, decpt := r.2 + 1, sign := sg } : DtoaOut) =
      { digits := r'.1.reverse, decpt := r'.2 + 1, sign := sg' }) : r = r' := by
  simp only [DtoaOut.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  have : r.1 = r'.1 := by simpa using congrArg List.reverse h1
  exact Prod.ext this (by omega)

/-! ## Modes 4 and 8 -/

/-- The tail of `_Py_dg_dtoa` from dtoa.c:2501 in the `leftright` modes 4 and 5: the
small-integer loop or the bignum path with `leftright = 1`. -/
def bigPathV45 (u' : F64) (mode : Nat) (b : Bigint) (be : Int) (bbits : Nat) (denorm k_check : Bool)
    (b2 s2 : Int) (b5 s5 : Nat) (k ilim ilim1 ndigits : Int) (sign : Bool) : Option DtoaOut :=
  let finish (r : List Nat × Int) : Option DtoaOut :=
    some { digits := r.1.reverse, decpt := r.2 + 1, sign }
  if 0 ≤ be && k ≤ Int_max then
    let ds' := tens k.toNat
    if ndigits < 0 && ilim ≤ 0 then
      if ilim < 0 || F64.le u' (F64.mul (F64.ofInt 5) ds') then
        finish ([], -1 - ndigits)
      else finish ([49], k + 1)
    else finish (smallIntDigits ds' ilim 40 1 u' [] k)
  else
    match dtoaBigG u' mode true b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits with
    | none => none
    | some r => finish r

/-- `ilim`, `ilim1`, `ndigits` of dtoa.c:2360 and the `switch` of :2362-2394. -/
def limits45 (mode : Nat) (ndigits0 k : Int) : Int × Int × Int :=
  if mode == 2 || mode == 4 then
    let n := if ndigits0 ≤ 0 then 1 else ndigits0
    (n, n, n)
  else if mode == 3 || mode == 5 then mode3Limits ndigits0 k
  else (-1, -1, 0)

open D2 in
/-- `_Py_dg_dtoa` in modes 4 and 5 (`leftright`), with the helpers of `dtoaV`; `try_quick` is
false in modes 8 and 9 (dtoa.c:2353-2357). -/
def dtoaV45 (dd : F64) (mode : Nat) (try_quick : Bool) (ndigits0 : Int) : Option DtoaOut :=
  let sign := word0 dd &&& Sign_bit != 0
  let u := if sign then setWord0 dd (word0 dd - Sign_bit) else dd
  if (word0 u &&& Exp_mask) == Exp_mask then
    let isInfBits := word1 u == 0 && (word0 u &&& 0xfffff) == 0
    some { digits := if isInfBits then [73, 110, 102, 105, 110, 105, 116, 121] else [78, 97, 78]
           decpt := 9999, sign }
  else if u.isZero then some { digits := [48], decpt := 1, sign }
  else
    let (b, be, bbits) := d2b u
    let (d2', i1, denorm) := tripOf u be bbits
    let (k, k_check) := kOf u d2' i1
    let (b2, s2, b5, s5) := scalesOf bbits i1 k
    let (ilim, ilim1, ndigits) := limits45 mode ndigits0 k
    let finish (r : List Nat × Int) : Option DtoaOut :=
      some { digits := r.1.reverse, decpt := r.2 + 1, sign }
    if try_quick && (0 ≤ ilim && ilim ≤ Quick_max) then
      match dtoaQuickG true u k ilim ilim1 ndigits k_check with
      | some r => finish r
      | none => bigPathV45 u mode b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits sign
    else bigPathV45 u mode b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits sign

theorem dtoa_eq4 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 4 nd = dtoaV45 dd 4 true nd := rfl
theorem dtoa_eq5 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 5 nd = dtoaV45 dd 5 true nd := rfl
/-- Mode 8 is mode 4 without the quick path (dtoa.c:2353-2357). -/
theorem dtoa_eq8 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 8 nd = dtoaV45 dd 4 false nd := rfl
/-- Mode 9 is mode 5 without the quick path (dtoa.c:2353-2357). -/
theorem dtoa_eq9 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 9 nd = dtoaV45 dd 5 false nd := rfl

/-- What mode 2 returns (`DtoaMode2Correct`), for a value `y = |x|` and a sign `sg`: between 1
and `n = max(ndigits, 1)` ASCII digits, the leading one not `0`, reading
`M * 10 ** (E + 1 - n)` with `E` the decimal exponent of `y` and `M` the integer nearest
`y * 10 ** (n - 1 - E)`, ties to even; and the last digit is not `0` (`NoTrailZero`). -/
def Mode2ResultV (sg : Bool) (y : Rat) (nd : Int) (out : DtoaOut) : Prop :=
  out.sign = sg ∧ (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧
    (out.digits.length : Int) ≤ max nd 1 ∧
    (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
    (∃ E M : Int, (10 : Rat) ^ E ≤ y ∧ y < (10 : Rat) ^ (E + 1) ∧
      IsRoundHalfEven (y * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
      digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1)) ∧
    NoTrailZero out

theorem mode2V_of_sig {y : Rat} {nd : Int} {r : List Nat × Int} (sg : Bool) (h : Sig y (max nd 1) r)
    (hH : HeadOK r.1) :
    Mode2ResultV sg y nd { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } := by
  obtain ⟨a, b, c, d, e, f⟩ := digits_sig sg h
  exact ⟨rfl, a, b, c, d, e, f, noTrail_of_head hH sg⟩

/-- The Steele & White quick loop in mode 4 (dtoa.c:2401-2471 with `leftright`,
`ilim = ilim1 = ndigits`), when it returns digits, returns mode 2's rounding (`Sig`), as the
non-`leftright` loop does in mode 2 (`quick2_sig`). -/
def QuickLRSig : Prop :=
  ∀ (x : F64), x.isFinite = true → x.sign = false → x.isZero = false →
    ∀ (k : Int) (kc : Bool),
      D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc) →
    ∀ (n : Int), 1 ≤ n → n ≤ 14 → ∀ r : List Nat × Int, dtoaQuickG true x k n n n kc = some r →
      Sig x.toRat n r ∧ HeadOK r.1

open D2 Dt Dk in
/-- Modes 4 and 8, every path (dtoa.c:2197-2814 with `mode = 4`, `leftright = 1`,
`ilim = ilim1 = max(ndigits, 1)`): next to the mode 0 run on the same `x`, the result is the
mode 0 result when that one has at most `n = max(ndigits, 1)` digits, else mode 2's rounding;
with the quick path (`tq`, mode 4) and `n <= 14`, the quick path may also return mode 2's
rounding when the mode 0 result is short. -/
theorem mode4_core (tq : Bool) (hQ : tq = true → QuickLRSig) (x0 : F64) (hx0 : x0.isFinite = true)
    (hz0 : x0.isZero = false) (nd : Int) :
    ∃ (r0 : List Nat × Int) (o : DtoaOut),
      _Py_dg_dtoa x0 0 0 = some { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∧
      dtoaV45 x0 4 tq nd = some o ∧
      (if (r0.1.length : Int) ≤ max nd 1 then
        (o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∨
          (tq = true ∧ max nd 1 ≤ 14 ∧ Mode2ResultV x0.sign x0.abs.toRat nd o))
      else Mode2ResultV x0.sign x0.abs.toRat nd o) := by
  obtain ⟨r0, h0, hd0, hin0, hns0, -⟩ := shortest_core x0 0 (Or.inl rfl) hx0 hz0 0
  simp only [show ((0 : Nat) != 1) = true from rfl, Bool.true_and] at hin0 hns0
  refine ⟨r0, ?_⟩
  suffices H : ∃ o, dtoaV45 x0 4 tq nd = some o ∧
      (if (r0.1.length : Int) ≤ max nd 1 then
        (o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∨
          (tq = true ∧ max nd 1 ≤ 14 ∧ Mode2ResultV x0.sign x0.abs.toRat nd o))
      else Mode2ResultV x0.sign x0.abs.toRat nd o) by
    obtain ⟨o, h1, h2⟩ := H
    exact ⟨o, h0, h1, h2⟩
  obtain ⟨hs, hx, -⟩ := abs_facts hx0
  have hz' : x0.abs.isZero = false := by
    obtain ⟨-, h2, h3⟩ := abs_fields x0
    unfold F64.isZero at hz0 ⊢; rw [h2, h3]; exact hz0
  have hexp : (word0 x0.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word hs]; have := (isFinite_eq _).1 hx; simp [Exp_mask]; omega
  rw [DS.dtoa_eqLR x0 0 0 (Or.inl rfl)] at h0
  unfold DS.dtoaVLR at h0
  unfold dtoaV45
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
  rw [if_neg (by simp [hz'])] at h0 ⊢
  generalize x0.sign = sg at h0 ⊢
  have hQ' : tq = true → ∀ (k : Int) (kc : Bool),
      kOf x0.abs (tripOf x0.abs (d2b x0.abs).2.1 (d2b x0.abs).2.2).1
        (tripOf x0.abs (d2b x0.abs).2.1 (d2b x0.abs).2.2).2.1 = (k, kc) →
      ∀ (n : Int), 1 ≤ n → n ≤ 14 → ∀ r : List Nat × Int, dtoaQuickG true x0.abs k n n n kc = some r →
        Sig x0.abs.toRat n r ∧ HeadOK r.1 :=
    fun htq k kc hK n h1 h2 r hr => hQ htq x0.abs hx hs hz' k kc hK n h1 h2 r hr
  generalize x0.abs = x at hs hx hz' hexp hin0 hns0 h0 hQ' ⊢
  clear hx0 hz0 hQ
  have uf := hx
  have us := hs
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨hden, hi1n⟩ := trip_den us (d2b x).2.1 (d2b x).2.2
  have hK := k_ns uf us hz'
  have hlow := pw_le_toRat uf us hz'
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hbb53 := bbits_le uf us hz'
  have hx0 : 0 ≤ x.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x
  rw [abs_of_nonneg hx0] at hD1
  have hbb : 1 ≤ (d2b x).2.2 := by
    rcases Nat.eq_zero_or_pos (d2b x).2.2 with h | h
    · rw [h] at hD3 hD4; simp at hD3 hD4; omega
    · exact h
  have hpw : pw (tripOf x (d2b x).2.1 (d2b x).2.2).2.1 ≤ x.toRat := by
    rw [ti, ← hD1]
    rw [show (d2b x).2.1 + ((d2b x).2.2 : Int) - 1 = (((d2b x).2.2 - 1 : Nat) : Int) + (d2b x).2.1 by omega,
      pw_add, pw_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD3) (Rat.le_of_lt (pw_pos _))
  generalize hT : tripOf x (d2b x).2.1 (d2b x).2.2 = T at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw h0 hQ' ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw h0 hQ' ⊢
  obtain ⟨ku1, ku2⟩ := k_up x tf t1 t2 ti0 ti1
  obtain ⟨hkl0, hklc⟩ := DS.k_low uf tf t1 t2 ti0 ti1 hpw
  have hkc := kOf_kc x d2' i1
  have hknn : 0 ≤ i1 → 1 ≤ x.toRat → 0 ≤ (kOf x d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x d2' i1 = KK at hK ku1 ku2 hkl0 hklc hkc hknn h0 hQ' ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at hK ku1 ku2 hkl0 hklc hkc hknn h0 hQ' ⊢
  have hQk := fun htq => hQ' htq k kc rfl
  clear hQ'
  generalize hDD : d2b x = D at hDn hD1 hD3 hD4 hbe ti hbb53 hbb h0 ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti hbb53 hbb h0 ⊢
  have hhi0 : 0 < hiH x := by unfold hiH; exact pw_pos _
  have hlo0 := loH_pos x
  have hXlo := lo_lt_x uf us hz'
  have hn1 : 1 ≤ max nd 1 := by omega
  have hmax : (if nd ≤ 0 then 1 else nd) = max nd 1 := by split <;> omega
  have hL : limits45 4 nd k = (max nd 1, max nd 1, max nd 1) := by
    simp only [limits45, show ((4 : Nat) == 2 || (4 : Nat) == 4) = true from rfl, ↓reduceIte, hmax]
  simp only [hL]
  -- the small-integer and bignum paths (dtoa.c:2501-2787)
  have hBP : ∃ o, bigPathV45 x 4 b be bbits denorm kc (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1
      (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k (max nd 1) (max nd 1) (max nd 1) sg = some o ∧
      (if (r0.1.length : Int) ≤ max nd 1 then o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := sg }
       else Mode2ResultV sg x.toRat nd o) := by
    unfold bigPathV45
    unfold DS.bigPathVLR at h0
    by_cases hc : (0 ≤ be && k ≤ Int_max) = true
    · simp only [if_pos hc] at h0 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hbe0, hk14⟩ := hc
      unfold Int_max at hk14
      obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le hbe0
      have hU : x.toRat = ((b.val * 2 ^ E : Nat) : Rat) := by
        rw [← hD1, pw_natCast]; push_cast; rfl
      have hb1 : 1 ≤ b.val := Nat.le_trans Nat.one_le_two_pow hD3
      have hU1 : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have h1 : 1 ≤ x.toRat := by rw [hU]; exact_mod_cast hU1
      have hk00 := hknn (by omega) h1
      have hkcf : kc = false := by
        cases kc
        · rfl
        · have := hkc rfl; omega
      have hXK := hklc hkcf
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk00
      have hn' : ¬ (decide ((0 : Int) < 0) && decide ((-1 : Int) ≤ 0)) = true := by decide
      rw [if_neg hn'] at h0
      have hn4 : ¬ (decide (max nd 1 < 0) && decide (max nd 1 ≤ 0)) = true := by simp; omega
      rw [if_neg hn4]
      simp only [Int.toNat_natCast] at h0 ⊢
      obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
      have hD48 : 10 ^ m < 2 ^ 48 := by
        have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hUlt : b.val * 2 ^ E < 10 * 10 ^ m := by
        rw [hU, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
        have := Rat.natCast_lt_natCast.1 hK
        rw [Nat.pow_succ] at this; omega
      obtain ⟨d, rest, h1r, -, hlen, -, -, -⟩ := smallInt0 (D := 10 ^ m) ⟨tf', tv'⟩
        (Nat.one_le_pow _ _ (by decide)) hD48 40 1 x [] (m : Int) (b.val * 2 ^ E) m (by omega)
        (Nat.dvd_mul_left _ _) ⟨uf, hU⟩ (by omega) hUlt (fun c hc => by simp at hc) rfl
      have hr0 : smallIntDigits (tens m) (-1) 40 1 x [] (m : Int) = r0 := fin_inj (Option.some.inj h0)
      by_cases hle : (r0.1.length : Int) ≤ max nd 1
      · simp only [hle, ↓reduceIte]
        have hsim := smallInt_sim (tens m) (max nd 1) 40 1 x [] (m : Int) (by omega)
          (by rw [hr0]; exact hle) (by rw [h1r]; simp only [List.length_nil] at hlen ⊢; omega) rfl
        exact ⟨_, rfl, by rw [hsim, hr0]⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨n', hn'⟩ : ∃ n' : Nat, max nd 1 = 1 + n' := ⟨(max nd 1 - 1).toNat, by omega⟩
        obtain ⟨hd, M, hM1, hM2⟩ := smallIntDigits_val (D := 10 ^ m) ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide))
          hD48 (max nd 1) n' 40 1 x [] (m : Int) (b.val * 2 ^ E)
          (Or.inr ⟨m, by omega, Nat.dvd_mul_left _ _⟩) ⟨uf, hU⟩ hUlt (fun c hc => by simp at hc) rfl hn'
        have hsh := smallIntDigits_shape (tens m) (max nd 1) 40 1 x [] (m : Int) rfl (by omega)
        have e : ((revVal [] * 10 : Nat) : Rat) = 0 := by simp [revVal]
        rw [e, Rat.zero_add] at hM2
        have hDp : (0 : Rat) < ((10 ^ m : Nat) : Rat) := Dk.pos10 m
        have hT' : ((b.val * 2 ^ E : Nat) : Rat) / ((10 ^ m : Nat) : Rat) * (10 : Rat) ^ ((n' : Nat) : Int) =
            x.toRat * (10 : Rat) ^ (max nd 1 - 1 - (m : Int)) := by
          rw [hU, show max nd 1 - 1 - (m : Int) = -(m : Int) + (n' : Int) by omega, t10_add, Dk.z10_neg, Rat.div_def]
          grind
        rw [hT'] at hM2
        exact ⟨_, rfl, mode2V_of_sig sg (sig_of1 hn1 hd hsh hM1 hM2 hXK hK)
          (smallInt_head ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide)) hD48 (max nd 1) 40 1 x [] (m : Int)
            (b.val * 2 ^ E) m (by omega) (Nat.dvd_mul_left _ _) ⟨uf, hU⟩ (by omega) hUlt ge48_nil)⟩
    · simp only [if_neg hc] at h0 ⊢
      have hk0 : -324 ≤ k := by
        apply Int.not_lt.1; intro hc'
        have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
        have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
        grind
      have hk2 : 1 ≤ k → -52 ≤ be := by
        intro h; have := mt ku2 (by omega); omega
      have hbe' : -1074 ≤ be := by
        have : -1074 ≤ x.lsbExp := by unfold F64.lsbExp; omega
        omega
      have hx' : (b.val : Rat) * pw be < (10 : Rat) ^ (k + 1) := by rw [hD1]; exact hK
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 ku1 hk2 hx'
      have hsc : ((5 ^ (scalesOf bbits i1 k).2.2.1 : Nat) : Rat) *
          pw ((scalesOf bbits i1 k).1 - (scalesOf bbits i1 k).2.1) / ((5 ^ (scalesOf bbits i1 k).2.2.2 : Nat) : Rat) =
          pw be * (10 : Rat) ^ (-k) := by
        have := DF.scales_val bbits be i1 k 1 ti
        rw [Nat.one_mul] at this
        rw [this]; simp
      have hI : ∀ i0 : Int, (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
          else 1 + (P : Int) - bbits) = i0 →
          1 ≤ i0 ∧ hiH x = pw (be - i0) ∧
          ∀ sc : Bool, (word1 x == 0 && (word0 x &&& Bndry_mask) == 0 &&
              (word0 x &&& (Exp_mask &&& 0xffefffff)) != 0) = sc →
            loH x = pw (be - i0 - (if sc = true then 1 else 0)) := by
        intro i0 hi0
        unfold Bias P at hi0
        by_cases hb0 : x.bexp = 0
        · have hdn : denorm = true := by rw [hden]; simp [hb0]
          rw [hdn] at hi0; simp only [↓reduceIte] at hi0
          have hl : x.lsbExp = -1074 := by unfold F64.lsbExp; simp [hb0]
          refine ⟨by omega, ?_, ?_⟩
          · unfold hiH; congr 1; omega
          · intro sc hsc'
            rw [sc_word us] at hsc'
            subst hsc'
            have hc : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by omega
            unfold loH
            rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
        · have hdn : denorm = false := by rw [hden]; simp [hb0]
          rw [hdn] at hi0; simp only [Bool.false_eq_true, ↓reduceIte] at hi0
          have h1 := hi1n hb0
          unfold Bias at h1
          have hl : x.lsbExp = (x.bexp : Int) - 1075 := by
            unfold F64.lsbExp; rw [Nat.max_def]; split <;> omega
          refine ⟨by omega, ?_, ?_⟩
          · unfold hiH; congr 1; omega
          · intro sc hsc'
            rw [sc_word us] at hsc'
            subst hsc'
            unfold loH
            by_cases hc : x.frac = 0 ∧ 2 ≤ x.bexp
            · rw [decide_eq_true hc, if_pos hc, if_pos rfl]; congr 1; omega
            · rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
      obtain ⟨r, kk, ilim, hr, hd, hcase, e1, e2, hor⟩ := dtoaBigLR4_val x 4 (Or.inl rfl) b be bbits denorm kc
        (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2
        k (max nd 1) (max nd 1) (max nd 1) hDn s1 s2 s4 s5 (fun _ => ⟨hn1, hn1⟩)
        (X := x.toRat) (lo := loH x) (hi := hiH x) hI hsc hD1.symm hK hkl0 hklc (x_lt_hi uf us)
        (hi_le_lo x) hXlo
      have hil : ilim = max nd 1 := by rcases hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
      subst hil
      rw [hr]
      rw [ev_word] at hor
      rcases hor with ⟨h1, -, -, h4⟩ | ⟨h1, -, h2⟩ | ⟨hm5, -⟩
      · rw [h1] at h0
        have hrr : r = r0 := fin_inj (Option.some.inj h0)
        subst hrr
        simp only [h4, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · have hlong : ¬ (r0.1.length : Int) ≤ max nd 1 := by
          intro hle
          have hv := hin0
          unfold DF.outVal at hv
          refine h1 (revVal r0.1) (r0.2 + 1 - (r0.1.length : Int)) ?_ hv
          have := revVal_lt r0.1 hd0
          have : 10 ^ r0.1.length ≤ 10 ^ (max nd 1).toNat := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [hlong, ↓reduceIte]
        obtain ⟨hH, hsh, M, hv, hM⟩ := h2
        exact ⟨_, rfl, mode2V_of_sig sg (sig_of1 hn1 hd hsh hv hM e1 e2) hH⟩
      · cases hm5
  by_cases hq : (tq && (decide (0 ≤ max nd 1) && decide (max nd 1 ≤ Quick_max))) = true
  · simp only [if_pos hq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨htq, -, hq14⟩ := hq
    unfold Quick_max at hq14
    split
    · rename_i r hr
      obtain ⟨hS, hH⟩ := hQk htq (max nd 1) hn1 hq14 r hr
      refine ⟨_, rfl, ?_⟩
      split
      · exact Or.inr ⟨htq, hq14, mode2V_of_sig sg hS hH⟩
      · exact mode2V_of_sig sg hS hH
    · obtain ⟨o, ho, hif⟩ := hBP
      refine ⟨o, ho, ?_⟩
      split
      · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact Or.inl hif
      · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact hif
  · simp only [if_neg hq]
    obtain ⟨o, ho, hif⟩ := hBP
    refine ⟨o, ho, ?_⟩
    split
    · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact Or.inl hif
    · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact hif

end DLR

open DLR

/-- What mode 2 returns for `x` with `ndigits` (`DtoaMode2Correct`): `sign(x)` and between 1
and `n = max(ndigits, 1)` ASCII digits, the leading one not `0`, reading `M * 10 ** (E + 1 - n)`
with `E` the decimal exponent of `|x|` and `M` the integer nearest `|x| * 10 ** (n - 1 - E)`,
ties to even. -/
def Mode2Result (x : F64) (nd : Int) (out : DtoaOut) : Prop :=
  Mode2ResultV x.sign (Rat.abs x.toRat) nd out

/-- Mode 8 of `_Py_dg_dtoa` (dtoa.c:2226-2227, a debugging mode: mode 4 without the
floating-point quick path, :2353-2357), which CPython never calls. Mode 4 is "similar to 2 ...
but with the tests of mode 0 to possibly return a shorter string that rounds to d"
(dtoa.c:2220-2222). For every finite nonzero `x` and every `ndigits`, with
`n = max(ndigits, 1)`: if mode 0's result (the shortest digits that read back as `|x|`,
`DtoaShortestRoundTrip`) has at most `n` digits, mode 8 returns exactly that result; otherwise
it returns mode 2's correctly rounded `n` digits (`Mode2Result`). -/
def DtoaMode8 : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.isZero = false →
    ∃ o0 o : DtoaOut, _Py_dg_dtoa x 0 0 = some o0 ∧ _Py_dg_dtoa x 8 nd = some o ∧
      (if (o0.digits.length : Int) ≤ max nd 1 then o = o0 else Mode2Result x nd o)

/-- Mode 4 of `_Py_dg_dtoa` (dtoa.c:2220-2222), which CPython never calls. For every finite
nonzero `x` and every `ndigits`, with `n = max(ndigits, 1)`: if mode 0's result has more than
`n` digits, mode 4 returns mode 2's correctly rounded `n` digits; if it has at most `n`, mode 4
returns exactly mode 0's result, except that for `n <= 14` the floating-point quick path
(dtoa.c:2401-2471, Steele & White's loop) may return mode 2's rounding instead. -/
def DtoaMode4 : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.isZero = false →
    ∃ o0 o : DtoaOut, _Py_dg_dtoa x 0 0 = some o0 ∧ _Py_dg_dtoa x 4 nd = some o ∧
      (if (o0.digits.length : Int) ≤ max nd 1 then o = o0 ∨ (max nd 1 ≤ 14 ∧ Mode2Result x nd o)
       else Mode2Result x nd o)

theorem dtoaMode8_proven : DtoaMode8 := by
  intro x nd hx hz
  obtain ⟨-, -, hv⟩ := Dk.abs_facts hx
  obtain ⟨r0, o, h0, h1, hif⟩ := mode4_core false (fun h => absurd h (by decide)) x hx hz nd
  refine ⟨_, o, h0, by rw [dtoa_eq8]; exact h1, ?_⟩
  simp only [List.length_reverse]
  unfold Mode2Result
  rw [← hv]
  split
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    rcases hif with h | ⟨h, -⟩
    · exact h
    · cases h
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    exact hif

theorem dtoaMode4_of_quick (hq : QuickLRSig) : DtoaMode4 := by
  intro x nd hx hz
  obtain ⟨-, -, hv⟩ := Dk.abs_facts hx
  obtain ⟨r0, o, h0, h1, hif⟩ := mode4_core true (fun _ => hq) x hx hz nd
  refine ⟨_, o, h0, by rw [dtoa_eq4]; exact h1, ?_⟩
  simp only [List.length_reverse]
  unfold Mode2Result
  rw [← hv]
  split
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    rcases hif with h | ⟨-, h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    exact hif

/-! ## The Steele & White quick loop, dtoa.c:2453-2471 -/

namespace DLR

open DS DF DSig DQR

/-- `eps *= 10.` for `0 < eps <= 1`: positive, finite, at most `10 * eps * r1`. -/
theorem eps10 {e : F64} (ef : e.isFinite = true) (e0 : 0 < e.toRat) (e1 : e.toRat ≤ 1) :
    (F64.mul e (F64.ofInt 10)).isFinite = true ∧ 0 < (F64.mul e (F64.ofInt 10)).toRat ∧
      (F64.mul e (F64.ofInt 10)).toRat ≤ 10 * e.toRat * r1 := by
  obtain ⟨tf, tv⟩ := DQ.ten_hasVal
  rw [mul_of_finite ef tf, tv]
  have hq : 0 < e.toRat * 10 := Rat.mul_pos e0 (by decide)
  rw [if_neg (Rat.ne_of_gt hq)]
  have qf : (ofRat (e.toRat * 10)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide))
  obtain ⟨Z, hZ⟩ := grid_mul ef 10
  obtain ⟨a, b⟩ := rnd_rel hq (Or.inr ⟨Z, by rw [← hZ]; rfl⟩) qf
  have hr : 1 + eu ≤ r1 := by unfold r1 eu; decide +kernel
  have heu : (0 : Rat) < 1 - eu := by unfold eu; decide +kernel
  refine ⟨qf, ?_, ?_⟩
  · have := Rat.mul_pos hq heu; grind
  · have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hq); grind

/-- `1. - u` for `u` in `[0, 1)` (dtoa.c:2464): finite, at least `(1 - u) * (1 - 2^-53)`. -/
theorem sub1 {w : F64} (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat) (w1 : w.toRat < 1) :
    (F64.sub d1 w).isFinite = true ∧ (1 - w.toRat) * (1 - eu) ≤ (F64.sub d1 w).toRat := by
  obtain ⟨hf, hv⟩ := d1_hasVal
  unfold F64.sub
  have nf : w.neg.isFinite = true := by rw [neg_isFinite]; exact wf
  rw [add_of_finite hf nf, hv, toRat_neg]
  have hq : 0 < 1 + -w.toRat := by grind
  rw [if_neg (Rat.ne_of_gt hq)]
  have qf : (ofRat (1 + -w.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 1) (by grind) (by grind) (by decide))
  have hg : ∃ Z : Int, 1 + -w.toRat = (Z : Rat) * pw (-1074) := by
    obtain ⟨Z, hZ⟩ := grid_of wf
    refine ⟨2 ^ 1074 - Z, ?_⟩
    rw [hZ]
    have : (1 : Rat) = ((2 ^ 1074 : Int) : Rat) * pw (-1074) := by decide +kernel
    rw [this]; push_cast; grind
  obtain ⟨a, -⟩ := rnd_rel hq (Or.inr hg) qf
  exact ⟨qf, by grind⟩

/-- The Steele & White loop of dtoa.c:2453-2471 returns the half-even rounding of `Y` at
`n = ilim` digits whenever it returns digits. Entering step `i` (`i` digits written, `i < n`)
the error of `u` is that of `qd_val`, `|Y * 10 ** (i + 1 - n) - 10 * D - u| <= 10 ** i * G -
10/9 * 2^-53`, and `eps * 10 ** (n - 1 - i) <= C * r1 ** i`; `C * r1 ** n + 10 ** (n - 1) * G`
below `(1 - 2^-53) / 2` makes both exits (`u < eps`, `1 - u < eps`) decide the rounding: the
digits, or the digits plus one, are within less than a half unit of the last place. -/
theorem qdLR_val (n : Nat) (Y G C : Rat) (kk : Int) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hkey : C * r1 ^ n + (10 : Rat) ^ ((n : Int) - 1) * G < (1 - eu) / 2) :
    ∀ (fuel i : Nat) (eps u : F64) (s : List Nat) (r : List Nat × Int),
    u.isFinite = true → 0 ≤ u.toRat → u.toRat < 10 → AllDig s → s.length = i → i < n →
    eps.isFinite = true → 0 < eps.toRat →
    eps.toRat * (10 : Rat) ^ ((n : Int) - 1 - i) ≤ C * r1 ^ i →
    Rat.abs (Y * (10 : Rat) ^ ((i : Int) + 1 - n) - 10 * (revVal s : Rat) - u.toRat) ≤
      (10 : Rat) ^ (i : Int) * G - 10 * eu / 9 →
    quickDigitsLR (n : Int) fuel i eps u s kk = some r →
    AllDig r.1 ∧ Shape kk n r ∧
      ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n) ∧ IsRoundHalfEven Y M := by
  have heu := eu_pos
  have heu1 : (0 : Rat) < 1 - eu := by unfold eu; decide +kernel
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [quickDigitsLR] at h
  | succ fuel ih =>
    intro i eps u s r uf u0 u1 hs hl hin ef e0 eB hR h
    obtain ⟨B, hB9, hT, ⟨wf, wv⟩, w0, w1⟩ := step_val uf u0 u1
    unfold quickDigitsLR at h
    simp only at h
    rw [hT] at h wf wv
    simp only [Int.toNat_natCast] at h
    generalize F64.sub u (F64.ofInt (B : Int)) = w at wf wv h
    have hd : isDigit (48 + B) = true := by simp [isDigit]; omega
    have hs' : AllDig ((48 + B) :: s) := allDig_cons hd hs
    have hrev : (revVal ((48 + B) :: s) : Rat) = 10 * (revVal s : Rat) + (B : Rat) := by
      simp only [revVal, show 48 + B - 48 = B by omega]; push_cast; rfl
    have hl' : (((48 + B) :: s).length : Int) = (i : Int) + 1 := by simp; omega
    obtain ⟨R1, R2⟩ := abs_le_iff.1 hR
    have w0' : 0 ≤ w.toRat := by rw [wv]; exact w0
    have w1' : w.toRat < 1 := by rw [wv]; exact w1
    obtain ⟨j, hj⟩ : ∃ j : Nat, (n : Int) - 1 - i = j := ⟨n - 1 - i, by omega⟩
    have hPn : (10 : Rat) ^ (j : Int) * (10 : Rat) ^ (i : Int) = (10 : Rat) ^ ((n : Int) - 1) := by
      rw [← t10_add]; congr 1; omega
    have hPQ : (10 : Rat) ^ (j : Int) * (10 : Rat) ^ ((i : Int) + 1 - n) = 1 := by
      rw [← t10_add, show (j : Int) + (i + 1 - n) = 0 by omega]; rfl
    rw [hj] at eB
    have hP0 := t10_pos (j : Int)
    have hP1 : (1 : Rat) ≤ (10 : Rat) ^ (j : Int) := by
      have := Dk.ten_le (a := 0) (b := (j : Int)) (by omega); simpa using this
    have hCi : C * r1 ^ i ≤ C * r1 ^ n := Rat.mul_le_mul_of_nonneg_left (rp_mono (by omega)) hC
    have hCn : 0 ≤ C * r1 ^ n := Rat.mul_nonneg hC (Rat.le_of_lt (rp_pos n))
    have hTi0 := t10_pos (i : Int)
    -- the error after the step, scaled to units of the last digit
    have E1 : Y - (10 : Rat) ^ (j : Int) * (revVal ((48 + B) :: s) : Rat) - (10 : Rat) ^ (j : Int) * w.toRat ≤
        (10 : Rat) ^ ((n : Int) - 1) * G := by
      have a : Y * (10 : Rat) ^ ((i : Int) + 1 - n) - (revVal ((48 + B) :: s) : Rat) - w.toRat ≤
          (10 : Rat) ^ (i : Int) * G := by rw [hrev, wv]; grind
      have m := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hP0)
      have e : (10 : Rat) ^ (j : Int) * (Y * (10 : Rat) ^ ((i : Int) + 1 - n) - (revVal ((48 + B) :: s) : Rat) - w.toRat)
          = Y * ((10 : Rat) ^ (j : Int) * (10 : Rat) ^ ((i : Int) + 1 - n)) -
            (10 : Rat) ^ (j : Int) * (revVal ((48 + B) :: s) : Rat) - (10 : Rat) ^ (j : Int) * w.toRat := by
        grind
      rw [e, hPQ, Rat.mul_one, ← Rat.mul_assoc, hPn] at m
      exact m
    have E2 : -((10 : Rat) ^ ((n : Int) - 1) * G) ≤
        Y - (10 : Rat) ^ (j : Int) * (revVal ((48 + B) :: s) : Rat) - (10 : Rat) ^ (j : Int) * w.toRat := by
      have a : -((10 : Rat) ^ (i : Int) * G) ≤
          Y * (10 : Rat) ^ ((i : Int) + 1 - n) - (revVal ((48 + B) :: s) : Rat) - w.toRat := by rw [hrev, wv]; grind
      have m := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hP0)
      have e : (10 : Rat) ^ (j : Int) * (Y * (10 : Rat) ^ ((i : Int) + 1 - n) - (revVal ((48 + B) :: s) : Rat) - w.toRat)
          = Y * ((10 : Rat) ^ (j : Int) * (10 : Rat) ^ ((i : Int) + 1 - n)) -
            (10 : Rat) ^ (j : Int) * (revVal ((48 + B) :: s) : Rat) - (10 : Rat) ^ (j : Int) * w.toRat := by
        grind
      have e2 : (10 : Rat) ^ (j : Int) * -((10 : Rat) ^ (i : Int) * G) = -((10 : Rat) ^ ((n : Int) - 1) * G) := by
        rw [Rat.mul_neg, ← Rat.mul_assoc, hPn]
      rw [e, hPQ, Rat.mul_one, e2] at m
      exact m
    have hPw : 0 ≤ (10 : Rat) ^ (j : Int) * w.toRat := Rat.mul_nonneg (Rat.le_of_lt hP0) w0'
    have hPe : (10 : Rat) ^ (j : Int) * eps.toRat ≤ C * r1 ^ n := by
      rw [Rat.mul_comm]; exact Rat.le_trans eB hCi
    have hPnG : 0 ≤ (10 : Rat) ^ ((n : Int) - 1) * G := Rat.mul_nonneg (Rat.le_of_lt (t10_pos _)) hG
    have hval : ∀ (D : Nat), (((D * 10 ^ j : Nat) : Int) : Rat) * (10 : Rat) ^ (kk + 1 - n) =
        (D : Rat) * (10 : Rat) ^ (kk + 1 - ((i : Int) + 1)) := by
      intro D
      have : (10 : Rat) ^ (kk + 1 - ((i : Int) + 1)) = (10 : Rat) ^ (j : Int) * (10 : Rat) ^ (kk + 1 - n) := by
        rw [← t10_add]; congr 1; omega
      rw [this, Dk.z10_nat]; push_cast; grind
    have hYM : ∀ (D : Nat), Y - (((D * 10 ^ j : Nat) : Int) : Rat) = Y - (10 : Rat) ^ (j : Int) * (D : Rat) := by
      intro D; rw [Dk.z10_nat]; push_cast; grind
    have hne : ((48 + B) :: s) ≠ [] := by simp
    split at h
    · -- `u < eps`: `goto ret1` (dtoa.c:2462-2463)
      rename_i hlt
      cases h
      rw [lt_of_finite wf ef] at hlt
      simp only [decide_eq_true_eq] at hlt
      have hPl : (10 : Rat) ^ (j : Int) * w.toRat < (10 : Rat) ^ (j : Int) * eps.toRat :=
        Rat.mul_lt_mul_of_pos_left hlt hP0
      refine ⟨hs', Or.inl ⟨rfl, by simp only; omega⟩, ((revVal ((48 + B) :: s) * 10 ^ j : Nat) : Int), ?_, ?_⟩
      · rw [hval]; unfold outVal; rw [hl']
      · rw [← hl'] at hval
        apply rhe_of_lt <;> rw [hYM] <;> grind
    · split at h
      · -- `1 - u < eps`: `goto bump_up` (dtoa.c:2464-2465)
        rename_i _ hlt
        cases h
        obtain ⟨sf, sv⟩ := sub1 wf w0' w1'
        rw [lt_of_finite sf ef] at hlt
        simp only [decide_eq_true_eq] at hlt
        have h1w : (1 - w.toRat) * (1 - eu) < eps.toRat := (by grind : (1 - w.toRat) * (1 - eu) < eps.toRat)
        have hP1w : (10 : Rat) ^ (j : Int) * ((1 - w.toRat) * (1 - eu)) < (10 : Rat) ^ (j : Int) * eps.toRat :=
          Rat.mul_lt_mul_of_pos_left h1w hP0
        refine ⟨(D2.bumpUp_ok _ kk hne hs').1, shape_bump (by omega),
          (((revVal ((48 + B) :: s) + 1) * 10 ^ j : Nat) : Int), ?_, ?_⟩
        · rw [hval, bumpUp_val _ _ hne hs', hl']; push_cast; rfl
        · apply rhe_of_lt' (Mq := (10 : Rat) ^ (j : Int) * ((revVal ((48 + B) :: s) : Rat) + 1))
            (by rw [Dk.z10_nat]; push_cast; grind)
          have hb : ((10 : Rat) ^ ((n : Int) - 1) * G + (10 : Rat) ^ (j : Int) * (1 - w.toRat)) * (1 - eu) <
              1 / 2 * (1 - eu) := by
            have := Rat.mul_le_mul_of_nonneg_left (show 1 - eu ≤ 1 by grind) hPnG
            grind
          have hb' := Rat.lt_of_mul_lt_mul_right hb (Rat.le_of_lt heu1)
          have hw1 : (10 : Rat) ^ (j : Int) * w.toRat ≤ (10 : Rat) ^ (j : Int) * 1 :=
            Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt w1') (Rat.le_of_lt hP0)
          clear ih
          constructor <;> grind
      · split at h
        · cases h
        · rename_i _ _ hn'
          -- the next digit (dtoa.c:2466-2470)
          have hi1 : i + 1 < n := by omega
          have he1 : eps.toRat ≤ 1 := by
            have := Rat.mul_le_mul_of_nonneg_right hP1 (Rat.le_of_lt e0)
            grind
          obtain ⟨ef', e0', eb'⟩ := eps10 ef e0 he1
          obtain ⟨m1, m2, m3⟩ := DQ.mul10 wf w0' w1'
          obtain ⟨q1, q2⟩ := abs_le_iff.1 (mul10_err wf w0' w1')
          refine ih (i + 1) _ _ _ r m1 m2 m3 hs' (by simp; omega) hi1 ef' e0' ?_ ?_ h
          · have e : (10 : Rat) ^ (j : Int) = 10 * (10 : Rat) ^ ((n : Int) - 1 - ((i + 1 : Nat) : Int)) := by
              rw [t10_succ]; congr 2; omega
            rw [e] at eB
            have := Rat.mul_le_mul_of_nonneg_right eb' (Rat.le_of_lt (t10_pos ((n : Int) - 1 - ((i + 1 : Nat) : Int))))
            rw [Rat.pow_succ]
            have := Rat.mul_le_mul_of_nonneg_right eB (Rat.le_of_lt r1_pos)
            grind
          · have e1' : (10 : Rat) ^ (((i + 1 : Nat) : Int) + 1 - n) = 10 * (10 : Rat) ^ ((i : Int) + 1 - n) := by
              rw [t10_succ]; congr 2; omega
            have e2' : (10 : Rat) ^ ((i + 1 : Nat) : Int) = 10 * (10 : Rat) ^ (i : Int) := by
              rw [t10_succ]; congr 2; omega
            rw [e1', e2', hrev]
            apply abs_le_iff.2
            rw [wv] at q1 q2
            constructor <;> grind

/-- `eps *= 10.` and `u *= 10.` (dtoa.c:2468-2469) keep `eps <= u`: rounding is monotone. -/
theorem mul10_mono {e w : F64} (ef : e.isFinite = true) (wf : w.isFinite = true) (e0 : 0 < e.toRat)
    (h : e.toRat ≤ w.toRat) (w1 : w.toRat ≤ 1) :
    (F64.mul e (F64.ofInt 10)).toRat ≤ (F64.mul w (F64.ofInt 10)).toRat := by
  obtain ⟨tf, tv⟩ := DQ.ten_hasVal
  rw [mul_of_finite ef tf, mul_of_finite wf tf, tv]
  have hq : 0 < e.toRat * 10 := Rat.mul_pos e0 (by decide)
  have w0 : 0 < w.toRat := by grind
  have hq' : 0 < w.toRat * 10 := Rat.mul_pos w0 (by decide)
  rw [if_neg (Rat.ne_of_gt hq), if_neg (Rat.ne_of_gt hq')]
  have e1 : e.toRat ≤ 1 := Rat.le_trans h w1
  exact DQ.ofRat_mono (Rat.mul_le_mul_of_nonneg_right h (by decide))
    ((ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide)))
    ((ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide)))

/-- The Steele & White loop (dtoa.c:2453-2471) returns no last `0`. Entering a step with
`eps <= u`, the `u < eps` exit (:2462-2463, `ret1`, no strip) needs a digit `L >= 1`, since
`L = 0` leaves `u` as it was; the `1 - u < eps` exit bumps the last digit (:2464-2465); and
the next step starts from `10 * u >= 10 * eps`, both rounded, so `eps <= u` again. -/
theorem qdLR_head (n : Int) (kk : Int) :
    ∀ (fuel i : Nat) (eps u : F64) (s : List Nat) (r : List Nat × Int),
    u.isFinite = true → 0 ≤ u.toRat → u.toRat < 10 → Ge48 s →
    eps.isFinite = true → 0 < eps.toRat → eps.toRat ≤ u.toRat →
    quickDigitsLR n fuel i eps u s kk = some r → HeadOK r.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [quickDigitsLR] at h
  | succ fuel ih =>
    intro i eps u s r uf u0 u1 hs ef e0 heu h
    obtain ⟨B, hB9, hT, ⟨wf, wv⟩, w0, w1⟩ := step_val uf u0 u1
    unfold quickDigitsLR at h
    simp only at h
    rw [hT] at h wf wv
    simp only [Int.toNat_natCast] at h
    generalize F64.sub u (F64.ofInt (B : Int)) = w at wf wv h
    have hs' : Ge48 ((48 + B) :: s) := ge48_cons (by omega) hs
    have w0' : 0 ≤ w.toRat := by rw [wv]; exact w0
    have w1' : w.toRat < 1 := by rw [wv]; exact w1
    split at h
    · rename_i hlt
      cases h
      rw [lt_of_finite wf ef] at hlt
      simp only [decide_eq_true_eq] at hlt
      simp only [HeadOK, List.head?_cons, ne_eq, Option.some.injEq]
      intro hB
      have hB0 : B = 0 := by omega
      subst hB0
      rw [wv] at hlt
      exact absurd heu (Rat.not_le.2 (by grind))
    · rename_i hge
      split at h
      · cases h; exact bumpUp_head _ _ hs'
      · split at h
        · cases h
        · rw [lt_of_finite wf ef] at hge
          simp only [decide_eq_true_eq] at hge
          have hew : eps.toRat ≤ w.toRat := Rat.not_lt.1 hge
          have he1 : eps.toRat ≤ 1 := by grind
          obtain ⟨ef', e0', -⟩ := eps10 ef e0 he1
          obtain ⟨m1, m2, m3⟩ := DQ.mul10 wf w0' w1'
          exact ih (i + 1) _ _ _ r m1 m2 m3 hs' ef' e0'
            (mul10_mono ef wf e0 hew (Rat.le_of_lt w1')) h

/-- The constant of the budget: `(1 + eu) * r1 ^ 14 / 2` and the slack `K = 14 eu (1 - eu)^2 -
10/9 eu` leave less than `(1 - eu) / 2`. -/
theorem lr_const : 1 / 2 * (1 + eu) * ((1 + eu) * r1 ^ 14) - (14 * eu * (1 - eu) ^ 2 - 10 * eu / 9) <
    (1 - eu) / 2 := by unfold r1 eu; decide +kernel

open DQ in
/-- dtoa.c:2442-2471 in the `leftright` modes once `ilim >= 1`: `eps = 0.5/tens[ilim-1] - eps`
and the Steele & White loop. When it returns digits, they are the half-even rounding of
`x * 10 ** ndigits`, in shape. -/
theorem tailLR (x : F64) (nd : Int) (u2 : F64) (ieps : Nat) (n : Nat) (k : Int) (r : List Nat × Int)
    (u2f : u2.isFinite = true) (u20 : 0 < u2.toRat) (u210 : u2.toRat < 10) (hx0 : 0 ≤ x.toRat)
    (hiv : Iv u2.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * ieps - 3)) (hie2 : 2 ≤ ieps) (hie9 : ieps ≤ 9)
    (hil : (n : Int) = nd + k + 1) (hn1 : 1 ≤ n) (hn14 : n ≤ 14) (hu2 : 1 / 2 ≤ u2.toRat)
    (h : quickDigitsLR (n : Int) (n + 1) 0
      (F64.sub (F64.div dHalf (tens (n - 1)))
        (setWord0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7))
          (word0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1))) u2 [] k =
      some r) :
    AllDig r.1 ∧ Shape k n r ∧ (∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M) ∧ HeadOK r.1 := by
  obtain ⟨ef, el, eh⟩ := eps1_facts u2f u20 u210 (ie := ieps) (by omega) hie9
  generalize setWord0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7))
    (word0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1) = e1 at ef el eh h
  rw [pw52] at el eh
  have heu := eu_pos
  have hu0 := Rat.le_of_lt u20
  have hie0 : (0 : Rat) ≤ (ieps : Rat) := Rat.natCast_nonneg
  have om : (0 : Rat) < 1 - eu := by unfold eu; decide +kernel
  have om3 : (1 - eu) ^ 3 ≤ (1 - eu) ^ 2 := by unfold eu; decide +kernel
  have om2 : (0 : Rat) ≤ (1 - eu) ^ 2 := by unfold eu; decide +kernel
  have hiu : (0 : Rat) ≤ (ieps : Rat) * u2.toRat := Rat.mul_nonneg hie0 hu0
  have e1p : 0 < e1.toRat := by
    have : (0 : Rat) < 7 * (1 - eu) ^ 2 * (2 * eu) := by unfold eu; decide +kernel
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (show (7 : Rat) ≤ (ieps : Rat) * u2.toRat + 7 by grind) om2)
      (show (0 : Rat) ≤ 2 * eu by grind)
    grind
  -- `0.5 / tens[n - 1]`
  obtain ⟨tf, tv⟩ := tens_exact (n - 1) (by omega)
  have tvz : (tens (n - 1)).toRat = (10 : Rat) ^ ((n : Int) - 1) := by
    rw [tv, ← Dk.z10_nat]; congr 1; omega
  have hp := t10_pos ((n : Int) - 1)
  have h1p : (1 : Rat) ≤ (10 : Rat) ^ ((n : Int) - 1) := by
    have := Dk.ten_le (a := 0) (b := (n : Int) - 1) (by omega); simpa using this
  have hp13 : (10 : Rat) ^ ((n : Int) - 1) ≤ (10 : Rat) ^ (13 : Int) := Dk.ten_le (by omega)
  obtain ⟨hf, hv⟩ := half_facts
  have tz : (tens (n - 1)).isZero = false := isZero_false_of_pos tf (by rw [tvz]; exact hp)
  rw [div_of_finite hf tf tz, hv, tvz] at h
  generalize hPn : (10 : Rat) ^ ((n : Int) - 1) = Pn at h hp h1p hp13 tvz
  have hq : 0 < 1 / 2 / Pn := by
    rw [Rat.div_def]; exact Rat.mul_pos (by decide +kernel) (Rat.inv_pos.2 hp)
  have hqP : 1 / 2 / Pn * Pn = 1 / 2 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hp), Rat.mul_one]
  have le_of_mul : ∀ {a b c : Rat}, 0 < c → a * c ≤ b * c → a ≤ b := fun {a b c} hc h =>
    Rat.not_lt.1 fun hlt => absurd h (Rat.not_le.2 (Rat.mul_lt_mul_of_pos_right hlt hc))
  have hq13 : 1 / 2 / (10 : Rat) ^ (13 : Int) ≤ 1 / 2 / Pn := by
    have p13 : (0 : Rat) < (10 : Rat) ^ (13 : Int) := t10_pos 13
    have e : 1 / 2 / (10 : Rat) ^ (13 : Int) * (10 : Rat) ^ (13 : Int) = 1 / 2 := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt p13), Rat.mul_one]
    apply le_of_mul p13
    rw [e]
    have := Rat.mul_le_mul_of_nonneg_left hp13 (Rat.le_of_lt hq)
    rw [hqP] at this; exact this
  have hq1 : 1 / 2 / Pn ≤ 1 / 2 := by
    have := Rat.mul_le_mul_of_nonneg_left h1p (Rat.le_of_lt hq)
    rw [hqP, Rat.mul_one] at this; exact this
  rw [if_neg (Rat.ne_of_gt hq)] at h
  have c13 : pw (-1022) ≤ 1 / 2 / (10 : Rat) ^ (13 : Int) := by decide +kernel
  have qf : (ofRat (1 / 2 / Pn)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 1) (by grind) (by grind) (by decide))
  obtain ⟨a1, a2⟩ := rnd_rel hq (Or.inl (Rat.le_trans c13 hq13)) qf
  generalize ofRat (1 / 2 / Pn) = hh at qf a1 a2 h
  -- `- eps`
  have c2 : 200 * (2 * eu) + pw (-1022) < 1 / 2 / (10 : Rat) ^ (13 : Int) * (1 - eu) := by
    unfold eu; decide +kernel
  have hq13' := Rat.mul_le_mul_of_nonneg_right hq13 (Rat.le_of_lt om)
  have := pw_pos (-1022)
  have hd0 : 0 < hh.toRat + -e1.toRat := by grind
  unfold F64.sub at h
  have nf : e1.neg.isFinite = true := by rw [neg_isFinite]; exact ef
  rw [add_of_finite qf nf, toRat_neg, if_neg (Rat.ne_of_gt hd0)] at h
  have df : (ofRat (hh.toRat + -e1.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 1) (by grind) (by grind) (by decide))
  obtain ⟨b1, b2⟩ := rnd_rel hd0 (Or.inl (by grind)) df
  generalize ofRat (hh.toRat + -e1.toRat) = e0 at df b1 b2 h
  have e0p : 0 < e0.toRat := by have := Rat.mul_pos hd0 om; grind
  -- `eps <= 1/2 <= u` on entry: the loop's first `u < eps` test needs a digit `L >= 1`
  have e0h : e0.toRat ≤ u2.toRat := by
    have l1 : 7 * (1 - eu) ^ 2 * (2 * eu) ≤ e1.toRat := by
      have := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (show (7 : Rat) ≤ (ieps : Rat) * u2.toRat + 7 by grind) om2)
        (show (0 : Rat) ≤ 2 * eu by grind)
      grind
    have l2 : hh.toRat ≤ 1 / 2 * (1 + eu) :=
      Rat.le_trans a2 (Rat.mul_le_mul_of_nonneg_right hq1 (by grind))
    have l3 : hh.toRat + -e1.toRat ≤ 1 / 2 * (1 + eu) - 7 * (1 - eu) ^ 2 * (2 * eu) := by grind
    have l4 := Rat.mul_le_mul_of_nonneg_right l3 (show (0 : Rat) ≤ 1 + eu by grind)
    have l5 : (1 / 2 * (1 + eu) - 7 * (1 - eu) ^ 2 * (2 * eu)) * (1 + eu) ≤ 1 / 2 := by
      unfold eu; decide +kernel
    grind
  -- the scaling error and the budget
  generalize hT : x.toRat * (10 : Rat) ^ (-k) = T at hiv
  obtain ⟨i1, i2⟩ := abs_le_iff.1 (iv_abs hiv hu0)
  have hb := bud_at hie2 hie9
  have hrm : 0 ≤ r1 ^ (2 * ieps - 3) - 1 := by have := one_le_rp (2 * ieps - 3); grind
  generalize hG : u2.toRat * (r1 ^ (2 * ieps - 3) - 1) + 10 * eu / 9 = G
  have hG0 : 0 ≤ G := by rw [← hG]; have := Rat.mul_nonneg hu0 hrm; grind
  have hK0 : (0 : Rat) ≤ 14 * eu * (1 - eu) ^ 2 - 10 * eu / 9 := by unfold eu; decide +kernel
  generalize hK : 14 * eu * (1 - eu) ^ 2 - 10 * eu / 9 = K at hK0
  have hGK : G + K ≤ e1.toRat := by
    rw [← hG, ← hK]
    have c := Rat.mul_le_mul_of_nonneg_left hb hu0
    have d := Rat.mul_le_mul_of_nonneg_left om3 (Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide)
      hiu) (Rat.le_of_lt heu))
    have e : ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 2 * (2 * eu) =
      2 * ((ieps : Rat) * u2.toRat) * eu * (1 - eu) ^ 2 + 14 * eu * (1 - eu) ^ 2 := by grind
    have e' : u2.toRat * (2 * (ieps : Rat) * eu * (1 - eu) ^ 3) = 2 * ((ieps : Rat) * u2.toRat) * eu * (1 - eu) ^ 3 := by
      grind
    grind
  generalize hC : Pn * e0.toRat = C
  have hC0 : 0 ≤ C := by rw [← hC]; exact Rat.le_of_lt (Rat.mul_pos hp e0p)
  have hR1 : 1 ≤ (1 + eu) * r1 ^ n := by
    have := one_le_rp n
    have := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ 1 + eu by grind) (Rat.le_of_lt (rp_pos n))
    grind
  have hR14 : (1 + eu) * r1 ^ n ≤ (1 + eu) * r1 ^ 14 :=
    Rat.mul_le_mul_of_nonneg_left (rp_mono hn14) (by grind)
  generalize hR : (1 + eu) * r1 ^ n = R at hR1 hR14
  have hCb : C * r1 ^ n ≤ (1 / 2 * (1 + eu) - Pn * e1.toRat) * R := by
    have s1 : Pn * hh.toRat ≤ 1 / 2 * (1 + eu) := by
      have := Rat.mul_le_mul_of_nonneg_left a2 (Rat.le_of_lt hp)
      have e : Pn * (1 / 2 / Pn * (1 + eu)) = 1 / 2 / Pn * Pn * (1 + eu) := by grind
      rw [e, hqP] at this; exact this
    have s2 : C ≤ (Pn * hh.toRat - Pn * e1.toRat) * (1 + eu) := by
      rw [← hC]
      have := Rat.mul_le_mul_of_nonneg_left b2 (Rat.le_of_lt hp)
      grind
    have s3 : C ≤ (1 / 2 * (1 + eu) - Pn * e1.toRat) * (1 + eu) := by
      have := Rat.mul_le_mul_of_nonneg_right s1 (show (0 : Rat) ≤ 1 + eu by grind)
      grind
    have := Rat.mul_le_mul_of_nonneg_right s3 (Rat.le_of_lt (rp_pos n))
    rw [← hR]; grind
  have hkey : C * r1 ^ n + Pn * G < (1 - eu) / 2 := by
    have hpe := Rat.le_of_lt (Rat.mul_pos hp e1p)
    have f1 : Pn * e1.toRat ≤ Pn * e1.toRat * R := by
      have := Rat.mul_le_mul_of_nonneg_left hR1 hpe; grind
    have f2 : 1 / 2 * (1 + eu) * R ≤ 1 / 2 * (1 + eu) * ((1 + eu) * r1 ^ 14) :=
      Rat.mul_le_mul_of_nonneg_left hR14 (by grind)
    have f3 : Pn * G ≤ Pn * e1.toRat - Pn * K := by
      have := Rat.mul_le_mul_of_nonneg_left hGK (Rat.le_of_lt hp); grind
    have f4 : K ≤ Pn * K := by have := Rat.mul_le_mul_of_nonneg_right h1p hK0; grind
    have := lr_const
    rw [hK] at this
    grind
  -- the loop
  have hY : x.toRat * (10 : Rat) ^ nd * (10 : Rat) ^ (((0 : Nat) : Int) + 1 - n) = T := by
    rw [← hT, Rat.mul_assoc, ← t10_add]; congr 2; omega
  have hPn' : (10 : Rat) ^ ((n : Int) - 1 - ((0 : Nat) : Int)) = Pn := by rw [← hPn]; congr 1; omega
  obtain ⟨d1, d2, M, d3, d4⟩ := qdLR_val n (x.toRat * (10 : Rat) ^ nd) G C k hG0 hC0
    (by rw [hPn]; exact hkey) (n + 1) 0 e0 u2 [] r u2f hu0 u210 (fun c hc => by simp at hc) rfl (by omega) df e0p
    (by rw [hPn', Rat.pow_zero, Rat.mul_one, ← hC, Rat.mul_comm]; exact Rat.le_refl)
    (by
      rw [hY]
      apply abs_le_iff.2
      have e0' : (10 : Rat) * ((revVal [] : Nat) : Rat) = 0 := by simp [revVal]
      rw [e0', show ((0 : Nat) : Int) = 0 from rfl, show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.one_mul, ← hG]
      constructor <;> grind) h
  exact ⟨d1, d2, ⟨M, by rw [d3]; congr 2; omega, d4⟩,
    qdLR_head n k (n + 1) 0 e0 u2 [] r u2f hu0 u210 ge48_nil df e0p e0h h⟩

/-- `u >= 1/2` from `1 <= u * Rq`. -/
theorem half_le_of_rq {u : Rat} (hu : 0 ≤ u) (h : 1 ≤ u * Rq) : 1 / 2 ≤ u := by
  have h2 : Rq ≤ 2 := by unfold Rq DQR.r1 DQR.eu; decide +kernel
  have := Rat.mul_le_mul_of_nonneg_left h2 hu
  grind

open DQR DQ in
/-- The quick path of the `leftright` modes (dtoa.c:2401-2471 with `ilim = ilim1 = n`), when it
returns digits, returns mode 2's rounding at `n` digits (`Sig`); `quick2_sig` is the same for
the loop of mode 2. -/
theorem quickLR_sig_aux (x : F64) (hx : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    (k : Int) (kc : Bool)
    (hK : D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc))
    (n : Int) (hn1 : 1 ≤ n) (hn14 : n ≤ 14) (r : List Nat × Int) (h : dtoaQuickG true x k n n n kc = some r) :
    Sig x.toRat n r ∧ HeadOK r.1 := by
  have hlowp := D2.pw_le_toRat hx hs hz
  have x0 : 0 < x.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
  have hx0 := Rat.le_of_lt x0
  have hm := DQ.k_margin hx hs hz
  have hlow := DQR.k_low hx hs hz
  have hq10 := DQ.qs_lt10 hx hs hz
  obtain ⟨kb1, kb2, hkns⟩ := k_bounds hx hs hz
  rw [hK] at hm hlow hq10 kb1 kb2 hkns
  simp only at hm hlow hq10 kb1 kb2 hkns
  obtain ⟨-, h308⟩ := hm
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hT : x.toRat * (10 : Rat) ^ (-k) < 10 := by
    have := Rat.mul_lt_mul_of_pos_right hkns (t10_pos (-k))
    rw [← t10_add, show k + 1 + -k = 1 by omega, t10_one] at this
    exact this
  have hn0 : (n == 0) = false := by simp; omega
  have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  unfold dtoaQuickG at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < n)) = true
  · -- the `k_check` step ran: `k - 1`, `u * 10`
    rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    rw [if_neg (by omega)] at h
    simp only at h
    obtain ⟨tf, tv⟩ := DQ.ten_hasVal
    have tp : 0 < (F64.ofInt 10).toRat := by rw [tv]; decide
    have hlim : u1.toRat * (F64.ofInt 10).toRat < overflowLimit := by
      rw [tv]; have : (10 : Rat) < overflowLimit := by decide +kernel
      grind
    obtain ⟨m1, m2, m3⟩ := mul_iv qf tf qp tp
      (by obtain ⟨Z, hZ⟩ := grid_mul qf 10; exact Or.inr ⟨Z, by rw [tv, ← hZ]; rfl⟩)
      hlim qiv (iv_eq tv) (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))) (by decide)
    obtain ⟨-, -, u2lt⟩ := DQ.mul10 qf (Rat.le_of_lt qp) hlt
    rw [← t10_neg_split] at m3
    have m3' := iv_mono m3 (show 1 + (2 * ie1 - 3 + 0) ≤ 2 * (ie1 + 1) - 3 by omega) (Rat.le_of_lt m2)
      (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _)))
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨nn, rfl⟩ : ∃ nn : Nat, n = nn := ⟨n.toNat, by omega⟩
    simp only [Int.toNat_natCast, show ((nn : Int) - 1).toNat = nn - 1 by omega] at h
    -- `x / 10 ** (k - 1)` is at least 1 (`k` is at most one too large) and below `10 * Rq`
    have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      have := Rat.mul_le_mul_of_nonneg_right kb1 (Rat.le_of_lt (t10_pos (-(k - 1))))
      rw [← t10_add, show (k - 1) + -(k - 1) = 0 by omega] at this
      exact this
    have hu2 : 1 / 2 ≤ (F64.mul u1 (F64.ofInt 10)).toRat := by
      apply half_le_of_rq (Rat.le_of_lt m2)
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      grind
    obtain ⟨d1', hsh, ⟨M, d2', d3'⟩, hH⟩ := tailLR x (nn - 1 - (k - 1)) _ (ie1 + 1) nn (k - 1) r m1 m2 u2lt hx0 m3'
      (by omega) (by omega) (by omega) (by omega) (by omega) hu2 h
    refine ⟨?_, hH⟩
    refine sig_of hn1 hn14 d1' hsh (by rw [d2']; congr 2; omega) d3' ?_
    have c2 : x.toRat * (10 : Rat) ^ (-(k - 1)) ≤ 10 * Rq := by
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      have a3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt u2lt) (Rat.le_of_lt (rp_pos 15))
      unfold Rq at *
      grind
    by_cases c3 : x.toRat * (10 : Rat) ^ (-(k - 1)) < 10
    · exact Or.inl ⟨c1, c3⟩
    · exact Or.inr (Or.inl ⟨Rat.not_lt.1 c3, c2⟩)
  · rw [if_neg hc] at h
    simp only at h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨nn, rfl⟩ : ∃ nn : Nat, n = nn := ⟨n.toNat, by omega⟩
    simp only [Int.toNat_natCast, show ((nn : Int) - 1).toNat = nn - 1 by omega] at h
    have hu2 : 1 / 2 ≤ u1.toRat := by
      cases hkc : kc
      · apply half_le_of_rq (Rat.le_of_lt qp)
        have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
          have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
          rw [← t10_add, show k + -k = 0 by omega] at this
          exact this
        have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
        have a1 := qiv.1
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.le_of_lt qp)
        grind
      · rw [hkc] at hc
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]
        have : u1.toRat < 1 := by grind
        simpa using this
    obtain ⟨d1', hsh, ⟨M, d2', d3'⟩, hH⟩ := tailLR x (nn - 1 - k) u1 ie1 nn k r qf qp hu10 hx0 qiv qie2 (by omega)
      (by omega) (by omega) (by omega) hu2 h
    refine ⟨?_, hH⟩
    refine sig_of hn1 hn14 d1' hsh (by rw [d2']; congr 2; omega) d3' ?_
    cases hkc : kc
    · -- the `tens[k]` check ran: `k` is exact
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
        have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
        rw [← t10_add, show k + -k = 0 by omega] at this
        exact this
      exact Or.inl ⟨c1, hT⟩
    · -- `u >= 1` in floating point: `x / 10 ** k >= 1 / Rq`
      rw [hkc] at hc
      have hge : 1 ≤ u1.toRat := by
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]; simpa using hl
      have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) * Rq := by
        have a1 := qiv.2
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.mul_nonneg hx0 (Rat.le_of_lt hpk))
        grind
      by_cases c3 : 1 ≤ x.toRat * (10 : Rat) ^ (-k)
      · exact Or.inl ⟨c3, hT⟩
      · exact Or.inr (Or.inr ⟨c1, Rat.not_le.1 c3⟩)

theorem quickLR_sig : QuickLRSig :=
  fun x hx hs hz k kc hK n hn1 hn14 r h => quickLR_sig_aux x hx hs hz k kc hK n hn1 hn14 r h

/-- dtoa.c:2442-2471 under `leftright`, after the `k_check` step: `eps`, the `ilim == 0` case
(`one_digit` / `no_digits`, the same code as in modes 2 and 3) and the Steele & White loop. -/
def tailLRF (u2 : F64) (ieps : Nat) (ilim k nd : Int) : Option (List Nat × Int) :=
  let eps0 := F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)
  let eps1 := setWord0 eps0 (word0 eps0 + 2 ^ 32 - (P - 1) * Exp_msk1)
  if ilim == 0 then
    let u3 := F64.sub u2 (F64.ofInt 5)
    if F64.gt u3 eps1 then some ([49], k + 1)
    else if F64.lt u3 eps1.neg then some ([], -1 - nd)
    else none
  else
    quickDigitsLR ilim (ilim.toNat + 1) 0 (F64.sub (F64.div dHalf (tens (ilim - 1).toNat)) eps1) u2 [] k

theorem dtoaQuickG_true (u0 : F64) (k0 ilim0 ilim1 nd : Int) (kc : Bool) :
    dtoaQuickG true u0 k0 ilim0 ilim1 nd kc =
      (let (u1, ieps1) := quickScale u0 k0
       let adj : Option (F64 × Nat × Int × Int) :=
         if kc && F64.lt u1 d1 && decide (0 < ilim0) then
           if ilim1 ≤ 0 then none
           else some (F64.mul u1 (F64.ofInt 10), ieps1 + 1, ilim1, k0 - 1)
         else some (u1, ieps1, ilim0, k0)
       match adj with
       | none => none
       | some (u2, ieps, ilim, k) => tailLRF u2 ieps ilim k nd) := rfl

open DQ in
/-- `tail_val` for the `leftright` tail: the half-even rounding of `x * 10 ** ndigits`. -/
theorem tailG (x : F64) (nd : Int) (u2 : F64) (ieps : Nat) (ilim k : Int) (r : List Nat × Int)
    (u2f : u2.isFinite = true) (u20 : 0 < u2.toRat) (u210 : u2.toRat < 10) (hx0 : 0 ≤ x.toRat)
    (hiv : Iv u2.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * ieps - 3)) (hie2 : 2 ≤ ieps) (hie9 : ieps ≤ 9)
    (hil : ilim = nd + k + 1) (hil0 : 0 ≤ ilim) (hil14 : ilim ≤ 14)
    (hz : ilim = 0 → x.toRat * (10 : Rat) ^ (-k) < 10) (hu2 : ilim ≠ 0 → 1 / 2 ≤ u2.toRat)
    (h : tailLRF u2 ieps ilim k nd = some r) :
    AllDig r.1 ∧ (∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M) ∧ HeadOK r.1 := by
  unfold tailLRF at h
  by_cases h0 : ilim = 0
  · have hb : (ilim == 0) = true := by simp [h0]
    obtain ⟨d1, M, d2, d3⟩ := tail_val x nd u2 ieps ilim k r u2f u20 u210 hx0 hiv hie2 hie9 hil hil0 hil14 hz
      (by simp only [hb, ↓reduceIte] at h ⊢; exact h)
    refine ⟨d1, ⟨M, d2, d3⟩, ?_⟩
    -- `one_digit` / `no_digits` (dtoa.c:2444-2452)
    simp only [hb, ↓reduceIte] at h
    split at h
    · cases h; exact headOK_one
    · split at h
      · cases h; exact headOK_nil
      · cases h
  · have hb : (ilim == 0) = false := by simp [h0]
    have hu2' := hu2 h0
    obtain ⟨n, rfl⟩ : ∃ n : Nat, ilim = n := ⟨ilim.toNat, by omega⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast,
      show ((n : Int) - 1).toNat = n - 1 by omega] at h
    obtain ⟨d1, -, ⟨M, d2, d3⟩, hH⟩ := tailLR x nd u2 ieps n k r u2f u20 u210 hx0 hiv hie2 hie9 hil (by omega)
      (by omega) hu2' h
    exact ⟨d1, ⟨M, d2, d3⟩, hH⟩

/-- `DtoaQuickRounds` for the `leftright` quick path of mode 5: when it returns digits, they
are the half-even rounding of `x * 10 ** ndigits`. -/
def DtoaQuickRoundsLR : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.sign = false → x.isZero = false →
    ∀ (k : Int) (kc : Bool),
    D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc) →
    0 ≤ nd + k + 1 → nd + k + 1 ≤ 14 →
    ∀ r, dtoaQuickG true x k (nd + k + 1) (nd + k) nd kc = some r →
      AllDig r.1 ∧ (∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
        IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M) ∧ HeadOK r.1

open DQR DQ in
/-- The quick path of mode 5 (dtoa.c:2401-2471 under `leftright`), as `dtoaQuickRounds_proven`
for mode 3. -/
theorem dtoaQuickRoundsLR_proven : DtoaQuickRoundsLR := by
  intro x nd hx hs hz k kc hK hil0 hil14 r h
  have hlowp := D2.pw_le_toRat hx hs hz
  have x0 : 0 < x.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
  have hx0 := Rat.le_of_lt x0
  obtain ⟨kb1, kb2, -⟩ := k_bounds hx hs hz
  rw [hK] at kb1 kb2
  simp only at kb1 kb2
  have hm := DQ.k_margin hx hs hz
  have hkns := D2.k_ns hx hs hz
  have hlow := k_low hx hs hz
  have hq10 := DQ.qs_lt10 hx hs hz
  rw [hK] at hm hkns hlow hq10
  simp only at hm hkns hlow hq10
  obtain ⟨-, h308⟩ := hm
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hT : x.toRat * (10 : Rat) ^ (-k) < 10 := by
    have := Rat.mul_lt_mul_of_pos_right hkns (t10_pos (-k))
    rw [← t10_add, show k + 1 + -k = 1 by omega, t10_one] at this
    exact this
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  rw [dtoaQuickG_true] at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < nd + k + 1)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    by_cases hil1 : nd + k ≤ 0
    · rw [if_pos hil1] at h; simp at h
    rw [if_neg hil1] at h
    simp only at h
    obtain ⟨tf, tv⟩ := DQ.ten_hasVal
    have tp : 0 < (F64.ofInt 10).toRat := by rw [tv]; decide
    have hlim : u1.toRat * (F64.ofInt 10).toRat < overflowLimit := by
      rw [tv]; have : (10 : Rat) < overflowLimit := by decide +kernel
      grind
    obtain ⟨m1, m2, m3⟩ := mul_iv qf tf qp tp
      (by obtain ⟨Z, hZ⟩ := grid_mul qf 10; exact Or.inr ⟨Z, by rw [tv, ← hZ]; rfl⟩)
      hlim qiv (iv_eq tv) (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))) (by decide)
    obtain ⟨-, -, u2lt⟩ := DQ.mul10 qf (Rat.le_of_lt qp) hlt
    have eT : x.toRat * (10 : Rat) ^ (-k) * 10 = x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      rw [show -(k - 1) = -k + 1 by omega, t10_add, t10_one, Rat.mul_assoc]
    rw [eT] at m3
    have m3' := iv_mono m3 (show 1 + (2 * ie1 - 3 + 0) ≤ 2 * (ie1 + 1) - 3 by omega) (Rat.le_of_lt m2)
      (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _)))
    have hu2 : 1 / 2 ≤ (F64.mul u1 (F64.ofInt 10)).toRat := by
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-(k - 1)) := by
        have := Rat.mul_le_mul_of_nonneg_right kb1 (Rat.le_of_lt (t10_pos (-(k - 1))))
        rw [← t10_add, show (k - 1) + -(k - 1) = 0 by omega] at this
        exact this
      have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
      apply half_le_of_rq (Rat.le_of_lt m2)
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      grind
    exact tailG x nd _ (ie1 + 1) (nd + k) (k - 1) r m1 m2 u2lt hx0 m3'
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => hu2) h
  · rw [if_neg hc] at h
    simp only at h
    have hu2 : nd + k + 1 ≠ 0 → 1 / 2 ≤ u1.toRat := by
      intro hn0
      cases hkc : kc
      · apply half_le_of_rq (Rat.le_of_lt qp)
        have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
        have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
          have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
          rw [← t10_add, show k + -k = 0 by omega] at this
          exact this
        have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
        have a1 := qiv.1
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.le_of_lt qp)
        grind
      · rw [hkc] at hc
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]
        have : u1.toRat < 1 := by grind
        simpa using this
    exact tailG x nd u1 ie1 (nd + k + 1) k r qf qp hu10 hx0 qiv qie2 (by omega) rfl hil0 hil14
      (fun _ => hT) hu2 h

open DQ in
/-- `tailG` with the shape of the result: the `one_digit` / `no_digits` exits (dtoa.c:2444-2452),
or a run in shape. -/
theorem tailG_shape (x : F64) (nd : Int) (u2 : F64) (ieps : Nat) (ilim k : Int) (r : List Nat × Int)
    (u2f : u2.isFinite = true) (u20 : 0 < u2.toRat) (u210 : u2.toRat < 10) (hx0 : 0 ≤ x.toRat)
    (hiv : Iv u2.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * ieps - 3)) (hie2 : 2 ≤ ieps) (hie9 : ieps ≤ 9)
    (hil : ilim = nd + k + 1) (hil0 : 0 ≤ ilim) (hil14 : ilim ≤ 14)
    (hz : ilim = 0 → x.toRat * (10 : Rat) ^ (-k) < 10) (hu2 : ilim ≠ 0 → 1 / 2 ≤ u2.toRat)
    (h : tailLRF u2 ieps ilim k nd = some r) :
    AllDig r.1 ∧ (∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M) ∧
      ((r = ([49], k + 1) ∨ r = ([], -1 - nd)) ∨ (1 ≤ ilim ∧ Shape k ilim r)) := by
  unfold tailLRF at h
  by_cases h0 : ilim = 0
  · have hb : (ilim == 0) = true := by simp [h0]
    obtain ⟨d1, M, d2, d3⟩ := tail_val x nd u2 ieps ilim k r u2f u20 u210 hx0 hiv hie2 hie9 hil hil0 hil14 hz
      (by simp only [hb, ↓reduceIte] at h ⊢; exact h)
    refine ⟨d1, ⟨M, d2, d3⟩, ?_⟩
    -- `one_digit` / `no_digits` (dtoa.c:2444-2452)
    simp only [hb, ↓reduceIte] at h
    split at h
    · cases h; exact Or.inl (Or.inl rfl)
    · split at h
      · cases h; exact Or.inl (Or.inr rfl)
      · cases h
  · have hb : (ilim == 0) = false := by simp [h0]
    have hu2' := hu2 h0
    obtain ⟨n, rfl⟩ : ∃ n : Nat, ilim = n := ⟨ilim.toNat, by omega⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast,
      show ((n : Int) - 1).toNat = n - 1 by omega] at h
    obtain ⟨d1, hsh, ⟨M, d2, d3⟩, -⟩ := tailLR x nd u2 ieps n k r u2f u20 u210 hx0 hiv hie2 hie9 hil (by omega)
      (by omega) hu2' h
    exact ⟨d1, ⟨M, d2, d3⟩, Or.inr ⟨by omega, hsh⟩⟩

open DQR DQ in
/-- The quick path of mode 5 (dtoa.c:2401-2471 under `leftright`, `ilim = ndigits + k + 1`):
what it returns has a nonzero leading digit, or is the `no_digits` exit (as `DLead.quick3_lead`). -/
theorem quick5_lead (x : F64) (nd : Int) (hx : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    (k : Int) (kc : Bool)
    (hK : D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc))
    (hil0 : 0 ≤ nd + k + 1) (hil14 : nd + k + 1 ≤ 14) (r : List Nat × Int)
    (h : dtoaQuickG true x k (nd + k + 1) (nd + k) nd kc = some r) : DLead.LeadR nd r := by
  have hlowp := D2.pw_le_toRat hx hs hz
  have x0 : 0 < x.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
  have hx0 := Rat.le_of_lt x0
  obtain ⟨kb1, kb2, -⟩ := k_bounds hx hs hz
  rw [hK] at kb1 kb2
  simp only at kb1 kb2
  have hm := DQ.k_margin hx hs hz
  have hkns := D2.k_ns hx hs hz
  have hlow := k_low hx hs hz
  have hq10 := DQ.qs_lt10 hx hs hz
  rw [hK] at hm hkns hlow hq10
  simp only at hm hkns hlow hq10
  obtain ⟨-, h308⟩ := hm
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hT : x.toRat * (10 : Rat) ^ (-k) < 10 := by
    have := Rat.mul_lt_mul_of_pos_right hkns (t10_pos (-k))
    rw [← t10_add, show k + 1 + -k = 1 by omega, t10_one] at this
    exact this
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  rw [dtoaQuickG_true] at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < nd + k + 1)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    by_cases hil1 : nd + k ≤ 0
    · rw [if_pos hil1] at h; simp at h
    rw [if_neg hil1] at h
    simp only at h
    obtain ⟨tf, tv⟩ := DQ.ten_hasVal
    have tp : 0 < (F64.ofInt 10).toRat := by rw [tv]; decide
    have hlim : u1.toRat * (F64.ofInt 10).toRat < overflowLimit := by
      rw [tv]; have : (10 : Rat) < overflowLimit := by decide +kernel
      grind
    obtain ⟨m1, m2, m3⟩ := mul_iv qf tf qp tp
      (by obtain ⟨Z, hZ⟩ := grid_mul qf 10; exact Or.inr ⟨Z, by rw [tv, ← hZ]; rfl⟩)
      hlim qiv (iv_eq tv) (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))) (by decide)
    obtain ⟨-, -, u2lt⟩ := DQ.mul10 qf (Rat.le_of_lt qp) hlt
    have eT : x.toRat * (10 : Rat) ^ (-k) * 10 = x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      rw [show -(k - 1) = -k + 1 by omega, t10_add, t10_one, Rat.mul_assoc]
    rw [eT] at m3
    have m3' := iv_mono m3 (show 1 + (2 * ie1 - 3 + 0) ≤ 2 * (ie1 + 1) - 3 by omega) (Rat.le_of_lt m2)
      (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _)))
    have hu2 : 1 / 2 ≤ (F64.mul u1 (F64.ofInt 10)).toRat := by
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-(k - 1)) := by
        have := Rat.mul_le_mul_of_nonneg_right kb1 (Rat.le_of_lt (t10_pos (-(k - 1))))
        rw [← t10_add, show (k - 1) + -(k - 1) = 0 by omega] at this
        exact this
      have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
      apply half_le_of_rq (Rat.le_of_lt m2)
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      grind
    obtain ⟨d1', ⟨M, d2', d3'⟩, hsr⟩ := tailG_shape x nd _ (ie1 + 1) (nd + k) (k - 1) r m1 m2 u2lt hx0 m3'
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => hu2) h
    rcases hsr with (hr1 | hr1) | ⟨hn1, hsh⟩
    · rw [hr1]; exact DLead.lead_one _ _
    · rw [hr1]; exact DLead.lead_nil _
    refine DLead.lead_of_sig (sig_of hn1 (by omega) d1' hsh
      (by rw [d2']; congr 2; omega) (by rw [show nd + k - 1 - (k - 1) = nd by omega]; exact d3') ?_)
    have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
    have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      have := Rat.mul_le_mul_of_nonneg_right kb1 (Rat.le_of_lt (t10_pos (-(k - 1))))
      rw [← t10_add, show (k - 1) + -(k - 1) = 0 by omega] at this
      exact this
    have c2 : x.toRat * (10 : Rat) ^ (-(k - 1)) ≤ 10 * Rq := by
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      have a3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt u2lt) (Rat.le_of_lt (rp_pos 15))
      unfold Rq at *
      grind
    by_cases c3 : x.toRat * (10 : Rat) ^ (-(k - 1)) < 10
    · exact Or.inl ⟨c1, c3⟩
    · exact Or.inr (Or.inl ⟨Rat.not_lt.1 c3, c2⟩)
  · rw [if_neg hc] at h
    simp only at h
    have hu2 : nd + k + 1 ≠ 0 → 1 / 2 ≤ u1.toRat := by
      intro hn0
      cases hkc : kc
      · apply half_le_of_rq (Rat.le_of_lt qp)
        have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
        have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
          have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
          rw [← t10_add, show k + -k = 0 by omega] at this
          exact this
        have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
        have a1 := qiv.1
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.le_of_lt qp)
        grind
      · rw [hkc] at hc
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]
        have : u1.toRat < 1 := by grind
        simpa using this
    obtain ⟨d1', ⟨M, d2', d3'⟩, hsr⟩ := tailG_shape x nd u1 ie1 (nd + k + 1) k r qf qp hu10 hx0 qiv qie2
      (by omega) rfl hil0 hil14 (fun _ => hT) hu2 h
    rcases hsr with (hr1 | hr1) | ⟨hn1, hsh⟩
    · rw [hr1]; exact DLead.lead_one _ _
    · rw [hr1]; exact DLead.lead_nil _
    refine DLead.lead_of_sig (sig_of hn1 hil14 d1' hsh
      (by rw [d2']; congr 2; omega) (by rw [show nd + k + 1 - 1 - k = nd by omega]; exact d3') ?_)
    have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
    cases hkc : kc
    · have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
        have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
        rw [← t10_add, show k + -k = 0 by omega] at this
        exact this
      exact Or.inl ⟨c1, hT⟩
    · rw [hkc] at hc
      have hge : 1 ≤ u1.toRat := by
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]; simpa using hl
      have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) * Rq := by
        have a1 := qiv.2
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.mul_nonneg hx0 (Rat.le_of_lt hpk))
        grind
      by_cases c3 : 1 ≤ x.toRat * (10 : Rat) ^ (-k)
      · exact Or.inl ⟨c3, hT⟩
      · exact Or.inr (Or.inr ⟨c1, Rat.not_le.1 c3⟩)

/-! ## Modes 5 and 9 -/

/-- A finite positive double is `M * 10 ** e` with `M < 10 ** 800` (its exact decimal
expansion). -/
theorem dec_exact {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    ∃ (M : Nat) (e : Int), M < 10 ^ 800 ∧ x.toRat = (M : Rat) * (10 : Rat) ^ e := by
  rw [toRat_pos_eq hf hs]
  have hm := mant_lt x
  have hl0 := lsbExp_ge x
  have hl1 := lsbExp_le x hf
  by_cases h0 : 0 ≤ x.lsbExp
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨x.mant * 2 ^ t, 0, ?_, ?_⟩
    · have : 2 ^ t ≤ 2 ^ 971 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : x.mant * 2 ^ t < 2 ^ 53 * 2 ^ 971 := Nat.mul_lt_mul_of_lt_of_le hm this (Nat.two_pow_pos _)
      have h3 : 2 ^ 53 * 2 ^ 971 < 10 ^ 800 := by decide +kernel
      omega
    · rw [ht, pw_natCast]; push_cast; simp
  · obtain ⟨t, ht⟩ : ∃ t : Nat, x.lsbExp = -(t : Int) := ⟨(-x.lsbExp).toNat, by omega⟩
    refine ⟨x.mant * 5 ^ t, -(t : Int), ?_, ?_⟩
    · have : 5 ^ t ≤ 5 ^ 1074 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : x.mant * 5 ^ t < 2 ^ 53 * 5 ^ 1074 := Nat.mul_lt_mul_of_lt_of_le hm this (Nat.pow_pos (by decide))
      have h3 : 2 ^ 53 * 5 ^ 1074 < 10 ^ 800 := by decide +kernel
      omega
    · rw [ht, pw_neg, pw_natCast, Dk.z10_neg]
      have h10 : ((10 ^ t : Nat) : Rat) = ((2 ^ t : Nat) : Rat) * ((5 ^ t : Nat) : Rat) := by
        rw [← Rat.natCast_mul, ← Nat.mul_pow]
      have h5 : ((5 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast Nat.pow_pos (by decide))
      have h2 : ((2 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast Nat.two_pow_pos t)
      rw [h10, Rat.inv_mul_rev]
      push_cast
      rw [Rat.mul_assoc, ← Rat.mul_assoc ((5 : Rat) ^ t), Rat.mul_inv_cancel _ (by push_cast at h5; exact h5),
        Rat.one_mul]

/-- The mode 0 digits are fewer than 801: the exact decimal expansion lies in the interval. -/
theorem len_bound {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {lo hi : Rat} {ev : Bool}
    (hlo : 0 < lo) (hhi : 0 < hi) {n : Nat} (h : NoShortV x.toRat lo hi ev n) : n < 800 := by
  apply Nat.not_le.1; intro hn
  obtain ⟨M, e, hM, hv⟩ := dec_exact hf hs
  have : M < 10 ^ n := Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hn)
  apply h M e this
  rw [← hv]
  exact ⟨Or.inl (by grind), Or.inl (by grind)⟩

theorem t10_unique {X : Rat} {a b : Int} (h1 : (10 : Rat) ^ a ≤ X) (h2 : X < (10 : Rat) ^ (a + 1))
    (h3 : (10 : Rat) ^ b ≤ X) (h4 : X < (10 : Rat) ^ (b + 1)) : a = b := by
  apply Int.le_antisymm
  · apply Int.not_lt.1; intro h
    have := Dk.ten_le (show b + 1 ≤ a by omega); grind
  · apply Int.not_lt.1; intro h
    have := Dk.ten_le (show a + 1 ≤ b by omega); grind

theorem bigPath45_small (u : F64) (b : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool) (b2 s2 : Int)
    (b5 s5 : Nat) (k ilim ilim1 nd : Int) (sg : Bool) (hc : (0 ≤ be && k ≤ Int_max) = true) :
    bigPathV45 u 5 b be bbits denorm kc b2 s2 b5 s5 k ilim ilim1 nd sg =
      D2.bigPathV u 3 b be bbits denorm kc b2 s2 b5 s5 k ilim ilim1 nd sg := by
  unfold bigPathV45 D2.bigPathV
  simp only [if_pos hc]

/-- What mode 3 returns, for a value `y = |x|` and a sign `sg`: the sign, ASCII digits reading
the half-even rounding of `y` at `10 ** -nd`, no trailing `0`, and `DLead.LeadDecpt` (empty with
`decpt = -nd` after the clamp, or a leading digit other than `0` with
`10 ** (decpt - 1) <= value < 10 ** decpt`). -/
def Mode3R (sg : Bool) (y : Rat) (nd : Int) (out : DtoaOut) : Prop :=
  out.sign = sg ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
    (∃ M : Int, digitsValue out = (M : Rat) * (10 : Rat) ^ (-nd) ∧ IsRoundHalfEven (y * (10 : Rat) ^ nd) M) ∧
    NoTrailZero out ∧ DLead.LeadDecpt nd out

open D2 Dt Dk in
/-- Modes 5 and 9, every path (dtoa.c:2197-2814 with `mode = 5`, `leftright = 1`, the `ilim` of
mode 3 after the clamp): next to the mode 0 run, the result is the mode 0 result when that one
ends at or above `10 ** -ndigits`, else mode 3's rounding; with the quick path (`tq`, mode 5) and
`ndigits + E + 1 <= 14`, the quick path may also return mode 3's rounding. -/
theorem mode5_core (tq : Bool) (x0 : F64) (hx0 : x0.isFinite = true) (hz0 : x0.isZero = false) (nd : Int)
    (hnd0 : -(2 : Int) ^ 31 ≤ nd) (hnd1 : nd < 2 ^ 31) (E : Int) (hE1 : (10 : Rat) ^ E ≤ x0.abs.toRat)
    (hE2 : x0.abs.toRat < (10 : Rat) ^ (E + 1)) :
    ∃ (r0 : List Nat × Int) (o : DtoaOut),
      _Py_dg_dtoa x0 0 0 = some { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∧
      dtoaV45 x0 5 tq nd = some o ∧
      (if (r0.1.length : Int) ≤ nd + E + 1 then
        (o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∨
          (tq = true ∧ nd + E + 1 ≤ 14 ∧ Mode3R x0.sign x0.abs.toRat nd o))
      else Mode3R x0.sign x0.abs.toRat nd o) := by
  obtain ⟨r0, h0, hd0, hin0, hns0, -⟩ := shortest_core x0 0 (Or.inl rfl) hx0 hz0 0
  simp only [show ((0 : Nat) != 1) = true from rfl, Bool.true_and] at hin0 hns0
  refine ⟨r0, ?_⟩
  suffices H : ∃ o, dtoaV45 x0 5 tq nd = some o ∧
      (if (r0.1.length : Int) ≤ nd + E + 1 then
        (o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x0.sign } ∨
          (tq = true ∧ nd + E + 1 ≤ 14 ∧ Mode3R x0.sign x0.abs.toRat nd o))
      else Mode3R x0.sign x0.abs.toRat nd o) by
    obtain ⟨o, h1, h2⟩ := H
    exact ⟨o, h0, h1, h2⟩
  obtain ⟨hs, hx, -⟩ := abs_facts hx0
  have hz' : x0.abs.isZero = false := by
    obtain ⟨-, h2, h3⟩ := abs_fields x0
    unfold F64.isZero at hz0 ⊢; rw [h2, h3]; exact hz0
  have hexp : (word0 x0.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word hs]; have := (isFinite_eq _).1 hx; simp [Exp_mask]; omega
  rw [DS.dtoa_eqLR x0 0 0 (Or.inl rfl)] at h0
  unfold DS.dtoaVLR at h0
  unfold dtoaV45
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
  rw [if_neg (by simp [hz'])] at h0 ⊢
  generalize x0.sign = sg at h0 ⊢
  generalize x0.abs = x at hs hx hz' hexp hin0 hns0 h0 hE1 hE2 ⊢
  clear hx0 hz0
  have uf := hx
  have us := hs
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨hden, hi1n⟩ := trip_den us (d2b x).2.1 (d2b x).2.2
  have hK := k_ns uf us hz'
  have hlow := pw_le_toRat uf us hz'
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hbb53 := bbits_le uf us hz'
  have hx0 : 0 ≤ x.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x
  rw [abs_of_nonneg hx0] at hD1
  -- the clamp of dtoa.c:2385-2388
  generalize hc : clampNdigits nd = c
  have hc0 : -precisionMax ≤ c ∧ c ≤ precisionMax ∧ (-precisionMax ≤ nd → nd ≤ precisionMax → c = nd) ∧
      (precisionMax < nd → c = precisionMax) ∧ (nd < -precisionMax → c = -precisionMax) := by
    rw [← hc]; unfold clampNdigits precisionMax at *
    split
    · omega
    · split <;> omega
  unfold precisionMax at hc0
  have hq' := fun k kc => dtoaQuickRoundsLR_proven x c uf us hz' k kc
  have hqL := fun k kc => quick5_lead x c uf us hz' k kc
  have hk308 := (DQ.k_margin uf us hz').2
  have hbb : 1 ≤ (d2b x).2.2 := by
    rcases Nat.eq_zero_or_pos (d2b x).2.2 with h | h
    · rw [h] at hD3 hD4; simp at hD3 hD4; omega
    · exact h
  have hpw : pw (tripOf x (d2b x).2.1 (d2b x).2.2).2.1 ≤ x.toRat := by
    rw [ti, ← hD1]
    rw [show (d2b x).2.1 + ((d2b x).2.2 : Int) - 1 = (((d2b x).2.2 - 1 : Nat) : Int) + (d2b x).2.1 by omega,
      pw_add, pw_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD3) (Rat.le_of_lt (pw_pos _))
  generalize hT : tripOf x (d2b x).2.1 (d2b x).2.2 = T at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw h0 hq' hqL hk308 ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw h0 hq' hqL hk308 ⊢
  obtain ⟨ku1, ku2⟩ := k_up x tf t1 t2 ti0 ti1
  obtain ⟨hkl0, hklc⟩ := DS.k_low uf tf t1 t2 ti0 ti1 hpw
  have hkc := kOf_kc x d2' i1
  have hknn : 0 ≤ i1 → 1 ≤ x.toRat → 0 ≤ (kOf x d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x d2' i1 = KK at hK ku1 ku2 hkl0 hklc hkc hknn h0 hq' hqL hk308 ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at hK ku1 ku2 hkl0 hklc hkc hknn h0 hq' hqL hk308 ⊢
  have hq5 := hq' k kc rfl
  have hq5L := hqL k kc rfl
  clear hq' hqL
  generalize hDD : d2b x = D at hDn hD1 hD3 hD4 hbe ti hbb53 hbb h0 ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti hbb53 hbb h0 ⊢
  have hhi0 : 0 < hiH x := by unfold hiH; exact pw_pos _
  have hlo0 := loH_pos x
  have hXlo := lo_lt_x uf us hz'
  -- `k` and the exponent `E`
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc'
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hEk : E ≤ k := by
    apply Int.not_lt.1; intro h
    have := Dk.ten_le (show k + 1 ≤ E by omega); grind
  have hEk' : k - 1 ≤ E := by
    apply Int.not_lt.1; intro h
    have := Dk.ten_le (show E + 1 ≤ k - 1 by omega); grind
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hbe' : -1074 ≤ be := by
    have : -1074 ≤ x.lsbExp := by unfold F64.lsbExp; omega
    omega
  have hsm : 0 ≤ be → 0 ≤ k := by
    intro h
    apply hknn (by omega)
    obtain ⟨Eb, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← hD1, pw_natCast]
    have hb1 : 1 ≤ b.val := Nat.le_trans (Nat.one_le_two_pow) hD3
    have : 1 ≤ b.val * 2 ^ Eb := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact_mod_cast this
  -- the mode 0 digits: at least one, fewer than 801
  have hL1 : 1 ≤ r0.1.length := by
    rcases Nat.eq_zero_or_pos r0.1.length with h | h
    · exfalso
      have hnil : r0.1 = [] := List.eq_nil_of_length_eq_zero h
      have hv : outVal r0 = 0 := by unfold outVal; rw [hnil]; simp [revVal]
      rw [hv] at hin0
      rcases hin0.1 with h1 | ⟨h1, -⟩ <;> grind
    · exact h
  have hL800 : r0.1.length ≤ 800 := by
    have := len_bound uf us hlo0 hhi0 hns0; omega
  obtain ⟨hL3, -⟩ := mode3NoWrap_proven nd k hnd0 hnd1 (by omega) (by omega)
  rw [hc] at hL3
  have hL : limits45 5 nd k = (c + k + 1, c + k, c) := by
    simp only [limits45, show ((5 : Nat) == 2 || (5 : Nat) == 4) = false from rfl,
      show ((5 : Nat) == 3 || (5 : Nat) == 5) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    exact hL3
  simp only [hL]
  -- from the rounding at `c` to the rounding at `ndigits` (as in `mode3_core`)
  have fin3 : ∀ (r : List Nat × Int) (M : Int), AllDig r.1 → outVal r = (M : Rat) * (10 : Rat) ^ (-c) →
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ c) M → HeadOK r.1 → DLead.LeadR c r →
      Mode3R sg x.toRat nd { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } := by
    intro r M hd hv hM hH hL
    have hLO := DLead.lead_out sg hd hL hc
    have hdv : digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } = outVal r := by
      rw [digitsValue_eq]
    have hdd : ∀ c ∈ r.1.reverse, isDigit c = true := fun c hc => hd c (List.mem_reverse.1 hc)
    by_cases hlo : nd < -(2147483647 - 1024)
    · have hcm := hc0.2.2.2.2 hlo
      obtain ⟨q0, q1⟩ := tiny_scale hx0 hK hk308 (show c ≤ -310 by omega)
      obtain ⟨p0, p1⟩ := tiny_scale hx0 hK hk308 (show nd ≤ -310 by omega)
      have hM0 : M = 0 := int_pin hM (by push_cast; grind) (by push_cast; grind)
      refine ⟨rfl, hdd, ⟨0, ?_, ?_⟩, noTrail_of_head hH sg, hLO⟩
      · rw [hdv, hv, hM0]; simp
      · unfold IsRoundHalfEven
        refine ⟨?_, fun _ => by decide⟩
        have e0 : x.toRat * (10 : Rat) ^ nd - ((0 : Int) : Rat) = x.toRat * (10 : Rat) ^ nd := by push_cast; grind
        rw [e0, abs_of_nonneg p0]
        exact Rat.le_of_lt p1
    by_cases hhi : (2147483647 - 1024) < nd
    · have hcm := hc0.2.2.2.1 hhi
      obtain ⟨Wc, hWc⟩ := int_of_large uf (c := c) (by omega)
      obtain ⟨Wn, hWn⟩ := int_of_large uf (c := nd) (by omega)
      rw [abs_of_nonneg hx0] at hWc hWn
      rw [hWc] at hM
      have hMW := rhe_int hM
      refine ⟨rfl, hdd, ⟨Wn, ?_, by rw [hWn]; exact rhe_exact Wn⟩, noTrail_of_head hH sg, hLO⟩
      rw [hdv, hv, hMW, ← hWc, ← hWn, Rat.mul_assoc, Rat.mul_assoc, ← t10_add, ← t10_add,
        show c + -c = 0 by omega, show nd + -nd = 0 by omega]
    · have hcd := hc0.2.2.1 (by omega) (by omega)
      subst hcd
      exact ⟨rfl, hdd, ⟨M, by rw [hdv]; exact hv, hM⟩, noTrail_of_head hH sg, hLO⟩
  -- the small-integer and bignum paths (dtoa.c:2501-2787)
  have hBP : ∃ o, bigPathV45 x 5 b be bbits denorm kc (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1
      (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k (c + k + 1) (c + k) c sg = some o ∧
      (if (r0.1.length : Int) ≤ nd + E + 1 then o = { digits := r0.1.reverse, decpt := r0.2 + 1, sign := sg }
       else Mode3R sg x.toRat nd o) := by
    by_cases hc : (0 ≤ be && k ≤ Int_max) = true
    · have hc' := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      obtain ⟨hbe0, hk14⟩ := hc'
      unfold Int_max at hk14
      unfold DS.bigPathVLR at h0
      simp only [if_pos hc] at h0
      obtain ⟨Eb, hEb⟩ := Int.eq_ofNat_of_zero_le hbe0
      have hU : x.toRat = ((b.val * 2 ^ Eb : Nat) : Rat) := by
        rw [← hD1, hEb, pw_natCast]; push_cast; rfl
      have hb1 : 1 ≤ b.val := Nat.le_trans Nat.one_le_two_pow hD3
      have hU1 : 1 ≤ b.val * 2 ^ Eb := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have h1 : 1 ≤ x.toRat := by rw [hU]; exact_mod_cast hU1
      have hk00 := hknn (by omega) h1
      have hkcf : kc = false := by
        cases kc
        · rfl
        · have := hkc rfl; omega
      have hXK := hklc hkcf
      have hEm : E = k := t10_unique hE1 hE2 hXK hK
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk00
      have hn' : ¬ (decide ((0 : Int) < 0) && decide ((-1 : Int) ≤ 0)) = true := by decide
      rw [if_neg hn'] at h0
      rw [hm] at h0
      simp only [Int.toNat_natCast] at h0
      obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
      have hD48 : 10 ^ m < 2 ^ 48 := by
        have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hUlt : b.val * 2 ^ Eb < 10 * 10 ^ m := by
        rw [hU, hm, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
        have := Rat.natCast_lt_natCast.1 hK
        rw [Nat.pow_succ] at this; omega
      obtain ⟨d, rest, h1r, -, hlen, -, -, -⟩ := smallInt0 (D := 10 ^ m) ⟨tf', tv'⟩
        (Nat.one_le_pow _ _ (by decide)) hD48 40 1 x [] (m : Int) (b.val * 2 ^ Eb) m (by omega)
        (Nat.dvd_mul_left _ _) ⟨uf, hU⟩ (by omega) hUlt (fun c hc => by simp at hc) rfl
      have hr0 : smallIntDigits (tens m) (-1) 40 1 x [] (m : Int) = r0 := fin_inj (Option.some.inj h0)
      have hL15 : r0.1.length ≤ m + 1 := by rw [← hr0, h1r]; simp only [List.length_nil] at hlen; omega
      by_cases hle : (r0.1.length : Int) ≤ nd + E + 1
      · simp only [hle, ↓reduceIte]
        have hle' : (r0.1.length : Int) ≤ c + m + 1 := by
          by_cases h1 : nd < -(2147483647 - 1024)
          · omega
          · by_cases h2 : (2147483647 - 1024) < nd
            · have := hc0.2.2.2.1 h2; omega
            · have := hc0.2.2.1 (by omega) (by omega); omega
        unfold bigPathV45
        rw [if_pos hc, hm]
        have hn4 : ¬ (decide (c < 0) && decide (c + (m : Int) + 1 ≤ 0)) = true := by simp; omega
        rw [if_neg hn4]
        simp only [Int.toNat_natCast]
        have hsim := smallInt_sim (tens m) (c + (m : Int) + 1) 40 1 x [] (m : Int) (by omega)
          (by rw [hr0]; exact hle') (by rw [h1r]; simp only [List.length_nil] at hlen ⊢; omega) rfl
        exact ⟨_, rfl, by rw [hsim, hr0]⟩
      · simp only [hle, ↓reduceIte]
        have hgt : c + k + 1 < (r0.1.length : Int) := by
          by_cases h1 : nd < -(2147483647 - 1024)
          · have := hc0.2.2.2.2 h1; omega
          · by_cases h2 : (2147483647 - 1024) < nd
            · omega
            · have := hc0.2.2.1 (by omega) (by omega); omega
        rw [bigPath45_small _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc]
        obtain ⟨r, hr, hd, hh, M, hM1, hM2⟩ := bigPath3_val x b be bbits denorm kc i1 k c sg uf hDn hD1.symm hK ti
          hbe' hk0 hk308 hk2 hsm (by omega)
        have hL := DLead.bigPath3_lead x uf b be bbits denorm kc i1 k hDn hD1.symm hK hkl0 hklc hkc ti hbe'
          hk0 hk308 hk2 hsm c sg r hr hd M hM1 hM2
        rw [hr]
        exact ⟨_, rfl, fin3 r M hd hM1 hM2 (hh (by omega)) hL⟩
    · unfold bigPathV45
      unfold DS.bigPathVLR at h0
      simp only [if_neg hc] at h0 ⊢
      have hx' : (b.val : Rat) * pw be < (10 : Rat) ^ (k + 1) := by rw [hD1]; exact hK
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 ku1 hk2 hx'
      have hsc : ((5 ^ (scalesOf bbits i1 k).2.2.1 : Nat) : Rat) *
          pw ((scalesOf bbits i1 k).1 - (scalesOf bbits i1 k).2.1) / ((5 ^ (scalesOf bbits i1 k).2.2.2 : Nat) : Rat) =
          pw be * (10 : Rat) ^ (-k) := by
        have := DF.scales_val bbits be i1 k 1 ti
        rw [Nat.one_mul] at this
        rw [this]; simp
      have hI : ∀ i0 : Int, (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
          else 1 + (P : Int) - bbits) = i0 →
          1 ≤ i0 ∧ hiH x = pw (be - i0) ∧
          ∀ sc : Bool, (word1 x == 0 && (word0 x &&& Bndry_mask) == 0 &&
              (word0 x &&& (Exp_mask &&& 0xffefffff)) != 0) = sc →
            loH x = pw (be - i0 - (if sc = true then 1 else 0)) := by
        intro i0 hi0
        unfold Bias P at hi0
        by_cases hb0 : x.bexp = 0
        · have hdn : denorm = true := by rw [hden]; simp [hb0]
          rw [hdn] at hi0; simp only [↓reduceIte] at hi0
          have hl : x.lsbExp = -1074 := by unfold F64.lsbExp; simp [hb0]
          refine ⟨by omega, ?_, ?_⟩
          · unfold hiH; congr 1; omega
          · intro sc hsc'
            rw [sc_word us] at hsc'
            subst hsc'
            have hc : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by omega
            unfold loH
            rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
        · have hdn : denorm = false := by rw [hden]; simp [hb0]
          rw [hdn] at hi0; simp only [Bool.false_eq_true, ↓reduceIte] at hi0
          have h1 := hi1n hb0
          unfold Bias at h1
          have hl : x.lsbExp = (x.bexp : Int) - 1075 := by
            unfold F64.lsbExp; rw [Nat.max_def]; split <;> omega
          refine ⟨by omega, ?_, ?_⟩
          · unfold hiH; congr 1; omega
          · intro sc hsc'
            rw [sc_word us] at hsc'
            subst hsc'
            unfold loH
            by_cases hc : x.frac = 0 ∧ 2 ≤ x.bexp
            · rw [decide_eq_true hc, if_pos hc, if_pos rfl]; congr 1; omega
            · rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
      obtain ⟨r, kk, ilim, hr, hd, hcase, e1, e2, hor⟩ := dtoaBigLR4_val x 5 (Or.inr rfl) b be bbits denorm kc
        (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2
        k (c + k + 1) (c + k) c hDn s1 s2 s4 s5 (fun h => absurd h (by decide))
        (X := x.toRat) (lo := loH x) (hi := hiH x) hI hsc hD1.symm hK hkl0 hklc (x_lt_hi uf us)
        (hi_le_lo x) hXlo
      have hkE : kk = E := t10_unique e1 e2 hE1 hE2
      have hil : ilim = c + E + 1 := by rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [hr]
      rw [ev_word] at hor
      rcases hor with ⟨h1, -, -, h4⟩ | ⟨h1, hil1, h2⟩ | ⟨-, hneg, hR, hH, M, hv, hM⟩
      · rw [h1] at h0
        have hrr : r = r0 := fin_inj (Option.some.inj h0)
        subst hrr
        have hle : (r.1.length : Int) ≤ nd + E + 1 := by
          by_cases hl : nd < -(2147483647 - 1024)
          · have := hc0.2.2.2.2 hl; omega
          · by_cases h2 : (2147483647 - 1024) < nd
            · have := hc0.2.2.2.1 h2; omega
            · have := hc0.2.2.1 (by omega) (by omega); omega
        simp only [hle, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · have hlong : ¬ (r0.1.length : Int) ≤ nd + E + 1 := by
          intro hle
          have hle' : (r0.1.length : Int) ≤ ilim := by
            by_cases hl : nd < -(2147483647 - 1024)
            · omega
            · by_cases h2 : (2147483647 - 1024) < nd
              · have := hc0.2.2.2.1 h2; omega
              · have := hc0.2.2.1 (by omega) (by omega); omega
          have hv := hin0
          unfold DF.outVal at hv
          refine h1 (revVal r0.1) (r0.2 + 1 - (r0.1.length : Int)) ?_ hv
          have := revVal_lt r0.1 hd0
          have : 10 ^ r0.1.length ≤ 10 ^ ilim.toNat := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [hlong, ↓reduceIte]
        obtain ⟨hH, hsh, M, hv, hM⟩ := h2
        have hv' : outVal r = (M : Rat) * (10 : Rat) ^ (-c) := by rw [hv]; congr 2; omega
        have hM' : IsRoundHalfEven (x.toRat * (10 : Rat) ^ c) M := by
          rw [show c = ilim - 1 - kk by omega]; exact hM
        exact ⟨_, rfl, fin3 r M hd hv' hM' hH (DLead.lead_shape hd hsh hil1 (by omega) hv' hM' e1)⟩
      · have hlong : ¬ (r0.1.length : Int) ≤ nd + E + 1 := by
          intro hle
          by_cases hl : nd < -(2147483647 - 1024)
          · omega
          · by_cases h2 : (2147483647 - 1024) < nd
            · have := hc0.2.2.2.1 h2; omega
            · have := hc0.2.2.1 (by omega) (by omega); omega
        simp only [hlong, ↓reduceIte]
        have hL : DLead.LeadR c r := by
          rcases hR with ⟨h1, h2⟩ | h1
          · exact Or.inl ⟨h1, h2⟩
          · rw [h1]; exact DLead.lead_one c _
        exact ⟨_, rfl, fin3 r M hd (by rw [hv]; congr 2; omega) (by rw [show c = ilim - 1 - kk by omega]; exact hM) hH hL⟩
  have hEk14 : c + k + 1 ≤ 14 → nd + E + 1 ≤ 14 := by
    intro h14
    by_cases hl : nd < -(2147483647 - 1024)
    · omega
    · by_cases h2 : (2147483647 - 1024) < nd
      · have := hc0.2.2.2.1 h2; omega
      · have := hc0.2.2.1 (by omega) (by omega); omega
  by_cases hq : (tq && (decide (0 ≤ c + k + 1) && decide (c + k + 1 ≤ Quick_max))) = true
  · simp only [if_pos hq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨htq, hq0, hq14⟩ := hq
    unfold Quick_max at hq14
    split
    · rename_i r hr
      obtain ⟨hd, ⟨M, hM1, hM2⟩, hH⟩ := hq5 hq0 hq14 r hr
      have hS := fin3 r M hd hM1 hM2 hH (hq5L hq0 hq14 r hr)
      refine ⟨_, rfl, ?_⟩
      split
      · exact Or.inr ⟨htq, hEk14 hq14, hS⟩
      · exact hS
    · obtain ⟨o, ho, hif⟩ := hBP
      refine ⟨o, ho, ?_⟩
      split
      · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact Or.inl hif
      · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact hif
  · simp only [if_neg hq]
    obtain ⟨o, ho, hif⟩ := hBP
    refine ⟨o, ho, ?_⟩
    split
    · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact Or.inl hif
    · rename_i hle; simp only [hle, ↓reduceIte] at hif; exact hif

end DLR

theorem dtoaMode4_proven : DtoaMode4 := dtoaMode4_of_quick DLR.quickLR_sig

/-- What mode 3 returns (`DtoaMode3AllNdigits`) for a nonzero `x` with `ndigits`: `sign(x)` and
ASCII digits reading `M * 10 ** -ndigits`, with `M` the integer nearest `|x| * 10 ** ndigits`,
ties to even, no trailing `0`, and `LeadDecpt`: an empty string (`M = 0`) has `decpt = -ndigits`
after the clamp of dtoa.c:2385-2388, a nonempty one starts with a digit other than `0`, so
`10 ** (decpt - 1) <= value < 10 ** decpt`. -/
def Mode3Result (x : F64) (nd : Int) (out : DtoaOut) : Prop :=
  DLR.Mode3R x.sign (Rat.abs x.toRat) nd out

/-- Mode 9 of `_Py_dg_dtoa` (mode 5 without the quick path, dtoa.c:2353-2357), which CPython
never calls. Mode 5 is "similar to 3 ... but with the tests of mode 0 to possibly return a
shorter string that rounds to d" (dtoa.c:2220-2225). For every finite nonzero `x`, every C
`int` `ndigits` and `E` the decimal exponent of `|x|`: if mode 0's result has at most
`ndigits + E + 1` digits (its last digit is at or above `10 ** -ndigits`), mode 9 returns
exactly mode 0's result; otherwise it returns mode 3's rounding at `10 ** -ndigits`. -/
def DtoaMode9 : Prop :=
  ∀ (x : F64) (nd E : Int), x.isFinite = true → x.isZero = false → -(2 : Int) ^ 31 ≤ nd → nd < 2 ^ 31 →
    (10 : Rat) ^ E ≤ Rat.abs x.toRat → Rat.abs x.toRat < (10 : Rat) ^ (E + 1) →
    ∃ o0 o : DtoaOut, _Py_dg_dtoa x 0 0 = some o0 ∧ _Py_dg_dtoa x 9 nd = some o ∧
      (if (o0.digits.length : Int) ≤ nd + E + 1 then o = o0 else Mode3Result x nd o)

/-- Mode 5 of `_Py_dg_dtoa` (dtoa.c:2220-2225), which CPython never calls: as `DtoaMode9`,
except that when mode 0's result is short enough and `ndigits + E + 1 <= 14` the quick path
(dtoa.c:2401-2471) may return mode 3's rounding instead. -/
def DtoaMode5 : Prop :=
  ∀ (x : F64) (nd E : Int), x.isFinite = true → x.isZero = false → -(2 : Int) ^ 31 ≤ nd → nd < 2 ^ 31 →
    (10 : Rat) ^ E ≤ Rat.abs x.toRat → Rat.abs x.toRat < (10 : Rat) ^ (E + 1) →
    ∃ o0 o : DtoaOut, _Py_dg_dtoa x 0 0 = some o0 ∧ _Py_dg_dtoa x 5 nd = some o ∧
      (if (o0.digits.length : Int) ≤ nd + E + 1 then o = o0 ∨ (nd + E + 1 ≤ 14 ∧ Mode3Result x nd o)
       else Mode3Result x nd o)

theorem dtoaMode9_proven : DtoaMode9 := by
  intro x nd E hx hz hn0 hn1 hE1 hE2
  obtain ⟨-, -, hv⟩ := Dk.abs_facts hx
  rw [← hv] at hE1 hE2
  obtain ⟨r0, o, h0, h1, hif⟩ := DLR.mode5_core false x hx hz nd hn0 hn1 E hE1 hE2
  refine ⟨_, o, h0, by rw [DLR.dtoa_eq9]; exact h1, ?_⟩
  simp only [List.length_reverse]
  unfold Mode3Result
  rw [← hv]
  split
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    rcases hif with h | ⟨h, -⟩
    · exact h
    · cases h
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    exact hif

theorem dtoaMode5_proven : DtoaMode5 := by
  intro x nd E hx hz hn0 hn1 hE1 hE2
  obtain ⟨-, -, hv⟩ := Dk.abs_facts hx
  rw [← hv] at hE1 hE2
  obtain ⟨r0, o, h0, h1, hif⟩ := DLR.mode5_core true x hx hz nd hn0 hn1 E hE1 hE2
  refine ⟨_, o, h0, by rw [DLR.dtoa_eq5]; exact h1, ?_⟩
  simp only [List.length_reverse]
  unfold Mode3Result
  rw [← hv]
  split
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    rcases hif with h | ⟨-, h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  · rename_i hle
    simp only [hle, ↓reduceIte] at hif
    exact hif

end PyLean.Binary64
