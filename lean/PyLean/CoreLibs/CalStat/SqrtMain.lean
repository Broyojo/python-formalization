import PyLean.CoreLibs.CalStat.SqrtCore
import PyLean.CoreLibs.CalStat.StatLinReg

/-!
`_sqrtprod` where the product of its arguments neither overflows nor rounds to zero: the correction `d / (2 h)` and its error.
-/

namespace PyLean.CoreLibs.CalStat.SqrtP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid sterbenzQ)

/-- `math.sumprod` of two pairs of floats. -/
theorem sumprod_two (a b c d : Flt) (h1 : (tlFma a b {}).hi.isFinite = true) (h2 : (tlFma c d (tlFma a b {})).hi.isFinite = true) :
    sumprod [(Val.flt a).toN, (Val.flt c).toN] [(Val.flt b).toN, (Val.flt d).toN] =
      .ok (.flt (Flt.add (.zero false) (tlToD (tlFma c d (tlFma a b {}))))) := by
  have s1 : spStep {} (Val.flt a).toN (Val.flt b).toN = .ok { intEnabled := false, fltInUse := true, fltTotal := tlFma a b {} } := by
    show (match (if (tlFma a b {}).hi.isFinite then some (tlFma a b {}) else none) with
      | some nt => _ | none => _) = _
    rw [if_pos h1]; rfl
  have s2 : spStep { intEnabled := false, fltInUse := true, fltTotal := tlFma a b {} } (Val.flt c).toN (Val.flt d).toN =
      .ok { intEnabled := false, fltInUse := true, fltTotal := tlFma c d (tlFma a b {}) } := by
    show (match (if (tlFma c d (tlFma a b {})).hi.isFinite then some (tlFma c d (tlFma a b {})) else none) with
      | some nt => _ | none => _) = _
    rw [if_pos h2]; rfl
  unfold sumprod sumprodLoop
  rw [s1]
  show sumprodLoop _ _ _ = _
  unfold sumprodLoop
  rw [s2]
  rfl

theorem eta_lt : eta < 1 / 340282366920938463463374607431768211456 := by decide +kernel

/-- What the correction adds: the exact residue of `h * h`, with errors of `2 ** -98` of the product and two halves of the least subnormal. -/
theorem residue {P p h : Rat} {a b : Rat} (hP : P = a * b) (p0 : 2 * eta ≤ p) (hp : p = R P) (Pl : Rat.abs P < overflowLimit) (P0 : 0 < P)
    (h0 : 0 < h) (hh : Is (.fin h) h) (h1 : Rat.abs (h * h - p) ≤ 1 / 2251799813685248 * p) (h2 : h * h ≤ pw 1024 - pw 971) :
    ∃ D, (sumprod [(Val.flt (.fin a)).toN, (Val.flt (.fin h)).toN] [(Val.flt (.fin b)).toN, (Val.flt (Flt.neg (.fin h))).toN] = .ok (.flt D)) ∧
      ∃ d, Is D d ∧ Rat.abs (d - (P - h * h)) ≤ 1 / 316912650057057350374175801344 * P + 5 / 2 * eta := by
  have ep := eta_pos
  have el := eta_lt
  have limb := lim_big
  rw [abs_iff] at h1
  -- the product and its error
  have er := R_err Pl
  rw [← hp, abs_of_nonneg (Rat.le_of_lt P0)] at er
  have pP : Rat.abs (P - p) ≤ 1 / 9007199254740992 * P + eta := by
    rcases er with h | h <;> grind
  have pP1 := abs_iff.1 pP
  have isp : Is (Flt.mul (.fin a) (.fin b)) p := by
    refine ⟨?_, ?_, by rw [hp]; exact R_rep Pl, by rw [hp]; exact R_lt Pl⟩
    · show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r).isFinite = true
      have := fin_of Pl; rw [hP] at this
      cases hz : Flt.ofRat (a * b) <;> rw [hz] at this <;> first | rfl | cases this
    · rw [hp, hP]; show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r).toRat = (Flt.ofRat (a * b)).toRat
      cases hz : Flt.ofRat (a * b) <;> rfl
  have isa := isp
  obtain ⟨-, -, rp, ltp⟩ := isp
  have lim2 : pw 1024 - pw 971 < overflowLimit := by decide +kernel
  have p1 : p ≤ pw 1024 - pw 971 := rep_below (j := 971) (by omega) rp (by have := abs_iff.1 (Rat.le_of_lt ltp); have := ltp; rw [abs_of_nonneg (by grind)] at this; exact this)
  have b971 : pw 971 ≤ 1 / 1000 * pw 1001 := by decide +kernel
  have b53 : 1 / 9007199254740992 * pw 1024 = pw 971 := by decide +kernel
  have b1001 : 1000 ≤ pw 1001 := by decide +kernel
  have Pl2 : P < pw 1024 := by have := lim_lt; rw [abs_of_nonneg (Rat.le_of_lt P0)] at Pl; grind
  -- e
  have ie := is_fma (a := a) (b := b) (is_neg isa) (by rw [← hP, ← Rat.sub_eq_add_neg]; exact lim_of pP (by grind))
  rw [← hP, ← Rat.sub_eq_add_neg] at ie
  have ee := R_err' (q := P - p) (lim_of pP (by grind))
  generalize he : R (P - p) = e at *
  have ee1 := abs_iff.1 (Rat.le_trans ee (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left pP (by decide +kernel))))
  have es : Rat.abs e ≤ 2 / 9007199254740992 * P + 3 * eta := abs_iff.2 (by constructor <;> grind)
  -- the square of h
  have hsq : 0 < h * h := Rat.mul_pos h0 h0
  have hn : h * -h = -(h * h) := by grind
  have hlt : Rat.abs (h * -h) < overflowLimit := by rw [hn, abs_neg, abs_of_nonneg (Rat.le_of_lt hsq)]; grind
  have ig := is_mul hh (is_neg hh) hlt
  have eg := R_err' hlt
  have egc := R_err hlt
  rw [hn, abs_neg, abs_of_nonneg (Rat.le_of_lt hsq)] at eg egc
  rw [hn] at ig
  generalize hG : R (-(h * h)) = G at *
  have eg1 := abs_iff.1 eg
  have gb : Rat.abs (-(h * h) - G) ≤ 1 / 9007199254740992 * pw 1024 + 1 := by
    refine Rat.le_trans eg ?_
    have := pw_pos 971; grind
  have if' := is_fma (a := h) (b := -h) (is_neg ig) (by rw [hn, ← Rat.sub_eq_add_neg]; exact lim_of gb (by grind))
  rw [hn, ← Rat.sub_eq_add_neg] at if'
  have ef := R_err' (q := -(h * h) - G) (lim_of gb (by grind))
  generalize hf : R (-(h * h) - G) = f at *
  have ef1 := abs_iff.1 (Rat.le_trans ef (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left eg (by decide +kernel))))
  have fs : Rat.abs f ≤ 2 / 9007199254740992 * P + 3 * eta := abs_iff.2 (by constructor <;> grind)
  -- p + G is a float
  have G0 : 0 ≤ -G := by
    have := R_nearest hlt rep_zero
    rw [hn, hG, show -(h * h) - 0 = -(h * h) by grind, abs_neg, abs_of_nonneg (Rat.le_of_lt hsq), abs_iff] at this
    grind
  have pg : Rat.abs (p + G) ≤ 10 / 9007199254740992 * P + 9 * eta := abs_iff.2 (by constructor <;> grind)
  have pg1 := abs_iff.1 pg
  have rpg : Rep binary64 (p + G) := by
    by_cases hs : Rat.abs (p + G) < pw (-1021)
    · exact rep_of_onGrid (k := -1074) (by omega) (onGrid_add (rep_onGrid rp) (rep_onGrid ig.2.2.1)) hs
    · have e : pw (-1021) = 18014398509481984 * eta := by decide +kernel
      have hb : 100 * eta ≤ P := by grind
      by_cases hc : -G ≤ p
      · have := sterbenzQ rp (rep_neg ig.2.2.1) G0 hc (by grind)
        rwa [show p - -G = p + G by grind] at this
      · have := rep_neg (sterbenzQ (rep_neg ig.2.2.1) rp (by grind) (by grind) (by grind))
        rwa [show -(-G - p) = p + G by grind] at this
  have lp : Rat.abs p < overflowLimit := by rw [abs_of_nonneg (by grind)]; grind
  have lz : Rat.abs 0 < overflowLimit := lim_pos
  have uP : 1 / 9007199254740992 * P ≤ pw 971 := by grind
  have le : Rat.abs e < overflowLimit := lim_of es (by grind)
  have lpg : Rat.abs (p + G) < overflowLimit := lim_of pg (by grind)
  have hG2 : -G ≤ pw 1024 - pw 971 := rep_below (j := 971) (by omega) (rep_neg ig.2.2.1) (by
    have := ig.2.2.2; rw [abs_eq_ite] at this; split at this <;> grind)
  have lG : Rat.abs G < overflowLimit := by rw [← abs_neg, abs_of_nonneg G0]; grind
  have zp : 0 + p = p := Rat.zero_add p
  have ze : 0 + e = e := Rat.zero_add e
  -- the first pair
  have a1 := dlSum_exact is_pz isa lz lp (by rw [zp]; exact rp) (by rw [zp]; exact lp)
  have a2 := dlSum_exact is_pz ie lz le (by rw [ze]; exact ie.2.2.1) (by rw [ze]; exact le)
  rw [zp] at a1; rw [ze] at a2
  have a3 := dlSum_exact a2.1 a1.2 le lz (by rw [Rat.add_zero]; exact ie.2.2.1) (by rw [Rat.add_zero]; exact le)
  rw [Rat.add_zero] at a3
  have z2 : Rat.abs (0 + 0) < overflowLimit := by rw [Rat.add_zero]; exact lz
  have a4 := is_add is_pz a2.2 z2
  rw [Rat.add_zero, R_zero] at a4
  have a5 := is_add a4 a3.2 z2
  rw [Rat.add_zero, R_zero] at a5
  obtain ⟨T, hT⟩ : ∃ T, tlFma (.fin a) (.fin b) {} = T := ⟨_, rfl⟩
  have t1 : Is T.hi p ∧ Is T.lo e ∧ Is T.tiny 0 := by rw [← hT]; exact ⟨a1.1, a3.1, a5⟩
  clear a1 a2 a3 a4 a5
  -- the second pair
  have b1 := dlSum_exact t1.1 ig lp lG rpg lpg
  obtain ⟨b2, b2e, s', b2l, b2s⟩ := dlSum_near t1.2.1 if' es fs (by grind)
  have b2e1 := abs_iff.1 b2e
  have b2s1 := abs_iff.1 b2s
  have es1 := abs_iff.1 es
  have fs1 := abs_iff.1 fs
  generalize hs : R (e + f) = s at *
  have ss : Rat.abs s ≤ 10 / 9007199254740992 * P + 9 * eta := abs_iff.2 (by constructor <;> grind)
  have ls : Rat.abs s < overflowLimit := lim_of ss (by grind)
  have b3 := dlSum_exact b2 b1.2 ls lz (by rw [Rat.add_zero]; exact b2.2.2.1) (by rw [Rat.add_zero]; exact ls)
  rw [Rat.add_zero] at b3
  have ls' : Rat.abs s' < overflowLimit := lim_of b2s (by grind)
  have b4 := is_add t1.2.2 b2l (by rw [Rat.zero_add]; exact ls')
  rw [Rat.zero_add, R_exact ls' b2l.2.2.1] at b4
  have b5 := is_add b4 b3.2 (by rw [Rat.add_zero]; exact ls')
  rw [Rat.add_zero, R_exact ls' b2l.2.2.1] at b5
  obtain ⟨V, hV⟩ : ∃ V, tlFma (.fin h) (Flt.neg (.fin h)) T = V := ⟨_, rfl⟩
  have t2 : Is V.hi (p + G) ∧ Is V.lo s ∧ Is V.tiny s' := by rw [← hV]; exact ⟨b1.1, b3.1, b5⟩
  clear b1 b2 b3 b4 b5
  -- the end
  obtain ⟨c1, c1e, l', c1l, c1s⟩ := dlSum_near t2.2.1 t2.1 ss pg (by grind)
  have c1e1 := abs_iff.1 c1e
  have c1s1 := abs_iff.1 c1s
  have ss1 := abs_iff.1 ss
  generalize hl : R (s + (p + G)) = l at *
  have w0 : Rat.abs (s' + l') ≤ 85 / 9007199254740992 * (1 / 9007199254740992 * P + eta) := abs_iff.2 (by constructor <;> grind)
  have c2 := is_add t2.2.2 c1l (lim_of w0 (by grind))
  have c2e := add_rel b2l.2.2.1 c1l.2.2.1 (lim_of w0 (by grind))
  have c2e1 := abs_iff.1 (Rat.le_trans c2e (Rat.mul_le_mul_of_nonneg_left w0 (by decide +kernel)))
  have w01 := abs_iff.1 w0
  generalize hw : R (s' + l') = w at *
  have v0 : Rat.abs (w + l) ≤ 21 / 9007199254740992 * P + 19 * eta := abs_iff.2 (by constructor <;> grind)
  have c3 := is_add c2 c1 (lim_of v0 (by grind))
  have c3e := add_rel c2.2.2.1 c1.2.2.1 (lim_of v0 (by grind))
  have c3e1 := abs_iff.1 (Rat.le_trans c3e (Rat.mul_le_mul_of_nonneg_left v0 (by decide +kernel)))
  generalize hd : R (w + l) = d at *
  have d0 : Rat.abs (d - (P - h * h)) ≤ 1 / 316912650057057350374175801344 * P + 5 / 2 * eta := abs_iff.2 (by constructor <;> grind)
  have ld : Rat.abs d < overflowLimit := lim_of (M := 22 / 9007199254740992 * P + 20 * eta) (abs_iff.2 (by have := abs_iff.1 v0; constructor <;> grind)) (by grind)
  have c4 := is_add (x := .zero false) (a := 0) ⟨rfl, rfl, rep_zero, by decide +kernel⟩ c3 (by rw [Rat.zero_add]; exact ld)
  rw [Rat.zero_add, R_exact ld c3.2.2.1] at c4
  refine ⟨_, sumprod_two _ _ _ _ (by rw [hT]; exact t1.1.1) (by rw [hT, hV]; exact t2.1.1), d, ?_, d0⟩
  rw [hT, hV]; exact c4

/-- `d / (2 h)` added to `h`: the square of the sum is the product again. -/
theorem closing {P p h d c : Rat} (p0 : 2 * eta ≤ p) (pP : Rat.abs (P - p) ≤ eta ∨ Rat.abs (P - p) ≤ 1 / 9007199254740992 * P) (h0 : 0 < h)
    (h1 : Rat.abs (h * h - p) ≤ 1 / 2251799813685248 * p) (hd : Rat.abs (d - (P - h * h)) ≤ 1 / 316912650057057350374175801344 * P + 5 / 2 * eta)
    (hc : Rat.abs (d / (2 * h) - c) ≤ 1 / 9007199254740992 * Rat.abs (d / (2 * h)) + eta) :
    h ≤ 16 * (h + c) ∧ Rat.abs c ≤ h ∧ Rat.abs ((h + c) * (h + c) - P) ≤ 1 / 158456325028528675187087900672 * P + 8 * eta := by
  have ep := eta_pos
  have el := eta_lt
  have hsq : 0 < h * h := Rat.mul_pos h0 h0
  rw [abs_iff] at h1 hd
  have pP1 : Rat.abs (P - p) ≤ 1 / 9007199254740992 * P + eta ∧ 0 < P := by rcases pP with h | h <;> rw [abs_iff] at h ⊢ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
  obtain ⟨pP1, P0⟩ := pP1
  rw [abs_iff] at pP1
  have eh : eta ≤ 5001 / 10000 * (h * h) := by grind
  have Ph : P ≤ 8 / 5 * (h * h) := by grind
  have dB : Rat.abs d ≤ 18 / 5 * eta + 6 / 9007199254740992 * P := abs_iff.2 (by constructor <;> grind)
  have h20 : 0 < 2 * h := by grind
  have e1 : d / (2 * h) * (2 * h) = d := Rat.div_mul_cancel (by grind)
  have e2 : Rat.abs (d / (2 * h)) * (2 * h) = Rat.abs d := by rw [← Binary64.abs_mul_pos _ h20, e1]
  have m := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt h20)
  rw [← Binary64.abs_mul_pos _ h20, show (d / (2 * h) - c) * (2 * h) = d - 2 * h * c by grind,
    show (1 / 9007199254740992 * Rat.abs (d / (2 * h)) + eta) * (2 * h) = 1 / 9007199254740992 * (Rat.abs (d / (2 * h)) * (2 * h)) + 2 * h * eta by grind, e2] at m
  have am : 0 ≤ (1024 * h - 1 / 1024) * (1024 * h - 1 / 1024) := by
    rcases (Rat.le_total : (0 : Rat) ≤ 1024 * h - 1 / 1024 ∨ _) with hx | hx
    · exact Rat.mul_nonneg hx hx
    · have := Rat.mul_nonneg (show 0 ≤ -(1024 * h - 1 / 1024) by grind) (show 0 ≤ -(1024 * h - 1 / 1024) by grind); grind
  have am2 : 2 * h ≤ 1048576 * (h * h) + 1 / 1048576 := by grind
  have am3 := Rat.mul_le_mul_of_nonneg_right am2 (Rat.le_of_lt ep)
  have am4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt el) (Rat.le_of_lt hsq)
  have am5 : 2 * h * eta ≤ 1 / 324518553658426726783156020576256 * (h * h) + 1 / 1048576 * eta := by grind
  have m2 := abs_iff.1 (Rat.le_trans m (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left dB (by decide +kernel))))
  have m3 : Rat.abs (2 * h * c - (P - h * h)) ≤ 1 / 158456325028528675187087900672 * (99 / 100 * P) - 40 / 81129638414606681695789005144064 * P + 3 * eta := abs_iff.2 (by constructor <;> grind)
  have m4 := abs_iff.1 m3
  have kB : Rat.abs (2 * h * c) ≤ 18 / 5 * eta + 6 / 9007199254740992 * P := abs_iff.2 (by constructor <;> grind)
  have kB1 := abs_iff.1 kB
  have cB : Rat.abs c ≤ h := by
    have : Rat.abs c * (2 * h) ≤ h * (2 * h) := by
      rw [← Binary64.abs_mul_pos _ h20, abs_iff]; constructor <;> grind
    exact Rat.le_of_mul_le_mul_right this h20
  have pos : h ≤ 16 * (h + c) := by
    have : h * (2 * h) ≤ 16 * (h + c) * (2 * h) := by grind
    exact Rat.le_of_mul_le_mul_right this h20
  refine ⟨pos, cB, ?_⟩
  generalize hK : 18 / 5 * eta + 6 / 9007199254740992 * P = K at kB kB1
  have K0 : 0 ≤ K := by grind
  have q1 : 0 ≤ (K - 2 * h * c) * (K + 2 * h * c) := Rat.mul_nonneg (by grind) (by grind)
  have q2 := Rat.mul_le_mul_of_nonneg_right eh (Rat.le_of_lt ep)
  have q3 := Rat.mul_le_mul_of_nonneg_right Ph (Rat.le_of_lt ep)
  have q4 := Rat.mul_le_mul_of_nonneg_right Ph (Rat.le_of_lt P0)
  have q5 : K * K ≤ (4 * (h * h)) * (2 * eta + 20 / 81129638414606681695789005144064 * P) := by
    have := Rat.mul_pos hsq ep
    have := Rat.mul_pos hsq P0
    rw [← hK]; grind
  have q6 : (4 * (h * h)) * (c * c) ≤ (4 * (h * h)) * (2 * eta + 20 / 81129638414606681695789005144064 * P) := by grind
  have q7 : c * c ≤ 2 * eta + 20 / 81129638414606681695789005144064 * P := Rat.le_of_mul_le_mul_left q6 (by grind)
  have q8 : 0 ≤ c * c := by
    rcases (Rat.le_total : (0 : Rat) ≤ c ∨ _) with hx | hx
    · exact Rat.mul_nonneg hx hx
    · have := Rat.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ -c by grind); grind
  rw [show (h + c) * (h + c) - P = (2 * h * c - (P - h * h)) + c * c by grind, abs_iff]
  constructor <;> grind

/-- The number is a float. -/
def IsFloat (a : Rat) : Prop := Rep binary64 a ∧ Rat.abs a < pw 1024

theorem is_of {a : Rat} (h : IsFloat a) (h0 : a ≠ 0) : Is (.fin a) a := ⟨rfl, rfl, h.1, h.2⟩

theorem R_ge {q : Rat} (hq : eta < q) (h : Rat.abs q < overflowLimit) : 2 * eta ≤ R q := by
  have e2 := two_eta
  have ep := eta_pos
  have r := R_rep h
  have n := R_nearest h (pwRep (k := -1074) (by omega))
  rw [e2] at n
  have : 0 < R q := by
    rw [abs_eq_ite, abs_eq_ite (q - _)] at n
    split at n <;> split at n <;> grind
  have := grid_step (MathInt.onGrid_zero (-1074)) (rep_onGrid r) this
  grind

theorem fin_ofRat {q : Rat} (hq : eta < q) (h : Rat.abs q < overflowLimit) : Flt.ofRat q = .fin (R q) :=
  is_fin (is_ofRat h) (by have := R_ge hq h; have := eta_pos; grind)

theorem mul_fin {a b : Rat} (hq : eta < a * b) (h : Rat.abs (a * b) < overflowLimit) : Flt.mul (.fin a) (.fin b) = .fin (R (a * b)) := by
  show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r) = _
  rw [fin_ofRat hq h]

/-- The last branch of `_sqrtprod`. -/
theorem go_step (n : Nat) {x y D : Flt} {h : Rat} (sq : mathSqrt (Flt.mul x y) = .ok (.fin h))
    (sD : sumprod [(Val.flt x).toN, (Val.flt (.fin h)).toN] [(Val.flt y).toN, (Val.flt (Flt.neg (.fin h))).toN] = .ok (.flt D)) :
    sqrtprodGo (n + 1) x y = .ok (Flt.add (.fin h) (Flt.div D (Flt.mul Flt.two (.fin h)))) := by
  unfold sqrtprodGo
  rw [sq]
  simp only [bind, Except.bind, Flt.isFinite, Flt.truthy, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [sD]
  rfl

/-- **`_sqrtprod` without rescaling.** The product neither overflows nor rounds to zero. -/
theorem go_mid {a b : Rat} (n : Nat) (h1 : eta < a * b) (h2 : a * b < overflowLimit) :
    ∃ t, pw (-542) ≤ t ∧ Rat.abs (t * t - a * b) ≤ 1 / 158456325028528675187087900672 * (a * b) + 8 * eta ∧ t < pw 514 ∧
      sqrtprodGo (n + 1) (.fin a) (.fin b) = .ok (Flt.ofRat t) := by
  have ep := eta_pos
  have hl : Rat.abs (a * b) < overflowLimit := by rw [abs_of_nonneg (by grind)]; exact h2
  have p0 := R_ge h1 hl
  have rp := R_rep hl
  have lp := R_lt hl
  obtain ⟨h, h0, hs, hn, hu⟩ := sqrt_near (q := R (a * b)) (by rw [two_eta]; exact p0) rp (by rw [abs_of_nonneg (by grind)] at lp; exact lp)
  have fh := is_fin hs (by grind)
  rw [fh] at hs
  obtain ⟨D, sD, d, iD, dn⟩ := residue rfl p0 rfl hl (by grind) h0 hs hn hu
  have h512 : h < pw 513 := by
    apply Rat.not_le.1; intro hc
    have : pw 513 * pw 513 ≤ h * h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (pw_pos _))) (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt h0))
    have : pw 1024 < pw 513 * pw 513 := by decide +kernel
    have := pw_pos 971
    grind
  have hlow : pw (-538) ≤ h := by
    apply Rat.not_lt.1; intro hc
    have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hc) (Rat.le_of_lt h0)) (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) (Rat.le_of_lt (pw_pos (-538))))
    have : pw (-538) * pw (-538) = 1 / 2 * eta := by decide +kernel
    rw [abs_iff] at hn
    grind
  have h20 : 0 < 2 * h := by grind
  have l2 : pw 514 < overflowLimit := by decide +kernel
  have l3 : pw 514 = 2 * pw 513 := by decide +kernel
  have i2 : Is (.fin (2 * h)) (2 * h) := by
    obtain ⟨M, E, hM, hE, hq⟩ := hs.2.2.1
    refine ⟨rfl, rfl, ⟨M, E + 1, hM, by omega, ?_⟩, ?_⟩
    · rw [pw_succ]; rcases hq with hq | hq
      · left; rw [hq]; grind
      · right; rw [hq]; grind
    · rw [abs_of_nonneg (by grind)]; have := lim_lt; grind
  have m2 : Flt.mul Flt.two (.fin h) = .fin (2 * h) := by
    have := mul_fin (a := 2) (b := h) (by have : eta < pw (-538) := by decide +kernel
                                          grind) (by rw [abs_of_nonneg (by grind)]; grind)
    rw [R_exact (by rw [abs_of_nonneg (by grind)]; grind) i2.2.2.1] at this
    exact this
  have dv : Rat.abs (d / (2 * h)) < overflowLimit := by
    have e1 : d / (2 * h) * (2 * h) = d := Rat.div_mul_cancel (by grind)
    have e2 : Rat.abs (d / (2 * h)) * (2 * h) = Rat.abs d := by rw [← Binary64.abs_mul_pos _ h20, e1]
    have er := R_err hl
    rw [abs_of_nonneg (a := a * b) (by grind)] at er
    have hn1 := abs_iff.1 hn
    have dn1 := abs_iff.1 dn
    have e3 : Rat.abs d ≤ 2 * h * (2 * h) := by
      rw [abs_iff]; rcases er with er | er <;> rw [abs_iff] at er <;> constructor <;> grind
    rw [← e2] at e3
    have := Rat.le_of_mul_le_mul_right e3 h20
    grind
  have hc := R_err' dv
  have ic := is_div iD (b := 2 * h) (by grind) dv
  have er := R_err hl
  rw [abs_of_nonneg (a := a * b) (by grind)] at er
  generalize R (d / (2 * h)) = c at *
  obtain ⟨tp, cb, tb⟩ := closing p0 er h0 hn dn hc
  rw [abs_iff] at cb
  have e542 : pw (-538) = 16 * pw (-542) := by decide +kernel
  refine ⟨h + c, by grind, tb, by grind, ?_⟩
  have sq : mathSqrt (Flt.mul (.fin a) (.fin b)) = .ok (.fin h) := by
    rw [mul_fin h1 hl]
    unfold mathSqrt
    have : Flt.sqrt (.fin (R (a * b))) = .fin h := by
      show (if R (a * b) < 0 then Flt.nan else Flt.sqrtRat (R (a * b))) = _
      rw [if_neg (by grind), fh]
    rw [this]; rfl
  rw [go_step n sq sD, m2]
  refine congrArg Except.ok ?_
  by_cases c0 : c = 0
  · subst c0
    have he : h + 0 = h := by grind
    rw [he, ofRat_exact (by grind) hs.2.2.1 (by rw [pow2_eq]; exact hs.2.2.2)]
    obtain ⟨f1, f2, -, -⟩ := ic
    generalize Flt.div D (.fin (2 * h)) = z at *
    cases z <;> first | (cases f1; done) | rfl | skip
    rename_i q
    have : q = 0 := f2
    subst this
    show Flt.ofRat (h + 0) = _
    rw [he, ofRat_exact (by grind) hs.2.2.1 (by rw [pow2_eq]; exact hs.2.2.2)]
  · rw [is_fin ic c0]; rfl

end PyLean.CoreLibs.CalStat.SqrtP
