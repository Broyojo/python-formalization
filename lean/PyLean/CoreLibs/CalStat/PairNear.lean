import PyLean.CoreLibs.CalStat.PairLaw

/-!
`math.sumprod` of any floats of moderate size: the triple-length sum is the exact one, rounded, up to a very small part of the sum of the absolute values.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid onGrid_zero twoSumQ abs_add_le)
open SqrtP

/-- The two models round alike. -/
theorem R_rnd {q : Rat} (h : Rat.abs q < overflowLimit) : R q = MathInt.rnd q := by
  by_cases hq : q = 0
  · subst hq; rw [R_zero, MathInt.rnd_zero]
  have e := (ofRat_of hq (mag_lt hq h)).2
  rcases F64.ofRat_cases hq with ⟨h1, -⟩ | ⟨m, k, hd, hv, -⟩
  · rw [← abs_eq_ite] at h1; grind
  · have hf : (F64.ofRat q).isFinite = true := (F64.ofRat_isFinite q).2 h
    unfold MathInt.rnd
    have h3 := F64.toRat_of_finite hf
    rw [h3, hd.sign, hd.mant, hd.lsb, e, hv]
    unfold mag; rw [roundMag_eq]
    simp only [decide_eq_true_eq]
    rfl

theorem sum_le {x y : Flt} {a b B : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a + b) ≤ B) (hB : B ≤ pw 1010) :
    Is (Flt.add x y) (R (a + b)) ∧ Rat.abs (R (a + b)) ≤ 9007199254740993 / 9007199254740992 * B ∧ Rat.abs (a + b) < overflowLimit ∧
      Rat.abs (a + b - R (a + b)) ≤ 1 / 9007199254740992 * Rat.abs (a + b) := by
  have l : Rat.abs (a + b) < overflowLimit := by have : pw 1010 < overflowLimit := by decide +kernel
                                                 grind
  have e := add_rel hx.2.2.1 hy.2.2.1 l
  refine ⟨is_add hx hy l, ?_, l, e⟩
  have e1 := abs_iff.1 (Rat.le_trans e (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel)))
  have h1 := abs_iff.1 h
  exact abs_iff.2 (by constructor <;> grind)

theorem sub_le {x y : Flt} {a b B : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a - b) ≤ B) (hB : B ≤ pw 1010) :
    Is (Flt.sub x y) (R (a - b)) ∧ Rat.abs (R (a - b)) ≤ 9007199254740993 / 9007199254740992 * B ∧ Rat.abs (a - b) < overflowLimit ∧
      Rat.abs (a - b - R (a - b)) ≤ 1 / 9007199254740992 * Rat.abs (a - b) := by
  rw [Rat.sub_eq_add_neg] at h ⊢; exact sum_le hx (is_neg hy) h hB

/-- `dl_sum`: the rounded sum, and exactly what is missing. -/
theorem dlSum_two {x y : Flt} {a b B : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs a + Rat.abs b ≤ B) (hB : B ≤ pw 1000) :
    Is (dlSum x y).hi (R (a + b)) ∧ Is (dlSum x y).lo (a + b - R (a + b)) ∧ Rat.abs (a + b - R (a + b)) ≤ 1 / 9007199254740992 * Rat.abs (a + b) := by
  have e1 : pw 1010 = 1024 * pw 1000 := by decide +kernel
  have p0 := pw_pos 1000
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have ll := lim_big
  have hab := abs_add_le a b
  have a1 := abs_iff.1 (show Rat.abs a ≤ B by grind)
  have b1 := abs_iff.1 (show Rat.abs b ≤ B by grind)
  have lw : pw 1000 < overflowLimit := by decide +kernel
  obtain ⟨-, -, -, -, -, -, ts⟩ := twoSumQ hx.2.2.1 hy.2.2.1 (by grind)
  obtain ⟨c1, c2, c3, c4⟩ := sum_le hx hy (B := B) (by grind) (by grind)
  have c2' := abs_iff.1 c2
  obtain ⟨d1, d2, d3, -⟩ := sub_le c1 hx (B := 3 * B) (abs_iff.2 (by constructor <;> grind)) (by grind)
  have d2' := abs_iff.1 d2
  obtain ⟨g1, g2, g3, -⟩ := sub_le c1 d1 (B := 5 * B) (abs_iff.2 (by constructor <;> grind)) (by grind)
  have g2' := abs_iff.1 g2
  obtain ⟨i1, i2, i3, -⟩ := sub_le hx g1 (B := 7 * B) (abs_iff.2 (by constructor <;> grind)) (by grind)
  have i2' := abs_iff.1 i2
  obtain ⟨j1, j2, j3, -⟩ := sub_le hy d1 (B := 5 * B) (abs_iff.2 (by constructor <;> grind)) (by grind)
  have j2' := abs_iff.1 j2
  obtain ⟨k1, k2, k3, -⟩ := sum_le i1 j1 (B := 13 * B) (abs_iff.2 (by constructor <;> grind)) (by grind)
  have key : R (R (a - R (R (a + b) - R (R (a + b) - a))) + R (b - R (R (a + b) - a))) = a + b - R (a + b) := by
    rw [R_rnd k3, R_rnd i3, R_rnd g3, R_rnd j3, R_rnd d3, R_rnd c3]; exact ts
  rw [key] at k1
  exact ⟨c1, k1, c4⟩

/-- `dl_mul`: the rounded product, and what is missing up to one more rounding. -/
theorem dlMul_near {x y : Flt} {a b G : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a * b) ≤ G) (hG : G ≤ pw 990) (hs : eta ≤ 1 / 730750818665451459101842416358141509827966271488 * G) :
    ∃ P e, Is (dlMul x y).hi P ∧ Is (dlMul x y).lo e ∧ Rat.abs (P - a * b) ≤ 11 / 10 / 9007199254740992 * G ∧ Rat.abs e ≤ 12 / 10 / 9007199254740992 * G ∧
      Rat.abs (P + e - a * b) ≤ 2 / 81129638414606681695789005144064 * G := by
  have ep := eta_pos
  have lw : pw 990 < overflowLimit := by decide +kernel
  have l : Rat.abs (a * b) < overflowLimit := by grind
  have m := is_mul hx hy l
  have e1 := R_err' l
  have e2 : Rat.abs (a * b - R (a * b)) ≤ 11 / 10 / 9007199254740992 * G := by grind
  have e2' := abs_iff.1 e2
  have l2 : Rat.abs (a * b + -R (a * b)) < overflowLimit := by rw [← Rat.sub_eq_add_neg]; grind
  have e3 := R_err' l2
  have ff : Is (Flt.fma x y (Flt.neg (Flt.mul x y))) (R (a * b + -R (a * b))) := by
    have key : a * b = 0 → Is (Flt.add (Flt.mul x y) (Flt.neg (Flt.mul x y))) (R (a * b + -R (a * b))) := by
      intro h0
      rw [h0, R_zero] at m ⊢
      have := is_add m (is_neg m) (by rw [show (0 : Rat) + -0 = 0 by grind]; exact lim_pos)
      exact this
    by_cases hc : ∃ q, x = .fin q
    · obtain ⟨q, rfl⟩ := hc
      have e1 : q = a := hx.2.1
      subst e1
      by_cases hd : ∃ r, y = .fin r
      · obtain ⟨r, rfl⟩ := hd
        have e2 : r = b := hy.2.1
        subst e2
        exact is_fma (is_neg m) l2
      · obtain ⟨h1, h2, -, -⟩ := hy
        cases y with
        | zero s => have : (0 : Rat) = b := h2
                    exact key (by rw [← this]; grind)
        | fin r => exact absurd ⟨_, rfl⟩ hd
        | _ => cases h1
    · obtain ⟨h1, h2, -, -⟩ := hx
      cases x with
      | zero s => have : (0 : Rat) = a := h2
                  exact key (by rw [← this]; grind)
      | fin r => exact absurd ⟨_, rfl⟩ hc
      | _ => cases h1
  have e2n : Rat.abs (a * b + -R (a * b)) ≤ 11 / 10 / 9007199254740992 * G := by rw [← Rat.sub_eq_add_neg]; exact e2
  have e3' := abs_iff.1 (show Rat.abs (a * b + -R (a * b) - R (a * b + -R (a * b))) ≤ 19 / 10 / 81129638414606681695789005144064 * G by grind)
  exact ⟨_, _, m, ff, abs_iff.2 (by constructor <;> grind), abs_iff.2 (by constructor <;> grind), abs_iff.2 (by constructor <;> grind)⟩

/-- The triple after some steps; `t` is `G` for each of them. -/
def Inv (G t : Rat) (T : TL) (A : Rat) : Prop :=
  (Ne0 T.hi ∧ Ne0 T.lo ∧ Ne0 T.tiny) ∧ ∃ H L Z, Is T.hi H ∧ Is T.lo L ∧ Is T.tiny Z ∧ Rat.abs (H + L + Z - A) ≤ 1 / 20282409603651670423947251286016 * t ∧
    Rat.abs L ≤ 8 / 9007199254740992 * t ∧ Rat.abs Z ≤ 1 / 1208925819614629174706176 * t

theorem inv_step {G t : Rat} {T : TL} {A a b : Rat} {x y : Flt} (hT : Inv G t T A) (hx : Is x a) (hy : Is y b) (hA : Rat.abs A ≤ G) (hp : Rat.abs (a * b) ≤ G)
    (t0 : 0 ≤ t) (ht : t ≤ 1048576 * G) (hG : G ≤ pw 990) (hs : eta ≤ 1 / 730750818665451459101842416358141509827966271488 * G) :
    Inv G (t + G) (tlFma x y T) (A + a * b) ∧ (tlFma x y T).hi.isFinite = true := by
  obtain ⟨⟨z1, z2, z3⟩, H, L, Z, h1, h2, h3, h4, h5, h6⟩ := hT
  have y1 := dlSum_ne0 z1 (mul_ne0 x y)
  have y2 := dlSum_ne0 z2 (fma_ne0 x y)
  have y3 := dlSum_ne0 y2.1 y1.2
  have y4 := add_ne0 (add_ne0 z3 y2.2) y3.2
  obtain ⟨P, e, p1, p2, p3, p4, p5⟩ := dlMul_near hx hy hp hG hs
  have ep := eta_pos
  have G0 : 0 ≤ G := by have := abs_nonneg A; grind
  have big : pw 1000 = 1024 * pw 990 := by decide +kernel
  have big2 : pw 1010 = 1048576 * pw 990 := by decide +kernel
  have h4' := abs_iff.1 h4
  have h5' := abs_iff.1 h5
  have h6' := abs_iff.1 h6
  have hA' := abs_iff.1 hA
  have hp' := abs_iff.1 hp
  have p3' := abs_iff.1 p3
  have p4' := abs_iff.1 p4
  have p5' := abs_iff.1 p5
  have Hb : Rat.abs H ≤ 11 / 10 * G := abs_iff.2 (by constructor <;> grind)
  have Pb : Rat.abs P ≤ 11 / 10 * G := abs_iff.2 (by constructor <;> grind)
  have Lb : Rat.abs L ≤ 1 / 100 * G := by grind
  have eb : Rat.abs e ≤ 1 / 100 * G := by grind
  -- hi
  obtain ⟨a1, a2, a3⟩ := dlSum_two h1 p1 (B := 3 * G) (by grind) (by grind)
  have a4 := abs_iff.1 (Rat.le_trans a3 (Rat.mul_le_mul_of_nonneg_left (show Rat.abs (H + P) ≤ 23 / 10 * G from Rat.le_trans (abs_add_le H P) (by grind)) (by decide +kernel)))
  generalize R (H + P) = H' at *
  generalize hl1 : H + P - H' = l1 at *
  -- r1
  obtain ⟨b1, b2, b3⟩ := dlSum_two h2 p2 (B := G) (by grind) (by grind)
  have b0 : Rat.abs (L + e) ≤ 8 / 9007199254740992 * t + 12 / 10 / 9007199254740992 * G := Rat.le_trans (abs_add_le L e) (by grind)
  have b0' := abs_iff.1 b0
  have b4 := abs_iff.1 (Rat.le_trans b3 (Rat.mul_le_mul_of_nonneg_left b0 (by decide +kernel)))
  generalize R (L + e) = r at *
  generalize hl2 : L + e - r = l2 at *
  -- r2
  have rb : Rat.abs r ≤ 1 / 10 * G := abs_iff.2 (by constructor <;> grind)
  have l1b : Rat.abs l1 ≤ 1 / 10 * G := abs_iff.2 (by constructor <;> grind)
  obtain ⟨c1, c2, c3⟩ := dlSum_two b1 a2 (B := G) (by grind) (by grind)
  have c0 : Rat.abs (r + l1) ≤ 8 / 9007199254740992 * t + 37 / 10 / 9007199254740992 * G := abs_iff.2 (by constructor <;> grind)
  have c0' := abs_iff.1 c0
  have c4 := abs_iff.1 (Rat.le_trans c3 (Rat.mul_le_mul_of_nonneg_left c0 (by decide +kernel)))
  generalize R (r + l1) = L' at *
  generalize hl3 : r + l1 - L' = l3 at *
  -- tiny
  have d0 : Rat.abs (Z + l2) ≤ 1 / 1208925819614629174706176 * t + 1 / 3000000000000000000000000 * G := abs_iff.2 (by constructor <;> grind)
  obtain ⟨d1, d2, -, d3⟩ := sum_le h3 b2 d0 (by grind)
  have d0' := abs_iff.1 d0
  have d4 := abs_iff.1 (Rat.le_trans d3 (Rat.mul_le_mul_of_nonneg_left d0 (by decide +kernel)))
  generalize R (Z + l2) = z1 at *
  have f0 : Rat.abs (z1 + l3) ≤ 1 / 1208925819614629174706176 * t + 9 / 10 / 1208925819614629174706176 * G := abs_iff.2 (by constructor <;> grind)
  obtain ⟨f1, f2, -, f3⟩ := sum_le d1 c2 f0 (by grind)
  have f0' := abs_iff.1 f0
  have f4 := abs_iff.1 (Rat.le_trans f3 (Rat.mul_le_mul_of_nonneg_left f0 (by decide +kernel)))
  generalize R (z1 + l3) = Z' at *
  exact ⟨⟨⟨y1.1, y3.1, y4⟩, H', L', Z', a1, c1, f1, abs_iff.2 (by constructor <;> grind), abs_iff.2 (by constructor <;> grind), abs_iff.2 (by constructor <;> grind)⟩, a1.1⟩

theorem tlToD_near {G t : Rat} {T : TL} {A : Rat} (hT : Inv G t T A) (hA : Rat.abs A ≤ G) (t0 : 0 ≤ t) (ht : t ≤ 1048576 * G) (hG : G ≤ pw 990) :
    ∃ D, Is (Flt.add (.zero false) (tlToD T)) D ∧ Ne0 (Flt.add (.zero false) (tlToD T)) ∧ Rat.abs (D - A) ≤ 1 / 9007199254740992 * Rat.abs A + 1 / 1208925819614629174706176 * G := by
  obtain ⟨⟨z1, z2, z3⟩, H, L, Z, h1, h2, h3, h4, h5, h6⟩ := hT
  have y1 := dlSum_ne0 z2 z1
  have y2 : Ne0 (Flt.add (.zero false) (tlToD T)) := add_ne0 (by simp [Ne0]) (add_ne0 (add_ne0 z3 y1.2) y1.1)
  have G0 : 0 ≤ G := by have := abs_nonneg A; grind
  have big : pw 1000 = 1024 * pw 990 := by decide +kernel
  have big2 : pw 1010 = 1048576 * pw 990 := by decide +kernel
  have h4' := abs_iff.1 h4
  have h5' := abs_iff.1 h5
  have h6' := abs_iff.1 h6
  have hA' := abs_iff.1 hA
  have Lb : Rat.abs L ≤ 1 / 100 * G := by grind
  have Hb : Rat.abs H ≤ 11 / 10 * G := abs_iff.2 (by constructor <;> grind)
  obtain ⟨a1, a2, a3⟩ := dlSum_two h2 h1 (B := 2 * G) (by grind) (by grind)
  have a4 := abs_iff.1 (Rat.le_trans a3 (Rat.mul_le_mul_of_nonneg_left (show Rat.abs (L + H) ≤ 2 * G from Rat.le_trans (abs_add_le L H) (by grind)) (by decide +kernel)))
  generalize R (L + H) = s at *
  generalize hr : L + H - s = r at *
  have b0 : Rat.abs (Z + r) ≤ 3 / 9007199254740992 * G := abs_iff.2 (by constructor <;> grind)
  obtain ⟨b1, b2, -, b3⟩ := sum_le h3 a2 b0 (by grind)
  have b0' := abs_iff.1 b0
  have b3' := abs_iff.1 (Rat.le_trans b3 (Rat.mul_le_mul_of_nonneg_left b0 (by decide +kernel)))
  generalize R (Z + r) = w at *
  have near : Rat.abs (w + s - A) ≤ 1 / 9671406556917033397649408 * G := abs_iff.2 (by constructor <;> grind)
  have near' := abs_iff.1 near
  have c0 : Rat.abs (w + s) ≤ Rat.abs A + 1 / 9671406556917033397649408 * G := by
    have := abs_add_le A (w + s - A)
    rw [show A + (w + s - A) = w + s by grind] at this; grind
  obtain ⟨c1, c2, -, c3⟩ := sum_le b1 a1 c0 (by grind)
  have c3' := abs_iff.1 (Rat.le_trans c3 (Rat.mul_le_mul_of_nonneg_left c0 (by decide +kernel)))
  generalize R (w + s) = d at *
  have l : Rat.abs (0 + d) < overflowLimit := by
    rw [Rat.zero_add]; have : pw 1010 < overflowLimit := by decide +kernel
    grind
  have e := is_add (x := .zero false) is_pz c1 l
  rw [R_exact l (by rw [Rat.zero_add]; exact c1.2.2.1), Rat.zero_add] at e
  exact ⟨d, e, y2, abs_iff.2 (by constructor <;> grind)⟩

theorem abs_dot : ∀ as bs, Rat.abs (dot as bs) ≤ adot as bs
  | [], _ => Rat.le_refl
  | _ :: _, [] => Rat.le_refl
  | a :: as, b :: bs => by
    have := abs_dot as bs; have := abs_add_le (a * b) (dot as bs)
    unfold dot adot; grind

theorem loop_near {G : Rat} (hG : G ≤ pw 990) (hs : eta ≤ 1 / 730750818665451459101842416358141509827966271488 * G) : ∀ (ps rs : List PyN) (qs ss : List Rat) (T : TL) (tot : SP) (A t : Rat),
    Vec ps qs → Vec rs ss → qs.length = ss.length → Inv G t T A → Rat.abs A + adot qs ss ≤ G → 0 ≤ t → t + (qs.length : Rat) * G ≤ 1048576 * G →
    (tot = { intEnabled := false, fltInUse := true, fltTotal := T } ∨ (tot = {} ∧ T = {} ∧ qs ≠ [])) →
    ∃ S s, sumprodLoop tot ps rs = .ok (.flt S) ∧ Is S s ∧ Ne0 S ∧ Rat.abs (s - (A + dot qs ss)) ≤ 1 / 9007199254740992 * Rat.abs (A + dot qs ss) + 1 / 1208925819614629174706176 * G
  | [], [], [], [], T, tot, A, t, _, _, _, hT, hb, t0, ht, hh => by
    rcases hh with rfl | ⟨-, -, h⟩
    · have hA : Rat.abs A ≤ G := by unfold adot at hb; rwa [Rat.add_zero] at hb
      obtain ⟨D, d1, d0, d2⟩ := tlToD_near hT hA t0 (by simp at ht; grind) hG
      exact ⟨_, D, rfl, d1, d0, by rw [show A + dot [] [] = A by simp [dot]; grind]; exact d2⟩
    · exact absurd rfl h
  | p :: ps, r :: rs, q :: qs, s :: ss, T, tot, A, t, hp, hr, hl, hT, hb, t0, ht, hh => by
    obtain ⟨⟨X, rfl, hX⟩, hp⟩ := hp
    obtain ⟨⟨Y, rfl, hY⟩, hr⟩ := hr
    unfold adot at hb
    have n0 := adot_nonneg qs ss
    have n1 := abs_nonneg A
    have n2 := abs_nonneg (q * s)
    have n3 := abs_add_le A (q * s)
    have nl : (0 : Rat) ≤ (qs.length : Rat) := Rat.natCast_nonneg
    have G0 : 0 ≤ G := by grind
    have n4 := Rat.mul_nonneg nl G0
    push_cast [List.length_cons] at ht
    obtain ⟨e, f⟩ := inv_step hT hX hY (by grind) (by grind) t0 (by grind) hG hs
    obtain ⟨S, d, e1, e2, e0, e3⟩ := loop_near hG hs ps rs qs ss _ _ _ _ hp hr (by simpa using hl) e (by grind) (by grind) (by grind) (.inl rfl)
    refine ⟨S, d, ?_, e2, e0, by rw [show A + dot (q :: qs) (s :: ss) = A + q * s + dot qs ss by rw [show dot (q :: qs) (s :: ss) = q * s + dot qs ss from rfl]; grind]; exact e3⟩
    unfold sumprodLoop
    rw [step_exact T tot (by rcases hh with h | h
                             · exact .inl h
                             · exact .inr ⟨h.1, h.2.1⟩) X Y f]
    exact e1
  | [], [], [], _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | [], [], _ :: _, _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | [], _ :: _, _, [], _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | [], _ :: _, _ :: _, _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | [], _ :: _, [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, _, _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h

/-- **`sumprod` of floats**, up to 2 ** 20 pairs: the exact sum up to half a unit in the last place, and `2 ** -80` of the sum of the absolute values. -/
theorem sumprod_near {G : Rat} (hG : G ≤ pw 990) (hs : pw (-900) ≤ G) {ps rs : List PyN} {qs ss : List Rat} (hp : Vec ps qs) (hr : Vec rs ss) (hl : qs.length = ss.length)
    (hn : qs ≠ []) (h20 : qs.length ≤ 1048576) (ha : adot qs ss ≤ G) :
    ∃ S s, sumprod ps rs = .ok (.flt S) ∧ Is S s ∧ Ne0 S ∧ Rat.abs (s - dot qs ss) ≤ 1 / 9007199254740992 * Rat.abs (dot qs ss) + 1 / 1208925819614629174706176 * G := by
  have p0 := pw_pos (-900)
  have e0 : Rat.abs 0 = 0 := rfl
  have h0 : Inv G 0 {} 0 := ⟨⟨by simp [Ne0, Flt.pz], by simp [Ne0, Flt.pz], by simp [Ne0, Flt.pz]⟩, 0, 0, 0, is_pz, is_pz, is_pz, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hc : eta ≤ 1 / 730750818665451459101842416358141509827966271488 * pw (-900) := by decide +kernel
  have h20' : (qs.length : Rat) ≤ 1048576 := by exact_mod_cast h20
  have := loop_near hG (by grind) ps rs qs ss {} {} 0 0 hp hr hl h0 (by rw [e0]; grind) Rat.le_refl
    (by rw [Rat.zero_add]; exact Rat.mul_le_mul_of_nonneg_right h20' (by grind)) (.inr ⟨rfl, rfl, hn⟩)
  rwa [Rat.zero_add] at this

end PyLean.CoreLibs.CalStat.PairP
