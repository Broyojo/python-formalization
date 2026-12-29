import PyLean.MathInt.CmathLaws
import PyLean.MathInt.FltNext
import PyLean.MathInt.FltHypot
import PyLean.Binary64.ComplexWhole

/-! Each law of CmathLaws.lean says exactly what the body in CmathFns.lean gives. -/

namespace PyLean.MathInt.Cm

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## Running C code -/
theorem run_bind {α β : Type} (m : E α) (k : α → E β) (e) : (m >>= k) e = k (m e).1 (m e).2 := rfl
theorem run_pure {α : Type} (a : α) (e) : (pure a : E α) e = (a, e) := rfl
theorem run_set (n e) : setErrno n e = ((), n) := rfl
theorem run1 (f x e) : (call1 f x e).1 = (f x).1 := rfl
theorem run2 (f x y e) : (call2 f x y e).1 = (f x y).1 := rfl
theorem run_ite {α : Type} (c : Prop) [Decidable c] (a b : E α) (e) : (if c then a else b) e = if c then a e else b e := by split <;> rfl
theorem notfin (z : C) : (!z.re.isFinite || !z.im.isFinite) = !fin z := by unfold fin; cases z.re.isFinite <;> cases z.im.isFinite <;> rfl
theorem protect_ok (f b z) : protect f b (.ok z) = protectedRet (f z .zero).1 (f z .zero).2 := rfl
theorem ret_zero (r) : protectedRet r .zero = .ok r := rfl
theorem ret_edom (r) : protectedRet r .edom = .error domain := rfl
theorem ret_erange (r) : protectedRet r .erange = .error range := rfl
theorem special_bad {t z rest e} (h : fin z = false) : specialValue t z rest e = (pick t z, .zero) := by
  unfold specialValue; rw [notfin, h]; rfl
theorem special_fin {t z rest} (h : fin z = true) : specialValue t z rest = rest := by unfold specialValue; rw [notfin, h]; rfl
theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by simp
theorem if_val {α : Type} {c : Prop} [Decidable c] {y a b : α} : ((c → y = a) ∧ (¬c → y = b)) ↔ y = if c then a else b := by by_cases h : c <;> simp [h]
theorem two {α β : Type} {a : α} {b : β} {P : α → β → Prop} : (∀ s t, s = a → t = b → P s t) ↔ P a b := ⟨fun h => h _ _ rfl rfl, fun h _ _ q r => by rw [q, r]; exact h⟩
theorem if_true' {α : Type} {y a : α} {P : Prop} : ((True → y = a) ∧ (¬True → P)) ↔ y = a := by simp
theorem if_false' {α : Type} {y a : α} {P : Prop} : ((False → y = a) ∧ (¬False → P)) ↔ P := by simp
theorem k_c0 : c0 = k0 := by decide +kernel
theorem k_c1 : c1 = k1 := by decide +kernel
theorem k_c2 : c2 = k2 := by decide +kernel
theorem k_inf : cInf = kInf := by decide +kernel
theorem k_large : large = kLarge := by decide +kernel
theorem k_rl : sqrtLarge = kRootLarge := by decide +kernel
theorem k_min : dblMin = kMin := by decide +kernel
theorem k_rm : sqrtMin = kRootMin := by decide +kernel
theorem k_4 : lit 4 = k4 := by decide +kernel
theorem k_8 : lit 8 = k8 := by decide +kernel
theorem k_53 : lit 53 = k53 := by decide +kernel
theorem k_m1 : lit (-1) = neg k1 := by decide +kernel
theorem k_m2 : lit (-2) = neg k2 := by decide +kernel
theorem k_pi2 : F64.div cPi k2 = kPi2 := by decide +kernel
theorem k_e : cE = kE := by decide +kernel
theorem k_ln2 : ln2 = kLn2 := by decide +kernel
theorem k_2ln2 : F64.mul kLn2 k2 = F64.mul k2 kLn2 := by decide +kernel
theorem k_ln10 : cLN10 = kLn10 := by decide +kernel
theorem k_low : decLit 71 2 = kLow := by decide +kernel
theorem k_high : decLit 173 2 = kHigh := by decide +kernel
theorem k_up : scaleUp = 53 := by decide
theorem k_down : scaleDown = -27 := by decide

/-! ## sqrt -/
def rootV (L : CLib) (ax ay : F64) : F64 :=
  if F64.lt ax kMin = true ∧ F64.lt ay kMin = true then F64.ldexp (F64.sqrt (F64.add (F64.ldexp ax 53) (L.hypot (F64.ldexp ax 53) (F64.ldexp ay 53)).1)) (-27)
  else F64.mul k2 (F64.sqrt (F64.add (F64.div ax k8) (L.hypot (F64.div ax k8) (F64.div ay k8)).1))
theorem root_iff {L ax ay s} : Root L ax ay s ↔ s = rootV L ax ay := if_val
def sqrtV (L : CLib) (z : C) : C := (sqrt L z .zero).1
theorem sqrt_run {L z} (h : fin z = true) (h0 : ¬(z.re.isZero = true ∧ z.im.isZero = true)) (e) : sqrt L z e =
    (if F64.le k0 z.re = true then ⟨rootV L (abs z.re) (abs z.im), F64.copysign (F64.div (abs z.im) (F64.mul k2 (rootV L (abs z.re) (abs z.im)))) z.im⟩
      else ⟨F64.div (abs z.im) (F64.mul k2 (rootV L (abs z.re) (abs z.im))), F64.copysign (rootV L (abs z.re) (abs z.im)) z.im⟩, .zero) := by
  unfold sqrt rootV
  rw [special_fin h]
  simp only [isZeroC_eq, and_true_iff, h0, if_false, F64.ge, k_c0, k_c2, k_8, k_min, k_up, k_down, run_ite, run_bind]
  by_cases a : F64.lt (abs z.re) kMin = true ∧ F64.lt (abs z.im) kMin = true <;> by_cases b : F64.le k0 z.re = true <;> simp only [a, b, if_true, if_false, and_self] <;> rfl
theorem sqrt_zero {L z} (h : fin z = true) (h0 : z.re.isZero = true ∧ z.im.isZero = true) (e) : sqrt L z e = (⟨k0, z.im⟩, e) := by
  unfold sqrt
  rw [special_fin h]; simp only [isZeroC_eq, and_true_iff, h0, if_true, and_self, k_c0]; rfl
theorem sqrt_val {L z e} : (sqrt L z e).1 = sqrtV L z := by
  unfold sqrtV
  cases h : fin z with
  | false => unfold sqrt; rw [special_bad h, special_bad h]
  | true =>
    by_cases h0 : z.re.isZero = true ∧ z.im.isZero = true
    · rw [sqrt_zero h h0, sqrt_zero h h0]
    · rw [sqrt_run h h0, sqrt_run h h0]
theorem sqrt_iff {L z y b} : SqrtAt L z y ↔ y = protect (sqrt L) b (.ok z) := by
  unfold SqrtAt; rw [protect_ok]
  cases h : fin z with
  | false => simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold sqrt; rw [special_bad h, of_agree sqrt_agree h (fun q => by cases q)]; exact Iff.rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, root_iff, forall_eq]
    by_cases h0 : z.re.isZero = true ∧ z.im.isZero = true
    · rw [sqrt_zero h h0]; simp only [h0, and_self, true_implies, not_true, false_implies, and_true]; exact Iff.rfl
    · rw [sqrt_run h h0, ret_zero]; simp only [h0, false_implies, true_and, not_false_eq_true, true_implies]
      rw [if_val]; split <;> rfl
theorem sqrt_ok_iff {L z s} : SqrtAt L z (.ok s) ↔ s = sqrtV L z := by
  rw [sqrt_iff (b := .zero), protect_ok]
  have : (sqrt L z .zero).2 = .zero := by
    cases h : fin z with
    | false => unfold sqrt; rw [special_bad h]
    | true => by_cases h0 : z.re.isZero = true ∧ z.im.isZero = true
              · rw [sqrt_zero h h0]
              · rw [sqrt_run h h0]
  rw [this, ret_zero]; unfold sqrtV; simp

/-! ## acos, acosh, asinh -/
theorem beyond_iff {z} : beyond large z = true ↔ Huge z := by unfold beyond Huge; rw [k_large]; simp
instance (z) : Decidable (Huge z) := decidable_of_iff _ beyond_iff
theorem logBig_run {L z e} : (logBig L z e).1 = logOf L z := by unfold logBig logOf; simp only [run_bind, run1, run2, run_pure, k_c2, k_ln2, k_2ln2]
theorem acos_iff {L z y b} : AcosAt L z y ↔ y = protect (acos L) b (.ok z) := by
  unfold AcosAt; rw [protect_ok]
  cases h : fin z with
  | false => simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold acos; rw [special_bad h, of_agree acos_agree h (fun q => by cases q)]; exact Iff.rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, sqrt_ok_iff, forall_eq]
    unfold acos; rw [special_fin h]
    simp only [run_bind, run_set, run_pure, run_ite, beyond_iff, ret_zero, if_val]
    by_cases c : Huge z <;> simp only [c, if_true, if_false, run2, run1, logBig_run, sqrt_val, k_c1, k_c2, if_true', if_false', two]
theorem acosh_iff {L z y b} : AcoshAt L z y ↔ y = protect (acosh L) b (.ok z) := by
  unfold AcoshAt; rw [protect_ok]
  cases h : fin z with
  | false => simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold acosh; rw [special_bad h, of_agree acosh_agree h (fun q => by cases q)]; exact Iff.rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, sqrt_ok_iff, forall_eq]
    unfold acosh; rw [special_fin h]
    simp only [run_bind, run_set, run_pure, run_ite, beyond_iff, ret_zero, if_val]
    by_cases c : Huge z <;> simp only [c, if_true, if_false, run2, run1, logBig_run, sqrt_val, k_c1, k_c2, if_true', if_false', two]
theorem asinh_iff {L z y b} : AsinhAt L z y ↔ y = protect (asinh L) b (.ok z) := by
  unfold AsinhAt; rw [protect_ok]
  cases h : fin z with
  | false => simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold asinh; rw [special_bad h, of_agree asinh_agree h (fun q => by cases q)]; exact Iff.rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, sqrt_ok_iff, forall_eq]
    unfold asinh; rw [special_fin h]
    simp only [run_bind, run_set, run_pure, run_ite, beyond_iff, ret_zero, if_val, F64.ge, k_c0]
    by_cases c : Huge z <;> by_cases d : F64.le k0 z.im = true <;> simp only [c, d, if_true, if_false, run2, run1, logBig_run, sqrt_val, k_c1, k_c2, Bool.false_eq_true, not_true, not_false_eq_true, true_implies, false_implies, and_true, true_and, two]

/-! ## The functions that turn z -/
theorem turned_iff {F : C → Py C → Prop} {f : C → E C} {z y b} (hF : ∀ z y, F z y ↔ y = protect f b (.ok z)) : Turned F z y ↔ y = protect (turned f) b (.ok z) := by
  unfold Turned; simp only [hF, forall_eq, protect_ok]
  unfold turned mulI; simp only [run_bind, run_pure]
  rcases f ⟨neg z.im, z.re⟩ .zero with ⟨r, e⟩
  unfold protectedRet
  have q : (∀ a b, r = ⟨a, b⟩ → y = .ok ⟨b, neg a⟩) ↔ y = .ok ⟨r.im, neg r.re⟩ := ⟨fun h => h _ _ rfl, fun h a b g => by rw [h, g]⟩
  cases e <;> simp [mulNegI, domain, range, q]

/-! ## atanh -/
theorem log1p_iff {L x v e} : Log1p L x v ↔ v = (m_log1p L x e).1 := by
  unfold Log1p m_log1p; rw [if_val, run_ite, isZeroC_eq]; split <;> rfl
theorem atanhRight_iff {L z y self} (h : fin z = true) (hz : ¬F64.lt z.re k0 = true) : AtanhRight L z y ↔ y = protectedRet (atanhBody self L z .zero).1 (atanhBody self L z .zero).2 := by
  unfold AtanhRight atanhBody
  rw [special_fin h]
  simp only [forall_eq, log1p_iff (e := .zero), k_c0, hz, if_false, k_rl, k_c1, k_rm, k_c2, isZeroC_eq, k_4, k_m2, k_pi2, k_inf, Bool.or_eq_true, and_true_iff, run_ite, run_bind, run_set, run_pure, run2, run1]
  by_cases a : F64.lt kRootLarge z.re = true ∨ F64.lt kRootLarge (abs z.im) = true
  · simp only [a, if_true, true_implies, not_true, false_implies, and_true]; exact Iff.rfl
  · by_cases b : F64.eq z.re k1 = true ∧ F64.lt (abs z.im) kRootMin = true
    · by_cases c : (abs z.im).isZero = true
      · simp only [a, b, c, if_true, if_false, true_implies, not_true, not_false_eq_true, false_implies, and_true, true_and, and_self]; exact Iff.rfl
      · simp only [a, b, c, if_true, if_false, true_implies, not_true, not_false_eq_true, false_implies, and_true, true_and, and_self, Bool.false_eq_true]; exact Iff.rfl
    · simp only [a, b, if_false, true_implies, not_false_eq_true, false_implies, true_and]
      constructor
      · intro q; rw [q _ _ rfl rfl]; rfl
      · intro q m v hm hv; rw [q, hm, hv, hm]; rfl
/-- x < 0 and -x < 0 are not both so. -/
theorem lt_neg_contra {z : C} (h : fin z = true) (c : F64.lt z.re k0 = true) (q : F64.lt (neg z.re) k0 = true) : False := by
  unfold fin at h; rw [and_true_iff] at h
  have b0 : k0.isNaN = false ∧ k0.isInf = false ∧ k0.toRat = 0 := by decide +kernel
  have f' : (neg z.re).isFinite = true := by rw [neg_isFinite]; exact h.1
  have h1 := h.1
  rw [finite_eq] at h1 f'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 f'
  unfold F64.lt at c q
  simp only [b0, h1, f', Bool.or_self, Bool.false_eq_true, if_false, decide_eq_true_eq, toRat_neg] at c q
  grind
theorem atanh_iff {L z y b} : AtanhAt L z y ↔ y = protect (atanh L) b (.ok z) := by
  unfold AtanhAt; rw [protect_ok]
  cases h : fin z with
  | false => simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold atanh atanhBody; rw [special_bad h, of_agree atanh_agree h (fun q => by cases q)]; exact Iff.rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies]
    by_cases c : F64.lt z.re k0 = true
    · have h' : fin ⟨neg z.re, neg z.im⟩ = true := by unfold fin at h ⊢; simpa [neg_isFinite] using h
      have c' : ¬F64.lt (neg z.re) k0 = true := by
        intro q
        have b0 : k0.isNaN = false ∧ k0.isInf = false := by decide +kernel
        exact lt_neg_contra h c q
      have e0 : atanh L z .zero = (_Py_c_neg (atanhBody (fun z => pure z) L ⟨neg z.re, neg z.im⟩ .zero).1, (atanhBody (fun z => pure z) L ⟨neg z.re, neg z.im⟩ .zero).2) := by
        unfold atanh; conv => lhs; unfold atanhBody
        rw [special_fin h]; simp only [k_c0, c, if_true, run_bind, run_pure]; rfl
      rw [e0]
      simp only [c, not_true, false_implies, true_and, true_implies, atanhRight_iff (self := fun z => pure z) h' c', forall_eq]
      rcases atanhBody (fun z => pure z) L ⟨neg z.re, neg z.im⟩ .zero with ⟨r, e⟩
      have q : (∀ a b, r = ⟨a, b⟩ → y = .ok ⟨neg a, neg b⟩) ↔ y = .ok ⟨neg r.re, neg r.im⟩ := ⟨fun h => h _ _ rfl, fun h a b g => by rw [h, g]⟩
      unfold protectedRet
      cases e <;> simp [_Py_c_neg, domain, range, q]
    · simp only [c, not_false_eq_true, true_implies, false_implies, and_true, Bool.false_eq_true]; exact atanhRight_iff h c

/-! ## cosh, sinh, exp, tanh -/
theorem ranged_iff {y r e} : Ranged y r ↔ y = protectedRet (ranged r e).1 (ranged r e).2 := by
  unfold Ranged ranged; rw [if_val]; simp only [run_bind, run_ite, run_set, run_pure, Bool.or_eq_true]
  split <;> rfl
theorem notFinite_iff {t rule z y} {Dom : Prop} {v : C} {inf : E C} {dom : Bool} {rest} (ha : agree t rule true = true) (h : fin z = false) (hd : dom = true ↔ z.im.isInf = true ∧ Dom)
    (hv : (inf .zero).1 = v) : NotFinite rule Dom v z y ↔ y = protectedRet (hyperbolic t z inf dom rest .zero).1 (hyperbolic t z inf dom rest .zero).2 := by
  unfold NotFinite hyperbolic
  rw [notfin, h]
  simp only [Bool.not_false, if_true, run_bind, run_ite, run_pure, run_set, ← hd]
  have q : (z.re.isInf && z.im.isFinite && !isZeroC z.im) = true ↔ (z.re.isInf = true ∧ z.im.isFinite = true ∧ z.im.isZero = false) := by rw [isZeroC_eq]; simp [and_assoc]
  simp only [q]
  cases dom with
  | true => simp only [true_implies, not_true, false_implies, and_true, if_true]; exact Iff.rfl
  | false =>
    simp only [Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and, if_false, ret_zero]
    by_cases c : z.re.isInf = true ∧ z.im.isFinite = true ∧ z.im.isZero = false
    · simp only [c, and_self, true_implies, not_true, false_implies, and_true, if_true, hv]
    · simp only [c, false_implies, not_false_eq_true, true_implies, true_and, if_false, of_agree ha h fun _ => c]
theorem hyper_fin {t z inf dom rest} (h : fin z = true) : hyperbolic t z inf dom rest = rest := by unfold hyperbolic; rw [notfin, h]; rfl
theorem beyondLog_run {L x e} : ((beyondLog L x e).1 = true) = Steep L x := by unfold beyondLog Steep; rw [k_large]; rfl
instance (L x) : Decidable (Steep L x) := by unfold Steep; infer_instance
theorem cosh_iff {L z y b} : CoshAt L z y ↔ y = protect (cosh L) b (.ok z) := by
  unfold CoshAt; rw [protect_ok]
  cases h : fin z with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold cosh
    refine notFinite_iff cosh_agree h (by simp) ?_
    simp only [run_bind, run_ite, run_pure, run1, k_c0, k_inf]; split <;> rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies]; unfold cosh; rw [hyper_fin h]
    simp only [run_bind, run_ite, beyondLog_run]
    by_cases c : Steep L (abs z.re) <;> simp only [c, true_implies, false_implies, not_true, not_false_eq_true, and_true, true_and, if_true, if_false] <;> exact ranged_iff
theorem sinh_iff {L z y b} : SinhAt L z y ↔ y = protect (sinh L) b (.ok z) := by
  unfold SinhAt; rw [protect_ok]
  cases h : fin z with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold sinh
    refine notFinite_iff sinh_agree h (by simp) ?_
    simp only [run_bind, run_ite, run_pure, run1, k_c0, k_inf]; split <;> rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies]; unfold sinh; rw [hyper_fin h]
    simp only [run_bind, run_ite, beyondLog_run]
    by_cases c : Steep L (abs z.re) <;> simp only [c, true_implies, false_implies, not_true, not_false_eq_true, and_true, true_and, if_true, if_false] <;> exact ranged_iff
theorem exp_iff {L z y b} : ExpAt L z y ↔ y = protect (exp L) b (.ok z) := by
  unfold ExpAt; rw [protect_ok]
  cases h : fin z with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold exp
    refine notFinite_iff exp_agree h ?_ ?_
    · have nn : z.re.isInf = true → z.re.isNaN = false := by intro i; have k := kind_ok z.re; unfold Kind.ok kind at k; simp [i] at k; exact k.1.1
      have lt0 : z.re.isInf = true → (F64.lt c0 z.re = true ↔ z.re.sign = false) := by
        intro i
        have b0 : c0.isNaN = false ∧ c0.isInf = false := by decide +kernel
        have n : z.re.isNaN = false := nn i
        unfold F64.lt; simp [b0, i, n]
      rw [finite_eq]
      cases i : z.re.isInf <;> cases n : z.re.isNaN <;> simp_all
    · simp only [run_bind, run_ite, run_pure, run1, k_c0, k_inf]; split <;> rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, forall_eq]; unfold exp; rw [hyper_fin h]
    simp only [run_bind, run_ite, beyondLog_run]
    by_cases c : Steep L z.re <;> simp only [c, true_implies, false_implies, not_true, not_false_eq_true, and_true, true_and, if_true, if_false] <;> exact ranged_iff
theorem tanh_iff {L z y b} : TanhAt L z y ↔ y = protect (tanh L) b (.ok z) := by
  unfold TanhAt; rw [protect_ok]
  cases h : fin z with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true]; unfold tanh
    refine notFinite_iff tanh_agree h (by simp) ?_
    simp only [run_bind, run_ite, run_pure, run1, k_c0, k_m1, k_c1, k_c2]; split <;> rfl
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, forall_eq]; unfold tanh; rw [hyper_fin h]
    simp only [run_bind, run_ite, beyondLog_run, run_set, run_pure, ret_zero]
    by_cases c : Steep L (abs z.re) <;> simp only [c, true_implies, false_implies, not_true, not_false_eq_true, and_true, true_and, if_true, if_false, run1, k_c1, k_4, k_m2]
    exact ⟨fun h => h _ _ _ _ rfl rfl rfl rfl, fun h _ _ _ _ a b c d => by rw [d, a, b, c]; exact h⟩

/-! ## log -/
def absV (L : CLib) (ax ay : F64) : F64 :=
  if F64.lt kLarge ax = true ∨ F64.lt kLarge ay = true then F64.add (L.log (L.hypot (F64.div ax k2) (F64.div ay k2)).1).1 kLn2
  else if F64.lt ax kMin = true ∧ F64.lt ay kMin = true then F64.sub (L.log (L.hypot (F64.ldexp ax 53) (F64.ldexp ay 53)).1).1 (F64.mul k53 kLn2)
  else if F64.le kLow (L.hypot ax ay).1 = true ∧ F64.le (L.hypot ax ay).1 kHigh = true then
    F64.div (m_log1p L (F64.add (F64.mul (F64.sub (if F64.lt ay ax = true then ax else ay) k1) (F64.add (if F64.lt ay ax = true then ax else ay) k1)) (F64.mul (if F64.lt ay ax = true then ay else ax) (if F64.lt ay ax = true then ay else ax))) .zero).1 k2
  else (L.log (L.hypot ax ay).1).1
theorem logAbs_iff {L ax ay v} : LogAbs L ax ay v ↔ v = absV L ax ay := by
  unfold LogAbs absV
  simp only [log1p_iff (e := .zero)]
  by_cases a : F64.lt kLarge ax = true ∨ F64.lt kLarge ay = true
  · simp only [a, if_true, true_implies, not_true, false_implies, and_true]
  · by_cases b : F64.lt ax kMin = true ∧ F64.lt ay kMin = true
    · simp only [a, b, and_self, if_true, if_false, true_implies, not_true, not_false_eq_true, false_implies, and_true, true_and]
    · by_cases c : F64.le kLow (L.hypot ax ay).1 = true ∧ F64.le (L.hypot ax ay).1 kHigh = true
      · by_cases d : F64.lt ay ax = true
        · simp only [a, b, c, d, and_self, if_true, if_false, true_implies, not_true, not_false_eq_true, false_implies, and_true, true_and]
          exact ⟨fun h => h _ _ _ ⟨rfl, rfl⟩ rfl, fun h _ _ _ ⟨p, q⟩ r => by rw [r, p, q]; exact h⟩
        · simp only [a, b, c, d, and_self, if_true, if_false, true_implies, not_true, not_false_eq_true, false_implies, and_true, true_and, Bool.false_eq_true]
          exact ⟨fun h => h _ _ _ ⟨rfl, rfl⟩ rfl, fun h _ _ _ ⟨p, q⟩ r => by rw [r, p, q]; exact h⟩
      · simp only [a, b, c, if_false, true_implies, not_false_eq_true, false_implies, true_and]
theorem k0_facts : k0.isNaN = false ∧ k0.isInf = false ∧ k0.toRat = 0 ∧ kMin.isNaN = false ∧ kMin.isInf = false ∧ 0 < kMin.toRat ∧ kLarge.isNaN = false ∧ kLarge.isInf = false ∧ 0 < kLarge.toRat := by decide +kernel
theorem abs_plain {x : F64} (h : x.isFinite = true) : (abs x).isNaN = false ∧ (abs x).isInf = false ∧ (abs x).toRat = Rat.abs x.toRat := by
  rw [finite_eq] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨by rw [abs_isNaN]; exact h.1, by rw [abs_isInf]; exact h.2, abs_toRat x⟩
theorem abs_pos {x : F64} (h : x.isFinite = true) : F64.lt k0 (abs x) = true ↔ ¬x.isZero = true := by
  obtain ⟨a, b, c⟩ := abs_plain h
  obtain ⟨d, e, f, _⟩ := k0_facts
  rw [isZero_iff_toRat h]
  unfold F64.lt; simp only [a, b, c, d, e, f, Bool.or_self, Bool.false_eq_true, if_false, decide_eq_true_eq]
  unfold Rat.abs; split <;> grind
theorem zero_small {x : F64} (h : x.isZero = true) : F64.lt (abs x) kMin = true ∧ F64.lt kLarge (abs x) = false := by
  have hf : x.isFinite = true := by unfold isZero at h; unfold isFinite; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1]; rfl
  have z := (isZero_iff_toRat hf).1 h
  obtain ⟨a, b, c⟩ := abs_plain hf
  obtain ⟨_, _, _, d, e, f, g, i, k⟩ := k0_facts
  have c' : (abs x).toRat = 0 := by rw [c, z]; rfl
  unfold F64.lt; simp only [a, b, c', d, e, g, i, Bool.or_self, Bool.false_eq_true, if_false, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨f, by grind⟩
theorem log_run {L z e} : c_log L z e = (if fin z = false then pick logTable z else if z.re.isZero = true ∧ z.im.isZero = true then ⟨neg kInf, (L.atan2 z.im z.re).1⟩ else ⟨absV L (abs z.re) (abs z.im), (L.atan2 z.im z.re).1⟩,
    if fin z = true ∧ z.re.isZero = true ∧ z.im.isZero = true then .edom else .zero) := by
  cases h : fin z with
  | false => unfold c_log; rw [special_bad h]; simp
  | true =>
    have h' := h; unfold fin at h'; rw [and_true_iff] at h'
    unfold c_log; rw [special_fin h]
    simp only [reduceCtorEq, if_false, true_and, run_ite, run_bind, run_set, run_pure, run1, run2, k_c0, k_c1, k_c2, k_large, k_min, k_ln2, k_53, k_low, k_high, k_inf, Bool.or_eq_true, and_true_iff, abs_pos h'.1, abs_pos h'.2]
    by_cases o : z.re.isZero = true ∧ z.im.isZero = true
    · have a := zero_small o.1
      have b := zero_small o.2
      simp only [a, b, o, Bool.false_eq_true, or_self, and_self, if_true, if_false, not_true]
    · have o' : ¬z.re.isZero = true ∨ ¬z.im.isZero = true := by by_cases p : z.re.isZero = true <;> simp_all
      simp only [o, o', if_false, if_true]
      have q : ∀ x e, (m_log1p L x e).1 = (m_log1p L x .zero).1 := fun x e => by unfold m_log1p; simp only [run_ite]; split <;> rfl
      unfold absV
      split
      · rfl
      · split
        · rfl
        · by_cases d : F64.le kLow (L.hypot (abs z.re) (abs z.im)).1 = true ∧ F64.le (L.hypot (abs z.re) (abs z.im)).1 kHigh = true
          · erw [if_pos d, if_pos d]; simp only [run_bind, run_set, run_pure, run2, q]
          · erw [if_neg d, if_neg d]; simp only [run_bind, run_set, run_pure, run2, run1]
theorem logOf_iff {L z r e} : LogOf L z r e ↔ (c_log L z .zero = (r, if e = true then .edom else .zero)) := by
  unfold LogOf; rw [log_run]
  cases h : fin z with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true, if_true, false_and, if_false, of_agree log_agree h (fun q => by cases q)]
    cases e <;> simp [eq_comm]
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, if_false, logAbs_iff, forall_eq]
    by_cases o : z.re.isZero = true ∧ z.im.isZero = true
    · simp only [o, and_self, true_implies, not_true, false_implies, and_true, if_true]; cases e <;> simp [eq_comm]
    · simp only [o, false_implies, true_and, not_false_eq_true, true_implies, if_false]; cases e <;> simp [eq_comm]
/-- Each z has one logarithm. -/
theorem log_flag (L z e) : ∃ r b, LogOf L z r b ∧ c_log L z e = (r, if b = true then .edom else .zero) := by
  refine ⟨(c_log L z .zero).1, decide (fin z = true ∧ z.re.isZero = true ∧ z.im.isZero = true), ?_, ?_⟩
  · rw [logOf_iff, log_run]; simp
  · rw [log_run, log_run]; simp
theorem logOf_one {L z r e r' e'} (a : LogOf L z r e) (b : LogOf L z r' e') : r = r' ∧ e = e' := by
  rw [logOf_iff] at a b; rw [a] at b
  cases e <;> cases e' <;> simp_all
theorem all_logs {L z r b} {P : C → Bool → Prop} (h : LogOf L z r b) : (∀ r e, LogOf L z r e → P r e) ↔ P r b :=
  ⟨fun q => q _ _ h, fun q r' e' h' => by obtain ⟨p, s⟩ := logOf_one h h'; rw [← p, ← s]; exact q⟩
theorem log10_iff {L z y b} : Log10At L z y ↔ y = protect (log10 L) b (.ok z) := by
  obtain ⟨r, f, h1, h2⟩ := log_flag L z .zero
  unfold Log10At; rw [all_logs h1, protect_ok]
  unfold log10; simp only [run_bind, run_pure, h2, k_ln10]
  cases f <;> simp [ret_zero, ret_edom]
theorem quot_flag (a b : C) : (_Py_c_quot a b).2 = true ↔ b.re.isZero = true ∧ b.im.isZero = true := by
  rw [quot_eq_smith]
  have q : (smithQuot a b).2 = (F64.ge b.re.abs b.im.abs && b.re.isZero) := by
    unfold smithQuot
    cases g : F64.ge b.re.abs b.im.abs <;> cases k : b.re.isZero <;> cases l : F64.ge b.im.abs b.re.abs <;> simp only [g, k, l, if_true, if_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true] <;> (split; (split; rfl; split <;> rfl); rfl)
  rw [q, Bool.and_eq_true]
  constructor
  · rintro ⟨h, z⟩
    refine ⟨z, ?_⟩
    have fr : b.re.isFinite = true := by unfold isZero at z; unfold isFinite; simp only [Bool.and_eq_true, beq_iff_eq] at z; rw [z.1]; rfl
    obtain ⟨a1, a2, a3⟩ := abs_plain fr
    have a4 : b.re.abs.toRat = 0 := by rw [a3, (isZero_iff_toRat fr).1 z]; rfl
    unfold F64.ge F64.le F64.lt F64.eq at h
    rcases classify b.im with f | i | n
    · obtain ⟨b1, b2, b3⟩ := abs_plain f
      simp only [a1, a2, a4, b1, b2, b3, Bool.or_self, Bool.false_eq_true, if_false, Bool.or_eq_true, decide_eq_true_eq] at h
      rw [isZero_iff_toRat f]; revert h; unfold Rat.abs; split <;> grind
    · have i' : b.im.abs.isInf = true := by rw [abs_isInf]; exact i
      have s : b.im.abs.sign = false := (abs_fields b.im).1
      simp [a1, a2, i', s] at h
    · have n' : b.im.abs.isNaN = true := by rw [abs_isNaN]; exact n
      simp [n'] at h
  · rintro ⟨z, w⟩
    refine ⟨?_, z⟩
    have fin0 : ∀ {x : F64}, x.isZero = true → x.isFinite = true := fun z => by unfold isZero at z; unfold isFinite; simp only [Bool.and_eq_true, beq_iff_eq] at z; rw [z.1]; rfl
    obtain ⟨a1, a2, a3⟩ := abs_plain (fin0 z)
    obtain ⟨b1, b2, b3⟩ := abs_plain (fin0 w)
    rw [(isZero_iff_toRat (fin0 z)).1 z] at a3
    rw [(isZero_iff_toRat (fin0 w)).1 w] at b3
    unfold F64.ge F64.le F64.eq; simp [a1, a2, a3, b1, b2, b3]
theorem log_iff {L z base y} : LogAt L z (base.map (·.1)) y ↔ y = log L (.ok z) base := by
  obtain ⟨r, f, h1, h2⟩ := log_flag L z .zero
  unfold LogAt; rw [all_logs h1]
  have h3 : (do setErrno .zero; c_log L z : E C) .zero = (r, if f = true then .edom else .zero) := h2
  unfold log; simp only [h3]
  cases base with
  | none => cases f <;> simp [cmath_math_error, domain]
  | some p =>
    obtain ⟨x, e⟩ := p
    cases x with
    | error x => simp
    | ok b =>
      obtain ⟨q, g, g1, g2⟩ := log_flag L b e
      simp only [Option.map_some, reduceCtorEq, false_implies, true_and, Option.some.injEq, Except.ok.injEq, implies_true, forall_eq', all_logs g1, g2]
      have k := quot_flag r q
      rw [← k]
      cases c : (_Py_c_quot r q).2 <;> cases g <;> simp [c, cmath_math_error, domain]

/-! ## rect -/
theorem rect_iff {L r p y} : RectAt L r p y ↔ y = cmath_rect L r p := by
  unfold RectAt cmath_rect
  have n := notfin ⟨r, p⟩
  rw [n]
  cases h : fin ⟨r, p⟩ with
  | false =>
    simp only [true_implies, reduceCtorEq, false_implies, and_true, Bool.not_false, if_true]
    unfold NotFinite
    simp only [isZeroC_eq, k_c0, k_inf]
    have a := of_agree rect_agree h
    unfold pick at a
    have q : (r.isInf && (p.isFinite && !p.isZero)) = true ↔ (r.isInf = true ∧ p.isFinite = true ∧ p.isZero = false) := by simp
    have q2 : (!r.isZero && !r.isNaN && p.isInf) = true ↔ (p.isInf = true ∧ r.isNaN = false ∧ r.isZero = false) := by cases r.isZero <;> cases r.isNaN <;> cases p.isInf <;> simp
    simp only [q, q2]
    by_cases c : p.isInf = true ∧ r.isNaN = false ∧ r.isZero = false
    · simp [c, cmath_math_error, domain]
    · by_cases d : r.isInf = true ∧ p.isFinite = true ∧ p.isZero = false
      · simp [c, d]
      · simp only [c, d, false_implies, not_false_eq_true, true_implies, true_and, if_false, a fun _ => d]; simp
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, Bool.not_true, Bool.false_eq_true, if_false, isZeroC_eq]
    exact if_val

end PyLean.MathInt.Cm
