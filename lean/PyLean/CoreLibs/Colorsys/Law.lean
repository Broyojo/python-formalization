import PyLean.CoreLibs.Colorsys.Rows
import PyLean.CoreLibs.Rand.F64Order
import PyLean.Binary64.FloatRem
import PyLean.Binary64.Exact

/-! Lib/colorsys.py on floats: coordinates from 0.0 to 1.0 give coordinates from 0.0 to 1.0 and raise nothing, and greys are exact. -/

namespace PyLean.CoreLibs.Colorsys

open PyLean PyLean.Binary64 PyLean.Binary64.F64 PyLean.CoreLibs.Rand.F64Order
open PyLean.MathInt hiding rnd
open PyLean.CoreLibs.Functools.Eff (EM bind_run pure_run)

/-- A finite float with a value from `a` to `b`. -/
def In (a b : Rat) (x : F64) : Prop := x.isFinite = true ∧ a ≤ x.toRat ∧ x.toRat ≤ b
/-- A coordinate: from 0.0 to 1.0, both signs of zero included. -/
def Unit' (x : F64) : Prop := In 0 1 x

theorem rnd_in {A B : F64} {q : Rat} (z : Bool) (hA : A.isFinite = true) (hB : B.isFinite = true) (h1 : A.toRat ≤ q) (h2 : q ≤ B.toRat) :
    In A.toRat B.toRat (rnd q z) := by
  have hf : (rnd q z).isFinite = true := by
    apply rnd_isFinite
    have a1 := abs_toRat_lt hA
    have a2 := abs_toRat_lt hB
    rw [abs_eq_ite] at a1 a2 ⊢
    split at a1 <;> split at a2 <;> split <;> grind
  exact ⟨hf, rnd_ge hA h1 hf, rnd_le hB h2 hf⟩

theorem rnd_mono {q1 q2 : Rat} {z1 z2 : Bool} (h : q1 ≤ q2) (h1 : (rnd q1 z1).isFinite = true) (h2 : (rnd q2 z2).isFinite = true) :
    (rnd q1 z1).toRat ≤ (rnd q2 z2).toRat := by
  have e : ∀ {q z}, (rnd q z).isFinite = true → (ofRat q).isFinite = true ∧ (ofRat q).toRat = (rnd q z).toRat := by
    intro q z hf
    unfold rnd at hf ⊢
    by_cases h0 : q = 0
    · subst h0; rw [ofRat_zero, ite_eq_left rfl, zero_toRat, zero_toRat]; exact ⟨zero_isFinite _, rfl⟩
    · rw [ite_eq_right h0] at hf ⊢; exact ⟨hf, rfl⟩
  obtain ⟨a1, a2⟩ := e h1
  obtain ⟨b1, b2⟩ := e h2
  rw [← a2, ← b2]; exact ofRat_mono h a1 b1

theorem sub_eq {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    F64.sub x y = rnd (x.toRat - y.toRat) (x.sign && y.neg.sign) := by
  rw [F64.sub, add_eq hx (by rw [neg_isFinite]; exact hy), toRat_neg]; congr 1; grind
theorem div_eq {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) (h0 : y.toRat ≠ 0) :
    F64.div x y = rnd (x.toRat / y.toRat) (x.sign != y.sign) :=
  div_of_finite hx hy (by cases h : y.isZero; rfl; exact absurd ((isZero_iff_toRat hy).1 h) h0)

theorem consts : (f0.isFinite = true ∧ f0.toRat = 0) ∧ (f05.isFinite = true ∧ f05.toRat = 1 / 2) ∧ (f1.isFinite = true ∧ f1.toRat = 1) ∧
    (f2.isFinite = true ∧ f2.toRat = 2) ∧ (f4.isFinite = true ∧ f4.toRat = 4) ∧ (f6.isFinite = true ∧ f6.toRat = 6) := by decide +kernel
theorem consts' : ((lit 0x4008000000000000).isFinite = true ∧ (lit 0x4008000000000000).toRat = 3) ∧
    ((lit 0x4014000000000000).isFinite = true ∧ (lit 0x4014000000000000).toRat = 5) ∧
    ((lit 0xbff0000000000000).isFinite = true ∧ (lit 0xbff0000000000000).toRat = -1) ∧
    ((lit 1).isFinite = true ∧ (lit 1).toRat = pw (-1074)) := by decide +kernel

theorem rnd_unit {q : Rat} (z : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Unit' (rnd q z) := by
  have := rnd_in z consts.1.1 consts.2.2.1.1 (by rw [consts.1.2]; exact h0) (by rw [consts.2.2.1.2]; exact h1)
  rwa [consts.1.2, consts.2.2.1.2] at this

theorem div_le {a b : Rat} (h : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  rw [Rat.div_def]
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.2 hb))
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)] at this
theorem div_ge {a b : Rat} (h : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 hb))

theorem div_unit {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) (h0 : 0 ≤ x.toRat) (h1 : x.toRat ≤ y.toRat) (hp : 0 < y.toRat) :
    Unit' (F64.div x y) := by
  rw [div_eq hx hy (Rat.ne_of_gt hp)]; exact rnd_unit _ (div_ge h0 hp) (div_le h1 hp)

/-- The difference of two different floats is not rounded to zero. -/
theorem sub_pos {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) (h : y.toRat < x.toRat) (hf : (F64.sub x y).isFinite = true) :
    0 < (F64.sub x y).toRat := by
  rw [sub_eq hx hy] at hf ⊢
  obtain ⟨Z1, h3⟩ := toRat_grid x hx
  obtain ⟨Z2, h4⟩ := toRat_grid y hy
  have hp := pw_pos (-1074)
  have : pw (-1074) ≤ x.toRat - y.toRat := by
    have hz : (Z2 : Rat) < Z1 := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 hn) (Rat.le_of_lt hp)
      rw [← h3, ← h4] at this; grind
    have hz : Z2 + 1 ≤ Z1 := by have := Rat.intCast_lt_intCast.1 hz; omega
    have hz : ((Z2 + 1 : Int) : Rat) ≤ Z1 := Rat.intCast_le_intCast.2 hz
    have := Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt hp)
    rw [h3, h4]; push_cast at this; grind
  have h := rnd_ge (y := lit 1) consts'.2.2.2.1 (by rw [consts'.2.2.2.2]; exact this) hf
  rw [consts'.2.2.2.2] at h
  grind

/-- `x % 1.0` is from 0.0 to 1.0; it is 1.0 if `x` is below 0 by less than half an ulp of 1. -/
theorem mod_one {x : F64} (hx : x.isFinite = true) : ∃ m, floatRemCore x f1 = .ok m ∧ Unit' m := by
  have hz : f1.isZero = false := by decide +kernel
  obtain ⟨z, h1, h2, _⟩ := (PyLean.Binary64.remIEEE_proven x f1).2.2.2 hx consts.2.2.1.1 hz
  rw [float_rem_floats] at h1
  rcases hr : floatRemCore x f1 with e | m <;> rw [hr] at h1
  · cases h1
  · have hm : m = z := by simpa [Except.map] using h1
    subst hm
    refine ⟨m, rfl, ?_⟩
    rw [consts.2.2.1.2] at h2
    have a1 := Rat.floor_le x.toRat
    have a2 := Rat.lt_floor_add_one x.toRat
    have e : x.toRat - 1 * ((x.toRat / 1).floor : Rat) = x.toRat - (x.toRat.floor : Rat) := by
      rw [show x.toRat / 1 = x.toRat by grind]; grind
    rw [e] at h2
    push_cast at a2
    generalize hq : x.toRat - (x.toRat.floor : Rat) = q at h2
    have q0 : 0 ≤ q := by grind
    have q1 : q ≤ 1 := by grind
    obtain ⟨c0, c1⟩ := consts
    have hf : m.isFinite = true := by
      rcases classify m with h | h | h
      · exact h
      · have := h2.inf.1 h
        have a1 := abs_toRat_lt c1.2.1.1
        rw [c1.2.1.2, abs_of_nonneg (by decide)] at a1
        rw [abs_of_nonneg q0] at this
        grind
      · rw [h2.notNaN] at h; cases h
    have n0 := h2.nearest hf f0 c0.1
    have n1 := h2.nearest hf f1 c1.2.1.1
    rw [c0.2, abs_eq_ite, abs_eq_ite] at n0
    rw [c1.2.1.2, abs_eq_ite, abs_eq_ite] at n1
    refine ⟨hf, ?_, ?_⟩
    · split at n0 <;> split at n0 <;> grind
    · split at n1 <;> split at n1 <;> grind

/-! ### The steps on floats -/

theorem add_in {a b c d : Rat} {x y A B : F64} (hx : In a b x) (hy : In c d y) (hA : A.isFinite = true) (hB : B.isFinite = true)
    (h1 : A.toRat ≤ a + c) (h2 : b + d ≤ B.toRat) : In A.toRat B.toRat (F64.add x y) := by
  obtain ⟨x0, x1, x2⟩ := hx; obtain ⟨y0, y1, y2⟩ := hy
  rw [add_eq x0 y0]; exact rnd_in _ hA hB (by grind) (by grind)
theorem sub_in {a b c d : Rat} {x y A B : F64} (hx : In a b x) (hy : In c d y) (hA : A.isFinite = true) (hB : B.isFinite = true)
    (h1 : A.toRat ≤ a - d) (h2 : b - c ≤ B.toRat) : In A.toRat B.toRat (F64.sub x y) := by
  obtain ⟨x0, x1, x2⟩ := hx; obtain ⟨y0, y1, y2⟩ := hy
  rw [sub_eq x0 y0]; exact rnd_in _ hA hB (by grind) (by grind)
theorem mul_unit' {x y : F64} (hx : Unit' x) (hy : Unit' y) : Unit' (F64.mul x y) := by
  obtain ⟨h1, h2, h3⟩ := mul_unit hx.1 hy.1 hx.2.1 hy.2.1 hy.2.2
  exact ⟨h1, h2, by have := hx.2.2; grind⟩
theorem one_sub {x : F64} (hx : Unit' x) : Unit' (F64.sub f1 x) := by
  obtain ⟨c0, _, c1, _⟩ := consts
  have := sub_in (A := f0) (B := f1) (hx := (⟨c1.1, by rw [c1.2]; exact Rat.le_refl, by rw [c1.2]; exact Rat.le_refl⟩ : In 1 1 f1)) hx c0.1 c1.1
    (by rw [c0.2]; grind) (by rw [c1.2]; grind)
  rwa [c0.2, c1.2] at this

theorem ev_v {σ V : Type} (W : NWorld σ V) (x : V) (s : σ) : ev W (.v x) s = (.ok x, s) := rfl
theorem ev_n {σ V : Type} (W : NWorld σ V) (x : F64) (s : σ) : ev W (.n x) s = (.ok (W.flt x), s) := rfl
theorem ev_op {σ V : Type} (W : NWorld σ V) (o : Op) (a b : Ex V) (s : σ) :
    ev W (.op o a b) s = (ev W a >>= fun a => ev W b >>= fun b => W.bin o a b) s := rfl
theorem ex_ops {V : Type} (a b : Ex V) : a + b = .op .add a b ∧ a - b = .op .sub a b ∧ a * b = .op .mul a b ∧ a / b = .op .div a b ∧
    a % b = .op .mod a b := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem flt_bin (o : Op) (a b : F64) (s : Unit) : fltW.bin o a b s = (binF o a b, s) := rfl
theorem flt_flt (x : F64) : fltW.flt x = x := rfl
theorem flt_cmp (c : Cmp) (a b : F64) (s : Unit) : fltW.cmp c a b s = (.ok (compareDoubles (cmpOp c) a b), s) := rfl
theorem bin_add (a b : F64) : binF .add a b = .ok (F64.add a b) := rfl
theorem bin_sub (a b : F64) : binF .sub a b = .ok (F64.sub a b) := rfl
theorem bin_mul (a b : F64) : binF .mul a b = .ok (F64.mul a b) := rfl
theorem bin_mod (a b : F64) : binF .mod a b = floatRemCore a b := rfl
theorem bin_div {a b : F64} (h : b.toRat ≠ 0) (hf : b.isFinite = true) : binF .div a b = .ok (F64.div a b) := by
  have : F64.eq b d0 = false := by rw [eq_of_finite hf d0_isFinite, d0_toRat]; simp [h]
  simp only [binF, this, Bool.false_eq_true, ite_false]

theorem cmp_lt {a b : F64} (ha : a.isFinite = true) (hb : b.isFinite = true) : compareDoubles (cmpOp .lt) a b = decide (a.toRat < b.toRat) :=
  lt_of_finite ha hb
theorem cmp_gt {a b : F64} (ha : a.isFinite = true) (hb : b.isFinite = true) : compareDoubles (cmpOp .gt) a b = decide (b.toRat < a.toRat) :=
  lt_of_finite hb ha
theorem cmp_eq {a b : F64} (ha : a.isFinite = true) (hb : b.isFinite = true) : compareDoubles (cmpOp .eq) a b = decide (a.toRat = b.toRat) :=
  eq_of_finite ha hb
theorem cmp_le {a b : F64} (ha : a.isFinite = true) (hb : b.isFinite = true) : compareDoubles (cmpOp .le) a b = decide (a.toRat ≤ b.toRat) :=
  le_of_finite ha hb

theorem best_max {r g b : F64} (hr : r.isFinite = true) (hg : g.isFinite = true) (hb : b.isFinite = true) :
    ∃ m, best fltW r g b .gt () = (.ok m, ()) ∧ (m = r ∨ m = g ∨ m = b) ∧ r.toRat ≤ m.toRat ∧ g.toRat ≤ m.toRat ∧ b.toRat ≤ m.toRat := by
  simp only [best, bind_run, flt_cmp, cmp_gt hg hr]
  by_cases h : r.toRat < g.toRat
  · simp only [h, decide_true, ite_true, pure_run, bind_run, flt_cmp, cmp_gt hb hg]
    by_cases h' : g.toRat < b.toRat
    · simp only [h', decide_true, ite_true, pure_run]; exact ⟨b, rfl, by simp, by grind, by grind, by grind⟩
    · simp only [h', decide_false, Bool.false_eq_true, ite_false, pure_run]; exact ⟨g, rfl, by simp, by grind, by grind, by grind⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, pure_run, bind_run, flt_cmp, cmp_gt hb hr]
    by_cases h' : r.toRat < b.toRat
    · simp only [h', decide_true, ite_true, pure_run]; exact ⟨b, rfl, by simp, by grind, by grind, by grind⟩
    · simp only [h', decide_false, Bool.false_eq_true, ite_false, pure_run]; exact ⟨r, rfl, by simp, by grind, by grind, by grind⟩

theorem best_min {r g b : F64} (hr : r.isFinite = true) (hg : g.isFinite = true) (hb : b.isFinite = true) :
    ∃ m, best fltW r g b .lt () = (.ok m, ()) ∧ (m = r ∨ m = g ∨ m = b) ∧ m.toRat ≤ r.toRat ∧ m.toRat ≤ g.toRat ∧ m.toRat ≤ b.toRat := by
  simp only [best, bind_run, flt_cmp, cmp_lt hg hr]
  by_cases h : g.toRat < r.toRat
  · simp only [h, decide_true, ite_true, pure_run, bind_run, flt_cmp, cmp_lt hb hg]
    by_cases h' : b.toRat < g.toRat
    · simp only [h', decide_true, ite_true, pure_run]; exact ⟨b, rfl, by simp, by grind, by grind, by grind⟩
    · simp only [h', decide_false, Bool.false_eq_true, ite_false, pure_run]; exact ⟨g, rfl, by simp, by grind, by grind, by grind⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, pure_run, bind_run, flt_cmp, cmp_lt hb hr]
    by_cases h' : b.toRat < r.toRat
    · simp only [h', decide_true, ite_true, pure_run]; exact ⟨b, rfl, by simp, by grind, by grind, by grind⟩
    · simp only [h', decide_false, Bool.false_eq_true, ite_false, pure_run]; exact ⟨r, rfl, by simp, by grind, by grind, by grind⟩

theorem ev_sixth (h six one : F64) (h6 : six.toRat ≠ 0) (hf : six.isFinite = true) :
    ev fltW (.v h / .n six % .n one) () = (floatRemCore (F64.div h six) one, ()) := by
  have e : ev fltW (.v h / .n six % .n one) () = (fltW.bin .div h six >>= fun a => fltW.bin .mod a one) () := rfl
  rw [e, bind_run, flt_bin, bin_div h6 hf]
  rfl
theorem ev_sub_vv (a b : F64) : ev fltW (.v a - .v b) () = (.ok (F64.sub a b), ()) := rfl
theorem ev_add_sub (c a b : F64) : ev fltW (.n c + .v a - .v b) () = (.ok (F64.sub (F64.add c a) b), ()) := rfl

/-- The last step of the hue: a sixth of `h`, modulo 1. -/
theorem sixth {h : F64} (hh : In (-1) 5 h) : ∃ z, ev fltW (.v h / .n f6 % .n f1) () = (.ok z, ()) ∧ Unit' z := by
  obtain ⟨_, _, c1, _, _, c6⟩ := consts
  obtain ⟨h0, h1, h2⟩ := hh
  have hd : (F64.div h f6).isFinite = true := by
    rw [div_eq h0 c6.1 (by rw [c6.2]; grind), c6.2]
    exact (rnd_in _ consts'.2.2.1.1 c1.1 (by rw [consts'.2.2.1.2]; grind) (by rw [c1.2]; grind)).1
  obtain ⟨z, e, hz⟩ := mod_one hd
  refine ⟨z, ?_, hz⟩
  rw [ev_sixth _ _ _ (by rw [c6.2]; grind) c6.1, e]

theorem hue_unit {r g maxc rc gc bc : F64} (h1 : Unit' rc) (h2 : Unit' gc) (h3 : Unit' bc) :
    ∃ h, hue fltW r g maxc rc gc bc () = (.ok h, ()) ∧ Unit' h := by
  obtain ⟨c0, _, c1, c2, c4, c6⟩ := consts
  obtain ⟨d3, d5, dm, _⟩ := consts'
  have i2 : In 2 2 f2 := ⟨c2.1, by rw [c2.2]; exact Rat.le_refl, by rw [c2.2]; exact Rat.le_refl⟩
  have i4 : In 4 4 f4 := ⟨c4.1, by rw [c4.2]; exact Rat.le_refl, by rw [c4.2]; exact Rat.le_refl⟩
  have wide : ∀ {a b x}, In a b x → -1 ≤ a → b ≤ 5 → In (-1) 5 x := fun h h1 h2 => ⟨h.1, by have := h.2.1; grind, by have := h.2.2; grind⟩
  have a1 : In (-1) 5 (F64.sub bc gc) := by
    have := sub_in h3 h2 dm.1 c1.1 (by rw [dm.2]; grind) (by rw [c1.2]; grind)
    exact wide this (by rw [dm.2]; grind) (by rw [c1.2]; grind)
  have a2 : In (-1) 5 (F64.sub (F64.add f2 rc) bc) := by
    have := sub_in (add_in i2 h1 c2.1 d3.1 (by rw [c2.2]; grind) (by rw [d3.2]; grind)) h3 c1.1 d3.1
      (by rw [c1.2, c2.2]; grind) (by rw [d3.2]; grind)
    exact wide this (by rw [c1.2]; grind) (by rw [d3.2]; grind)
  have a3 : In (-1) 5 (F64.sub (F64.add f4 gc) rc) := by
    have := sub_in (add_in i4 h2 c4.1 d5.1 (by rw [c4.2]; grind) (by rw [d5.2]; grind)) h1 d3.1 d5.1
      (by rw [d3.2, c4.2]; grind) (by rw [d5.2]; grind)
    exact wide this (by rw [d3.2]; grind) (by rw [d5.2]; grind)
  obtain ⟨z1, e1, u1⟩ := sixth a1
  obtain ⟨z2, e2, u2⟩ := sixth a2
  obtain ⟨z3, e3, u3⟩ := sixth a3
  rw [hue_eq, bind_run, flt_cmp]
  dsimp only
  cases compareDoubles (cmpOp .eq) r maxc with
  | true => rw [ite_eq_left rfl, bind_run, ev_sub_vv]; exact ⟨z1, e1, u1⟩
  | false =>
    rw [ite_eq_right (by simp), bind_run, flt_cmp]
    dsimp only
    cases compareDoubles (cmpOp .eq) g maxc with
    | true => rw [ite_eq_left rfl, bind_run, ev_add_sub]; exact ⟨z2, e2, u2⟩
    | false => rw [ite_eq_right (by simp), bind_run, ev_add_sub]; exact ⟨z3, e3, u3⟩

/-- `(maxc - x) / rangec` is a coordinate. -/
theorem dist_unit {M m x : F64} (hM : M.isFinite = true) (hm : m.isFinite = true) (hx : x.isFinite = true) (h1 : m.toRat ≤ x.toRat)
    (h2 : x.toRat ≤ M.toRat) (hr : (F64.sub M m).isFinite = true) (hp : 0 < (F64.sub M m).toRat) :
    Unit' (F64.div (F64.sub M x) (F64.sub M m)) := by
  have hle : M.toRat - x.toRat ≤ M.toRat - m.toRat := by grind
  have hf : (F64.sub M x).isFinite = true := by
    rw [sub_eq hM hm] at hr
    rw [sub_eq hM hx]
    unfold rnd at hr ⊢
    split
    · exact zero_isFinite _
    · rw [ofRat_isFinite, abs_of_nonneg (by grind)]
      split at hr
      · grind
      · rw [ofRat_isFinite, abs_of_nonneg (by grind)] at hr; grind
  refine div_unit hf hr (sub_nonneg hx hM h2 hf) ?_ hp
  rw [sub_eq hM hm, sub_eq hM hx] at *
  exact rnd_mono hle hf hr

/-- What the first steps of the two functions give: the maximum and the minimum are among the three, and in between is every one. -/
theorem extremes {r g b : F64} (hr : Unit' r) (hg : Unit' g) (hb : Unit' b) : ∃ M m, best fltW r g b .gt () = (.ok M, ()) ∧
    best fltW r g b .lt () = (.ok m, ()) ∧ Unit' M ∧ Unit' m ∧ m.toRat ≤ M.toRat ∧ (M = r ∨ M = g ∨ M = b) ∧
    (∀ x, x = r ∨ x = g ∨ x = b → m.toRat ≤ x.toRat ∧ x.toRat ≤ M.toRat) := by
  obtain ⟨M, e1, h1, a1, a2, a3⟩ := best_max hr.1 hg.1 hb.1
  obtain ⟨m, e2, h2, b1, b2, b3⟩ := best_min hr.1 hg.1 hb.1
  refine ⟨M, m, e1, e2, ?_, ?_, by grind, h1, ?_⟩
  · rcases h1 with rfl | rfl | rfl <;> assumption
  · rcases h2 with rfl | rfl | rfl <;> assumption
  · rintro x (rfl | rfl | rfl) <;> constructor <;> assumption

theorem ev_div_vv {a b : F64} (h : b.toRat ≠ 0) (hf : b.isFinite = true) : ev fltW (.v a / .v b) () = (.ok (F64.div a b), ()) := by
  change (binF .div a b, ()) = _; rw [bin_div h hf]
theorem ev_div_vn {a b : F64} (h : b.toRat ≠ 0) (hf : b.isFinite = true) : ev fltW (.v a / .n b) () = (.ok (F64.div a b), ()) := by
  change (binF .div a b, ()) = _; rw [bin_div h hf]
theorem ev_dist {M x R : F64} (h : R.toRat ≠ 0) (hf : R.isFinite = true) : ev fltW ((.v M - .v x) / .v R) () = (.ok (F64.div (F64.sub M x) R), ()) := by
  change (binF .div (F64.sub M x) R, ()) = _; rw [bin_div h hf]
theorem ev_light {R M m two : F64} (h : (F64.sub (F64.sub two M) m).toRat ≠ 0) (hf : (F64.sub (F64.sub two M) m).isFinite = true) :
    ev fltW (.v R / (.n two - .v M - .v m)) () = (.ok (F64.div R (F64.sub (F64.sub two M) m)), ()) := by
  change (binF .div R (F64.sub (F64.sub two M) m), ()) = _; rw [bin_div h hf]
theorem ev_add_vv (a b : F64) : ev fltW (.v a + .v b) () = (.ok (F64.add a b), ()) := rfl

/-- `rgb_to_hsv` for three coordinates: no exception, three coordinates, and the value is the largest of the three. -/
theorem hsv_unit {r g b : F64} (hr : Unit' r) (hg : Unit' g) (hb : Unit' b) : ∃ h s v, rgbToHsv fltW r g b () = (.ok (h, s, v), ()) ∧
    Unit' h ∧ Unit' s ∧ Unit' v ∧ (v = r ∨ v = g ∨ v = b) ∧ r.toRat ≤ v.toRat ∧ g.toRat ≤ v.toRat ∧ b.toRat ≤ v.toRat := by
  obtain ⟨M, m, e1, e2, hM, hm, hle, hv, hall⟩ := extremes hr hg hb
  have zero : Unit' f0 := ⟨consts.1.1, by rw [consts.1.2]; grind, by rw [consts.1.2]; grind⟩
  have top := (hall r (by simp)).2
  have top2 := (hall g (by simp)).2
  have top3 := (hall b (by simp)).2
  rw [rgbToHsv, bind_run, e1]
  dsimp only
  rw [bind_run, e2]
  dsimp only
  rw [bind_run, ev_sub_vv]
  dsimp only
  rw [bind_run, flt_cmp, cmp_eq hm.1 hM.1]
  dsimp only
  by_cases hq : m.toRat = M.toRat
  · rw [ite_eq_left (by simp [hq])]
    exact ⟨_, _, _, rfl, zero, zero, hM, hv, top, top2, top3⟩
  rw [ite_eq_right (by simp [hq])]
  have hlt : m.toRat < M.toRat := by grind
  have hM0 : 0 < M.toRat := by have := hm.2.1; grind
  have hR := sub_in (hx := (⟨hM.1, Rat.le_refl, Rat.le_refl⟩ : In M.toRat M.toRat M)) (hy := (⟨hm.1, Rat.le_refl, Rat.le_refl⟩ : In m.toRat m.toRat m))
    consts.1.1 hM.1 (by rw [consts.1.2]; grind) (by have := hm.2.1; grind)
  have hR0 := sub_pos hM.1 hm.1 hlt hR.1
  have ne : (F64.sub M m).toRat ≠ 0 := by grind
  have d := fun x (hx : x = r ∨ x = g ∨ x = b) (hf : x.isFinite = true) =>
    dist_unit hM.1 hm.1 hf (hall x hx).1 (hall x hx).2 hR.1 hR0
  obtain ⟨h, eh, uh⟩ := hue_unit (r := r) (g := g) (maxc := M) (d r (by simp) hr.1) (d g (by simp) hg.1) (d b (by simp) hb.1)
  rw [bind_run, ev_div_vv (by grind) hM.1]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, eh]
  exact ⟨_, _, _, rfl, uh, div_unit hR.1 hM.1 (by grind) hR.2.2 hM0, hM, hv, top, top2, top3⟩

/-- `rgb_to_hls` for three coordinates: no exception, in particular no division by zero (gh-106498), and three coordinates. -/
theorem hls_unit {r g b : F64} (hr : Unit' r) (hg : Unit' g) (hb : Unit' b) : ∃ h l s, rgbToHls fltW r g b () = (.ok (h, l, s), ()) ∧
    Unit' h ∧ Unit' l ∧ Unit' s := by
  obtain ⟨M, m, e1, e2, hM, hm, hle, hv, hall⟩ := extremes hr hg hb
  obtain ⟨c0, c5, c1, c2, _, _⟩ := consts
  have zero : Unit' f0 := ⟨c0.1, by rw [c0.2]; grind, by rw [c0.2]; grind⟩
  have iM : In M.toRat M.toRat M := ⟨hM.1, Rat.le_refl, Rat.le_refl⟩
  have im : In m.toRat m.toRat m := ⟨hm.1, Rat.le_refl, Rat.le_refl⟩
  have m0 := hm.2.1
  have m1 := hM.2.2
  have hS := add_in iM im hM.1 c2.1 (by grind) (by rw [c2.2]; grind)
  rw [c2.2] at hS
  have hl : Unit' (F64.div (F64.add M m) f2) := by
    rw [div_eq hS.1 c2.1 (by rw [c2.2]; grind), c2.2]
    exact rnd_unit _ (by have := hS.2.1; grind) (by have := hS.2.2; grind)
  rw [rgbToHls, bind_run, e1]
  dsimp only
  rw [bind_run, e2]
  dsimp only
  rw [bind_run, ev_add_vv]
  dsimp only
  rw [bind_run, ev_sub_vv]
  dsimp only
  rw [bind_run, ev_div_vn (by rw [c2.2]; grind) c2.1]
  dsimp only
  rw [bind_run, flt_cmp, cmp_eq hm.1 hM.1]
  dsimp only
  by_cases hq : m.toRat = M.toRat
  · rw [ite_eq_left (by simp [hq])]; exact ⟨_, _, _, rfl, zero, hl, zero⟩
  rw [ite_eq_right (by simp [hq])]
  have hlt : m.toRat < M.toRat := by grind
  have hR := sub_in iM im c0.1 hM.1 (by rw [c0.2]; grind) (by grind)
  have hR0 := sub_pos hM.1 hm.1 hlt hR.1
  have ne : (F64.sub M m).toRat ≠ 0 := by grind
  have d := fun x (hx : x = r ∨ x = g ∨ x = b) (hf : x.isFinite = true) =>
    dist_unit hM.1 hm.1 hf (hall x hx).1 (hall x hx).2 hR.1 hR0
  obtain ⟨h, eh, uh⟩ := hue_unit (r := r) (g := g) (maxc := M) (d r (by simp) hr.1) (d g (by simp) hg.1) (d b (by simp) hb.1)
  have sat : ∃ s, (do
      if ← fltW.cmp .le (F64.div (F64.add M m) f2) (fltW.flt f05) then ev fltW (.v (F64.sub M m) / .v (F64.add M m))
      else ev fltW (.v (F64.sub M m) / (.n f2 - .v M - .v m)) : EM Unit F64) () = (.ok s, ()) ∧ Unit' s := by
    rw [bind_run, flt_cmp]
    dsimp only
    split
    · have hp : 0 < (F64.add M m).toRat := by have := hS.2.1; grind
      rw [ev_div_vv (by grind) hS.1]
      exact ⟨_, rfl, div_unit hR.1 hS.1 (by grind) (by have := hS.2.1; have := hR.2.2; grind) hp⟩
    · have hA := sub_in (hx := (⟨c2.1, Rat.le_refl, Rat.le_refl⟩ : In f2.toRat f2.toRat f2)) hM c1.1 c2.1 (by rw [c1.2, c2.2]; grind) (by grind)
      have hB := sub_in hA hm c0.1 c2.1 (by rw [c0.2, c1.2]; grind) (by grind)
      have cmp : (F64.sub M m).toRat ≤ (F64.sub (F64.sub f2 M) m).toRat := by
        have h1 := hR.1
        have h2 := hB.1
        have h3 := hA.2.1
        rw [c1.2] at h3
        rw [sub_eq hM.1 hm.1] at h1 ⊢
        rw [sub_eq hA.1 hm.1] at h2 ⊢
        exact rnd_mono (by grind) h1 h2
      have hp : 0 < (F64.sub (F64.sub f2 M) m).toRat := by grind
      rw [ev_light (by grind) hB.1]
      exact ⟨_, rfl, div_unit hR.1 hB.1 (by grind) cmp hp⟩
  obtain ⟨s, es, us⟩ := sat
  rw [bind_run, es]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, ev_dist ne hR.1]
  dsimp only
  rw [bind_run, eh]
  exact ⟨_, _, _, rfl, uh, hl, us⟩

/-- `yiq_to_rgb` for any floats, infinities and NaN too: no exception, and each result is a coordinate or NaN. -/
def Safe (x : F64) : Prop := x.isNaN = true ∨ Unit' x

theorem clamp_low (x : F64) : ∃ y, low fltW x () = (.ok y, ()) ∧ (y.isNaN = true ∨ F64.lt y f0 = false) := by
  rw [low, bind_run, flt_cmp]
  dsimp only
  cases h : compareDoubles (cmpOp .lt) x (fltW.flt f0) with
  | true => exact ⟨f0, rfl, .inr (by decide +kernel)⟩
  | false => exact ⟨x, rfl, .inr h⟩

theorem clamp_high {x : F64} (hx : x.isNaN = true ∨ F64.lt x f0 = false) : ∃ y, high fltW x () = (.ok y, ()) ∧ Safe y := by
  obtain ⟨c0, _, c1, _⟩ := consts
  have one : Unit' f1 := ⟨c1.1, by rw [c1.2]; grind, by rw [c1.2]; grind⟩
  rw [high, bind_run, flt_cmp]
  dsimp only
  cases h : compareDoubles (cmpOp .gt) x (fltW.flt f1) with
  | true => exact ⟨f1, rfl, .inr one⟩
  | false =>
    refine ⟨x, rfl, ?_⟩
    rcases hx with hx | hx
    · exact .inl hx
    have h : F64.lt f1 x = false := h
    rcases classify x with hf | hi | hn
    · right
      rw [lt_of_finite hf c0.1, c0.2] at hx
      rw [lt_of_finite c1.1 hf, c1.2] at h
      have hx := of_decide_eq_false hx
      have h := of_decide_eq_false h
      exact ⟨hf, by grind, by grind⟩
    · have n0 := isNaN_false_of_finite c0.1
      have n1 := isNaN_false_of_finite c1.1
      have i0 := isInf_false_of_finite c0.1
      have i1 := isInf_false_of_finite c1.1
      have nx := not_nan_of_inf hi
      simp [F64.lt, n0, nx, hi, i0] at hx
      simp [F64.lt, n1, nx, hi, i1, hx] at h
    · exact .inl hn

theorem rgb_safe (y i q : F64) : ∃ r g b, yiqToRgb fltW y i q () = (.ok (r, g, b), ()) ∧ Safe r ∧ Safe g ∧ Safe b := by
  have e1 : ∀ c d : F64, ∃ x, ev fltW (.v y + .n c * .v i + .n d * .v q) () = (.ok x, ()) := fun _ _ => ⟨_, rfl⟩
  have e2 : ∀ c d : F64, ∃ x, ev fltW (.v y - .n c * .v i - .n d * .v q) () = (.ok x, ()) := fun _ _ => ⟨_, rfl⟩
  have e3 : ∀ c d : F64, ∃ x, ev fltW (.v y - .n c * .v i + .n d * .v q) () = (.ok x, ()) := fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, er⟩ := e1 (lit 0x3fee4cdbef721b32) (lit 0x3fe3f42ceedac0be)
  obtain ⟨g, eg⟩ := e2 (lit 0x3fd1961eec8cbb3a) (lit 0x3fe45794d16efff3)
  obtain ⟨b, eb⟩ := e3 (lit 0x3ff1bc99b7dee436) (lit 0x3ffb5817a6224a7f)
  obtain ⟨r1, h1, p1⟩ := clamp_low r
  obtain ⟨g1, h2, p2⟩ := clamp_low g
  obtain ⟨b1, h3, p3⟩ := clamp_low b
  obtain ⟨r2, h4, p4⟩ := clamp_high p1
  obtain ⟨g2, h5, p5⟩ := clamp_high p2
  obtain ⟨b2, h6, p6⟩ := clamp_high p3
  refine ⟨r2, g2, b2, ?_, p4, p5, p6⟩
  rw [yiqToRgb, bind_run, er]
  dsimp only
  rw [bind_run, eg]
  dsimp only
  rw [bind_run, eb]
  dsimp only
  rw [bind_run, h1]
  dsimp only
  rw [bind_run, h2]
  dsimp only
  rw [bind_run, h3]
  dsimp only
  rw [bind_run, h4]
  dsimp only
  rw [bind_run, h5]
  dsimp only
  rw [bind_run, h6]
  rfl

theorem ev_v6 (h six : F64) : ev fltW (.v h * .n six) () = (.ok (F64.mul h six), ()) := rfl
theorem ev_f (h six i : F64) : ev fltW (.v h * .n six - .v i) () = (.ok (F64.sub (F64.mul h six) i), ()) := rfl
theorem ev_p (v one s : F64) : ev fltW (.v v * (.n one - .v s)) () = (.ok (F64.mul v (F64.sub one s)), ()) := rfl
theorem ev_q (v one s f : F64) : ev fltW (.v v * (.n one - .v s * .v f)) () = (.ok (F64.mul v (F64.sub one (F64.mul s f))), ()) := rfl
theorem ev_t (v one s f : F64) : ev fltW (.v v * (.n one - .v s * (.n one - .v f))) () =
    (.ok (F64.mul v (F64.sub one (F64.mul s (F64.sub one f)))), ()) := rfl

theorem sector_all {α : Type} (P : α → Prop) (i : Int) {v p q t : α} (hv : P v) (hp : P p) (hq : P q) (ht : P t) :
    P (sector i v p q t).1 ∧ P (sector i v p q t).2.1 ∧ P (sector i v p q t).2.2 := by
  unfold sector
  repeat' split
  all_goals exact ⟨‹_›, ‹_›, ‹_›⟩

/-- `hsv_to_rgb` for three coordinates: no exception and three coordinates. -/
theorem fromHsv_unit {h s v : F64} (hh : Unit' h) (hs : Unit' s) (hv : Unit' v) : ∃ r g b, hsvToRgb fltW h s v () = (.ok (r, g, b), ()) ∧
    Unit' r ∧ Unit' g ∧ Unit' b := by
  obtain ⟨c0, _, c1, _, _, c6⟩ := consts
  rw [hsvToRgb, bind_run, flt_cmp]
  dsimp only
  split
  · exact ⟨_, _, _, rfl, hv, hv, hv⟩
  have h6 : In 0 6 (F64.mul h f6) := by
    rw [mul_eq hh.1 c6.1, c6.2]
    have := rnd_in (q := h.toRat * 6) (h.sign != f6.sign) c0.1 c6.1 (by rw [c0.2]; have := hh.2.1; grind) (by rw [c6.2]; have := hh.2.2; grind)
    rwa [c0.2, c6.2] at this
  generalize hx : F64.mul h f6 = x at h6
  have ti := truncInt_of_nonneg (hasVal_self h6.1) h6.2.1
  have eI : fltW.toInt x () = (.ok x.truncInt, ()) := by
    change (PyLong_FromDouble x, ()) = _
    simp [PyLong_FromDouble, isNaN_false_of_finite h6.1, isInf_false_of_finite h6.1]
  generalize hi : x.truncInt = i at ti eI
  have a1 := Rat.floor_le x.toRat
  have a2 := Rat.lt_floor_add_one x.toRat
  rw [← ti] at a1 a2
  push_cast at a2
  have i0 : 0 ≤ i := by rw [ti]; exact Rat.le_floor_iff.2 (by push_cast; exact h6.2.1)
  have i6 : i ≤ 6 := by
    have : (i : Rat) ≤ ((6 : Int) : Rat) := by push_cast; have := h6.2.2; grind
    exact Rat.intCast_le_intCast.1 this
  obtain ⟨j1, j2⟩ := ofInt_small (n := i) (by omega)
  have uf : Unit' (F64.sub x (F64.ofInt i)) := by
    rw [sub_eq h6.1 j1, j2]; exact rnd_unit _ (by grind) (by grind)
  have up := mul_unit' hv (one_sub hs)
  have uq := mul_unit' hv (one_sub (mul_unit' hs uf))
  have ut := mul_unit' hv (one_sub (mul_unit' hs (one_sub uf)))
  rw [bind_run, ev_v6, hx]
  dsimp only
  rw [bind_run, eI]
  dsimp only
  rw [bind_run, ev_f, hx, show fltW.int i = F64.ofInt i from rfl]
  dsimp only
  rw [bind_run, ev_p]
  dsimp only
  rw [bind_run, ev_q]
  dsimp only
  rw [bind_run, ev_t]
  dsimp only
  exact ⟨_, _, _, rfl, sector_all Unit' _ hv up uq ut⟩

/-! ### The statements -/

/-- For floats from 0.0 to 1.0, `rgb_to_hsv`, `rgb_to_hls` and `hsv_to_rgb` raise nothing and give floats from 0.0 to 1.0; the value of
`rgb_to_hsv` is the largest of the three. `yiq_to_rgb` does so for any floats, but for a NaN, which stays. -/
def Ranges : Prop :=
  (∀ r g b, Unit' r → Unit' g → Unit' b → ∃ h s v, rgbToHsv fltW r g b () = (.ok (h, s, v), ()) ∧
    Unit' h ∧ Unit' s ∧ Unit' v ∧ (v = r ∨ v = g ∨ v = b) ∧ r.toRat ≤ v.toRat ∧ g.toRat ≤ v.toRat ∧ b.toRat ≤ v.toRat) ∧
  (∀ r g b, Unit' r → Unit' g → Unit' b → ∃ h l s, rgbToHls fltW r g b () = (.ok (h, l, s), ()) ∧ Unit' h ∧ Unit' l ∧ Unit' s) ∧
  (∀ h s v, Unit' h → Unit' s → Unit' v → ∃ r g b, hsvToRgb fltW h s v () = (.ok (r, g, b), ()) ∧ Unit' r ∧ Unit' g ∧ Unit' b) ∧
  (∀ y i q, ∃ r g b, yiqToRgb fltW y i q () = (.ok (r, g, b), ()) ∧ Safe r ∧ Safe g ∧ Safe b)
theorem ranges_proven : Ranges := ⟨fun _ _ _ => hsv_unit, fun _ _ _ => hls_unit, fun _ _ _ => fromHsv_unit, rgb_safe⟩

/-- The same for `hls_to_rgb`. -/
def HlsRange : Prop := ∀ h l s, Unit' h → Unit' l → Unit' s →
  ∃ r g b, hlsToRgb fltW h l s () = (.ok (r, g, b), ()) ∧ Unit' r ∧ Unit' g ∧ Unit' b

/-- A grey comes back exactly: `hsv_to_rgb(*rgb_to_hsv(v, v, v))` is `(v, v, v)` for every float but NaN, and so is
`hls_to_rgb(*rgb_to_hls(v, v, v))` for a coordinate `v`. -/
def Greys : Prop :=
  (∀ v : F64, v.isNaN = false → rgbToHsv fltW v v v () = (.ok (f0, f0, v), ()) ∧ hsvToRgb fltW f0 f0 v () = (.ok (v, v, v), ())) ∧
  (∀ v : F64, Unit' v → rgbToHls fltW v v v () = (.ok (f0, v, f0), ()) ∧ hlsToRgb fltW f0 v f0 () = (.ok (v, v, v), ()))

theorem half_double {v : F64} (hv : Unit' v) : F64.div (F64.add v v) f2 = v := by
  obtain ⟨_, _, _, c2, _⟩ := consts
  have hq : v.toRat + v.toRat = 2 * v.toRat := by grind
  by_cases hz : v.isZero = true
  · have z := toRat_of_isZero hz
    rw [add_eq hv.1 hv.1, z, show (0 : Rat) + 0 = 0 by grind, rnd, ite_eq_left rfl, Bool.and_self,
      div_eq (zero_isFinite _) c2.1 (by rw [c2.2]; grind), zero_toRat, c2.2, show (0 : Rat) / 2 = 0 by grind, rnd, ite_eq_left rfl, zero_sign,
      show f2.sign = false by decide +kernel]
    simp only [Bool.bne_false]
    obtain ⟨h1, h2⟩ := (isZero_eq v).1 hz
    have z := (isZero_eq (F64.zero v.sign)).1 (zero_isZero _)
    exact eq_of_fields (zero_sign _) (by rw [z.1, h1]) (by rw [z.2, h2])
  · have hz : v.isZero = false := by simpa using hz
    have hne : v.toRat ≠ 0 := fun h => by rw [(isZero_iff_toRat hv.1).2 h] at hz; cases hz
    have hm := mant_pos_of_not_zero hz
    have hval : v.toRat = (v.mant : Rat) * pw v.lsbExp := by
      have h := toRat_of_finite hv.1
      have p : 0 < (v.mant : Rat) * pw v.lsbExp := Rat.mul_pos (natCast_pos' hm) (pw_pos _)
      have := hv.2.1
      split at h <;> grind
    have hlsb : v.lsbExp ≤ 0 := by
      apply Classical.byContradiction; intro hc
      have h1 := pw_lt (show (0 : Int) < v.lsbExp by omega)
      rw [pw_zero] at h1
      have h2 : ((1 : Nat) : Rat) ≤ v.mant := Rat.natCast_le_natCast.2 hm
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (pw_pos v.lsbExp))
      have := hv.2.2
      push_cast at h3
      grind
    have g := ofRat_grid_pos (N := v.mant) (e := v.lsbExp + 1) (mant_lt v) (by have := lsbExp_ge v; omega) (by omega)
    have e2 : (v.mant : Rat) * pw (v.lsbExp + 1) = v.toRat + v.toRat := by rw [pw_succ, hval]; grind
    rw [e2] at g
    rw [add_eq hv.1 hv.1, rnd, ite_eq_right (by grind), div_eq g.1 c2.1 (by rw [c2.2]; grind), g.2, c2.2,
      show (v.toRat + v.toRat) / 2 = v.toRat by grind, rnd, ite_eq_right hne, ofRat_toRat hv.1 hz]

theorem greys_proven : Greys := by
  have eq0 : compareDoubles (cmpOp .eq) f0 f0 = true := by decide +kernel
  have irr : ∀ v : F64, v.isNaN = false → F64.lt v v = false ∧ F64.eq v v = true := by
    intro v h
    rcases classify v with hf | hi | hn
    · rw [lt_of_finite hf hf, eq_of_finite hf hf]; simp
    · constructor
      · simp [F64.lt, h, hi]
      · simp [F64.eq, h, hi]
    · rw [h] at hn; cases hn
  have best' : ∀ v : F64, v.isNaN = false → ∀ c, c = .gt ∨ c = .lt → best fltW v v v c () = (.ok v, ()) := by
    intro v h c hc
    have : compareDoubles (cmpOp c) v v = false := by rcases hc with rfl | rfl <;> exact (irr v h).1
    rw [best, bind_run, bind_run, flt_cmp, this]
    dsimp only
    rw [ite_eq_right (by simp), pure_run]
    dsimp only
    rw [bind_run, flt_cmp, this]
    rfl
  have back : ∀ v : F64, hsvToRgb fltW f0 f0 v () = (.ok (v, v, v), ()) := by
    intro v
    rw [hsvToRgb, bind_run, flt_cmp, flt_flt, eq0]; rfl
  refine ⟨fun v h => ⟨?_, back v⟩, fun v h => ⟨?_, ?_⟩⟩
  · have e : compareDoubles (cmpOp .eq) v v = true := (irr v h).2
    rw [rgbToHsv, bind_run, best' v h _ (.inl rfl)]
    dsimp only
    rw [bind_run, best' v h _ (.inr rfl)]
    dsimp only
    rw [bind_run, ev_sub_vv]
    dsimp only
    rw [bind_run, flt_cmp, e]
    rfl
  · have hn := isNaN_false_of_finite h.1
    have e : compareDoubles (cmpOp .eq) v v = true := (irr v hn).2
    obtain ⟨_, _, _, c2, _⟩ := consts
    rw [rgbToHls, bind_run, best' v hn _ (.inl rfl)]
    dsimp only
    rw [bind_run, best' v hn _ (.inr rfl)]
    dsimp only
    rw [bind_run, ev_add_vv]
    dsimp only
    rw [bind_run, ev_sub_vv]
    dsimp only
    rw [bind_run, ev_div_vn (by rw [c2.2]; grind) c2.1, half_double h]
    dsimp only
    rw [bind_run, flt_cmp, e]
    rfl
  · rw [hlsToRgb, bind_run, flt_cmp, flt_flt, eq0]; rfl

end PyLean.CoreLibs.Colorsys
