import PyLean.CoreLibs.CalStat.PairGrid

/-!
`covariance` and `correlation` of `Lib/statistics.py:658-739`: the formulas of the documentation.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid onGrid_zero)
open SqrtP

/-- An item of the data with its value: an int or a Fraction whose value is a float, or a finite float. -/
inductive Item : Val → Rat → Prop where
  | int (i : Int) : IsFloat i → Item (.int i) i
  | frac (q : Rat) : IsFloat q → Item (.frac q) q
  | flt (q : Rat) : IsFloat q → q ≠ 0 → Item (.flt (.fin q)) q
  | zero (s : Bool) : Item (.flt (.zero s)) 0

theorem ofRat_float {q : Rat} (h : IsFloat q) (h0 : q ≠ 0) : Flt.ofRat q = .fin q := ofRat_exact h0 h.1 (by rw [pow2_eq]; exact h.2)

theorem conv_int {i : Int} (h : IsFloat i) : ∃ X, intToFlt i = .ok X ∧ Is X i := by
  unfold intToFlt Flt.ofInt
  by_cases h0 : (i : Rat) = 0
  · rw [h0]; exact ⟨.zero false, rfl, is_pz⟩
  · rw [ofRat_float h h0]; exact ⟨_, rfl, is_of h h0⟩

theorem conv_frac {q : Rat} (h : IsFloat q) : ∃ X, ratToFlt q = .ok X ∧ Is X q := by
  unfold ratToFlt intTrueDiv
  rw [if_neg (by have := q.den_nz; omega)]
  dsimp only
  by_cases h0 : q = 0
  · subst h0; exact ⟨_, rfl, rfl, rfl, rep_zero, pw_pos _⟩
  · rw [if_neg (by simpa using h0), show ((q.num : Rat) / ((q.den : Int) : Rat)) = q by
      rw [Rat.intCast_natCast, ← Rat.mkRat_eq_div, Rat.mkRat_self], ofRat_float h h0]
    exact ⟨_, rfl, is_of h h0⟩

theorem item_conv {v : Val} {q : Rat} (h : Item v q) : ∃ X, asDouble v = .ok X ∧ Is X q ∧ ∀ c, vsub v (.flt c) = .ok (.flt (Flt.sub X c)) := by
  cases h with
  | int i h => obtain ⟨X, h1, h2⟩ := conv_int h
               refine ⟨X, h1, h2, fun c => ?_⟩
               show (do return Val.flt (← subOp.onFlt (← intToFlt i) c)) = _
               rw [h1]; rfl
  | frac q h => obtain ⟨X, h1, h2⟩ := conv_frac h
                refine ⟨X, h1, h2, fun c => ?_⟩
                show (do return Val.flt (← subOp.onFlt (← ratToFlt q) c)) = _
                rw [h1]; rfl
  | flt q h h0 => exact ⟨_, rfl, is_of h h0, fun c => rfl⟩
  | zero s => exact ⟨_, rfl, ⟨rfl, rfl, rep_zero, pw_pos _⟩, fun c => rfl⟩

def Items : List PyN → List Rat → Prop
  | [], [] => True
  | p :: ps, q :: qs => Item p.v q ∧ Items ps qs
  | _, _ => False

theorem items_len : ∀ {xs : List PyN} {qs : List Rat}, Items xs qs → xs.length = qs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [items_len h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem items_conv : ∀ {xs : List PyN} {qs : List Rat}, Items xs qs → Convs (xs.map (·.v)) qs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    obtain ⟨X, h1, h2, -⟩ := item_conv h.1
    exact ⟨⟨X, h1, h2⟩, items_conv h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The arithmetic mean, and the deviations from it. -/
def mean (qs : List Rat) : Rat := sumQ qs / (qs.length : Rat)
def devs (qs : List Rat) : List Rat := qs.map (· - mean qs)

/-- The items and their mean are multiples of `2 ** k`, and the absolute values add up to less than `2 ** (52 + k)`. -/
def Fit (k : Int) (qs : List Rat) : Prop := -1074 ≤ k ∧ k ≤ 900 ∧ (∀ q ∈ qs, OnGrid k q) ∧ OnGrid k (mean qs) ∧ asum qs < pw (52 + k)

theorem abs_sumQ : ∀ qs, Rat.abs (sumQ qs) ≤ asum qs
  | [] => Rat.le_refl
  | q :: qs => by
    have := abs_sumQ qs; have := MathInt.abs_add_le q (sumQ qs)
    unfold sumQ asum; grind
theorem abs_mem {q : Rat} : ∀ {qs : List Rat}, q ∈ qs → Rat.abs q ≤ asum qs
  | a :: qs, h => by
    have := asum_nonneg qs; have := abs_nonneg a
    unfold asum
    rcases List.mem_cons.1 h with rfl | h
    · grind
    · have := abs_mem h; grind

theorem mean_le {qs : List Rat} (h : qs ≠ []) : Rat.abs (mean qs) ≤ asum qs := by
  have hn : (1 : Rat) ≤ (qs.length : Rat) := by
    have : 1 ≤ qs.length := List.length_pos_iff.2 h
    exact_mod_cast this
  have e : mean qs * (qs.length : Rat) = sumQ qs := Rat.div_mul_cancel (by grind)
  have e2 := Binary64.abs_mul_pos (mean qs) (c := (qs.length : Rat)) (by grind)
  rw [e] at e2
  have := abs_sumQ qs
  have := Rat.mul_le_mul_of_nonneg_left hn (abs_nonneg (mean qs))
  grind

theorem ofNat_fin {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 53) : Flt.ofInt (n : Int) = .fin (n : Rat) := by
  have := ofRat_int (n : Int) (by omega) (by omega)
  rw [Rat.intCast_natCast] at this
  unfold Flt.ofInt; rw [Rat.intCast_natCast]; exact this

theorem fbar_exact {k : Int} {xs : List PyN} {qs : List Rat} (hi : Items xs qs) (hf : Fit k qs) (hn : qs ≠ []) (hl : qs.length < 2 ^ 53) :
    ∃ c, fbar xs = .ok c ∧ Is c (mean qs) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hf
  have p2 : pw (53 + k) = 2 * pw (52 + k) := by rw [show (53 : Int) + k = 52 + k + 1 by omega, pw_succ]
  have pp := pw_pos (52 + k)
  have hB : Range k (asum qs) := ⟨k1, k2, by grind⟩
  have gs : ∀ l : List Rat, (∀ q ∈ l, OnGrid k q) → OnGrid k (sumQ l) := by
    intro l; induction l with
    | nil => intro _; exact onGrid_zero k
    | cons a l ih => intro h; exact onGrid_add (h a (by simp)) (ih fun q hq => h q (by simp [hq]))
  have rs := range_ok hB (abs_sumQ qs) (gs qs k3)
  have rm := range_ok hB (mean_le hn) k4
  obtain ⟨F, e, f⟩ := fsum_exact hB (items_conv hi) k3 rs.1 (by have := lim_lt; grind)
  unfold fbar
  rw [e]
  have h0 : qs.length ≠ 0 := by simpa using hn
  show ∃ c, fltDiv F (Flt.ofInt (xs.length : Int)) = _ ∧ _
  rw [items_len hi, ofNat_fin h0 hl]
  have := is_div f.1 (b := (qs.length : Rat)) (by exact_mod_cast h0) rm.2
  rw [show sumQ qs / (qs.length : Rat) = mean qs from rfl, R_exact rm.2 rm.1] at this
  exact ⟨_, rfl, this⟩

theorem centered_exact {c : Flt} {m : Rat} (hc : Is c m) : ∀ {xs : List PyN} {qs : List Rat}, Items xs qs → (∀ q ∈ qs, Rep binary64 (q - m) ∧ Rat.abs (q - m) < overflowLimit) →
    ∃ ps, centered xs c = .ok ps ∧ Vec ps (qs.map (· - m))
  | [], [], _, _ => ⟨[], rfl, trivial⟩
  | p :: xs, q :: qs, h, hr => by
    obtain ⟨X, h1, h2, h3⟩ := item_conv h.1
    obtain ⟨ps, e, v⟩ := centered_exact hc h.2 (fun x hx => hr x (by simp [hx]))
    obtain ⟨r1, r2⟩ := hr q (by simp)
    have := is_sub h2 hc r2
    rw [R_exact r2 r1] at this
    refine ⟨(Val.flt (Flt.sub X c)).toN :: ps, ?_, ⟨_, rfl, this⟩, v⟩
    unfold centered at e ⊢
    rw [List.mapM_cons, h3 c]
    show (do let bs ← (List.mapM (fun xi : PyN => do return (← vsub xi.v (.flt c)).toN) xs : Py (List PyN)); pure (_ :: bs) : Py (List PyN)) = _
    rw [e]; rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem devs_fit {k : Int} {qs : List Rat} (hf : Fit k qs) : ∀ q ∈ qs, OnGrid k (q - mean qs) ∧ Rep binary64 (q - mean qs) ∧ Rat.abs (q - mean qs) < overflowLimit := by
  intro q hq
  obtain ⟨k1, k2, k3, k4, k5⟩ := hf
  have p2 : pw (53 + k) = 2 * pw (52 + k) := by rw [show (53 : Int) + k = 52 + k + 1 by omega, pw_succ]
  have g := onGrid_sub (k3 q hq) k4
  have a1 := abs_mem hq
  have a2 := mean_le (List.ne_nil_of_mem hq)
  have a3 := MathInt.abs_add_le q (-mean qs)
  rw [abs_neg, ← Rat.sub_eq_add_neg] at a3
  exact ⟨g, range_ok (K := k) (B := Rat.abs (q - mean qs)) ⟨k1, k2, by grind⟩ Rat.le_refl g⟩

/-- The deviations of one input, as the code has them. -/
theorem dev_vec {k : Int} {xs : List PyN} {qs : List Rat} (hi : Items xs qs) (hf : Fit k qs) (hn : qs ≠ []) (hl : qs.length < 2 ^ 53) :
    ∃ c ps, fbar xs = .ok c ∧ centered xs c = .ok ps ∧ Vec ps (devs qs) := by
  obtain ⟨c, h1, h2⟩ := fbar_exact hi hf hn hl
  obtain ⟨ps, h3, h4⟩ := centered_exact h2 hi (fun q hq => (devs_fit hf q hq).2)
  exact ⟨c, ps, h1, h3, h4⟩

theorem mul_grid {k l : Int} {a b : Rat} (ha : OnGrid k a) (hb : OnGrid l b) : OnGrid (k + l) (a * b) := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  exact ⟨m * n, by rw [pw_add]; push_cast; grind⟩

theorem zip_grid {k l : Int} {as bs : List Rat} (ha : ∀ a ∈ as, OnGrid k a) (hb : ∀ b ∈ bs, OnGrid l b) : ∀ p ∈ as.zip bs, OnGrid (k + l) (p.1 * p.2) := by
  intro p hp
  have := List.of_mem_zip (a := p.1) (b := p.2) hp
  exact mul_grid (ha _ this.1) (hb _ this.2)

theorem devs_grid {k : Int} {qs : List Rat} (hf : Fit k qs) : ∀ d ∈ devs qs, OnGrid k d := by
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
  exact (devs_fit hf q hq).1

theorem div_iz {S : Flt} {s b : Rat} (h : Iz S s) (hb : 0 < b) : Flt.div S (.fin b) = Flt.ofRat (s / b) := by
  by_cases h0 : s = 0
  · rw [h.2 h0, h0, Rat.div_def, Rat.zero_mul]
    show Flt.zero (false != decide (b < 0)) = _
    rw [show decide (b < 0) = false by simp; grind]; rfl
  · rw [is_fin h.1 h0]
    have hq : s / b ≠ 0 := by
      rw [Rat.div_def]; intro hc
      have := Rat.div_mul_cancel (a := s) (b := b) (by grind)
      rw [Rat.div_def, hc, Rat.zero_mul] at this; exact h0 this.symm
    show (match Flt.ofRat (s / b) with | .zero _ => Flt.zero (decide (s / b < 0)) | r => r) = _
    cases hz : Flt.ofRat (s / b) <;> try rfl
    unfold Flt.ofRat at hz
    rw [if_neg hq] at hz
    dsimp only at hz
    split at hz
    · exact hz
    · split at hz <;> cases hz

/-! ### `covariance` -/

/-- **`covariance(x, y)`.** The two errors, before any item is looked at. Then for ints, Fractions and floats, where the items of an input and its mean
are multiples of one power of two and small against it (`Fit`), and so are the products: the sum of the products of the deviations over `n - 1`,
rounded once. -/
def CovarianceLawOf (f : List PyN → List PyN → Py Val) : Prop :=
  (∀ x y, y.length ≠ x.length → f x y = .error (statErr "covariance requires that both inputs have same number of data points")) ∧
  (∀ x y, y.length = x.length → x.length < 2 → f x y = .error (statErr "covariance requires at least two data points")) ∧
  ∀ x y qx qy k l, Items x qx → Items y qy → qy.length = qx.length → 2 ≤ qx.length → qx.length < 2 ^ 53 → Fit k qx → Fit l qy →
    Range (k + l) (adot (devs qx) (devs qy)) → f x y = .ok (.flt (Flt.ofRat (dot (devs qx) (devs qy) / ((qx.length : Rat) - 1))))

def CovarianceLaw : Prop := CovarianceLawOf covariance

theorem covarianceLaw_proven : CovarianceLaw := by
  refine ⟨fun x y h => ?_, fun x y h h2 => ?_, fun x y qx qy k l ix iy hl h2 hb fx fy hr => ?_⟩
  · unfold covariance; simp [h]; rfl
  · unfold covariance; simp [h, h2]; rfl
  · have lx := items_len ix
    have ly := items_len iy
    have nx : qx ≠ [] := by intro h; rw [h] at h2; simp at h2
    have ny : qy ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
    obtain ⟨c, ps, a1, a2, a3⟩ := dev_vec ix fx nx hb
    obtain ⟨d, rs, b1, b2, b3⟩ := dev_vec iy fy ny (by omega)
    obtain ⟨S, s1, s2⟩ := sumprod_exact hr a3 b3 (by simp [devs, hl]) (zip_grid (devs_grid fx) (devs_grid fy)) (by simpa [devs] using nx)
    unfold covariance
    dsimp only
    rw [if_neg (by simp; omega), if_neg (by omega), a1, b1]
    show (do let sxy ← sumprod (← centered x c) (← centered y d); vdiv sxy _) = _
    rw [a2, b2]
    show (do let sxy ← sumprod ps rs; vdiv sxy _) = _
    rw [s1]
    show (do return Val.flt (← divOp.onFlt S (← intToFlt _))) = _
    have e := ofNat_fin (n := qx.length - 1) (by omega) (by omega)
    rw [show ((x.length : Int) - 1) = ((qx.length - 1 : Nat) : Int) by omega]
    unfold intToFlt; rw [e]
    show Except.ok (Val.flt (Flt.div S (.fin _))) = _
    have hc : ((qx.length - 1 : Nat) : Rat) = (qx.length : Rat) - 1 := by
      have : qx.length = (qx.length - 1) + 1 := by omega
      have : (qx.length : Rat) = ((qx.length - 1 : Nat) : Rat) + 1 := by conv => lhs; rw [this]
                                                                         push_cast; rfl
      grind
    rw [div_iz s2 (by have : 0 < qx.length - 1 := by omega
                      exact_mod_cast this), hc]

end PyLean.CoreLibs.CalStat.PairP
