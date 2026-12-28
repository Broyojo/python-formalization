import PyLean.CoreLibs.CalStat.PairNear
import PyLean.CoreLibs.CalStat.PairCorr

/-!
`covariance` and `correlation` of any ints, Fractions and floats of moderate size: the formulas of the documentation, with a bound for what the
rounding changes. The means are rounded (`fsum(x) / n`), then each deviation from them, then the sums of the products.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_zero abs_add_le abs_mul')
open SqrtP
open PyLean.CoreLibs.ValMod.St (Real qOf)

/-- The differences from a number. -/
def less (qs : List Rat) (m : Rat) : List Rat := qs.map (· - m)

theorem dot_shift (m p : Rat) : ∀ qs rs : List Rat, qs.length = rs.length →
    dot (less qs m) (less rs p) = dot qs rs - p * sumQ qs - m * sumQ rs + (qs.length : Rat) * (m * p)
  | [], [], _ => by simp [less, dot, sumQ]; grind
  | q :: qs, r :: rs, h => by
    have ih := dot_shift m p qs rs (by simpa using h)
    rw [show dot (less (q :: qs) m) (less (r :: rs) p) = (q - m) * (r - p) + dot (less qs m) (less rs p) from rfl, ih,
      show dot (q :: qs) (r :: rs) = q * r + dot qs rs from rfl, show sumQ (q :: qs) = q + sumQ qs from rfl, show sumQ (r :: rs) = r + sumQ rs from rfl]
    push_cast [List.length_cons]; grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The products of the differences from any two numbers: those from the means, and what the two shifts add. -/
theorem dot_mean {qs rs : List Rat} (m p : Rat) (h : qs.length = rs.length) (hn : qs ≠ []) :
    dot (less qs m) (less rs p) = dot (devs qs) (devs rs) + (qs.length : Rat) * ((m - mean qs) * (p - mean rs)) := by
  have h1 := dot_shift m p qs rs h
  have h2 := dot_shift (mean qs) (mean rs) qs rs h
  rw [h1, show devs qs = less qs (mean qs) from rfl, show devs rs = less rs (mean rs) from rfl, h2]
  have hN : (qs.length : Rat) ≠ 0 := by
    have : qs.length ≠ 0 := by simpa using hn
    exact_mod_cast this
  have e1 : mean qs * (qs.length : Rat) = sumQ qs := Rat.div_mul_cancel hN
  have e2 : mean rs * (qs.length : Rat) = sumQ rs := by rw [h] at hN ⊢; exact Rat.div_mul_cancel hN
  rw [← e1, ← e2]; grind

/-- One is the other rounded once. -/
def Rel : List Rat → List Rat → Prop
  | [], [] => True
  | d :: ds, a :: as => Rat.abs (d - a) ≤ 1 / 9007199254740992 * Rat.abs a ∧ Rel ds as
  | _, _ => False

theorem rel_dot : ∀ {ds as es bs : List Rat}, Rel ds as → Rel es bs → as.length = bs.length →
    Rat.abs (dot ds es - dot as bs) ≤ 21 / 10 / 9007199254740992 * adot as bs ∧ adot ds es ≤ 101 / 100 * adot as bs
  | [], [], [], [], _, _, _ => by constructor <;> decide +kernel
  | d :: ds, a :: as, e :: es, b :: bs, h1, h2, hl => by
    obtain ⟨i1, i2⟩ := rel_dot h1.2 h2.2 (by simpa using hl)
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    have hab := Rat.mul_nonneg ha hb
    have m1 : Rat.abs ((d - a) * (e - b)) ≤ 1 / 9007199254740992 * Rat.abs a * (1 / 9007199254740992 * Rat.abs b) := by
      rw [abs_mul']; exact mul_mono h1.1 h2.1 (abs_nonneg _) (by grind)
    have m2 : Rat.abs ((d - a) * b) ≤ 1 / 9007199254740992 * Rat.abs a * Rat.abs b := by
      rw [abs_mul']; exact Rat.mul_le_mul_of_nonneg_right h1.1 hb
    have m3 : Rat.abs (a * (e - b)) ≤ Rat.abs a * (1 / 9007199254740992 * Rat.abs b) := by
      rw [abs_mul']; exact Rat.mul_le_mul_of_nonneg_left h2.1 ha
    have k : Rat.abs (d * e - a * b) ≤ 21 / 10 / 9007199254740992 * Rat.abs (a * b) := by
      rw [abs_mul' a b]
      have x1 := abs_add_le ((d - a) * (e - b)) ((d - a) * b)
      have x2 := abs_add_le ((d - a) * (e - b) + (d - a) * b) (a * (e - b))
      rw [show (d - a) * (e - b) + (d - a) * b + a * (e - b) = d * e - a * b by grind] at x2
      grind
    have x3 := abs_add_le (d * e - a * b) (dot ds es - dot as bs)
    have x4 := abs_add_le (d * e - a * b) (a * b)
    rw [show d * e - a * b + a * b = d * e by grind] at x4
    have x5 := abs_nonneg (a * b)
    unfold dot adot
    rw [show d * e + dot ds es - (a * b + dot as bs) = d * e - a * b + (dot ds es - dot as bs) by grind]
    constructor <;> grind
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _, _, [], _ :: _, _, h, _ => h.elim
  | _, _, _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _ :: _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], [], _, _, h => by simp at h

theorem centered_any {c : Flt} {m : Rat} (hc : Is c m) : ∀ {xs : List PyN} {qs : List Rat}, Items xs qs → (∀ q ∈ qs, Rat.abs (q - m) < overflowLimit) →
    ∃ ps ds, centered xs c = .ok ps ∧ Vec ps ds ∧ Rel ds (less qs m)
  | [], [], _, _ => ⟨[], [], rfl, trivial, trivial⟩
  | p :: xs, q :: qs, h, hr => by
    obtain ⟨X, h1, h2, h3⟩ := item_conv h.1
    obtain ⟨ps, ds, e, v, r⟩ := centered_any hc h.2 (fun x hx => hr x (by simp [hx]))
    have r2 := hr q (by simp)
    have i := is_sub h2 hc r2
    have er := add_rel h2.2.2.1 (rep_neg hc.2.2.1) (by rw [← Rat.sub_eq_add_neg]; exact r2)
    rw [← Rat.sub_eq_add_neg] at er
    refine ⟨(Val.flt (Flt.sub X c)).toN :: ps, _ :: ds, ?_, ⟨⟨_, rfl, i⟩, v⟩, by rw [← abs_neg, show -(R (q - m) - (q - m)) = q - m - R (q - m) by grind]; exact er, r⟩
    unfold centered at e ⊢
    rw [List.mapM_cons, h3 c]
    show (do let bs ← (List.mapM (fun xi : PyN => do return (← vsub xi.v (.flt c)).toN) xs : Py (List PyN)); pure (_ :: bs) : Py (List PyN)) = _
    rw [e]; rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem vec_len : ∀ {ps : List PyN} {ds : List Rat}, Vec ps ds → ps.length = ds.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [vec_len h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem rel_len : ∀ {ps ds : List Rat}, Rel ps ds → ps.length = ds.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [rel_len h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- `s` is the sum of the products of the deviations from the means, plus `n` times the product of the errors of the two rounded means `m`, `p`,
up to `2 ** -51` of the sum of the absolute values of the products that are added. -/
def Near (qs rs : List Rat) (m p s : Rat) : Prop :=
  Rat.abs (s - (dot (devs qs) (devs rs) + (qs.length : Rat) * ((m - mean qs) * (p - mean rs)))) ≤ pw (-51) * adot (less qs m) (less rs p) + pw (-950)

theorem near_of {ps rs : List PyN} {ds es qs ss : List Rat} {m p : Rat} (hp : Vec ps ds) (hr : Vec rs es) (r1 : Rel ds (less qs m)) (r2 : Rel es (less ss p))
    (hl : qs.length = ss.length) (hn : qs ≠ []) (h20 : qs.length ≤ 1048576) (hb : adot (less qs m) (less ss p) ≤ pw 980) :
    ∃ S s, sumprod ps rs = .ok (.flt S) ∧ Is S s ∧ Ne0 S ∧ Near qs ss m p s := by
  have l1 := rel_len r1
  have l2 := rel_len r2
  have ll1 : (less qs m).length = qs.length := by simp [less]
  have ll2 : (less ss p).length = ss.length := by simp [less]
  obtain ⟨a1, a2⟩ := rel_dot r1 r2 (by omega)
  have w0 := adot_nonneg (less qs m) (less ss p)
  have p9 := pw_pos (-900)
  have big : 2 * pw 980 + pw (-900) ≤ pw 990 := by decide +kernel
  have sm : pw (-900) * (1 / 1208925819614629174706176) ≤ pw (-950) := by decide +kernel
  have hds : ds ≠ [] := by intro h; rw [h] at l1; simp at l1; have : qs.length ≠ 0 := by simpa using hn
                           omega
  obtain ⟨S, s, b1, b2, b0, b3⟩ := sumprod_near (G := 101 / 100 * adot (less qs m) (less ss p) + pw (-900)) (by grind) (by grind) hp hr (by omega) hds (by omega) (by grind)
  refine ⟨S, s, b1, b2, b0, ?_⟩
  unfold Near
  rw [← dot_mean m p hl hn]
  have e1 : pw (-51) = 4 / 9007199254740992 := by decide +kernel
  have c1 := abs_dot ds es
  have c2 := abs_add_le (s - dot ds es) (dot ds es - dot (less qs m) (less ss p))
  rw [show s - dot ds es + (dot ds es - dot (less qs m) (less ss p)) = s - dot (less qs m) (less ss p) by grind] at c2
  rw [e1]
  grind

/-! ### The statements -/

/-- `fsum(x) / n` is the float `m`. -/
def MeanIs (x : List PyN) (m : Rat) : Prop := ∃ c, fbar x = .ok c ∧ Is c m

/-- **`covariance(x, y)` of any ints, Fractions and floats**, up to 2 ** 20 pairs. `m`, `p` are what `fsum(x) / n` and `fsum(y) / n` give. The result, times `n - 1`, is the
sum of the products of the deviations from the means, plus `n` times the product of the errors of `m` and `p`, up to `2 ** -50` of the sum of the absolute values of the
products `(xi - m) * (yi - p)`. -/
def CovarianceAnyOf (f : List PyN → List PyN → Py Val) : Prop :=
  ∀ x y qx qy m p, Items x qx → Items y qy → qy.length = qx.length → 2 ≤ qx.length → qx.length ≤ 1048576 → MeanIs x m → MeanIs y p →
    (∀ q ∈ qx, Rat.abs (q - m) < overflowLimit) → (∀ q ∈ qy, Rat.abs (q - p) < overflowLimit) → adot (less qx m) (less qy p) ≤ pw 980 →
    ∃ V v, f x y = .ok (.flt V) ∧ Is V v ∧
      Rat.abs (v * ((qx.length : Rat) - 1) - (dot (devs qx) (devs qy) + (qx.length : Rat) * ((m - mean qx) * (p - mean qy)))) ≤
        pw (-50) * adot (less qx m) (less qy p) + pw (-900)

/-- What `fsum(x) / n` gives where the items are multiples of a power of two and small against it, as all ints with a sum of absolute values below 2 ** 53 are: the mean, rounded once. -/
def MeanRounded (g : List PyN → Py Flt) : Prop :=
  ∀ x qs k, Items x qs → qs ≠ [] → qs.length < 2 ^ 53 → (∀ q ∈ qs, OnGrid k q) → Range k (asum qs) →
    ∃ c, g x = .ok c ∧ Is c (R (mean qs)) ∧ Rat.abs (R (mean qs) - mean qs) ≤ pw (-53) * Rat.abs (mean qs) + pw (-1075)

theorem meanRounded_proven : MeanRounded fbar := by
  intro x qs k hi hn hl hg hB
  have gs : ∀ l : List Rat, (∀ q ∈ l, OnGrid k q) → OnGrid k (sumQ l) := by
    intro l; induction l with
    | nil => intro _; exact onGrid_zero k
    | cons a l ih => intro h; exact MathInt.onGrid_add (h a (by simp)) (ih fun q hq => h q (by simp [hq]))
  have rs := range_ok hB (abs_sumQ qs) (gs qs hg)
  obtain ⟨F, e, f⟩ := fsum_exact hB (items_conv hi) hg rs.1 (by have := lim_lt; grind)
  have lm : Rat.abs (mean qs) < overflowLimit := by
    have := mean_le hn; obtain ⟨-, h2, h3⟩ := hB
    have : pw (53 + k) ≤ pw 1001 := pw_le (by omega)
    have := lim_big
    grind
  have h0 : qs.length ≠ 0 := by simpa using hn
  have hd := is_div f.1 (b := (qs.length : Rat)) (by exact_mod_cast h0) lm
  refine ⟨Flt.div F (.fin (qs.length : Rat)), ?_, hd, ?_⟩
  · unfold fbar
    rw [e]
    show fltDiv F (Flt.ofInt (x.length : Int)) = _
    rw [items_len hi, ofNat_fin h0 hl]; rfl
  · have := R_err' lm
    rw [show pw (-53) = 1 / 9007199254740992 by decide +kernel, ← abs_neg, show -(R (mean qs) - mean qs) = mean qs - R (mean qs) by grind]
    exact this

def CovarianceAny : Prop := CovarianceAnyOf covariance ∧ MeanRounded fbar

theorem covarianceAny_proven : CovarianceAny := by
  refine ⟨fun x y qx qy m p ix iy hl h2 h20 hm hp rx ry hb => ?_, meanRounded_proven⟩
  obtain ⟨c, c1, c2⟩ := hm
  obtain ⟨d, d1, d2⟩ := hp
  have lx := items_len ix
  have ly := items_len iy
  have nx : qx ≠ [] := by intro h; rw [h] at h2; simp at h2
  obtain ⟨ps, ds, a1, a2, a3⟩ := centered_any c2 ix rx
  obtain ⟨rs, es, b1, b2, b3⟩ := centered_any d2 iy ry
  obtain ⟨S, s, s1, s2, -, s3⟩ := near_of a2 b2 a3 b3 hl.symm nx h20 hb
  have hc : ((qx.length - 1 : Nat) : Rat) = (qx.length : Rat) - 1 := by
    have h1 : qx.length = (qx.length - 1) + 1 := by omega
    have : (qx.length : Rat) = ((qx.length - 1 : Nat) : Rat) + 1 := by conv => lhs; rw [h1]
                                                                       push_cast; rfl
    grind
  have hN : (1 : Rat) ≤ (qx.length : Rat) - 1 := by
    rw [← hc]; have : 1 ≤ qx.length - 1 := by omega
    exact_mod_cast this
  have hN2 : (qx.length : Rat) - 1 ≤ 1048576 := by
    have : (qx.length : Rat) ≤ 1048576 := by exact_mod_cast h20
    grind
  generalize hNN : (qx.length : Rat) - 1 = N at *
  have w0 := adot_nonneg (less qx m) (less qy p)
  have ed : s / N * N = s := Rat.div_mul_cancel (by grind)
  have ed2 : Rat.abs (s / N) * N = Rat.abs s := by rw [← Binary64.abs_mul_pos _ (by grind), ed]
  have sm := s2.2.2.2
  have an := abs_nonneg (s / N)
  have ls : Rat.abs (s / N) ≤ Rat.abs s := by
    have := Rat.mul_le_mul_of_nonneg_left hN an; grind
  have ls2 : Rat.abs s < overflowLimit := by
    have t1 := abs_dot (less qx m) (less qy p)
    rw [dot_mean m p hl.symm nx] at t1
    unfold Near at s3
    have t2 := abs_add_le (s - (dot (devs qx) (devs qy) + (qx.length : Rat) * ((m - mean qx) * (p - mean qy)))) (dot (devs qx) (devs qy) + (qx.length : Rat) * ((m - mean qx) * (p - mean qy)))
    rw [show ∀ a b : Rat, a - b + b = a by intros; grind] at t2
    have e1 : pw (-51) = 4 / 9007199254740992 := by decide +kernel
    have e2 : 2 * pw 980 + pw (-950) < overflowLimit := by decide +kernel
    rw [e1] at s3
    grind
  have hd := is_div s2 (b := N) (by grind) (by grind)
  have er := R_err' (q := s / N) (by grind)
  refine ⟨Flt.div S (.fin N), R (s / N), ?_, hd, ?_⟩
  · unfold covariance
    dsimp only
    rw [if_neg (by simp; omega), if_neg (by omega), c1, d1]
    show (do let sxy ← sumprod (← centered x c) (← centered y d); vdiv sxy _) = _
    rw [a1, b1]
    show (do let sxy ← sumprod ps rs; vdiv sxy _) = _
    rw [s1]
    show (do return Val.flt (← divOp.onFlt S (← intToFlt _))) = _
    have e := ofNat_fin (n := qx.length - 1) (by omega) (by omega)
    rw [show ((x.length : Int) - 1) = ((qx.length - 1 : Nat) : Int) by omega]
    unfold intToFlt; rw [e, hc]; rfl
  · unfold Near at s3
    have t0 := dot_mean m p hl.symm nx
    generalize dot (devs qx) (devs qy) + (qx.length : Rat) * ((m - mean qx) * (p - mean qy)) = T at *
    have k1 : Rat.abs (R (s / N) * N - s) ≤ 1 / 9007199254740992 * Rat.abs s + eta * N := by
      have h1 := Rat.mul_le_mul_of_nonneg_right er (show 0 ≤ N by grind)
      rw [← Binary64.abs_mul_pos _ (by grind), show (s / N - R (s / N)) * N = s - R (s / N) * N by grind, ← abs_neg, show -(s - R (s / N) * N) = R (s / N) * N - s by grind] at h1
      grind
    have t1 := abs_dot (less qx m) (less qy p)
    have t2 := abs_add_le (s - T) T
    rw [show s - T + T = s by grind] at t2
    have t3 := abs_add_le (R (s / N) * N - s) (s - T)
    rw [show R (s / N) * N - s + (s - T) = R (s / N) * N - T by grind] at t3
    have e1 : pw (-51) = 4 / 9007199254740992 := by decide +kernel
    have e2 : pw (-50) = 8 / 9007199254740992 := by decide +kernel
    have e3 : 2 * pw (-950) + eta * 1048576 ≤ pw (-900) := by decide +kernel
    have e4 := Rat.mul_le_mul_of_nonneg_left hN2 (Rat.le_of_lt eta_pos)
    have e5 := pw_pos (-950)
    have t4 : Rat.abs T ≤ adot (less qx m) (less qy p) := by
      rw [← t0]; exact t1
    rw [e1] at s3
    rw [e2]
    grind

/-- **`correlation(x, y)` of any ints, Fractions and floats**, up to 2 ** 20 pairs, with `m`, `p` as for `covariance`. There are three floats `sxy`, `sxx`, `syy`, each of them
`Near` its sum of the products of the deviations from the means. If `sxx` or `syy` is 0 the input is refused as constant. Else the result is `sxy / v`, rounded once, where
`v * v` is `sxx * syy` up to `2 ** -52` (and a bit). -/
def CorrelationAnyOf (f : List PyN → List PyN → String → Py Val) : Prop :=
  ∀ x y qx qy m p, Items x qx → Items y qy → qy.length = qx.length → 2 ≤ qx.length → qx.length ≤ 1048576 → MeanIs x m → MeanIs y p →
    (∀ q ∈ qx, Rat.abs (q - m) < overflowLimit) → (∀ q ∈ qy, Rat.abs (q - p) < overflowLimit) →
    adot (less qx m) (less qy p) ≤ pw 980 → adot (less qx m) (less qx m) ≤ pw 980 → adot (less qy p) (less qy p) ≤ pw 980 →
    ∃ Sxy sxy sxx syy, Is Sxy sxy ∧ Near qx qy m p sxy ∧ Near qx qx m m sxx ∧ Near qy qy p p syy ∧
      (sxx = 0 ∨ syy = 0 → f x y "linear" = .error (statErr "at least one of the inputs is constant")) ∧
      (0 < sxx → 0 < syy → pw (-900) ≤ sxx * syy → ∃ v, 0 < v ∧ Rat.abs (v * v - sxx * syy) ≤ 1099511627777 / 1099511627776 * pw (-52) * (sxx * syy) ∧
        f x y "linear" = .ok (.flt (Flt.div Sxy (.fin v))))

def CorrelationAny : Prop := CorrelationAnyOf correlation

theorem is_zero {x : Flt} (h : Is x 0) (hn : Ne0 x) : ∃ s, x = .zero s := by
  obtain ⟨h1, h2, -, -⟩ := h
  cases x with
  | zero s => exact ⟨s, rfl⟩
  | fin q => exact absurd (congrArg Flt.fin h2) hn
  | _ => cases h1

theorem correlationAny_proven : CorrelationAny := by
  intro x y qx qy m p ix iy hl h2 h20 hm hp rx ry b1 b2 b3
  obtain ⟨c, c1, c2⟩ := hm
  obtain ⟨d, d1, d2⟩ := hp
  have lx := items_len ix
  have ly := items_len iy
  have nx : qx ≠ [] := by intro h; rw [h] at h2; simp at h2
  have ny : qy ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  obtain ⟨ps, ds, u1, u2, u3⟩ := centered_any c2 ix rx
  obtain ⟨rs, es, v1, v2, v3⟩ := centered_any d2 iy ry
  obtain ⟨S, s, s1, s2, -, s3⟩ := near_of u2 v2 u3 v3 hl.symm nx h20 b1
  obtain ⟨X, xx, x1, x2, x0, x3⟩ := near_of u2 u2 u3 u3 rfl nx h20 b2
  obtain ⟨Y, yy, y1, y2, y0, y3⟩ := near_of v2 v2 v3 v3 rfl ny (by omega) b3
  have go : correlation x y "linear" = (do
      let d ← sqrtprod X Y
      match vdiv (.flt S) (.flt d) with
      | .error (.zeroDivisionError _) => .error (statErr "at least one of the inputs is constant")
      | r => r) := by
    have e : correlation x y "linear" = tail ps rs := by
      unfold correlation
      dsimp only
      rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by decide), if_neg (by decide), c1, d1]
      simp only [bind, Except.bind, pure, Except.pure, u1, v1]
      rfl
    rw [e]; unfold tail; rw [s1, x1, y1]; rfl
  have zz := sqrtprodValue_proven.2.1
  refine ⟨S, s, xx, yy, s2, s3, x3, y3, fun h => ?_, fun h1 h2 h3 => ?_⟩
  · rw [go]
    have : ∃ s, sqrtprod X Y = .ok (.zero s) := by
      rcases h with h | h
      · rw [h] at x2; obtain ⟨t, rfl⟩ := is_zero x2 x0; exact ⟨_, (zz Y y2.1 t).1⟩
      · rw [h] at y2; obtain ⟨t, rfl⟩ := is_zero y2 y0; exact ⟨_, (zz X x2.1 t).2⟩
    obtain ⟨t, ht⟩ := this
    rw [ht]; rfl
  · obtain ⟨v, v0, w1, w2⟩ := sqrtprodNear_proven _ _ h1 h2 ⟨x2.2.2.1, x2.2.2.2⟩ ⟨y2.2.2.1, y2.2.2.2⟩ h3
    refine ⟨v, v0, w2, ?_⟩
    rw [go, is_fin x2 (by grind), is_fin y2 (by grind), w1]; rfl

end PyLean.CoreLibs.CalStat.PairP
