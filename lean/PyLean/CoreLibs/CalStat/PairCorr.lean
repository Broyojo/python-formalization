import PyLean.CoreLibs.CalStat.PairLaw
import PyLean.CoreLibs.ValMod.StVal
import PyLean.MathInt.FltProd

/-!
`correlation` of `Lib/statistics.py:687-739`, linear and ranked.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid onGrid_zero)
open SqrtP
open PyLean.CoreLibs.ValMod.St (Real qOf)

/-- The coefficient from the centred inputs: the sum of the products over the root of the product of the sums of squares. The root `v` is a float
whose square is that product up to `2 ** -52` (and a bit); the quotient is rounded once. -/
def Coef (as bs : List Rat) (r : Py Val) : Prop :=
  (dot as as = 0 ∨ dot bs bs = 0 → r = .error (statErr "at least one of the inputs is constant")) ∧
  (dot as as ≠ 0 → dot bs bs ≠ 0 → pw (-900) ≤ dot as as * dot bs bs → ∃ v, 0 < v ∧
    Rat.abs (v * v - dot as as * dot bs bs) ≤ 1099511627777 / 1099511627776 * pw (-52) * (dot as as * dot bs bs) ∧
    r = .ok (.flt (Flt.ofRat (dot as bs / v))))

/-- The end of `correlation`. -/
def tail (x' y' : List PyN) : Py Val := do
  let sxy ← sumprod x' y'
  let sxx ← sumprod x' x'
  let syy ← sumprod y' y'
  let d ← sqrtprod (← toFloat sxx) (← toFloat syy)
  match vdiv sxy (.flt d) with
  | .error (.zeroDivisionError _) => .error (statErr "at least one of the inputs is constant")
  | r => r

theorem dot_sq : ∀ as : List Rat, 0 ≤ dot as as ∧ (dot as as = 0 → ∀ a ∈ as, a = 0)
  | [] => ⟨Rat.le_refl, fun _ a h => by simp at h⟩
  | a :: as => by
    obtain ⟨h1, h2⟩ := dot_sq as
    have h3 : 0 ≤ a * a := by
      rcases (Rat.le_total : (0 : Rat) ≤ a ∨ _) with h | h
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
    rw [show dot (a :: as) (a :: as) = a * a + dot as as from rfl]
    refine ⟨by grind, fun h x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have : x * x = 0 := by grind
      rcases Rat.mul_eq_zero.1 this with h | h <;> exact h
    · exact h2 (by grind) x hx

theorem coef_tail {k l : Int} {ps rs : List PyN} {as bs : List Rat} (hp : Vec ps as) (hr : Vec rs bs) (hl : as.length = bs.length) (hn : as ≠ [])
    (ga : ∀ a ∈ as, OnGrid k a) (gb : ∀ b ∈ bs, OnGrid l b) (r1 : Range (k + l) (adot as bs)) (r2 : Range (k + k) (adot as as)) (r3 : Range (l + l) (adot bs bs)) :
    Coef as bs (tail ps rs) := by
  have hm : bs ≠ [] := by intro h; rw [h] at hl; exact hn (List.length_eq_zero_iff.1 hl)
  obtain ⟨S, s1, s2⟩ := sumprod_exact r1 hp hr hl (zip_grid ga gb) hn
  obtain ⟨X, x1, x2⟩ := sumprod_exact r2 hp hp rfl (zip_grid ga ga) hn
  obtain ⟨Y, y1, y2⟩ := sumprod_exact r3 hr hr rfl (zip_grid gb gb) hm
  have n1 := (dot_sq as).1
  have n2 := (dot_sq bs).1
  have go : tail ps rs = (do
      let d ← sqrtprod X Y
      match vdiv (.flt S) (.flt d) with
      | .error (.zeroDivisionError _) => .error (statErr "at least one of the inputs is constant")
      | r => r) := by
    unfold tail; rw [s1, x1, y1]; rfl
  rw [go]
  have zz := sqrtprodValue_proven.2.1
  constructor
  · intro h
    have : ∃ s, sqrtprod X Y = .ok (.zero s) := by
      rcases h with h | h
      · rw [x2.2 h]; exact ⟨_, (zz Y y2.1.1 false).1⟩
      · rw [y2.2 h]; exact ⟨_, (zz X x2.1.1 false).2⟩
    obtain ⟨s, hs⟩ := this
    rw [hs]; rfl
  · intro h1 h2 h3
    have fx := is_fin x2.1 h1
    have fy := is_fin y2.1 h2
    obtain ⟨v, v0, v1, v2⟩ := sqrtprodNear_proven _ _ (by grind) (by grind) ⟨x2.1.2.2.1, x2.1.2.2.2⟩ ⟨y2.1.2.2.1, y2.1.2.2.2⟩ h3
    refine ⟨v, v0, v2, ?_⟩
    rw [fx, fy, v1]
    show Except.ok (Val.flt (Flt.div S (.fin v))) = _
    rw [div_iz s2 v0]

/-! ### Constant data -/

/-- All values are the same. -/
def Constant (qs : List Rat) : Prop := ∀ q ∈ qs, ∀ r ∈ qs, q = r

theorem sum_const {c : Rat} : ∀ qs : List Rat, (∀ q ∈ qs, q = c) → sumQ qs = (qs.length : Rat) * c
  | [], _ => by simp [sumQ]
  | q :: qs, h => by
    rw [show sumQ (q :: qs) = q + sumQ qs from rfl, sum_const qs (fun x hx => h x (by simp [hx])), h q (by simp)]
    push_cast [List.length_cons]; grind

theorem dot_zero : ∀ as : List Rat, (∀ a ∈ as, a = 0) → dot as as = 0
  | [], _ => rfl
  | a :: as, h => by
    rw [show dot (a :: as) (a :: as) = a * a + dot as as from rfl, dot_zero as (fun x hx => h x (by simp [hx])), h a (by simp)]; grind

theorem devs_zero (qs : List Rat) : dot (devs qs) (devs qs) = 0 ↔ Constant qs := by
  constructor
  · intro h q hq r hr
    have := (dot_sq (devs qs)).2 h
    have h1 := this _ (List.mem_map_of_mem (f := (· - mean qs)) hq)
    have h2 := this _ (List.mem_map_of_mem (f := (· - mean qs)) hr)
    grind
  · intro h
    apply dot_zero
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    have hs := sum_const (c := q) qs (fun x hx => h x hx q hq)
    have hn : (qs.length : Rat) ≠ 0 := by
      have := List.ne_nil_of_mem hq
      have : qs.length ≠ 0 := by simpa using this
      exact_mod_cast this
    have : mean qs = q := by unfold mean; rw [hs, Rat.div_def]; grind
    show q - mean qs = 0
    grind

/-! ### Ranks -/

/-- How many items are smaller than `q`, and how many are equal to it. -/
def below (D : List Rat) (q : Rat) : Nat := D.countP fun y => decide (y < q)
def ties (D : List Rat) (q : Rat) : Nat := D.countP fun y => decide (y = q)
/-- The rank of an item less the middle rank: it and its equals have the mean of the places that they take. -/
def ranks (D : List Rat) : List Rat := D.map fun q => (below D q : Rat) + ((ties D q : Rat) - (D.length : Rat)) / 2

theorem below_tie {a b : Rat} (h : a < b) : ∀ D : List Rat, below D a + ties D a ≤ below D b
  | [] => by simp [below, ties]
  | d :: D => by
    have := below_tie h D
    unfold below ties at *
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem ties_pos {D : List Rat} {q : Rat} (h : q ∈ D) : 0 < ties D q := by
  unfold ties; rw [List.countP_pos_iff]; exact ⟨q, h, by simp⟩

theorem ranks_zero (D : List Rat) : dot (ranks D) (ranks D) = 0 ↔ Constant D := by
  constructor
  · intro h
    have hz : ∀ q ∈ D, 2 * below D q + ties D q = D.length := by
      intro q hq
      have := (dot_sq (ranks D)).2 h _ (List.mem_map_of_mem hq)
      have h2 : ((2 * below D q + ties D q : Nat) : Rat) = (D.length : Rat) := by push_cast; grind
      exact_mod_cast h2
    have key : ∀ a ∈ D, ∀ b ∈ D, ¬a < b := by
      intro a ha b hb hc
      have := below_tie hc D; have := ties_pos ha; have := ties_pos hb; have := hz a ha; have := hz b hb
      omega
    intro q hq r hr
    have := key q hq r hr; have := key r hr q hq
    grind
  · intro h
    apply dot_zero
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    have h1 : below D q = 0 := by
      unfold below; rw [List.countP_eq_zero]; intro a ha; have := h a ha q hq; subst this; simp
    have h2 : ties D q = D.length := by
      unfold ties; rw [List.countP_eq_length]; intro a ha; simpa using h a ha q hq
    rw [h1, h2]; simp; grind

theorem ranks_grid (D : List Rat) : ∀ r ∈ ranks D, OnGrid (-1) r ∧ Rat.abs r ≤ (D.length : Rat) := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  have p1 : pw (-1) = 1 / 2 := by decide +kernel
  have b1 : below D q ≤ D.length := List.countP_le_length
  have b2 : ties D q ≤ D.length := List.countP_le_length
  have c1 : (below D q : Rat) ≤ D.length := by exact_mod_cast b1
  have c2 : (ties D q : Rat) ≤ D.length := by exact_mod_cast b2
  have c3 : (0 : Rat) ≤ below D q := Rat.natCast_nonneg
  have c4 : (0 : Rat) ≤ ties D q := Rat.natCast_nonneg
  refine ⟨⟨2 * (below D q : Int) + ties D q - D.length, ?_⟩, abs_iff.2 (by constructor <;> grind)⟩
  rw [p1]; push_cast; grind

theorem adot_le {B : Rat} (hB : 0 ≤ B) : ∀ as bs : List Rat, (∀ a ∈ as, Rat.abs a ≤ B) → (∀ b ∈ bs, Rat.abs b ≤ B) → adot as bs ≤ (as.length : Rat) * (B * B)
  | [], bs, _, _ => by simp [adot]
  | a :: as, [], _, _ => by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (a :: as).length)) (Rat.mul_nonneg hB hB)
    simpa [adot] using this
  | a :: as, b :: bs, ha, hb => by
    have h1 := adot_le hB as bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    have h2 := mul_mono (ha a (by simp)) (hb b (by simp)) (abs_nonneg b) hB
    rw [show adot (a :: as) (b :: bs) = Rat.abs (a * b) + adot as bs from rfl, MathInt.abs_mul']
    push_cast [List.length_cons]; grind

theorem ranks_range {D E : List Rat} (hl : D.length = E.length) (h : D.length ≤ 100000) : Range (-1 + -1) (adot (ranks D) (ranks E)) := by
  refine ⟨by omega, by omega, ?_⟩
  have h1 : (D.length : Rat) ≤ 100000 := by exact_mod_cast h
  have h0 : (0 : Rat) ≤ D.length := Rat.natCast_nonneg
  have := adot_le (B := 100000) (by decide) (ranks D) (ranks E) (fun a ha => Rat.le_trans (ranks_grid D a ha).2 h1) (fun a ha => Rat.le_trans (ranks_grid E a ha).2 (by rw [← hl]; exact h1))
  rw [show (ranks D).length = D.length by simp [ranks]] at this
  have : pw (53 + (-1 + -1)) = 2251799813685248 := by decide +kernel
  rw [this]; grind

theorem vec_of : ∀ (r : List Val) (T : List Rat), r.length = T.length → (∀ (i : Nat) (h : i < T.length), ∃ x, r[i]? = some (.flt x) ∧ Is x T[i]) → Vec (r.map Val.toN) T
  | [], [], _, _ => trivial
  | v :: r, t :: T, hl, h => by
    obtain ⟨x, h1, h2⟩ := h 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    refine ⟨⟨x, by rw [h1], h2⟩, vec_of r T (by simpa using hl) fun i hi => ?_⟩
    obtain ⟨y, h3, h4⟩ := h (i + 1) (by simpa using hi)
    exact ⟨y, by simpa using h3, h4⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem start_eq {n : Nat} (h2 : 2 ≤ n) (hn : n ≤ 100000) : intTrueDiv ((n : Int) - 1) (-2) = .ok (.fin (((-((n : Int) - 1) : Int) : Rat) / 2)) := by
  unfold intTrueDiv
  rw [if_neg (by decide)]; dsimp only
  rw [if_neg (by omega), show ((((n : Int) - 1 : Int) : Rat) / ((-2 : Int) : Rat)) = (((-((n : Int) - 1) : Int) : Rat) / 2) by push_cast; grind,
    PyLean.CoreLibs.ValMod.St.half_fin _ (by omega) (by omega)]

/-- The ranks of one input. -/
theorem rank_vec {x : List PyN} (hr : ∀ p ∈ x, Real p.v) (h2 : 2 ≤ x.length) (hn : x.length ≤ 100000) :
    ∃ r, rankOf (x.map (·.v)) false "average" (.flt (.fin (((-((x.length : Int) - 1) : Int) : Rat) / 2))) = .ok r ∧ Vec (r.map Val.toN) (ranks (x.map fun p => qOf p.v)) := by
  generalize hs : ((-((x.length : Int) - 1) : Int) : Rat) / 2 = s
  obtain ⟨r, h1, h3, h4⟩ := (PyLean.CoreLibs.ValMod.St.rankReal_proven).2 (x.map (·.v)) false (.flt (.fin s)) (-((x.length : Int) - 1))
    (by intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact hr p hp) ⟨rfl, rfl⟩ rfl (by simp) (by rw [hs]; rfl) (by simp; omega)
  refine ⟨r, h1, vec_of _ _ (by simp [ranks, h3]) fun i hi => ?_⟩
  have hi' : i < (x.map (·.v)).length := by simpa [ranks] using hi
  have hi2 : i < x.length := by simpa using hi'
  obtain ⟨y, a1, a2, a3⟩ := h4 i hi'
  refine ⟨y, a1, ?_⟩
  have g := ranks_grid (x.map fun p => qOf p.v) _ (List.getElem_mem hi)
  have hm : (((x.map fun p => qOf p.v).length : Nat) : Rat) ≤ 100000 := by simp only [List.length_map]; exact_mod_cast hn
  have rr := range_ok (K := -1) (B := 100000) ⟨by omega, by omega, by decide +kernel⟩ (Rat.le_trans g.2 hm) g.1
  refine ⟨a2, ?_, rr.1, by have := lim_lt; have := rr.2; grind⟩
  rw [a3]
  have b1 : PyLean.CoreLibs.ValMod.St.bef false (x.map (·.v)) (qOf (x.map (·.v))[i]) = below (x.map fun p => qOf p.v) (qOf x[i].v) := by
    unfold PyLean.CoreLibs.ValMod.St.bef below
    rw [List.countP_map, List.countP_map]
    simp only [List.getElem_map]
    congr 1
  have b2 : PyLean.CoreLibs.ValMod.St.eqs (x.map (·.v)) (qOf (x.map (·.v))[i]) = ties (x.map fun p => qOf p.v) (qOf x[i].v) := by
    unfold PyLean.CoreLibs.ValMod.St.eqs ties
    rw [List.countP_map, List.countP_map]
    simp only [List.getElem_map]
    rfl
  rw [b1, b2]
  simp only [ranks, List.getElem_map, List.length_map]
  show s - 1 + _ + _ = _
  rw [← hs]; push_cast; grind

/-! ### The statement -/

/-- **`correlation(x, y, method=...)`.** The three refusals in their order, before an item is looked at. "linear": for ints, Fractions and floats that, with
their mean, are multiples of a power of two and small against it (`Fit`), as are the products, the coefficient of the deviations from the means. "ranked": for all ints,
Fractions, finite floats and Decimals, up to 100000 of them, that of the ranks, where equal items share the mean of their places. An input is constant exactly
if its sum of squares is 0. -/
def CorrelationLawOf (f : List PyN → List PyN → String → Py Val) : Prop :=
  (∀ x y m, y.length ≠ x.length → f x y m = .error (statErr "correlation requires that both inputs have same number of data points")) ∧
  (∀ x y m, y.length = x.length → x.length < 2 → f x y m = .error (statErr "correlation requires at least two data points")) ∧
  (∀ x y m, y.length = x.length → 2 ≤ x.length → m ≠ "linear" → m ≠ "ranked" → f x y m = .error (.valueError s!"~Unknown method: '{m}'")) ∧
  (∀ x y qx qy k l, Items x qx → Items y qy → qy.length = qx.length → 2 ≤ qx.length → qx.length < 2 ^ 53 → Fit k qx → Fit l qy →
    Range (k + l) (adot (devs qx) (devs qy)) → Range (k + k) (adot (devs qx) (devs qx)) → Range (l + l) (adot (devs qy) (devs qy)) →
    Coef (devs qx) (devs qy) (f x y "linear") ∧ (dot (devs qx) (devs qx) = 0 ↔ Constant qx) ∧ (dot (devs qy) (devs qy) = 0 ↔ Constant qy)) ∧
  ∀ x y, (∀ p ∈ x, Real p.v) → (∀ p ∈ y, Real p.v) → y.length = x.length → 2 ≤ x.length → x.length ≤ 100000 →
    let X := x.map fun p => qOf p.v
    let Y := y.map fun p => qOf p.v
    Coef (ranks X) (ranks Y) (f x y "ranked") ∧ (dot (ranks X) (ranks X) = 0 ↔ Constant X) ∧ (dot (ranks Y) (ranks Y) = 0 ↔ Constant Y)

def CorrelationLaw : Prop := CorrelationLawOf correlation

theorem correlationLaw_proven : CorrelationLaw := by
  refine ⟨fun x y m h => ?_, fun x y m h h2 => ?_, fun x y m h h2 h3 h4 => ?_, fun x y qx qy k l ix iy hl h2 hb fx fy r1 r2 r3 => ?_, fun x y hx hy hl h2 hb => ?_⟩
  · unfold correlation; simp [h]; rfl
  · unfold correlation; simp [h, h2]; rfl
  · unfold correlation; simp [h, h3, h4, show ¬x.length < 2 by omega]; rfl
  · refine ⟨?_, devs_zero _, devs_zero _⟩
    have lx := items_len ix
    have ly := items_len iy
    have nx : qx ≠ [] := by intro h; rw [h] at h2; simp at h2
    have ny : qy ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
    obtain ⟨c, ps, a1, a2, a3⟩ := dev_vec ix fx nx hb
    obtain ⟨d, rs, b1, b2, b3⟩ := dev_vec iy fy ny (by omega)
    have := coef_tail a3 b3 (by simp [devs, hl]) (by simpa [devs] using nx) (devs_grid fx) (devs_grid fy) r1 r2 r3
    have e : correlation x y "linear" = tail ps rs := by
      unfold correlation
      dsimp only
      rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by decide), if_neg (by decide), a1, b1]
      simp only [bind, Except.bind, pure, Except.pure, a2, b2]
      rfl
    rw [e]; exact this
  · refine ⟨?_, ranks_zero _, ranks_zero _⟩
    obtain ⟨rx, a1, a2⟩ := rank_vec hx h2 hb
    obtain ⟨ry, b1, b2⟩ := rank_vec hy (by omega) (by omega)
    have hlen : (x.map fun p => qOf p.v).length = (y.map fun p => qOf p.v).length := by simp [hl]
    have hbx : (x.map fun p => qOf p.v).length ≤ 100000 := by simpa using hb
    have := coef_tail a2 b2 (by simp [ranks, hl]) (by simp [ranks]; intro h; rw [h] at h2; simp at h2) (fun a ha => (ranks_grid _ a ha).1) (fun a ha => (ranks_grid _ a ha).1)
      (ranks_range hlen hbx) (ranks_range rfl hbx) (ranks_range rfl (by rw [← hlen]; exact hbx))
    have e : correlation x y "ranked" = tail (rx.map Val.toN) (ry.map Val.toN) := by
      unfold correlation
      dsimp only
      rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by decide), if_pos rfl, start_eq h2 hb]
      rw [hl] at b1
      simp only [bind, Except.bind, pure, Except.pure, a1, b1]
      rfl
    rw [e]; exact this

end PyLean.CoreLibs.CalStat.PairP
