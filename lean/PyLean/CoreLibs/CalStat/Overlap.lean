import PyLean.CoreLibs.CalStat.Dist

/-!
`NormalDist.overlap` (Lib/statistics.py:1298-1330): the body once for any arithmetic. In binary64 it is the model that the
difftest runs; in an ordered field it is what the method is meant to compute: the two points it finds are where the densities agree.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-- The arithmetic that the body uses. `cdf mu sigma x`. -/
structure OvOps (F : Type) where
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → F
  abs : F → F
  lt : F → F → Bool
  eq : F → F → Bool
  truthy : F → Bool
  one : F
  two : F
  sqrt2 : F
  sqrt : F → Py F
  log : F → Py F
  erfc : F → F
  cdf : F → F → F → Py F

/-- Lib/statistics.py:1314-1330 on two pairs `(mu, sigma)`. -/
def overlapG {F : Type} (o : OvOps F) (A B : F × F) : Py F := do
  let swap := o.lt B.2 A.2 || (o.eq B.2 A.2 && o.lt B.1 A.1)
  let (X, Y) := if swap then (B, A) else (A, B)
  let xv := o.mul X.2 X.2
  let yv := o.mul Y.2 Y.2
  if !o.truthy xv || !o.truthy yv then throw (statErr "overlap() not defined when sigma is zero")
  let dv := o.sub yv xv
  let dm := o.abs (o.sub Y.1 X.1)
  if !o.truthy dv then
    return o.erfc (o.div dm (o.mul (o.mul o.two X.2) o.sqrt2))
  let a := o.sub (o.mul X.1 yv) (o.mul Y.1 xv)
  let lg ← o.log (o.div yv xv)
  let b := o.mul (o.mul X.2 Y.2) (← o.sqrt (o.add (o.mul dm dm) (o.mul dv lg)))
  let x1 := o.div (o.add a b) dv
  let x2 := o.div (o.sub a b) dv
  let t1 := o.abs (o.sub (← o.cdf Y.1 Y.2 x1) (← o.cdf X.1 X.2 x1))
  let t2 := o.abs (o.sub (← o.cdf Y.1 Y.2 x2) (← o.cdf X.1 X.2 x2))
  return o.sub o.one (o.add t1 t2)

/-- binary64 with the C library `L`. -/
def fltOps (L : Libm) : OvOps Flt where
  add := Flt.add
  sub := Flt.sub
  mul := Flt.mul
  div := Flt.div
  abs := Flt.abs
  lt := Flt.lt
  eq := Flt.eq
  truthy := Flt.truthy
  one := Flt.one
  two := Flt.two
  sqrt2 := sqrt2
  sqrt := mathSqrt
  log := mathLogF L
  erfc := mathErfc L
  cdf := fun mu sigma x => do toFloat (← ND.cdf L ⟨mu, sigma⟩ (.flt x))

/-- The model of the method is this body in binary64. -/
theorem overlap_flt (L : Libm) (A B : ND) : ND.overlap L A B = overlapG (fltOps L) (A.mu, A.sigma) (B.mu, B.sigma) := by
  unfold ND.overlap overlapG
  by_cases h : (Flt.lt B.sigma A.sigma || (Flt.eq B.sigma A.sigma && Flt.lt B.mu A.mu)) = true
  · simp only [fltOps, h, if_true]; rfl
  · simp only [fltOps, h, if_false]; rfl

/-! ## Exact arithmetic -/

section
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- An ordered field with a root, a logarithm, `erfc` and a `cdf`, which are any functions; `r2` stands for the root of 2. -/
def exactOps (r2 : F) (sq lg erfc : F → F) (cdf : F → F → F → F) : OvOps F where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  abs := fun x => if x < 0 then -x else x
  lt := fun x y => decide (x < y)
  eq := fun x y => decide (x = y)
  truthy := fun x => decide (x ≠ 0)
  one := 1
  two := 2
  sqrt2 := r2
  sqrt := fun x => .ok (sq x)
  log := fun x => .ok (lg x)
  erfc := erfc
  cdf := fun m s x => .ok (cdf m s x)

/-- `|x|` -/
def fabs' (x : F) : F := if x < 0 then -x else x

/-- The densities of `N(m1, s1)` and `N(m2, s2)` agree at `x`: `ln` of their quotient, twice, is 0. -/
def Agree (lg : F → F) (m1 s1 m2 s2 x : F) : Prop :=
  (x - m1) * (x - m1) / (s1 * s1) - (x - m2) * (x - m2) / (s2 * s2) = lg (s2 * s2 / (s1 * s1))
end

/-- What `overlap` computes, over every ordered field: (1) with `s1 < s2`, where the logarithm of `s2**2 / s1**2 > 1` is
positive and the root is exact, the result is `1 - (|F2(x1) - F1(x1)| + |F2(x2) - F1(x2)|)` for the two different points at which
the densities agree; (2) with equal deviations it is `erfc(|m2 - m1| / (2 * s1 * sqrt(2)))`; (3) the order of the two does not
matter; (4) a zero deviation raises. -/
def OverlapOf (f : {F : Type} → OvOps F → F × F → F × F → Py F) : Prop :=
  (∀ L A B, f (fltOps L) (A.mu, A.sigma) (B.mu, B.sigma) = ND.overlap L A B) ∧
  ∀ (F : Type) [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]
    [DecidableEq F] [DecidableLT F] (r2 : F) (sq lg erfc : F → F) (cdf : F → F → F → F) (m1 s1 m2 s2 : F),
    (0 < s1 → s1 < s2 → 0 < lg (s2 * s2 / (s1 * s1)) →
      (∀ t, t = (m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1)) → sq t * sq t = t) →
      ∃ x1 x2, x1 ≠ x2 ∧ Agree lg m1 s1 m2 s2 x1 ∧ Agree lg m1 s1 m2 s2 x2 ∧
        f (exactOps r2 sq lg erfc cdf) (m1, s1) (m2, s2) =
          .ok (1 - (fabs' (cdf m2 s2 x1 - cdf m1 s1 x1) + fabs' (cdf m2 s2 x2 - cdf m1 s1 x2)))) ∧
    (0 < s1 → f (exactOps r2 sq lg erfc cdf) (m1, s1) (m2, s1) = .ok (erfc (fabs' (m2 - m1) / (2 * s1 * r2)))) ∧
    f (exactOps r2 sq lg erfc cdf) (m1, s1) (m2, s2) = f (exactOps r2 sq lg erfc cdf) (m2, s2) (m1, s1) ∧
    (s1 = 0 ∨ s2 = 0 → f (exactOps r2 sq lg erfc cdf) (m1, s1) (m2, s2) = .error (statErr "overlap() not defined when sigma is zero"))

section
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]
  [DecidableEq F] [DecidableLT F]

theorem fabs_sq (x : F) : fabs' x * fabs' x = x * x := by unfold fabs'; split <;> grind

/-- The points `(a + b) / dv` solve the equation of the densities. -/
theorem agree_root (lg : F → F) (m1 s1 m2 s2 b : F) (h1 : 0 < s1) (h2 : s1 < s2)
    (hb : b * b = s1 * s1 * (s2 * s2) * ((m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1)))) :
    Agree lg m1 s1 m2 s2 ((m1 * (s2 * s2) - m2 * (s1 * s1) + b) / (s2 * s2 - s1 * s1)) := by
  unfold Agree
  generalize lg (s2 * s2 / (s1 * s1)) = l at *
  have p1 : 0 < s1 * s1 := Lean.Grind.OrderedRing.mul_pos h1 h1
  have p2 : 0 < s2 * s2 := by have : 0 < s2 := by grind
                              exact Lean.Grind.OrderedRing.mul_pos this this
  have p3 : 0 < s2 * s2 - s1 * s1 := by
    have := Lean.Grind.OrderedRing.mul_pos (show 0 < s2 - s1 by grind) (show 0 < s2 + s1 by grind)
    grind
  generalize s1 * s1 = v1 at *
  generalize s2 * s2 = v2 at *
  have n1 : v1 ≠ 0 := by grind
  have n2 : v2 ≠ 0 := by grind
  have n3 : v2 - v1 ≠ 0 := by grind
  generalize hx : (m1 * v2 - m2 * v1 + b) / (v2 - v1) = x
  have hx' : x * (v2 - v1) = m1 * v2 - m2 * v1 + b := by grind
  have key : (v2 - v1) * (v2 * ((x - m1) * (x - m1)) - v1 * ((x - m2) * (x - m2)) - v1 * v2 * l) = 0 := by grind
  have key2 : v2 * ((x - m1) * (x - m1)) - v1 * ((x - m2) * (x - m2)) - v1 * v2 * l = 0 := by grind
  grind

theorem fabs_comm (x y : F) : fabs' (x - y) = fabs' (y - x) := by
  unfold fabs'; split <;> split <;> grind

/-- The body on two that are sorted. -/
def sorted' (r2 : F) (sq lg erfc : F → F) (cdf : F → F → F → F) (m1 s1 m2 s2 : F) : Py F :=
  if s1 * s1 = 0 ∨ s2 * s2 = 0 then .error (statErr "overlap() not defined when sigma is zero")
  else if s2 * s2 - s1 * s1 = 0 then .ok (erfc (fabs' (m2 - m1) / (2 * s1 * r2)))
  else
    let b := s1 * s2 * sq (fabs' (m2 - m1) * fabs' (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1)))
    let x1 := (m1 * (s2 * s2) - m2 * (s1 * s1) + b) / (s2 * s2 - s1 * s1)
    let x2 := (m1 * (s2 * s2) - m2 * (s1 * s1) - b) / (s2 * s2 - s1 * s1)
    .ok (1 - (fabs' (cdf m2 s2 x1 - cdf m1 s1 x1) + fabs' (cdf m2 s2 x2 - cdf m1 s1 x2)))

theorem exact_eq (r2 : F) (sq lg erfc : F → F) (cdf : F → F → F → F) (m1 s1 m2 s2 : F) :
    overlapG (exactOps r2 sq lg erfc cdf) (m1, s1) (m2, s2) =
      if s2 < s1 ∨ (s2 = s1 ∧ m2 < m1) then sorted' r2 sq lg erfc cdf m2 s2 m1 s1 else sorted' r2 sq lg erfc cdf m1 s1 m2 s2 := by
  have core : ∀ a b c d : F, (do
      let X := (a, b)
      let Y := (c, d)
      let o := exactOps r2 sq lg erfc cdf
      let xv := o.mul X.2 X.2
      let yv := o.mul Y.2 Y.2
      if !o.truthy xv || !o.truthy yv then throw (statErr "overlap() not defined when sigma is zero")
      let dv := o.sub yv xv
      let dm := o.abs (o.sub Y.1 X.1)
      if !o.truthy dv then
        return o.erfc (o.div dm (o.mul (o.mul o.two X.2) o.sqrt2))
      let a := o.sub (o.mul X.1 yv) (o.mul Y.1 xv)
      let lg ← o.log (o.div yv xv)
      let b := o.mul (o.mul X.2 Y.2) (← o.sqrt (o.add (o.mul dm dm) (o.mul dv lg)))
      let x1 := o.div (o.add a b) dv
      let x2 := o.div (o.sub a b) dv
      let t1 := o.abs (o.sub (← o.cdf Y.1 Y.2 x1) (← o.cdf X.1 X.2 x1))
      let t2 := o.abs (o.sub (← o.cdf Y.1 Y.2 x2) (← o.cdf X.1 X.2 x2))
      return o.sub o.one (o.add t1 t2) : Py F) = sorted' r2 sq lg erfc cdf a b c d := by
    intro a b c d
    unfold sorted'
    by_cases h1 : b * b = 0
    · simp [exactOps, h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · by_cases h2 : d * d = 0
      · simp [exactOps, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · have d1 : (!decide (b * b ≠ 0) || !decide (d * d ≠ 0)) = false := by simp [h1, h2]
        have d2 : ¬ (b * b = 0 ∨ d * d = 0) := by simp [h1, h2]
        by_cases h3 : d * d - b * b = 0
        · have d3 : (!decide (d * d - b * b ≠ 0)) = true := by simp [h3]
          rw [if_neg d2, if_pos h3]
          simp only [exactOps, d1, d3, Bool.false_eq_true, if_false, if_true]; rfl
        · have d3 : (!decide (d * d - b * b ≠ 0)) = false := by simp [h3]
          rw [if_neg d2, if_neg h3]
          simp only [exactOps, d1, d3, Bool.false_eq_true, if_false]; rfl
  unfold overlapG
  by_cases h : s2 < s1 ∨ (s2 = s1 ∧ m2 < m1)
  · have hs : ((exactOps r2 sq lg erfc cdf).lt s2 s1 || ((exactOps r2 sq lg erfc cdf).eq s2 s1 && (exactOps r2 sq lg erfc cdf).lt m2 m1)) = true := by
      simpa [exactOps] using h
    simp only [hs, if_true, if_pos h]
    exact core m2 s2 m1 s1
  · have hs : ((exactOps r2 sq lg erfc cdf).lt s2 s1 || ((exactOps r2 sq lg erfc cdf).eq s2 s1 && (exactOps r2 sq lg erfc cdf).lt m2 m1)) = false := by
      rw [← Bool.not_eq_true]; intro hc; exact h (by simpa [exactOps] using hc)
    simp only [hs, if_neg h]
    exact core m1 s1 m2 s2
end

theorem overlap_spec : OverlapOf overlapG := by
  refine ⟨fun L A B => (overlap_flt L A B).symm, ?_⟩
  intro F _ _ _ _ _ _ _ _ r2 sq lg erfc cdf m1 s1 m2 s2
  dsimp only
  refine ⟨fun h1 h2 h3 h4 => ?_, fun h1 => ?_, ?_, fun h => ?_⟩
  · have p1 : 0 < s1 * s1 := Lean.Grind.OrderedRing.mul_pos h1 h1
    have p2 : 0 < s2 * s2 := Lean.Grind.OrderedRing.mul_pos (show 0 < s2 by grind) (show 0 < s2 by grind)
    have p3 : 0 < s2 * s2 - s1 * s1 := by
      have := Lean.Grind.OrderedRing.mul_pos (show 0 < s2 - s1 by grind) (show 0 < s2 + s1 by grind)
      grind
    have p4 := Lean.Grind.OrderedRing.mul_pos p3 h3
    have p5 : 0 ≤ (m2 - m1) * (m2 - m1) := by
      rw [← fabs_sq]
      have : 0 ≤ fabs' (m2 - m1) := by unfold fabs'; split <;> grind
      exact Lean.Grind.OrderedRing.mul_nonneg this this
    have p6 := Lean.Grind.OrderedRing.mul_pos p1 p2
    have h5 := h4 _ rfl
    have hbb : ∀ r, r * r = (m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1)) → s1 * s2 * r * (s1 * s2 * r) =
        s1 * s1 * (s2 * s2) * ((m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1))) := fun r hr => by
      rw [← hr]; grind
    have hb := hbb _ h5
    have hne : s1 * s2 * sq ((m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1))) ≠ 0 := by
      intro hc
      rw [hc] at hb
      have := Lean.Grind.OrderedRing.mul_pos p6 (show 0 < (m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1)) by grind)
      grind
    rw [exact_eq, if_neg (by grind)]
    unfold sorted'
    rw [if_neg (by grind), if_neg (by grind), fabs_sq]
    generalize s1 * s2 * sq ((m2 - m1) * (m2 - m1) + (s2 * s2 - s1 * s1) * lg (s2 * s2 / (s1 * s1))) = b at *
    refine ⟨_, _, ?_, agree_root lg m1 s1 m2 s2 b h1 h2 hb, agree_root lg m1 s1 m2 s2 (-b) h1 h2 (by rw [← hb]; grind), ?_⟩
    · intro hc
      have n3 : s2 * s2 - s1 * s1 ≠ 0 := by grind
      generalize s2 * s2 - s1 * s1 = dv at *
      grind
    · simp only [show ∀ a : F, a - b = a + -b from fun a => by grind]
  · have p1 : 0 < s1 * s1 := Lean.Grind.OrderedRing.mul_pos h1 h1
    rw [exact_eq]
    unfold sorted'
    split
    · rw [if_neg (by grind), if_pos (by grind), fabs_comm]
    · rw [if_neg (by grind), if_pos (by grind)]
  · rw [exact_eq, exact_eq]
    by_cases a : s2 < s1 ∨ (s2 = s1 ∧ m2 < m1)
    · rw [if_pos a, if_neg (by grind)]
    · by_cases b : s1 < s2 ∨ (s1 = s2 ∧ m1 < m2)
      · rw [if_neg a, if_pos b]
      · have e1 : s1 = s2 := by grind
        have e2 : m1 = m2 := by grind
        subst e1; subst e2; rfl
  · rw [exact_eq]
    unfold sorted'
    have : s1 * s1 = 0 ∨ s2 * s2 = 0 := by
      rcases h with h | h
      · left; rw [h]; grind
      · right; rw [h]; grind
    by_cases c : s2 < s1 ∨ (s2 = s1 ∧ m2 < m1)
    · rw [if_pos c, if_pos this.symm]
    · rw [if_neg c, if_pos this]

/-- `OverlapOf` of the body. -/
def OverlapCrossing : Prop := OverlapOf overlapG
theorem overlapCrossing_proven : OverlapCrossing := overlap_spec

/-! ## Wrong functions -/

/-- The body with its parts as parameters: the sort, `a` from `X.1 * yv` and `Y.1 * xv`, `dv` in the root, the two points from
`a`, `b`, the last line from the two distances. -/
def overlapWith (sort : Bool) (fa : {F : Type} → OvOps F → F → F → F) (fd : {F : Type} → OvOps F → F → F)
    (fx : {F : Type} → OvOps F → F → F → F × F) (fr : {F : Type} → OvOps F → F → F → F) {F : Type} (o : OvOps F) (A B : F × F) : Py F := do
  let swap := sort && (o.lt B.2 A.2 || (o.eq B.2 A.2 && o.lt B.1 A.1))
  let (X, Y) := if swap then (B, A) else (A, B)
  let xv := o.mul X.2 X.2
  let yv := o.mul Y.2 Y.2
  if !o.truthy xv || !o.truthy yv then throw (statErr "overlap() not defined when sigma is zero")
  let dv := o.sub yv xv
  let dm := o.abs (o.sub Y.1 X.1)
  if !o.truthy dv then
    return o.erfc (o.div dm (o.mul (o.mul o.two X.2) o.sqrt2))
  let a := fa o (o.mul X.1 yv) (o.mul Y.1 xv)
  let lg ← o.log (o.div yv xv)
  let b := o.mul (o.mul X.2 Y.2) (← o.sqrt (o.add (o.mul dm dm) (fd o (o.mul dv lg))))
  let (p, q) := fx o a b
  let x1 := o.div p dv
  let x2 := o.div q dv
  let t1 := o.abs (o.sub (← o.cdf Y.1 Y.2 x1) (← o.cdf X.1 X.2 x1))
  let t2 := o.abs (o.sub (← o.cdf Y.1 Y.2 x2) (← o.cdf X.1 X.2 x2))
  return fr o t1 t2

/-- `N(0, 1)` and `N(1, 2)` on fractions, a logarithm that makes the root 2 and a `cdf` that tells points apart: the densities agree
where `x * x - (x - 1) * (x - 1) / 4 = 1`, at `1` and `-5/3`. -/
def ratOps : OvOps Rat := exactOps 1 (fun t => if t = 4 then 2 else if t = -2 then 3 else 5) (fun _ => 1) id fun m s x => (x - m) / s + x * x * 3 * (s - 1)

theorem at_rat {f : {F : Type} → OvOps F → F × F → F × F → Py F} (h : OverlapOf f) :
    f ratOps (0, 1) (1, 2) = .ok (-29 / 3) := by
  obtain ⟨x1, x2, ne, a1, a2, e⟩ := (h.2 Rat 1 (fun t => if t = 4 then 2 else if t = -2 then 3 else 5) (fun _ => 1) id
    (fun m s x => (x - m) / s + x * x * 3 * (s - 1)) 0 1 1 2).1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by
      intro t ht
      rw [show ((1 : Rat) - 0) * (1 - 0) + (2 * 2 - 1 * 1) * 1 = 4 by decide +kernel] at ht
      rw [if_pos ht, ht]; decide +kernel)
  have root : ∀ x : Rat, Agree (fun _ => 1) 0 1 1 2 x → x = 1 ∨ x = -5 / 3 := by
    intro x hx
    unfold Agree at hx
    have : (x - 1) * (3 * x + 5) = 0 := by grind
    rcases Rat.mul_eq_zero.1 this with h | h
    · left; grind
    · right; grind
  show f (exactOps 1 (fun t => if t = 4 then 2 else if t = -2 then 3 else 5) (fun _ => 1) id fun m s x => (x - m) / s + x * x * 3 * (s - 1)) (0, 1) (1, 2) = _
  dsimp only at e
  rw [e]
  rcases root x1 a1 with rfl | rfl <;> rcases root x2 a2 with rfl | rfl
  · exact absurd rfl ne
  · decide +kernel
  · decide +kernel
  · exact absurd rfl ne

/-- The body itself in this form. -/
def idB {F : Type} (o : OvOps F) (a b : F) : F × F := (o.add a b, o.sub a b)
def oneB {F : Type} (o : OvOps F) (t1 t2 : F) : F := o.sub o.one (o.add t1 t2)

/-- `a` with the wrong sign. -/
theorem not_a : ¬ OverlapOf (overlapWith true (fun o x y => o.sub y x) (fun _ x => x) idB oneB) := fun h =>
  absurd (at_rat h) (by decide +kernel)
/-- `a` a sum. -/
theorem not_aSum : ¬ OverlapOf (overlapWith true (fun o x y => o.add x y) (fun _ x => x) idB oneB) := fun h =>
  absurd (at_rat h) (by decide +kernel)
/-- `dv * log` subtracted in the root. -/
theorem not_dv : ¬ OverlapOf (overlapWith true (fun o x y => o.sub x y) (fun o x => o.sub (o.sub x x) x) idB oneB) := fun h =>
  absurd (at_rat h) (by decide +kernel)
/-- The first point twice. -/
theorem not_twice : ¬ OverlapOf (overlapWith true (fun o x y => o.sub x y) (fun _ x => x) (fun o a b => (o.add a b, o.add a b)) oneB) :=
  fun h => absurd (at_rat h) (by decide +kernel)
/-- The difference of the distances. -/
theorem not_diff : ¬ OverlapOf (overlapWith true (fun o x y => o.sub x y) (fun _ x => x) idB (fun o a b => o.sub o.one (o.sub a b))) :=
  fun h => absurd (at_rat h) (by decide +kernel)
/-- The area that does not overlap. -/
theorem not_rest : ¬ OverlapOf (overlapWith true (fun o x y => o.sub x y) (fun _ x => x) idB (fun o a b => o.add a b)) := fun h =>
  absurd (at_rat h) (by decide +kernel)
/-- A constant. -/
theorem not_const : ¬ OverlapOf (fun o _ _ => .ok o.one) := fun h => absurd (at_rat h) (by decide +kernel)

end PyLean.CoreLibs.CalStat
