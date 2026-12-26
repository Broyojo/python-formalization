import PyLean.Fractions.ObjNew
import PyLean.Fractions.Limit

/-!
`Fraction.limit_denominator(max_denominator=1000000)` (fractions.py:384-439) on objects: the
default, the bound compared by its own operators, and the new `Fraction` that comes back.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `self.limit_denominator(max_denominator)`.

For `self = n/d` in lowest terms (the class invariant) and an int bound `M`: `M < 1` is the
`ValueError`; otherwise the result is a new object of class `Fraction`, also when `self` is
returned unchanged in value or is a subclass instance, whose int slots `r/s` are in lowest terms
with `1 <= s <= M`, no fraction with a denominator up to `M` is strictly closer to `self`, and
any other one exactly as close has a larger denominator, or both are integers and `r` is the
floor of `self`. The default bound is 1000000.

For any other bound `v` (a float, a Fraction, an object): `v < 1` is asked first and
`self._denominator <= v` next, each exception propagating; when the latter is true the result
is a new `Fraction` with `self`'s slots. When it is false and `q > v` answers like `q > M` for
an int `M`, changing nothing (`M` is the floor of a float or Fraction bound), the loop ends in
the state `(p0, q0, p1, q1, _, e)` it reaches for `M`, and from there `k = (v - q0) // q1`,
`2*e*(q0 + k*q1) <= self._denominator`, and the result's slots are computed with the operators
of `v` and `k` (so a float bound can give float slots). -/
def LimitBody : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → (rt.cls 0).abstract = [] →
    (limitF rt D i : M Val) w = limitF rt D i (.int 1000000) w ∧
    (∀ n d : Int, o.num = .int n → o.den = .int d → 0 < d → Int.gcd n d = 1 → ∀ M : Int,
      (M < 1 → limitF rt D i (.int M) w =
        .error (.valueError "max_denominator should be at least 1") w) ∧
      (1 ≤ M → ∃ r s : Int, limitF rt D i (.int M) w = stored 0 (.int r) (.int s) w ∧
        0 < s ∧ s ≤ M ∧ Int.gcd r s = 1 ∧ (d ≤ M → r = n ∧ s = d) ∧
        (∀ r' s' : Int, 1 ≤ s' → s' ≤ M → iabs (r * d - s * n) * s' ≤ iabs (r' * d - s' * n) * s) ∧
        (∀ r' s' : Int, 1 ≤ s' → s' ≤ M → Int.gcd r' s' = 1 →
          iabs (r' * d - s' * n) * s = iabs (r * d - s * n) * s' →
          (r' = r ∧ s' = s) ∨ s < s' ∨ (s = 1 ∧ s' = 1 ∧ r = n / d ∧ r' = r + 1)))) ∧
    (∀ v : Val,
      (∀ e w1, cmpV rt .lt v (.int 1) w = .error e w1 → limitF rt D i v w = .error e w1) ∧
      (∀ r w1, cmpV rt .lt v (.int 1) w = .ok r w1 →
        (∀ e w2, truthV rt r w1 = .error e w2 → limitF rt D i v w = .error e w2) ∧
        (∀ w2, truthV rt r w1 = .ok true w2 →
          limitF rt D i v w = .error (.valueError "max_denominator should be at least 1") w2) ∧
        (∀ w2 o2, truthV rt r w1 = .ok false w2 → w2.fracs[i]? = some o2 →
          (∀ e w3, cmpV rt .le o2.den v w2 = .error e w3 → limitF rt D i v w = .error e w3) ∧
          (∀ r' w3, cmpV rt .le o2.den v w2 = .ok r' w3 →
            (∀ e w4, truthV rt r' w3 = .error e w4 → limitF rt D i v w = .error e w4) ∧
            (∀ w4 o4, truthV rt r' w3 = .ok true w4 → w4.fracs[i]? = some o4 →
              limitF rt D i v w = stored 0 o4.num o4.den w4) ∧
            (∀ (w4 : W) (o4 : FObj) (n d M p0 q0 p1 q1 z e : Int), truthV rt r' w3 = .ok false w4 →
              w4.fracs[i]? = some o4 → o4.num = .int n → o4.den = .int d →
              (∀ q : Int, ∃ b, cmpV rt .gt (.int q) v w4 = .ok b w4 ∧
                truthV rt b w4 = .ok (decide (q > M)) w4) →
              ldLoop M (d.toNat + 1) (0, 1, 1, 0, n, d) = .ok (p0, q0, p1, q1, z, e) →
              ∀ a w5 k w6 t1 w7 t w8 l w9 o9 b w10 yes w11,
                subV rt v (.int q0) w4 = .ok a w5 → floordivV rt a (.int q1) w5 = .ok k w6 →
                mulV rt k (.int q1) w6 = .ok t1 w7 → addV rt (.int q0) t1 w7 = .ok t w8 →
                mulV rt (.int (2 * e)) t w8 = .ok l w9 → w9.fracs[i]? = some o9 →
                cmpV rt .le l o9.den w9 = .ok b w10 → truthV rt b w10 = .ok yes w11 →
                (yes = true → limitF rt D i v w = stored 0 (.int p1) (.int q1) w11) ∧
                (yes = false → ∀ u w12 x w13 u' w14 y w15,
                  mulV rt k (.int p1) w11 = .ok u w12 → addV rt (.int p0) u w12 = .ok x w13 →
                  mulV rt k (.int q1) w13 = .ok u' w14 → addV rt (.int q0) u' w14 = .ok y w15 →
                  limitF rt D i v w = stored 0 x y w15))))))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem ldLoopV_eq (rt : Rt) (v : Val) (M : Int) (w : W)
    (hv : ∀ q : Int, ∃ b, cmpV rt .gt (.int q) v w = .ok b w ∧ truthV rt b w = .ok (decide (q > M)) w) :
    ∀ fuel st, ldLoopV rt v fuel st w = match ldLoop M fuel st with
      | .ok r => .ok r w
      | .error e => .error e w := by
  intro fuel
  induction fuel with
  | zero => intro st; simp [ldLoopV, ldLoop]
  | succ fuel ih =>
    rintro ⟨p0, q0, p1, q1, n, d⟩
    by_cases hd : d = 0
    · simp [ldLoopV, ldLoop, hd]
    · obtain ⟨b, h1, h2⟩ := hv (q0 + pyDiv n d * q1)
      by_cases hq : q0 + pyDiv n d * q1 > M
      · simp [ldLoopV, ldLoop, hd, h1, h2, hq]
      · have := ih (p1, q1, p0 + pyDiv n d * p1, q0 + pyDiv n d * q1, d, n - pyDiv n d * d)
        simp [ldLoopV, ldLoop, hd, h1, h2, hq, this]

theorem int_bound (rt : Rt) (M : Int) (w : W) (q : Int) : ∃ b, cmpV rt .gt (.int q) (.int M) w = .ok b w ∧
    truthV rt b w = .ok (decide (q > M)) w := ⟨.bool (decide (q > M)), by simp [cmpV, Op.int], by simp [truthV]⟩

theorem newF_frac0 (rt : Rt) (D : DecTwin) (j : Nat) (o : FObj) (w : W) (h : (rt.cls 0).abstract = [])
    (hj : w.fracs[j]? = some o) : newF rt D 0 (.frac j) .none w = stored 0 o.num o.den w :=
  (newOneArg_proven rt D 0 w h).2.2.2.1 j o hj

theorem limitF_int (rt : Rt) (D : DecTwin) (i : Nat) (o : FObj) (w : W) (n d M : Int)
    (h : w.fracs[i]? = some o) (h0 : (rt.cls 0).abstract = []) (hn : o.num = .int n) (hd : o.den = .int d) :
    limitF rt D i (.int M) w = match limitDenominator ⟨n, d⟩ M with
      | .ok r => stored 0 (.int r.num) (.int r.den) w
      | .error e => .error e w := by
  by_cases hM : M < 1
  · simp [limitF, cmpV, Op.int, truthV, hM, limitDenominator, limitMsg, Except.bind, MonadExcept.throw]
  by_cases hs : d ≤ M
  · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hs, limitDenominator, newF_frac0 rt D i o w h0 h, hn, Except.pure]
  have hl := ldLoopV_eq rt (.int M) M w (int_bound rt M w) (d.toNat + 1) (0, 1, 1, 0, n, d)
  rcases hr : ldLoop M (d.toNat + 1) (0, 1, 1, 0, n, d) with e | ⟨p0, q0, p1, q1, z, e⟩
  · rw [hr] at hl
    simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hl, limitDenominator, hr, Except.bind]
  · rw [hr] at hl
    by_cases hq : q1 = 0
    · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hl, limitDenominator, hr, Except.bind, ldPick,
        subV, floordivV, hq, MonadExcept.throw]
    · by_cases hc : 2 * e * (q0 + pyDiv (M - q0) q1 * q1) ≤ d
      · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hl, limitDenominator, hr, Except.bind, ldPick,
          subV, floordivV, hq, mulV, addV, hc, newObj, h0, stored, Except.pure]
      · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hl, limitDenominator, hr, Except.bind, ldPick,
          subV, floordivV, hq, mulV, addV, hc, newObj, h0, stored, Except.pure]

theorem limitBody_proven : LimitBody := by
  intro rt D i o w h h0
  refine ⟨rfl, fun n d hn hd hd0 hg M => ⟨fun hM => ?_, fun hM => ?_⟩, fun v => ⟨fun e w1 h1 => ?_, fun r w1 h1 =>
    ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_, fun w2 o2 h2 ho2 => ⟨fun e w3 h3 => ?_, fun r' w3 h3 => ⟨fun e w4 h4 => ?_,
      fun w4 o4 h4 ho4 => ?_, ?_⟩⟩⟩⟩⟩
  · simp [limitF, cmpV, Op.int, truthV, hM, limitMsg]
  · have hx : (⟨n, d⟩ : Frac).Normal := ⟨hd0, hg⟩
    obtain ⟨c, hc, hcn, hcM, hclose⟩ := (limitDenominatorClosest_proven ⟨n, d⟩ hx M).2 hM
    have ht := limitDenominatorTie_proven ⟨n, d⟩ hx M hM c hc
    refine ⟨c.num, c.den, by rw [limitF_int rt D i o w n d M h h0 hn hd, hc], hcn.1, hcM, hcn.2, fun hs => ?_,
      hclose, ht⟩
    simp only [limitDenominator, show ¬ M < 1 by omega, hs, ↓reduceIte] at hc
    cases hc; exact ⟨rfl, rfl⟩
  · simp [limitF, h1]
  · simp [limitF, h1, h2]
  · simp [limitF, h1, h2, limitMsg]
  · simp [limitF, h1, h2, ho2, h3]
  · simp [limitF, h1, h2, ho2, h3, h4]
  · simp [limitF, h1, h2, ho2, h3, h4, newF_frac0 rt D i o4 w4 h0 ho4]
  · intro w4 o4 n d M p0 q0 p1 q1 z e h4 ho4 hn hd hv hr a w5 k w6 t1 w7 t w8 l w9 o9 b w10 yes w11 k1 k2 k3 k4 k5 ho9 k6 k7
    have hl := ldLoopV_eq rt v M w4 hv (d.toNat + 1) (0, 1, 1, 0, n, d)
    rw [hr] at hl
    refine ⟨fun hy => ?_, fun hy u w12 x w13 u' w14 y w15 j1 j2 j3 j4 => ?_⟩
    · subst hy
      simp [limitF, h1, h2, ho2, h3, h4, ho4, hn, hd, hl, ldPick, k1, k2, k3, k4, k5, ho9, k6, k7, newObj, h0, stored]
    · subst hy
      simp [limitF, h1, h2, ho2, h3, h4, ho4, hn, hd, hl, ldPick, k1, k2, k3, k4, k5, ho9, k6, k7, j1, j2, j3, j4,
        newObj, h0, stored]

end

end PyLean.Fractions.Obj
