import PyLean.Fractions.ObjNew
import PyLean.Fractions.Limit

/-!
`Fraction.limit_denominator(max_denominator=1000000)` (fractions.py:384-439) on objects: the
default, the bound compared by its own operators, and the new `Fraction` that comes back.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- The loop state `(p0, q0, p1, q1, n, d)`. -/
abbrev LdState := Int × Int × Int × Int × Int × Int

/-- `LoopEnds rt v st w r`: from the state `st` and the interpreter state `w`, the loop
fractions.py:423-429 with bound `v` ends with `r`, the state at the `break` or an exception. One
rule for each way a round can go; with `a = n // d` and `q2 = q0 + a * q1` it is `d = 0`, or
`q2 > v` raises, or its truth value raises, or it is true, or it is false and the next round
starts from `(p1, q1, p0 + a * p1, q2, d, n - a * d)`. The bound is asked again in every round and
may answer as it likes. -/
inductive LoopEnds (rt : Rt) (v : Val) : LdState → W → EStateM.Result PyExc W LdState → Prop
  | zero {p0 q0 p1 q1 n w} :
    LoopEnds rt v (p0, q0, p1, q1, n, 0) w (.error (.zeroDivisionError "division by zero") w)
  | cmpRaises {p0 q0 p1 q1 n d w e w1} (hd : d ≠ 0)
    (h : cmpV rt .gt (.int (q0 + n.fdiv d * q1)) v w = .error e w1) :
    LoopEnds rt v (p0, q0, p1, q1, n, d) w (.error e w1)
  | truthRaises {p0 q0 p1 q1 n d w b w1 e w2} (hd : d ≠ 0)
    (h : cmpV rt .gt (.int (q0 + n.fdiv d * q1)) v w = .ok b w1) (h2 : truthV rt b w1 = .error e w2) :
    LoopEnds rt v (p0, q0, p1, q1, n, d) w (.error e w2)
  | stop {p0 q0 p1 q1 n d w b w1 w2} (hd : d ≠ 0)
    (h : cmpV rt .gt (.int (q0 + n.fdiv d * q1)) v w = .ok b w1) (h2 : truthV rt b w1 = .ok true w2) :
    LoopEnds rt v (p0, q0, p1, q1, n, d) w (.ok (p0, q0, p1, q1, n, d) w2)
  | next {p0 q0 p1 q1 n d w b w1 w2 r} (hd : d ≠ 0)
    (h : cmpV rt .gt (.int (q0 + n.fdiv d * q1)) v w = .ok b w1) (h2 : truthV rt b w1 = .ok false w2)
    (h3 : LoopEnds rt v (p1, q1, p0 + n.fdiv d * p1, q0 + n.fdiv d * q1, d, n - n.fdiv d * d) w2 r) :
    LoopEnds rt v (p0, q0, p1, q1, n, d) w r

/-- The rules leave one result. -/
theorem LoopEnds.unique {rt : Rt} {v : Val} {st : LdState} {w : W} {r r' : EStateM.Result PyExc W LdState}
    (h : LoopEnds rt v st w r) (h' : LoopEnds rt v st w r') : r = r' := by
  induction h with
  | zero => cases h' with
    | zero => rfl
    | cmpRaises hd => exact absurd rfl hd
    | truthRaises hd => exact absurd rfl hd
    | stop hd => exact absurd rfl hd
    | next hd => exact absurd rfl hd
  | cmpRaises hd h => cases h' with
    | zero => exact absurd rfl hd
    | cmpRaises _ k => rw [h] at k; cases k; rfl
    | truthRaises _ k => rw [h] at k; cases k
    | stop _ k => rw [h] at k; cases k
    | next _ k => rw [h] at k; cases k
  | truthRaises hd h h2 => cases h' with
    | zero => exact absurd rfl hd
    | cmpRaises _ k => rw [h] at k; cases k
    | truthRaises _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2; rfl
    | stop _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
    | next _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
  | stop hd h h2 => cases h' with
    | zero => exact absurd rfl hd
    | cmpRaises _ k => rw [h] at k; cases k
    | truthRaises _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
    | stop _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2; rfl
    | next _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
  | next hd h h2 _ ih => cases h' with
    | zero => exact absurd rfl hd
    | cmpRaises _ k => rw [h] at k; cases k
    | truthRaises _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
    | stop _ k k2 => rw [h] at k; cases k; rw [h2] at k2; cases k2
    | next _ k k2 k3 => rw [h] at k; cases k; rw [h2] at k2; cases k2; exact ih k3

/-- fractions.py:430-439 after the loop ended in `(p0, q0, p1, q1, _, e)`, with the operators of the
bound `v` and of what they return: `k = (v - q0) // q1`, then `2*e*(q0 + k*q1) <=
self._denominator` and its truth value; the slots of the new `Fraction` are `p1`, `q1` when it is
true and `p0 + k*p1`, `q0 + k*q1` when it is false. -/
def PickInto (rt : Rt) (i : Nat) (v : Val) (p0 q0 p1 q1 e : Int) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  After (subV rt v (.int q0) w) R fun a w1 => After (floordivV rt a (.int q1) w1) R fun k w2 =>
  After (mulV rt k (.int q1) w2) R fun t w3 => After (addV rt (.int q0) t w3) R fun t w4 =>
  After (mulV rt (.int (2 * e)) t w4) R fun l w5 => ∀ o, w5.fracs[i]? = some o →
  After (cmpV rt .le l o.den w5) R fun b w6 => After (truthV rt b w6) R fun yes w7 =>
    (yes = true → R = stored 0 (.int p1) (.int q1) w7) ∧
    (yes = false → After (mulV rt k (.int p1) w7) R fun u w8 => After (addV rt (.int p0) u w8) R fun x w9 =>
      After (mulV rt k (.int q1) w9) R fun u w10 => After (addV rt (.int q0) u w10) R fun y w11 =>
        R = stored 0 x y w11)

/-- `self.limit_denominator(max_denominator)`.

For `self = n/d` in lowest terms (the class invariant) and an int bound `M`: `M < 1` is the
`ValueError`; otherwise the result is a new object of class `Fraction`, also when `self` is
returned unchanged in value or is a subclass instance, whose int slots `r/s` are in lowest terms
with `1 <= s <= M`, no fraction with a denominator up to `M` is strictly closer to `self`, and
any other one exactly as close has a larger denominator, or both are integers and `r` is the
floor of `self`.

For any bound `v` (an int, a float, a Fraction, an object): `v < 1` is asked first and
`self._denominator <= v` next, each exception propagating; when the latter is true the result
is a new `Fraction` with `self`'s slots. When it is false and those slots are ints `n`, `d`, the
loop runs from `(0, 1, 1, 0, n, d)` (`LoopEnds`); its exception propagates, and from the state
it breaks in the result is `PickInto`'s.

A NaN answers `False` to every comparison, so both guards let it pass, the loop never breaks, and
the result is the `ZeroDivisionError` of `n // d`. -/
def LimitIs (f : Rt → DecTwin → Nat → Val → M Val) : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → (rt.cls 0).abstract = [] →
    (∀ n d : Int, o.num = .int n → o.den = .int d → 0 < d → Int.gcd n d = 1 → ∀ M : Int,
      (M < 1 → f rt D i (.int M) w =
        .error (.valueError "max_denominator should be at least 1") w) ∧
      (1 ≤ M → ∃ r s : Int, f rt D i (.int M) w = stored 0 (.int r) (.int s) w ∧
        0 < s ∧ s ≤ M ∧ Int.gcd r s = 1 ∧ (d ≤ M → r = n ∧ s = d) ∧
        (∀ r' s' : Int, 1 ≤ s' → s' ≤ M → iabs (r * d - s * n) * s' ≤ iabs (r' * d - s' * n) * s) ∧
        (∀ r' s' : Int, 1 ≤ s' → s' ≤ M → Int.gcd r' s' = 1 →
          iabs (r' * d - s' * n) * s = iabs (r * d - s * n) * s' →
          (r' = r ∧ s' = s) ∨ s < s' ∨ (s = 1 ∧ s' = 1 ∧ r = n / d ∧ r' = r + 1)))) ∧
    (∀ v : Val,
      After (cmpV rt .lt v (.int 1) w) (f rt D i v w) fun r w1 => After (truthV rt r w1) (f rt D i v w) fun low w2 =>
        (low = true → f rt D i v w = .error (.valueError "max_denominator should be at least 1") w2) ∧
        (low = false → ∀ o2, w2.fracs[i]? = some o2 →
          After (cmpV rt .le o2.den v w2) (f rt D i v w) fun r w3 =>
          After (truthV rt r w3) (f rt D i v w) fun fits w4 => ∀ o4, w4.fracs[i]? = some o4 →
            (fits = true → f rt D i v w = stored 0 o4.num o4.den w4) ∧
            (fits = false → ∀ n d : Int, o4.num = .int n → o4.den = .int d →
              ∃ r, LoopEnds rt v (0, 1, 1, 0, n, d) w4 r ∧
                (∀ e w5, r = .error e w5 → f rt D i v w = .error e w5) ∧
                (∀ p0 q0 p1 q1 z e w5, r = .ok (p0, q0, p1, q1, z, e) w5 →
                  PickInto rt i v p0 q0 p1 q1 e w5 (f rt D i v w))))) ∧
    (∀ x : F64, x.isNaN = true → ∀ n d : Int, o.num = .int n → o.den = .int d →
      f rt D i (.float x) w = .error (.zeroDivisionError "division by zero") w)

/-- `Fraction.limit_denominator`; the default bound is 1000000. -/
def LimitBody : Prop :=
  LimitIs @limitF ∧
  ∀ (rt : Rt) (D : DecTwin) (i : Nat), limitF rt D i = limitF rt D i (.int 1000000)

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

/-- `d` gets closer to zero in every round. -/
theorem round_decreases (n d : Int) (hd : d ≠ 0) : (n - n.fdiv d * d).natAbs < d.natAbs := by
  have e : n - n.fdiv d * d = n.fmod d := by
    have := Int.mul_fdiv_add_fmod n d
    rw [Int.mul_comm] at this; omega
  rw [e]
  rcases Int.lt_or_gt_of_ne hd with h | h
  · have h1 := Int.fmod_nonneg_of_pos (-n) (show 0 < -d by omega)
    have h2 := Int.fmod_lt_of_pos (-n) (show 0 < -d by omega)
    rw [Int.neg_fmod_neg] at h1 h2; omega
  · have h1 := Int.fmod_nonneg_of_pos n h
    have h2 := Int.fmod_lt_of_pos n h
    omega

theorem ldLoopV_ends (rt : Rt) (v : Val) : ∀ (fuel : Nat) (p0 q0 p1 q1 n d : Int) (w : W), d.natAbs < fuel →
    LoopEnds rt v (p0, q0, p1, q1, n, d) w (ldLoopV rt v fuel (p0, q0, p1, q1, n, d) w) := by
  intro fuel
  induction fuel with
  | zero => intro p0 q0 p1 q1 n d w h; omega
  | succ fuel ih =>
    intro p0 q0 p1 q1 n d w h
    by_cases hd : d = 0
    · subst hd
      have : ldLoopV rt v (fuel + 1) (p0, q0, p1, q1, n, 0) w = .error (.zeroDivisionError "division by zero") w := by
        simp [ldLoopV, intDivZeroMsg]
      rw [this]; exact .zero
    · rcases h1 : cmpV rt .gt (.int (q0 + n.fdiv d * q1)) v w with ⟨b, w1⟩ | ⟨e, w1⟩
      · rcases h2 : truthV rt b w1 with ⟨z, w2⟩ | ⟨e, w2⟩
        · cases z
          · have hr : ldLoopV rt v (fuel + 1) (p0, q0, p1, q1, n, d) w = ldLoopV rt v fuel
                (p1, q1, p0 + n.fdiv d * p1, q0 + n.fdiv d * q1, d, n - n.fdiv d * d) w2 := by
              simp [ldLoopV, hd, pyDiv, h1, h2]
            rw [hr]
            exact .next hd h1 h2 (ih _ _ _ _ _ _ _ (by have := round_decreases n d hd; omega))
          · have hr : ldLoopV rt v (fuel + 1) (p0, q0, p1, q1, n, d) w = .ok (p0, q0, p1, q1, n, d) w2 := by
              simp [ldLoopV, hd, pyDiv, h1, h2]
            rw [hr]; exact .stop hd h1 h2
        · have hr : ldLoopV rt v (fuel + 1) (p0, q0, p1, q1, n, d) w = .error e w2 := by
            simp [ldLoopV, hd, pyDiv, h1, h2]
          rw [hr]; exact .truthRaises hd h1 h2
      · have hr : ldLoopV rt v (fuel + 1) (p0, q0, p1, q1, n, d) w = .error e w1 := by
          simp [ldLoopV, hd, pyDiv, h1]
        rw [hr]; exact .cmpRaises hd h1

theorem ldLoopV_nan (rt : Rt) (x : F64) (hx : x.isNaN = true) (w : W) : ∀ (fuel : Nat) (p0 q0 p1 q1 n d : Int),
    d.natAbs < fuel → ldLoopV rt (.float x) fuel (p0, q0, p1, q1, n, d) w =
      .error (.zeroDivisionError "division by zero") w := by
  intro fuel
  induction fuel with
  | zero => intro p0 q0 p1 q1 n d h; omega
  | succ fuel ih =>
    intro p0 q0 p1 q1 n d h
    by_cases hd : d = 0
    · simp [ldLoopV, hd, intDivZeroMsg]
    · have := ih p1 q1 (p0 + n.fdiv d * p1) (q0 + n.fdiv d * q1) d (n - n.fdiv d * d)
        (by have := round_decreases n d hd; omega)
      simp [ldLoopV, hd, pyDiv, cmpV, Op.intFloat, hx, truthV, this]

theorem ldPick_into (rt : Rt) (i : Nat) (v : Val) (p0 q0 p1 q1 z e : Int) (w : W) (h0 : (rt.cls 0).abstract = []) :
    PickInto rt i v p0 q0 p1 q1 e w (ldPick rt i v (p0, q0, p1, q1, z, e) w) := by
  refine ⟨fun e w1 h1 => ?_, fun a w1 h1 => ⟨fun e w2 h2 => ?_, fun k w2 h2 => ⟨fun e w3 h3 => ?_, fun t w3 h3 =>
    ⟨fun e w4 h4 => ?_, fun t' w4 h4 => ⟨fun e w5 h5 => ?_, fun l w5 h5 o ho => ⟨fun e w6 h6 => ?_, fun b w6 h6 =>
      ⟨fun e w7 h7 => ?_, fun y w7 h7 => ⟨fun hy => ?_, fun hy => ⟨fun e w8 h8 => ?_, fun u w8 h8 =>
        ⟨fun e w9 h9 => ?_, fun x w9 h9 => ⟨fun e w10 h10 => ?_, fun u' w10 h10 => ⟨fun e w11 h11 => ?_,
          fun y w11 h11 => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [ldPick, h1]
  · simp [ldPick, h1, h2]
  · simp [ldPick, h1, h2, h3]
  · simp [ldPick, h1, h2, h3, h4]
  · simp [ldPick, h1, h2, h3, h4, h5]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7]
  all_goals subst hy
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, newObj, h0, stored]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, h8]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, h8, h9]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, h8, h9, h10]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, h8, h9, h10, h11]
  · simp [ldPick, h1, h2, h3, h4, h5, ho, h6, h7, h8, h9, h10, h11, newObj, h0, stored]

theorem limitF_int (rt : Rt) (D : DecTwin) (i : Nat) (o : FObj) (w : W) (n d M : Int) (hd0 : 0 < d)
    (h : w.fracs[i]? = some o) (h0 : (rt.cls 0).abstract = []) (hn : o.num = .int n) (hd : o.den = .int d) :
    limitF rt D i (.int M) w = match limitDenominator ⟨n, d⟩ M with
      | .ok r => stored 0 (.int r.num) (.int r.den) w
      | .error e => .error e w := by
  have hnat : d.natAbs = d.toNat := by omega
  by_cases hM : M < 1
  · simp [limitF, cmpV, Op.int, truthV, hM, limitDenominator, limitMsg, Except.bind, MonadExcept.throw]
  by_cases hs : d ≤ M
  · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hs, limitDenominator, newF_frac0 rt D i o w h0 h, hn, Except.pure]
  have hl := ldLoopV_eq rt (.int M) M w (int_bound rt M w) (d.toNat + 1) (0, 1, 1, 0, n, d)
  rcases hr : ldLoop M (d.toNat + 1) (0, 1, 1, 0, n, d) with e | ⟨p0, q0, p1, q1, z, e⟩
  · rw [hr] at hl
    simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hnat, hl, limitDenominator, hr, Except.bind]
  · rw [hr] at hl
    by_cases hq : q1 = 0
    · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hnat, hl, limitDenominator, hr, Except.bind, ldPick,
        subV, floordivV, hq, MonadExcept.throw]
    · by_cases hc : 2 * e * (q0 + pyDiv (M - q0) q1 * q1) ≤ d
      · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hnat, hl, limitDenominator, hr, Except.bind, ldPick,
          subV, floordivV, hq, mulV, addV, hc, newObj, h0, stored, Except.pure]
      · simp [limitF, cmpV, Op.int, truthV, hM, h, hd, hn, hs, hnat, hl, limitDenominator, hr, Except.bind, ldPick,
          subV, floordivV, hq, mulV, addV, hc, newObj, h0, stored, Except.pure]

theorem limitIs_proven : LimitIs @limitF := by
  intro rt D i o w h h0
  refine ⟨fun n d hn hd hd0 hg M => ⟨fun hM => ?_, fun hM => ?_⟩, fun v => ⟨fun e w1 h1 => ?_, fun r w1 h1 =>
    ⟨fun e w2 h2 => ?_, fun low w2 h2 => ⟨fun hl => ?_, fun hl o2 ho2 => ⟨fun e w3 h3 => ?_, fun r' w3 h3 =>
      ⟨fun e w4 h4 => ?_, fun fits w4 h4 o4 ho4 => ⟨fun hf => ?_, fun hf n d hn hd => ?_⟩⟩⟩⟩⟩⟩, fun x hx n d hn hd => ?_⟩
  · simp [limitF, cmpV, Op.int, truthV, hM, limitMsg]
  · have hx : (⟨n, d⟩ : Frac).Normal := ⟨hd0, hg⟩
    obtain ⟨c, hc, hcn, hcM, hclose⟩ := (limitDenominatorClosest_proven ⟨n, d⟩ hx M).2 hM
    have ht := limitDenominatorTie_proven ⟨n, d⟩ hx M hM c hc
    refine ⟨c.num, c.den, by rw [limitF_int rt D i o w n d M hd0 h h0 hn hd, hc], hcn.1, hcM, hcn.2, fun hs => ?_,
      hclose, ht⟩
    simp only [limitDenominator, show ¬ M < 1 by omega, hs, ↓reduceIte] at hc
    cases hc; exact ⟨rfl, rfl⟩
  · simp [limitF, h1]
  · simp [limitF, h1, h2]
  all_goals try subst hl
  · simp [limitF, h1, h2, limitMsg]
  · simp [limitF, h1, h2, ho2, h3]
  · simp [limitF, h1, h2, ho2, h3, h4]
  all_goals try subst hf
  · simp [limitF, h1, h2, ho2, h3, h4, newF_frac0 rt D i o4 w4 h0 ho4]
  · refine ⟨_, ldLoopV_ends rt v (d.natAbs + 1) 0 1 1 0 n d w4 (by omega), fun e w5 h5 => ?_,
      fun p0 q0 p1 q1 z e w5 h5 => ?_⟩
    · simp [limitF, h1, h2, ho2, h3, h4, ho4, hn, hd, h5]
    · have := ldPick_into rt i v p0 q0 p1 q1 z e w5 h0
      simpa [limitF, h1, h2, ho2, h3, h4, ho4, hn, hd, h5] using this
  · have := ldLoopV_nan rt x hx w (d.natAbs + 1) 0 1 1 0 n d (by omega)
    simp [limitF, cmpV, Op.intFloat, hx, truthV, h, hn, hd, this]

theorem limitBody_proven : LimitBody := ⟨limitIs_proven, fun _ _ _ => rfl⟩

end

end PyLean.Fractions.Obj
