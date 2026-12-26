import PyLean.Fractions.ObjMore

/-!
`Fraction.as_integer_ratio` (fractions.py:377-382) and `Fraction.__int__` (:947-952) on the
slots as stored.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `self.as_integer_ratio()` is the 2-tuple of the two slots, the objects as they were stored
(not reduced, not converted to ints), and nothing changes. So for a Fraction made by
`from_number` from a Rational, it is what `numerator` and `denominator` answered. -/
def AsIntegerRatioBody : Prop :=
  (∀ (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → asIntegerRatioF i w = .ok (.pair o.num o.den) w) ∧
  (∀ (rt : Rt) (D : DecTwin) (c ob : Nat) (w w1 w2 w3 : W) (n d : Val), (rt.cls c).abstract = [] →
    rt.isRational ob w = .ok true w1 → rt.numerator ob w1 = .ok n w2 → rt.denominator ob w2 = .ok d w3 →
    ∃ i w4, fromNumber rt D c (.obj ob) w = .ok (.frac i) w4 ∧ asIntegerRatioF i w4 = .ok (.pair n d) w4)

/-- `a.__int__(_index)` for every callable `_index`, `operator.index` by default.

* Int slots `n`, `d`: `_index` is given the quotient rounded toward zero (`Int.tdiv` for
  `d > 0`; `-(-n // d)` or `n // d` as written for any `d ≠ 0`), and its result or exception is
  the method's; `d = 0` is the `ZeroDivisionError` of `//`.
* Any slots: `numerator < 0`, its truth value, `//` (and the two negations in the negative
  branch) and `_index` run in this order, `self`'s slots read again after each, each exception
  propagating.
* `operator.index` gives an int back, refuses a float, and otherwise is the object's own. -/
def IntBody : Prop :=
  (∀ (rt : Rt) (index : Val → M Val) (i : Nat) (o : FObj) (w : W) (n d : Int),
    w.fracs[i]? = some o → o.num = .int n → o.den = .int d →
    (d ≠ 0 → intF rt i index w = index (.int (if n < 0 then -((-n).fdiv d) else n.fdiv d)) w) ∧
    (0 < d → intF rt i index w = index (.int (n.tdiv d)) w ∧
      intF rt i (indexV rt) w = .ok (.int (n.tdiv d)) w) ∧
    (d = 0 → intF rt i index w = .error (.zeroDivisionError "division by zero") w)) ∧
  (∀ (rt : Rt) (index : Val → M Val) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o →
    (∀ e w1, cmpV rt .lt o.num (.int 0) w = .error e w1 → intF rt i index w = .error e w1) ∧
    (∀ r w1, cmpV rt .lt o.num (.int 0) w = .ok r w1 →
      (∀ e w2, truthV rt r w1 = .error e w2 → intF rt i index w = .error e w2) ∧
      (∀ w2 o2, truthV rt r w1 = .ok false w2 → w2.fracs[i]? = some o2 →
        (∀ e w3, floordivV rt o2.num o2.den w2 = .error e w3 → intF rt i index w = .error e w3) ∧
        (∀ q w3, floordivV rt o2.num o2.den w2 = .ok q w3 → intF rt i index w = index q w3)) ∧
      (∀ w2 o2, truthV rt r w1 = .ok true w2 → w2.fracs[i]? = some o2 →
        (∀ e w3, negV rt o2.num w2 = .error e w3 → intF rt i index w = .error e w3) ∧
        (∀ m w3 o3, negV rt o2.num w2 = .ok m w3 → w3.fracs[i]? = some o3 →
          (∀ e w4, floordivV rt m o3.den w3 = .error e w4 → intF rt i index w = .error e w4) ∧
          (∀ q w4, floordivV rt m o3.den w3 = .ok q w4 →
            (∀ e w5, negV rt q w4 = .error e w5 → intF rt i index w = .error e w5) ∧
            (∀ q' w5, negV rt q w4 = .ok q' w5 → intF rt i index w = index q' w5)))))) ∧
  (∀ (rt : Rt) (w : W), (∀ n, indexV rt (.int n) w = .ok (.int n) w) ∧
    (∀ x, indexV rt (.float x) w =
      .error (.typeError "'float' object cannot be interpreted as an integer") w) ∧
    (∀ ob, indexV rt (.obj ob) w = rt.unary .index (.obj ob) w))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem asIntegerRatioBody_proven : AsIntegerRatioBody := by
  refine ⟨fun i o w h => by simp [asIntegerRatioF, h], ?_⟩
  intro rt D c ob w w1 w2 w3 n d ha h1 h2 h3
  refine ⟨w3.fracs.length, _, by
    simp [fromNumber, isRational, h1, numeratorOf, h2, denominatorOf, h3, newObj, ha]; rfl, ?_⟩
  simp [asIntegerRatioF]

theorem tdiv_eq_branches (n d : Int) (hd : 0 < d) :
    (if n < 0 then -((-n).fdiv d) else n.fdiv d) = n.tdiv d := by
  split
  · rename_i h
    rw [Int.fdiv_eq_tdiv_of_nonneg (by omega) (by omega), Int.neg_tdiv, Int.neg_neg]
  · rw [Int.fdiv_eq_tdiv_of_nonneg (by omega) (by omega)]

theorem intF_int (rt : Rt) (index : Val → M Val) (i : Nat) (o : FObj) (w : W) (n d : Int)
    (h : w.fracs[i]? = some o) (hn : o.num = .int n) (hd : o.den = .int d) (h0 : d ≠ 0) :
    intF rt i index w = index (.int (if n < 0 then -((-n).fdiv d) else n.fdiv d)) w := by
  by_cases hneg : n < 0 <;>
    simp [intF, h, hn, hd, cmpV, Op.int, truthV, hneg, negV, floordivV, h0, pyDiv]

theorem intBody_proven : IntBody := by
  refine ⟨fun rt index i o w n d h hn hd => ⟨fun h0 => intF_int rt index i o w n d h hn hd h0,
    fun h0 => ⟨?_, ?_⟩, fun h0 => ?_⟩, fun rt index i o w h => ?_,
    fun rt w => ⟨fun n => rfl, fun x => rfl, fun ob => rfl⟩⟩
  · rw [intF_int rt index i o w n d h hn hd (by omega), tdiv_eq_branches n d h0]
  · rw [intF_int rt _ i o w n d h hn hd (by omega), tdiv_eq_branches n d h0]; rfl
  · by_cases hneg : n < 0 <;>
      simp [intF, h, hn, hd, cmpV, Op.int, truthV, hneg, negV, floordivV, h0, intDivZeroMsg]
  · refine ⟨fun e w1 h1 => by simp [intF, h, h1], fun r w1 h1 => ⟨fun e w2 h2 => by simp [intF, h, h1, h2],
      fun w2 o2 h2 ho2 => ⟨fun e w3 h3 => by simp [intF, h, h1, h2, ho2, h3],
        fun q w3 h3 => by simp [intF, h, h1, h2, ho2, h3]⟩,
      fun w2 o2 h2 ho2 => ⟨fun e w3 h3 => by simp [intF, h, h1, h2, ho2, h3],
        fun m w3 o3 h3 ho3 => ⟨fun e w4 h4 => by simp [intF, h, h1, h2, ho2, h3, ho3, h4],
          fun q w4 h4 => ⟨fun e w5 h5 => by simp [intF, h, h1, h2, ho2, h3, ho3, h4, h5],
            fun q' w5 h5 => by simp [intF, h, h1, h2, ho2, h3, ho3, h4, h5]⟩⟩⟩⟩⟩

end

end PyLean.Fractions.Obj
