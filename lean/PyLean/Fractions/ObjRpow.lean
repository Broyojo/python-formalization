import PyLean.Fractions.ObjCmp

/-!
`Fraction.__rpow__(b, a, modulo=None)` (fractions.py:919-933), the reflected `a ** b` with
the Fraction `b` as exponent. Branches in source order: a modulus gives `NotImplemented`; a
non-negative integral `b` gives `a ** b._numerator`, the operand's own `**` (an exact int is
computed); a Rational `a` becomes `Fraction(a.numerator, a.denominator)`, a new Fraction,
raised by `Fraction.__pow__` (exactly for an integral `b`, through floats otherwise);
otherwise `a ** b._numerator` for an integral `b` and `a ** float(b)` for the rest.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- The whole behaviour of `b.__rpow__(a, modulo)` for a Fraction `b` with int slots `n/d`,
`d > 0` (the class invariant). -/
def RpowBody : Prop :=
  ∀ (rt : Rt) (b : Nat) (o : FObj) (w : W) (n d : Int), w.fracs[b]? = some o →
    o.num = .int n → o.den = .int d → 0 < d → (rt.cls 0).abstract = [] →
    (∀ a m, m ≠ .none → rpow rt b a m w = .ok .notImpl w) ∧
    -- `b` a non-negative integer: `a ** b._numerator`
    (d = 1 → 0 ≤ n →
      (∀ a, rpow rt b a .none w = powV rt a (.int n) w) ∧
      (∀ x : Int, rpow rt b (.int x) .none w = .ok (.int (x ^ n.toNat)) w)) ∧
    -- `a` an int: `Fraction(a, 1) ** b`
    (¬(d = 1 ∧ 0 ≤ n) → ∀ x : Int,
      let w1 : W := { w with fracs := w.fracs ++ [({ cls := 0, num := .int x, den := .int 1 } : FObj)] }
      (d = 1 → rpow rt b (.int x) .none w = match Fractions.pow ⟨x, 1⟩ n with
        | .ok r => newObj rt 0 (.int r.num) (.int r.den) w1
        | .error e => .error e w1) ∧
      (d ≠ 1 → rpow rt b (.int x) .none w = match trueDiv x 1, trueDiv n d with
        | .ok fx, .ok fb => rt.binary .pow (.float fx) (.float fb) w1
        | .error e, _ => .error e w1
        | .ok _, .error e => .error e w1)) ∧
    -- `a` not Rational (a float, a str, None, a Decimal, ...): its own `**`
    (∀ a, (∀ w', isRational rt a w' = .ok false w') → ¬(d = 1 ∧ 0 ≤ n) →
      (d = 1 → rpow rt b a .none w = rt.binary .pow a (.int n) w) ∧
      (d ≠ 1 → rpow rt b a .none w = match trueDiv n d with
        | .ok fb => rt.binary .pow a (.float fb) w
        | .error e => .error e w)) ∧
    -- an object: `isinstance(a, numbers.Rational)` first, then its answers in order
    (¬(d = 1 ∧ 0 ≤ n) → ∀ ob,
      (∀ e w1, rt.isRational ob w = .error e w1 → rpow rt b (.obj ob) .none w = .error e w1) ∧
      (∀ w1, rt.isRational ob w = .ok true w1 →
        (∀ e w2, rt.numerator ob w1 = .error e w2 → rpow rt b (.obj ob) .none w = .error e w2) ∧
        (∀ an w2, rt.numerator ob w1 = .ok an w2 →
          (∀ e w3, rt.denominator ob w2 = .error e w3 → rpow rt b (.obj ob) .none w = .error e w3) ∧
          (∀ x y w3, rt.numerator ob w1 = .ok (.int x) w2 → rt.denominator ob w2 = .ok (.int y) w3 →
            (∀ e, Fractions.normalize x y = .error e → rpow rt b (.obj ob) .none w = .error e w3)))) ∧
      (∀ w1 o1 n1 d1, rt.isRational ob w = .ok false w1 → w1.fracs[b]? = some o1 →
        o1.num = .int n1 → o1.den = .int d1 →
        (d1 = 1 → rpow rt b (.obj ob) .none w = rt.binary .pow (.obj ob) (.int n1) w1) ∧
        (d1 ≠ 1 → rpow rt b (.obj ob) .none w = match trueDiv n1 d1 with
          | .ok fb => rt.binary .pow (.obj ob) (.float fb) w1
          | .error e => .error e w1)))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem normalize_int_one (x : Int) : Fractions.normalize x 1 = .ok ⟨x, 1⟩ := by
  simp [Fractions.normalize, pyDiv, Int.gcd_one, Int.fdiv_one, pure, Except.pure]

theorem rpowFirst_false (rt : Rt) (b : Nat) (o : FObj) (w : W) (n d : Int) (h : w.fracs[b]? = some o)
    (hn : o.num = .int n) (hd : o.den = .int d) (hnf : ¬(d = 1 ∧ 0 ≤ n)) :
    rpowFirst rt b w = .ok false w := by
  by_cases hd1 : d = 1
  · have hn0 : ¬ 0 ≤ n := fun h2 => hnf ⟨hd1, h2⟩
    simp [rpowFirst, h, hn, hd, eqV, geV, truthV, hd1, hn0]
  · simp [rpowFirst, h, hd, eqV, truthV, hd1]

theorem rpow_rest (rt : Rt) (b : Nat) (o : FObj) (w : W) (n d : Int) (h : w.fracs[b]? = some o)
    (hn : o.num = .int n) (hd : o.den = .int d) (hnf : ¬(d = 1 ∧ 0 ≤ n)) (a : Val) :
    rpow rt b a .none w = rpowRest rt b a w := by
  simp [rpow, rpowFirst_false rt b o w n d h hn hd hnf]

theorem rpowBody_proven : RpowBody := by
  intro rt b o w n d h hn hd hd0 h0
  have hlt : b < w.fracs.length := by
    rcases Nat.lt_or_ge b w.fracs.length with hl | hl
    · exact hl
    · simp [List.getElem?_eq_none hl] at h
  refine ⟨fun a m hm => ?_, fun h1 h2 => ⟨fun a => ?_, fun x => ?_⟩, fun hnf x => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun a ha hnf => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun hnf ob => ⟨fun e w1 h1 => ?_, fun w1 h1 => ?_, ?_⟩⟩
  · simp [rpow, hm]
  · simp [rpow, rpowFirst, h, hn, hd, eqV, geV, truthV, h1, h2]
  · simp [rpow, rpowFirst, h, hn, hd, eqV, geV, truthV, h1, h2, powV]
  · -- `Fraction(x, 1) ** b` with `b` integral and negative
    have hn0 : ¬ 0 ≤ n := fun h2 => hnf ⟨h1, h2⟩
    have ha' : (w.fracs ++ [({ cls := 0, num := .int x, den := .int 1 } : FObj)])[b]? = some o := by
      rw [List.getElem?_append_left hlt]; exact h
    rcases hp : Fractions.pow ⟨x, 1⟩ n with e | r
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, h, hn, hd, eqV, truthV, h1, hn0, isRational, numeratorOf, denominatorOf, ctorPair,
        liftPy, normalize_int_one, newObj, h0, fracPow, ha', hp]
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, h, hn, hd, eqV, truthV, h1, hn0, isRational, numeratorOf, denominatorOf, ctorPair,
        liftPy, normalize_int_one, newObj, h0, fracPow, ha', hp]
  · have ha' : (w.fracs ++ [({ cls := 0, num := .int x, den := .int 1 } : FObj)])[b]? = some o := by
      rw [List.getElem?_append_left hlt]; exact h
    rcases h3 : trueDiv x 1 with e | fx <;> rcases h4 : trueDiv n d with e' | fb <;>
      simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, h, hn, hd, eqV, truthV, h1, isRational, numeratorOf, denominatorOf, ctorPair,
        liftPy, normalize_int_one, newObj, h0, fracPow, ha', floatF, toIntV, h3, h4]
  · have hn0 : ¬ 0 ≤ n := fun h2 => hnf ⟨h1, h2⟩
    have hp : powV rt a (.int n) = rt.binary .pow a (.int n) := by
      cases a <;> simp [powV, hn0] <;> simp [isRational] at ha <;> exact absurd (ha w) (by simp)
    have hr : isRational rt a = pure false := by funext w'; exact ha w'
    simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, h, hn, hd, eqV, truthV, h1, hr, hp]
  · have hp : ∀ fb, powV rt a (.float fb) = rt.binary .pow a (.float fb) := by
      intro fb; cases a <;> simp [powV] <;> simp [isRational] at ha <;> exact absurd (ha w) (by simp)
    have hr : isRational rt a = pure false := by funext w'; exact ha w'
    rcases h4 : trueDiv n d with e | fb <;>
      simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, h, hn, hd, eqV, truthV, h1, hr, hp, floatF, toIntV, liftPy, h4]
  · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1]
  · refine ⟨fun e w2 h2 => ?_, fun an w2 h2 => ⟨fun e w3 h3 => ?_, fun x y w3 h2' h3 e he => ?_⟩⟩
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1, numeratorOf, h2]
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1, numeratorOf, h2, denominatorOf, h3]
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1, numeratorOf, h2', denominatorOf, h3,
        ctorPair, liftPy, he]
  · intro w1 o1 n1 d1 h1 ho1 hn1 hd1
    refine ⟨fun hd1' => ?_, fun hd1' => ?_⟩
    · simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1, ho1, hn1, hd1, hd1', powV, eqV, truthV]
    · rcases h4 : trueDiv n1 d1 with e | fb <;>
        simp [rpow_rest rt b o w n d h hn hd hnf, rpowRest, isRational, h1, ho1, hn1, hd1, hd1', powV, eqV, truthV, floatF,
          toIntV, liftPy, h4]

end

end PyLean.Fractions.Obj
