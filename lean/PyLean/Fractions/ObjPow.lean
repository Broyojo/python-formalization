import PyLean.Fractions.ObjNew

/-!
The whole behaviour of `Fraction.__pow__(a, b, modulo=None)` (fractions.py:885-917).
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `Fraction(n, d) ** p` for ints: `n**p / d**p` for `p >= 0`; for `p < 0`, with `k = -p`,
`d**k / n**k` for `n > 0` and `(-d)**k / (-n)**k` for `n < 0` (so a positive denominator stays
positive), and for `n = 0` the `ZeroDivisionError` whose text shows `d**k` (or the 4300-digit
`ValueError` raised while building it). The result is a new `Fraction`, stored without
reduction. -/
def powIntR (rt : Rt) (n d p : Int) (w : W) : EStateM.Result PyExc W Val :=
  let k := p.natAbs
  if 0 ≤ p then newObj rt 0 (.int (n ^ k)) (.int (d ^ k)) w
  else if 0 < n then newObj rt 0 (.int (d ^ k)) (.int (n ^ k)) w
  else if n = 0 then
    if numDigits (d ^ k).natAbs > maxStrDigits then .error (.valueError limitToStrMsg) w
    else .error (.zeroDivisionError (String.ofList ("Fraction(".toList ++ decStr (d ^ k) ++ ", 0)".toList))) w
  else newObj rt 0 (.int ((-d) ^ k)) (.int ((-n) ^ k)) w

/-- `float(a) ** y` for a Fraction with int slots `n`, `d`: `int / int` true division
(`OverflowError` when it is too large, `ZeroDivisionError` for `d = 0`), then the float's `**`. -/
def floatPowR (rt : Rt) (n d : Int) (y : Val) (w : W) : EStateM.Result PyExc W Val :=
  match trueDiv n d with
  | .ok x => rt.binary .pow (.float x) y w
  | .error e => .error e w

/-- `a.__pow__(b, modulo)` for a Fraction `a` with int slots `n`, `d`.

A modulus gives `NotImplemented`. A Rational exponent with denominator 1 is an exact power
(`powIntR`, whose slots are again in lowest terms with a positive denominator when `n`, `d`
are, and have the value `(n/d)**p`); any other Rational exponent is `float(a) ** float(b)`; a
float or complex exponent is `float(a) ** b`; anything else is `NotImplemented`. An object is
asked `isinstance(b, numbers.Rational)`, `denominator`, `== 1`, `numerator`, or `isinstance`
against `float` and `complex`, in this order, each exception propagating and `a`'s slots read
afterwards. -/
def PowBody : Prop :=
  (∀ (rt : Rt) (a : Nat) (o : FObj) (w : W) (n d : Int), w.fracs[a]? = some o → o.num = .int n → o.den = .int d →
    (∀ b m, m ≠ .none → powF rt a b m w = .ok .notImpl w) ∧
    (∀ p : Int, powF rt a (.int p) .none w = powIntR rt n d p w) ∧
    (∀ b : Bool, powF rt a (.bool b) .none w = powIntR rt n d (if b then 1 else 0) w) ∧
    (∀ j o' p q, w.fracs[j]? = some o' → o'.num = .int p → o'.den = .int q →
      powF rt a (.frac j) .none w = if q = 1 then powIntR rt n d p w
        else match trueDiv n d with
          | .error e => .error e w
          | .ok x => match trueDiv p q with
            | .error e => .error e w
            | .ok y => rt.binary .pow (.float x) (.float y) w) ∧
    (∀ x : F64, powF rt a (.float x) .none w = floatPowR rt n d (.float x) w) ∧
    (∀ re im : F64, powF rt a (.complex re im) .none w = floatPowR rt n d (.complex re im) w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → powF rt a v .none w = .ok .notImpl w)) ∧
  (∀ (rt : Rt) (a ob : Nat) (w : W),
    (∀ e w1, rt.isRational ob w = .error e w1 → powF rt a (.obj ob) .none w = .error e w1) ∧
    (∀ w1, rt.isRational ob w = .ok true w1 →
      (∀ e w2, rt.denominator ob w1 = .error e w2 → powF rt a (.obj ob) .none w = .error e w2) ∧
      (∀ bd w2, rt.denominator ob w1 = .ok bd w2 →
        (∀ e w3, eqV rt bd (.int 1) w2 = .error e w3 → powF rt a (.obj ob) .none w = .error e w3) ∧
        (∀ r w3, eqV rt bd (.int 1) w2 = .ok r w3 →
          (∀ e w4, truthV rt r w3 = .error e w4 → powF rt a (.obj ob) .none w = .error e w4) ∧
          (∀ w4, truthV rt r w3 = .ok true w4 →
            (∀ e w5, rt.numerator ob w4 = .error e w5 → powF rt a (.obj ob) .none w = .error e w5) ∧
            (∀ p w5 o5 n d, rt.numerator ob w4 = .ok (.int p) w5 → w5.fracs[a]? = some o5 →
              o5.num = .int n → o5.den = .int d → powF rt a (.obj ob) .none w = powIntR rt n d p w5)) ∧
          (∀ w4 o4 n d, truthV rt r w3 = .ok false w4 → w4.fracs[a]? = some o4 →
              o4.num = .int n → o4.den = .int d →
            (∀ e, trueDiv n d = .error e → powF rt a (.obj ob) .none w = .error e w4) ∧
            (∀ x, trueDiv n d = .ok x →
              (∀ e w5, rt.toFloat (.obj ob) w4 = .error e w5 → powF rt a (.obj ob) .none w = .error e w5) ∧
              (∀ y w5, rt.toFloat (.obj ob) w4 = .ok y w5 →
                powF rt a (.obj ob) .none w = rt.binary .pow (.float x) (.float y) w5)))))) ∧
    (∀ w1, rt.isRational ob w = .ok false w1 →
      (∀ e w2, rt.floatOf ob w1 = .error e w2 → powF rt a (.obj ob) .none w = .error e w2) ∧
      (∀ x w2 o2 n d, rt.floatOf ob w1 = .ok (some x) w2 → w2.fracs[a]? = some o2 →
        o2.num = .int n → o2.den = .int d → powF rt a (.obj ob) .none w = floatPowR rt n d (.obj ob) w2) ∧
      (∀ w2, rt.floatOf ob w1 = .ok none w2 →
        (∀ e w3, rt.isComplexTy ob w2 = .error e w3 → powF rt a (.obj ob) .none w = .error e w3) ∧
        (∀ w3, rt.isComplexTy ob w2 = .ok false w3 → powF rt a (.obj ob) .none w = .ok .notImpl w3) ∧
        (∀ w3 o3 n d, rt.isComplexTy ob w2 = .ok true w3 → w3.fracs[a]? = some o3 →
          o3.num = .int n → o3.den = .int d →
          powF rt a (.obj ob) .none w = floatPowR rt n d (.obj ob) w3)))) ∧
  -- the exact power: lowest terms, positive denominator, value `(n/d)**p`
  (∀ (rt : Rt) (w : W) (n d p : Int), (rt.cls 0).abstract = [] → 0 < d → Int.gcd n d = 1 →
    (0 ≤ p ∨ n ≠ 0) → ∃ r s : Int, powIntR rt n d p w = stored 0 (.int r) (.int s) w ∧
      0 < s ∧ Int.gcd r s = 1 ∧ (0 ≤ p → r * d ^ p.natAbs = n ^ p.natAbs * s) ∧
      (p < 0 → r * n ^ p.natAbs = d ^ p.natAbs * s)) ∧
  (∀ (rt : Rt) (w : W) (p : Int), p < 0 →
    powIntR rt 0 1 p w = .error (.zeroDivisionError "Fraction(1, 0)") w)

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem powInt_eq (rt : Rt) (a : Nat) (o : FObj) (w : W) (n d p : Int) (h : w.fracs[a]? = some o)
    (hn : o.num = .int n) (hd : o.den = .int d) : powInt rt a (.int p) w = powIntR rt n d p w := by
  by_cases hp : 0 ≤ p
  · have : p.toNat = p.natAbs := by omega
    simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, this]
  · have h1 : (-p).toNat = p.natAbs := by omega
    have h2 : p ≤ 0 := by omega
    by_cases hn0 : 0 < n
    · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, hn0, negV, h1, h2]
    · by_cases hz : n = 0
      · subst hz
        by_cases hl : numDigits (d ^ p.natAbs).natAbs > maxStrDigits <;> rw [Int.natAbs_pow] at hl
        · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, negV, h1, h2, eqV,
            strV, strInt, liftPy, hl]
        · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, negV, h1, h2, eqV,
            strV, strInt, liftPy, hl, decStr, String.append_assoc]
      · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, hn0, hz, negV, h1, h2, eqV]

theorem floatF_eq (rt : Rt) (a : Nat) (o : FObj) (w : W) (n d : Int) (h : w.fracs[a]? = some o)
    (hn : o.num = .int n) (hd : o.den = .int d) : floatF rt a w = match trueDiv n d with
      | .ok x => .ok x w
      | .error e => .error e w := by
  rcases h1 : trueDiv n d with e | x <;> simp [floatF, h, hn, hd, toIntV, liftPy, h1]

theorem powBody_proven : PowBody := by
  refine ⟨fun rt a o w n d h hn hd => ⟨fun b m hm => ?_, fun p => ?_, fun b => ?_, fun j o' p q hj hp hq => ?_,
      fun x => ?_, fun re im => ?_, fun v hv => ?_⟩, fun rt a ob w => ⟨fun e w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_,
        fun bd w2 h2 => ⟨fun e w3 h3 => ?_, fun r w3 h3 => ⟨fun e w4 h4 => ?_, fun w4 h4 => ⟨fun e w5 h5 => ?_,
          fun p w5 o5 n d h5 ho hn hd => ?_⟩, fun w4 o4 n d h4 ho hn hd => ⟨fun e h5 => ?_, fun x h5 =>
            ⟨fun e w5 h6 => ?_, fun y w5 h6 => ?_⟩⟩⟩⟩⟩, fun w1 h1 => ⟨fun e w2 h2 => ?_,
              fun x w2 o2 n d h2 ho hn hd => ?_, fun w2 h2 => ⟨fun e w3 h3 => ?_, fun w3 h3 => ?_,
                fun w3 o3 n d h3 ho hn hd => ?_⟩⟩⟩, fun rt w n d p h0 hd hg hp => ?_, fun rt w p hp => ?_⟩
  · simp [powF, hm]
  · have := powInt_eq rt a o w n d p h hn hd
    simp [powF, isRational, denominatorOf, numeratorOf, eqV, truthV, this]
  · have := powInt_eq rt a o w n d (if b then 1 else 0) h hn hd
    simp [powF, isRational, denominatorOf, numeratorOf, eqV, truthV, this]
  · by_cases hq1 : q = 1
    · have := powInt_eq rt a o w n d p h hn hd
      simp [powF, isRational, denominatorOf, numeratorOf, hj, hp, hq, eqV, truthV, hq1, this]
    · rcases h1 : trueDiv n d with e | x <;> rcases h2 : trueDiv p q with e' | y <;>
        simp [powF, isRational, denominatorOf, hj, hq, eqV, truthV, hq1, toFloatV,
          floatF_eq rt a o w n d h hn hd, floatF_eq rt j o' w p q hj hp hq, h1, h2]
  · rcases h1 : trueDiv n d with e | y <;>
      simp [powF, isRational, floatOf, floatF_eq rt a o w n d h hn hd, h1, floatPowR]
  · rcases h1 : trueDiv n d with e | y <;>
      simp [powF, isRational, floatOf, isComplexTy, floatF_eq rt a o w n d h hn hd, h1, floatPowR]
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ <;>
      simp [powF, isRational, floatOf, isComplexTy]
  · simp [powF, isRational, h1]
  · simp [powF, isRational, h1, denominatorOf, h2]
  · simp [powF, isRational, h1, denominatorOf, h2, h3]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4, numeratorOf, h5]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4, numeratorOf, h5, powInt_eq rt a o5 w5 n d p ho hn hd]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4, floatF_eq rt a o4 w4 n d ho hn hd, h5]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4, floatF_eq rt a o4 w4 n d ho hn hd, h5, toFloatV, h6]
  · simp [powF, isRational, h1, denominatorOf, h2, h3, h4, floatF_eq rt a o4 w4 n d ho hn hd, h5, toFloatV, h6]
  · simp [powF, isRational, h1, floatOf, h2]
  · rcases h3 : trueDiv n d with e | y <;>
      simp [powF, isRational, h1, floatOf, h2, floatF_eq rt a o2 w2 n d ho hn hd, floatPowR, h3]
  · simp [powF, isRational, h1, floatOf, h2, isComplexTy, h3]
  · simp [powF, isRational, h1, floatOf, h2, isComplexTy, h3]
  · rcases h4 : trueDiv n d with e | y <;>
      simp [powF, isRational, h1, floatOf, h2, isComplexTy, h3, floatF_eq rt a o3 w3 n d ho hn hd, floatPowR, h4]
  · have hx : (⟨n, d⟩ : Frac).Normal := ⟨hd, hg⟩
    obtain ⟨e1, e2, _⟩ := powExact_proven ⟨n, d⟩ hx p
    by_cases hp0 : 0 ≤ p
    · refine ⟨n ^ p.natAbs, d ^ p.natAbs, by simp [powIntR, hp0, newObj, h0, stored], Int.pow_pos hd,
        Int.pow_gcd_pow_of_gcd_eq_one hg, fun _ => rfl, fun h => by omega⟩
    · have hn0 : n ≠ 0 := by rcases hp with h | h; exact absurd h hp0; exact h
      by_cases hpos : 0 < n
      · exact ⟨d ^ p.natAbs, n ^ p.natAbs, by simp [powIntR, hp0, hpos, newObj, h0, stored], Int.pow_pos hpos,
          Int.pow_gcd_pow_of_gcd_eq_one (gcd_one_comm hg), fun h => absurd h hp0, fun _ => rfl⟩
      · refine ⟨(-d) ^ p.natAbs, (-n) ^ p.natAbs, by simp [powIntR, hp0, hpos, hn0, newObj, h0, stored],
          Int.pow_pos (by omega), Int.pow_gcd_pow_of_gcd_eq_one ?_, fun h => absurd h hp0, fun _ => ?_⟩
        · simp only [Int.neg_gcd, Int.gcd_neg]; exact gcd_one_comm hg
        · rw [← Int.mul_pow, ← Int.mul_pow]; congr 1; grind
  · have h1 : ¬ 0 ≤ p := by omega
    have h2 : ¬ numDigits (Int.natAbs 1) > maxStrDigits := by decide
    simp only [powIntR, h1, Int.one_pow, h2, ↓reduceIte, Int.lt_irrefl]
    congr 2

end

end PyLean.Fractions.Obj
