import PyLean.Fractions.ObjProps
import PyLean.Binary64.RatioProps

/-!
Whole-body properties of `Fraction.from_number`, `from_float` and `from_decimal`
(fractions.py:314-359): the branch each kind of argument takes, the exact result for every
builtin argument (a float through `float.as_integer_ratio`, exact for every finite double), the
exact `TypeError` texts, and, for an object the model does not compute, every answer it gives
in the order the source asks, with each exception propagated and the state it leaves.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- The explicit effect of `cls._from_coprime_ints(*r)`. -/
def unpackR (rt : Rt) (c : Nat) (r : Except (List Char) (List Val)) (w : W) :
    EStateM.Result PyExc W Val :=
  match r with
  | .error tn => .error (.typeError (String.ofList ("Value after * must be an iterable, not ".toList ++ tn))) w
  | .ok [n, d] => newObj rt c n d w
  | .ok [] => .error (.typeError
      "Fraction._from_coprime_ints() missing 2 required positional arguments: 'numerator' and 'denominator'") w
  | .ok [_] => .error (.typeError
      "Fraction._from_coprime_ints() missing 1 required positional argument: 'denominator'") w
  | .ok l => .error (.typeError (fciArityMsg l.length)) w

theorem fci_eq (rt : Rt) (c : Nat) (n d : Val) (w : W) :
    fromCoprimeInts rt c n d w = newObj rt c n d w := fromCoprimeIntsBody_proven.1 rt c n d w

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem callFCI_eq (rt : Rt) (c : Nat) (r : Except (List Char) (List Val)) (w : W) :
    callFCI rt c r w = unpackR rt c r w := by
  rcases r with tn | l
  · simp [callFCI, unpackR]
  · match l with
    | [] => simp [callFCI, unpackR]
    | [_] => simp [callFCI, unpackR]
    | [n, d] => simp [callFCI, unpackR]
    | _ :: _ :: _ :: _ => simp [callFCI, unpackR]

/-- The float facts used below: every finite double has an exact ratio, and infinities and
NaNs raise (`AsIntegerRatioExact`, Binary64/RatioProps.lean). -/
theorem float_ratio_finite {x : F64} (hx : x.isFinite = true) :
    ∃ n d : Int, float_as_integer_ratio x = .ok (n, d) ∧ 0 < d ∧ (n : Rat) / d = x.toRat ∧
      Nat.gcd n.natAbs d.natAbs = 1 :=
  (asIntegerRatioExact_proven x).1 hx

end

/-! ## `from_number` -/

/-- `Fraction.from_number(x)` (fractions.py:314-333), in the source's order: an exact int is
stored over 1; a `numbers.Rational` (a bool, a Fraction, a registered object) is stored as
its `numerator` and `denominator` answer, unnormalized; a float, or a non-type with
`as_integer_ratio`, is unpacked into `_from_coprime_ints`; anything else is the `TypeError`.
For a finite float the result is exactly its value in lowest terms. -/
def FromNumberBody : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (c : Nat) (w : W),
    (∀ n : Int, fromNumber rt D c (.int n) w = newObj rt c (.int n) (.int 1) w) ∧
    (∀ b : Bool, fromNumber rt D c (.bool b) w = newObj rt c (.int (if b then 1 else 0)) (.int 1) w) ∧
    (∀ (j : Nat) (o : FObj), w.fracs[j]? = some o → fromNumber rt D c (.frac j) w = newObj rt c o.num o.den w) ∧
    (∀ x : F64, x.isFinite = true → ∃ n d : Int, float_as_integer_ratio x = .ok (n, d) ∧
      0 < d ∧ (n : Rat) / d = x.toRat ∧ Nat.gcd n.natAbs d.natAbs = 1 ∧
      fromNumber rt D c (.float x) w = newObj rt c (.int n) (.int d) w) ∧
    (∀ x : F64, x.isInf = true → fromNumber rt D c (.float x) w =
      .error (.overflowError "cannot convert Infinity to integer ratio") w) ∧
    (∀ x : F64, x.isNaN = true → fromNumber rt D c (.float x) w =
      .error (.valueError "cannot convert NaN to integer ratio") w) ∧
    (∀ d, fromNumber rt D c (.dec d) w = match D.ratio d with
      | .ok (p, q) => newObj rt c (.int p) (.int q) w
      | .error e => .error e w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ a b, v = .pair a b) ∨ (∃ a b, v = .complex a b) ∨ (∃ k, v = .cls k)) →
      fromNumber rt D c v w = .error (.typeError fromNumberMsg) w) ∧
    -- an object the model does not compute, answer by answer
    (∀ o e w1, rt.isRational o w = .error e w1 → fromNumber rt D c (.obj o) w = .error e w1) ∧
    (∀ o w1, rt.isRational o w = .ok true w1 →
      (∀ e w2, rt.numerator o w1 = .error e w2 → fromNumber rt D c (.obj o) w = .error e w2) ∧
      (∀ n w2, rt.numerator o w1 = .ok n w2 →
        (∀ e w3, rt.denominator o w2 = .error e w3 → fromNumber rt D c (.obj o) w = .error e w3) ∧
        (∀ d w3, rt.denominator o w2 = .ok d w3 → fromNumber rt D c (.obj o) w = newObj rt c n d w3))) ∧
    (∀ o w1, rt.isRational o w = .ok false w1 →
      (∀ e w2, rt.floatOf o w1 = .error e w2 → fromNumber rt D c (.obj o) w = .error e w2) ∧
      (∀ x w2, rt.floatOf o w1 = .ok (some x) w2 →
        (∀ e w3, rt.ratio o w2 = .error e w3 → fromNumber rt D c (.obj o) w = .error e w3) ∧
        (∀ r w3, rt.ratio o w2 = .ok r w3 → fromNumber rt D c (.obj o) w = unpackR rt c r w3)) ∧
      (∀ w2, rt.floatOf o w1 = .ok none w2 →
        (∀ e w3, rt.isType o w2 = .error e w3 → fromNumber rt D c (.obj o) w = .error e w3) ∧
        (∀ w3, rt.isType o w2 = .ok true w3 → fromNumber rt D c (.obj o) w = .error (.typeError fromNumberMsg) w3) ∧
        (∀ w3, rt.isType o w2 = .ok false w3 →
          (∀ e w4, rt.hasRatio o w3 = .error e w4 → fromNumber rt D c (.obj o) w = .error e w4) ∧
          (∀ w4, rt.hasRatio o w3 = .ok false w4 → fromNumber rt D c (.obj o) w = .error (.typeError fromNumberMsg) w4) ∧
          (∀ w4, rt.hasRatio o w3 = .ok true w4 →
            (∀ e w5, rt.ratio o w4 = .error e w5 → fromNumber rt D c (.obj o) w = .error e w5) ∧
            (∀ r w5, rt.ratio o w4 = .ok r w5 → fromNumber rt D c (.obj o) w = unpackR rt c r w5))))) ∧
    -- the unpacking texts
    fciArityMsg 3 = "Fraction._from_coprime_ints() takes 3 positional arguments but 4 were given" ∧
    fromNumberMsg = "argument should be a Rational instance or have the as_integer_ratio() method"

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem fromNumberBody_proven : FromNumberBody := by
  intro rt D c w
  refine ⟨fun n => ?_, fun b => ?_, fun j o h => ?_, fun x hx => ?_, fun x hi => ?_, fun x hn => ?_,
    fun d => ?_, fun v hv => ?_, fun o e w1 h1 => ?_, fun o w1 h1 => ?_, fun o w1 h1 => ?_,
    by decide +kernel, rfl⟩
  · simp [fromNumber]
  · simp [fromNumber, isRational, numeratorOf, denominatorOf]
  · simp [fromNumber, isRational, numeratorOf, denominatorOf, h]
  · obtain ⟨n, d, hr, hd, hv, hg⟩ := float_ratio_finite hx
    refine ⟨n, d, hr, hd, hv, hg, ?_⟩
    simp [fromNumber, isRational, floatOf, ratioOf, pairOf, hr, callFCI_eq, unpackR]
  · simp [fromNumber, isRational, floatOf, ratioOf, pairOf, float_as_integer_ratio, hi]
  · simp [fromNumber, isRational, floatOf, ratioOf, pairOf, float_as_integer_ratio, hn, not_inf_of_nan hn]
  · rcases hr : D.ratio d with e | ⟨p, q⟩
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, ratioOf, pairOf, hr]
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, ratioOf, pairOf, hr, callFCI_eq, unpackR]
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ <;>
      simp [fromNumber, isRational, floatOf, isType, hasRatio]
  · simp [fromNumber, isRational, h1]
  · refine ⟨fun e w2 h2 => ?_, fun n w2 h2 => ⟨fun e w3 h3 => ?_, fun d w3 h3 => ?_⟩⟩
    · simp [fromNumber, isRational, numeratorOf, h1, h2]
    · simp [fromNumber, isRational, numeratorOf, denominatorOf, h1, h2, h3]
    · simp [fromNumber, isRational, numeratorOf, denominatorOf, h1, h2, h3]
  · refine ⟨fun e w2 h2 => ?_, fun x w2 h2 => ⟨fun e w3 h3 => ?_, fun r w3 h3 => ?_⟩,
      fun w2 h2 => ⟨fun e w3 h3 => ?_, fun w3 h3 => ?_, fun w3 h3 =>
        ⟨fun e w4 h4 => ?_, fun w4 h4 => ?_, fun w4 h4 => ⟨fun e w5 h5 => ?_, fun r w5 h5 => ?_⟩⟩⟩⟩
    · simp [fromNumber, isRational, floatOf, h1, h2]
    · simp [fromNumber, isRational, floatOf, ratioOf, h1, h2, h3]
    · simp [fromNumber, isRational, floatOf, ratioOf, h1, h2, h3, callFCI_eq]
    · simp [fromNumber, isRational, floatOf, isType, h1, h2, h3]
    · simp [fromNumber, isRational, floatOf, isType, h1, h2, h3]
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, h1, h2, h3, h4]
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, h1, h2, h3, h4]
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, ratioOf, h1, h2, h3, h4, h5]
    · simp [fromNumber, isRational, floatOf, isType, hasRatio, ratioOf, h1, h2, h3, h4, h5, callFCI_eq]

end

/-! ## `from_float` -/

/-- The `TypeError` of `from_float` for an argument whose repr is `r`. -/
def fromFloatMsg (cls tn r : List Char) : String :=
  String.ofList (cls ++ ".from_float() only takes floats, not ".toList ++ r ++ " (".toList ++ tn ++ ")".toList)

/-- `Fraction.from_float(f)` (fractions.py:336-347): a `numbers.Integral` is handed to
`cls(f)`; anything that is not a float is the `TypeError` naming the class, the argument's
repr and its type, with the repr's own exception propagated; a float is unpacked from
`f.as_integer_ratio()`, exact for every finite double. -/
def FromFloatBody : Prop :=
  ∀ (rt : Rt) (c : Nat) (w : W),
    (∀ n : Int, fromFloat rt c (.int n) w = (rt.cls c).call [.int n] w) ∧
    (∀ b : Bool, fromFloat rt c (.bool b) w = (rt.cls c).call [.bool b] w) ∧
    (∀ x : F64, x.isFinite = true → ∃ n d : Int, float_as_integer_ratio x = .ok (n, d) ∧
      0 < d ∧ (n : Rat) / d = x.toRat ∧ Nat.gcd n.natAbs d.natAbs = 1 ∧
      fromFloat rt c (.float x) w = newObj rt c (.int n) (.int d) w) ∧
    (∀ x : F64, x.isInf = true → fromFloat rt c (.float x) w =
      .error (.overflowError "cannot convert Infinity to integer ratio") w) ∧
    (∀ x : F64, x.isNaN = true → fromFloat rt c (.float x) w =
      .error (.valueError "cannot convert NaN to integer ratio") w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ a b, v = .pair a b) ∨ (∃ a b, v = .complex a b) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d) ∨ (∃ j, v = .frac j)) →
      (∀ r w1, rt.repr v w = .ok r w1 →
        fromFloat rt c v w = .error (.typeError (fromFloatMsg (rt.cls c).name (typeName rt w v) r)) w1) ∧
      (∀ e w1, rt.repr v w = .error e w1 → fromFloat rt c v w = .error e w1)) ∧
    (∀ o e w1, rt.isIntegral o w = .error e w1 → fromFloat rt c (.obj o) w = .error e w1) ∧
    (∀ o w1, rt.isIntegral o w = .ok true w1 → fromFloat rt c (.obj o) w = (rt.cls c).call [.obj o] w1) ∧
    (∀ o w1, rt.isIntegral o w = .ok false w1 →
      (∀ e w2, rt.floatOf o w1 = .error e w2 → fromFloat rt c (.obj o) w = .error e w2) ∧
      (∀ x w2, rt.floatOf o w1 = .ok (some x) w2 →
        (∀ e w3, rt.ratio o w2 = .error e w3 → fromFloat rt c (.obj o) w = .error e w3) ∧
        (∀ r w3, rt.ratio o w2 = .ok r w3 → fromFloat rt c (.obj o) w = unpackR rt c r w3)) ∧
      (∀ w2, rt.floatOf o w1 = .ok none w2 →
        (∀ r w3, rt.repr (.obj o) w2 = .ok r w3 → fromFloat rt c (.obj o) w =
          .error (.typeError (fromFloatMsg (rt.cls c).name (rt.typeName o) r)) w3) ∧
        (∀ e w3, rt.repr (.obj o) w2 = .error e w3 → fromFloat rt c (.obj o) w = .error e w3))) ∧
    typeName rt w (.dec default) = "Decimal".toList ∧
    fromFloatMsg "Fraction".toList "str".toList "'x'".toList = "Fraction.from_float() only takes floats, not 'x' (str)"

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem fromFloatBody_proven : FromFloatBody := by
  intro rt c w
  refine ⟨fun n => ?_, fun b => ?_, fun x hx => ?_, fun x hi => ?_, fun x hn => ?_, fun v hv => ?_,
    fun o e w1 h1 => ?_, fun o w1 h1 => ?_, fun o w1 h1 => ?_, rfl, by decide +kernel⟩
  · simp [fromFloat, isIntegral]
  · simp [fromFloat, isIntegral]
  · obtain ⟨n, d, hr, hd, hv, hg⟩ := float_ratio_finite hx
    refine ⟨n, d, hr, hd, hv, hg, ?_⟩
    simp [fromFloat, isIntegral, floatOf, ratioOf, pairOf, hr, callFCI_eq, unpackR]
  · simp [fromFloat, isIntegral, floatOf, ratioOf, pairOf, float_as_integer_ratio, hi]
  · simp [fromFloat, isIntegral, floatOf, ratioOf, pairOf, float_as_integer_ratio, hn, not_inf_of_nan hn]
  · have hr : reprV rt v = rt.repr v := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    have hi : isIntegral rt v = pure false := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    have hf : floatOf rt v = pure none := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    refine ⟨fun r w1 h1 => ?_, fun e w1 h1 => ?_⟩
    · simp [fromFloat, hr, hi, hf, h1, fromFloatMsg]
    · simp [fromFloat, hr, hi, hf, h1]
  · simp [fromFloat, isIntegral, h1]
  · simp [fromFloat, isIntegral, h1]
  · refine ⟨fun e w2 h2 => ?_, fun x w2 h2 => ⟨fun e w3 h3 => ?_, fun r w3 h3 => ?_⟩,
      fun w2 h2 => ⟨fun r w3 h3 => ?_, fun e w3 h3 => ?_⟩⟩
    · simp [fromFloat, isIntegral, floatOf, h1, h2]
    · simp [fromFloat, isIntegral, floatOf, ratioOf, h1, h2, h3]
    · simp [fromFloat, isIntegral, floatOf, ratioOf, h1, h2, h3, callFCI_eq]
    · simp [fromFloat, isIntegral, floatOf, reprV, typeName, h1, h2, h3, fromFloatMsg]
    · simp [fromFloat, isIntegral, floatOf, reprV, h1, h2, h3]

end

/-! ## `from_decimal` -/

/-- The `TypeError` of `from_decimal`. -/
def fromDecimalMsg (cls tn r : List Char) : String :=
  String.ofList (cls ++ ".from_decimal() only takes Decimals, not ".toList ++ r ++ " (".toList ++ tn ++ ")".toList)

/-- `Fraction.from_decimal(dec)` (fractions.py:350-359): a `numbers.Integral` becomes
`Decimal(int(dec))`, which for an int `n` gives `n` over 1 with the C `_decimal` and with
`_pydecimal` too unless `n` has more than 4300 digits (`_pydecimal`'s `str(abs(value))`
raises); a `Decimal` is unpacked from its `as_integer_ratio()`; anything else is the
`TypeError` with the argument's repr (a float's is `float_repr`). -/
def FromDecimalBody : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (c : Nat) (w : W),
    (∀ n : Int, fromDecimal rt D c (.int n) w = match D.fromInt n with
      | .error e => .error e w
      | .ok d => match D.ratio d with
        | .ok (p, q) => newObj rt c (.int p) (.int q) w
        | .error e => .error e w) ∧
    (∀ n : Int, fromDecimal rt DecTwin.c c (.int n) w = newObj rt c (.int n) (.int 1) w) ∧
    (∀ n : Int, fromDecimal rt DecTwin.py c (.int n) w =
      if PyLean.Decimal.numDigits n.natAbs > PyLean.Decimal.maxStrDigits then
        .error (.valueError PyLean.Decimal.limitToStrMsg) w
      else newObj rt c (.int n) (.int 1) w) ∧
    (∀ b : Bool, fromDecimal rt D c (.bool b) w = fromDecimal rt D c (.int (if b then 1 else 0)) w) ∧
    (∀ d, fromDecimal rt D c (.dec d) w = match D.ratio d with
      | .ok (p, q) => newObj rt c (.int p) (.int q) w
      | .error e => .error e w) ∧
    (∀ x : F64, ∀ cs, float_repr x = some cs → fromDecimal rt D c (.float x) w =
      .error (.typeError (fromDecimalMsg (rt.cls c).name "float".toList (cs.map Char.ofNat))) w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ a b, v = .pair a b) ∨ (∃ a b, v = .complex a b) ∨ (∃ k, v = .cls k) ∨
        (∃ j, v = .frac j)) →
      (∀ r w1, rt.repr v w = .ok r w1 →
        fromDecimal rt D c v w = .error (.typeError (fromDecimalMsg (rt.cls c).name (typeName rt w v) r)) w1) ∧
      (∀ e w1, rt.repr v w = .error e w1 → fromDecimal rt D c v w = .error e w1)) ∧
    (∀ o e w1, rt.isIntegral o w = .error e w1 → fromDecimal rt D c (.obj o) w = .error e w1) ∧
    (∀ o w1, rt.isIntegral o w = .ok true w1 →
      (∀ e w2, rt.toInt (.obj o) w1 = .error e w2 → fromDecimal rt D c (.obj o) w = .error e w2) ∧
      (∀ n w2, rt.toInt (.obj o) w1 = .ok n w2 → fromDecimal rt D c (.obj o) w = match D.fromInt n with
        | .error e => .error e w2
        | .ok d => match D.ratio d with
          | .ok (p, q) => newObj rt c (.int p) (.int q) w2
          | .error e => .error e w2)) ∧
    (∀ o w1, rt.isIntegral o w = .ok false w1 →
      (∀ e w2, rt.isDecimal o w1 = .error e w2 → fromDecimal rt D c (.obj o) w = .error e w2) ∧
      (∀ w2, rt.isDecimal o w1 = .ok true w2 →
        (∀ e w3, rt.ratio o w2 = .error e w3 → fromDecimal rt D c (.obj o) w = .error e w3) ∧
        (∀ r w3, rt.ratio o w2 = .ok r w3 → fromDecimal rt D c (.obj o) w = unpackR rt c r w3)) ∧
      (∀ w2, rt.isDecimal o w1 = .ok false w2 →
        (∀ r w3, rt.repr (.obj o) w2 = .ok r w3 → fromDecimal rt D c (.obj o) w =
          .error (.typeError (fromDecimalMsg (rt.cls c).name (rt.typeName o) r)) w3) ∧
        (∀ e w3, rt.repr (.obj o) w2 = .error e w3 → fromDecimal rt D c (.obj o) w = .error e w3))) ∧
    fromDecimalMsg "Fraction".toList "float".toList "1.5".toList =
      "Fraction.from_decimal() only takes Decimals, not 1.5 (float)"

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem fromDecimal_int (rt : Rt) (D : DecTwin) (c : Nat) (w : W) (n : Int) :
    fromDecimal rt D c (.int n) w = match D.fromInt n with
      | .error e => .error e w
      | .ok d => match D.ratio d with
        | .ok (p, q) => newObj rt c (.int p) (.int q) w
        | .error e => .error e w := by
  rcases h1 : D.fromInt n with e | d
  · simp [fromDecimal, isIntegral, toIntV, liftPy, h1]
  · rcases h2 : D.ratio d with e | ⟨p, q⟩
    · simp [fromDecimal, isIntegral, toIntV, liftPy, h1, ratioOf, pairOf, h2]
    · simp [fromDecimal, isIntegral, toIntV, liftPy, h1, ratioOf, pairOf, h2, callFCI_eq, unpackR]

theorem fromDecimalBody_proven : FromDecimalBody := by
  intro rt D c w
  refine ⟨fromDecimal_int rt D c w, fun n => ?_, fun n => ?_, fun b => ?_, fun d => ?_, fun x cs hx => ?_,
    fun v hv => ?_, fun o e w1 h1 => ?_, fun o w1 h1 => ?_, fun o w1 h1 => ?_, by decide +kernel⟩
  · rw [fromDecimal_int]
    simp only [DecTwin.c, PyLean.Decimal.cFromInt, PyLean.Decimal.cRatio]
    by_cases hn : n < 0
    · have : -(n.natAbs : Int) = n := by omega
      simp [hn, this]
    · have : (n.natAbs : Int) = n := by omega
      simp [hn, this]
  · rw [fromDecimal_int]
    simp only [DecTwin.py, PyLean.Decimal.pyFromInt, PyLean.Decimal.strLimit]
    by_cases hl : PyLean.Decimal.numDigits n.natAbs > PyLean.Decimal.maxStrDigits
    · simp [hl, bind, Except.bind]
    · have hl' : ¬ n.natAbs > PyLean.Decimal.maxStrDigits ∨ True := Or.inr trivial
      by_cases h0 : n.natAbs = 0
      · have : n = 0 := by omega
        subst this
        have hz : ¬ PyLean.Decimal.maxStrDigits < PyLean.Decimal.numDigits 0 := by decide
        simp [hz, bind, Except.bind, pure, Except.pure, PyLean.Decimal.pyRatio]
      · simp [hl, h0, bind, Except.bind, pure, Except.pure, PyLean.Decimal.pyRatio,
          PyLean.Decimal.intLimit]
        by_cases hn : n < 0
        · have : -(n.natAbs : Int) = n := by omega
          simp [hn, this]
        · have : (n.natAbs : Int) = n := by omega
          simp [hn, this]
  · rcases b <;> simp [fromDecimal, isIntegral, toIntV]
  · rcases hr : D.ratio d with e | ⟨p, q⟩
    · simp [fromDecimal, isIntegral, isDecimal, ratioOf, pairOf, hr]
    · simp [fromDecimal, isIntegral, isDecimal, ratioOf, pairOf, hr, callFCI_eq, unpackR]
  · simp [fromDecimal, isIntegral, isDecimal, reprV, typeName, hx, fromDecimalMsg]
  · have hr : reprV rt v = rt.repr v := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    have hi : isIntegral rt v = pure false := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    have hd : isDecimal rt v = pure false := by
      rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ | ⟨j, rfl⟩ <;> rfl
    refine ⟨fun r w1 h1 => ?_, fun e w1 h1 => ?_⟩
    · simp [fromDecimal, hr, hi, hd, h1, fromDecimalMsg]
    · simp [fromDecimal, hr, hi, hd, h1]
  · simp [fromDecimal, isIntegral, h1]
  · refine ⟨fun e w2 h2 => ?_, fun n w2 h2 => ?_⟩
    · simp [fromDecimal, isIntegral, toIntV, h1, h2]
    · rcases h3 : D.fromInt n with e | d
      · simp [fromDecimal, isIntegral, toIntV, liftPy, h1, h2, h3]
      · rcases h4 : D.ratio d with e | ⟨p, q⟩
        · simp [fromDecimal, isIntegral, toIntV, liftPy, h1, h2, h3, ratioOf, pairOf, h4]
        · simp [fromDecimal, isIntegral, toIntV, liftPy, h1, h2, h3, ratioOf, pairOf, h4, callFCI_eq, unpackR]
  · refine ⟨fun e w2 h2 => ?_, fun w2 h2 => ⟨fun e w3 h3 => ?_, fun r w3 h3 => ?_⟩,
      fun w2 h2 => ⟨fun r w3 h3 => ?_, fun e w3 h3 => ?_⟩⟩
    · simp [fromDecimal, isIntegral, isDecimal, h1, h2]
    · simp [fromDecimal, isIntegral, isDecimal, ratioOf, h1, h2, h3]
    · simp [fromDecimal, isIntegral, isDecimal, ratioOf, h1, h2, h3, callFCI_eq]
    · simp [fromDecimal, isIntegral, isDecimal, reprV, typeName, h1, h2, h3, fromDecimalMsg]
    · simp [fromDecimal, isIntegral, isDecimal, reprV, h1, h2, h3]

end

end PyLean.Fractions.Obj
