import PyLean.Fractions.ObjMore

/-!
The whole behaviour of `Fraction.__new__(cls, numerator=0, denominator=None)`
(fractions.py:206-311), argument form by argument form. What the string branch accepts, and the
value it reads, is `Gram.lean`'s subject.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `R` is the result of a computation that starts with the step whose own result is `r`: an
exception of the step is `R`, with the state it left; otherwise `k` says what `R` is, given the
step's value and state. -/
def After {α β : Type} (r : EStateM.Result PyExc W α) (R : EStateM.Result PyExc W β) (k : α → W → Prop) : Prop :=
  (∀ e w1, r = .error e w1 → R = .error e w1) ∧ (∀ a w1, r = .ok a w1 → k a w1)

/-- The common tail on two ints: the `ZeroDivisionError` whose text shows the numerator (or the
4300-digit `ValueError` raised while building that text), or a new object of class `c` holding
the ratio in lowest terms with a positive denominator. `R` is the whole result from state `w`. -/
def ReducedInto (c : Nat) (n d : Int) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  (d = 0 → R = if numDigits n.natAbs > maxStrDigits then .error (.valueError limitToStrMsg) w
    else .error (.zeroDivisionError (String.ofList ("Fraction(".toList ++ decStr n ++ ", 0)".toList))) w) ∧
  (d ≠ 0 → ∃ p q : Int, 0 < q ∧ Int.gcd p q = 1 ∧ p * d = n * q ∧
    R = .ok (.frac w.fracs.length)
      { w with fracs := w.fracs ++ [({ cls := c, num := .int p, den := .int q } : FObj)] })

/-- A new object of class `c` with slots `n`, `d`. -/
def stored (c : Nat) (n d : Val) (w : W) : EStateM.Result PyExc W Val :=
  .ok (.frac w.fracs.length) { w with fracs := w.fracs ++ [({ cls := c, num := n, den := d } : FObj)] }

/-- The string branch for the object `v` with text `s`: no match is the `ValueError` with
`repr(v)` (whose own exception propagates); a match gives the two ints `strRatio` reads, or
`int()`'s digit-limit `ValueError`, and then the common tail. -/
def StringInto (rt : Rt) (c : Nat) (v : Val) (s : List Char) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  (matchRational s = none →
    (∀ e w1, rt.repr v w = .error e w1 → R = .error e w1) ∧
    (∀ r w1, rt.repr v w = .ok r w1 →
      R = .error (.valueError (String.ofList ("Invalid literal for Fraction: ".toList ++ r))) w1)) ∧
  (∀ m, matchRational s = some m →
    (∀ e, strRatio m = .error e → R = .error e w) ∧
    (∀ n d, strRatio m = .ok (n, d) → ReducedInto c n d w R))

/-- The unpacking of `as_integer_ratio()`'s result into the two slots, which are stored as they
are. -/
def UnpackInto (c : Nat) (r : Seq) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  match r with
  | .nonIter tn => R = .error (.typeError (String.ofList
      ("cannot unpack non-iterable ".toList ++ tn ++ " object".toList))) w
  | .items [a, b] _ => R = stored c a b w
  | .items [] _ => R = .error (.valueError "not enough values to unpack (expected 2, got 0)") w
  | .items [_] _ => R = .error (.valueError "not enough values to unpack (expected 2, got 1)") w
  | .items l true => R = .error (.valueError s!"too many values to unpack (expected 2, got {l.length})") w
  | .items _ false => R = .error (.valueError "too many values to unpack (expected 2)") w

/-- From the `isinstance(numerator, str)` test on (fractions.py:252-287), for an object. -/
def AfterRatioInto (rt : Rt) (c ob : Nat) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  (∀ e w1, rt.strOf ob w = .error e w1 → R = .error e w1) ∧
  (∀ s w1, rt.strOf ob w = .ok (some s) w1 → StringInto rt c (.obj ob) s w1 R) ∧
  (∀ w1, rt.strOf ob w = .ok none w1 →
    (∀ e w2, rt.isRational ob w1 = .error e w2 → R = .error e w2) ∧
    (∀ w2, rt.isRational ob w1 = .ok false w2 → R = .error (.typeError
      "argument should be a string or a Rational instance or have the as_integer_ratio() method") w2) ∧
    (∀ w2, rt.isRational ob w1 = .ok true w2 →
      (∀ e w3, rt.numerator ob w2 = .error e w3 → R = .error e w3) ∧
      (∀ n w3, rt.numerator ob w2 = .ok n w3 →
        (∀ e w4, rt.denominator ob w3 = .error e w4 → R = .error e w4) ∧
        (∀ d w4, rt.denominator ob w3 = .ok d w4 → R = stored c n d w4))))

/-- `cls(numerator)` and `cls()` (fractions.py:237-287) for a concrete `cls`. -/
def NewOneArg : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (c : Nat) (w : W), (rt.cls c).abstract = [] →
    (newF rt D c : M Val) w = stored c (.int 0) (.int 1) w ∧
    (∀ n : Int, newF rt D c (.int n) .none w = stored c (.int n) (.int 1) w) ∧
    (∀ b : Bool, newF rt D c (.bool b) .none w = stored c (.int (if b then 1 else 0)) (.int 1) w) ∧
    (∀ (j : Nat) (o : FObj), w.fracs[j]? = some o → newF rt D c (.frac j) .none w = stored c o.num o.den w) ∧
    (∀ x : F64, x.isFinite = true → ∃ n d : Int, 0 < d ∧ (n : Rat) / d = x.toRat ∧
      Int.gcd n d = 1 ∧ newF rt D c (.float x) .none w = stored c (.int n) (.int d) w) ∧
    (∀ x : F64, x.isInf = true → newF rt D c (.float x) .none w =
      .error (.overflowError "cannot convert Infinity to integer ratio") w) ∧
    (∀ x : F64, x.isNaN = true → newF rt D c (.float x) .none w =
      .error (.valueError "cannot convert NaN to integer ratio") w) ∧
    (∀ d, newF rt D c (.dec d) .none w = match D.ratio d with
      | .ok (p, q) => stored c (.int p) (.int q) w
      | .error e => .error e w) ∧
    (∀ s, StringInto rt c (.str s) s w (newF rt D c (.str s) .none w)) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ a b, v = .complex a b) ∨ (∃ a b, v = .pair a b) ∨ (∃ k, v = .cls k)) →
      newF rt D c v .none w = .error (.typeError
        "argument should be a string or a Rational instance or have the as_integer_ratio() method") w) ∧
    -- an object the model does not compute: `isinstance(x, float)`, `isinstance(x, type)`,
    -- `hasattr(x, 'as_integer_ratio')`, then `as_integer_ratio()` or the later tests
    (∀ ob e w1, rt.floatOf ob w = .error e w1 → newF rt D c (.obj ob) .none w = .error e w1) ∧
    (∀ ob x w1, rt.floatOf ob w = .ok (some x) w1 →
      (∀ e w2, rt.ratioSeq ob w1 = .error e w2 → newF rt D c (.obj ob) .none w = .error e w2) ∧
      (∀ r w2, rt.ratioSeq ob w1 = .ok r w2 → UnpackInto c r w2 (newF rt D c (.obj ob) .none w))) ∧
    (∀ ob w1, rt.floatOf ob w = .ok none w1 →
      (∀ e w2, rt.isType ob w1 = .error e w2 → newF rt D c (.obj ob) .none w = .error e w2) ∧
      (∀ w2, rt.isType ob w1 = .ok true w2 → AfterRatioInto rt c ob w2 (newF rt D c (.obj ob) .none w)) ∧
      (∀ w2, rt.isType ob w1 = .ok false w2 →
        (∀ e w3, rt.hasRatio ob w2 = .error e w3 → newF rt D c (.obj ob) .none w = .error e w3) ∧
        (∀ w3, rt.hasRatio ob w2 = .ok false w3 →
          AfterRatioInto rt c ob w3 (newF rt D c (.obj ob) .none w)) ∧
        (∀ w3, rt.hasRatio ob w2 = .ok true w3 →
          (∀ e w4, rt.ratioSeq ob w3 = .error e w4 → newF rt D c (.obj ob) .none w = .error e w4) ∧
          (∀ r w4, rt.ratioSeq ob w3 = .ok r w4 → UnpackInto c r w4 (newF rt D c (.obj ob) .none w)))))

/-- The common tail (fractions.py:302-311) on any two objects `n` and `d`, step by step:
`d == 0` and its truth value; when true, the `ZeroDivisionError` with the text of `n`
(`pctV`); when false `math.gcd(n, d)`, `d < 0` and its truth value, `-g` if that is true,
`n //= g`, `d //= g` (`ifloordivV`: the object's own `__ifloordiv__`), and the two results stored
as they are. -/
def TailInto (rt : Rt) (c : Nat) (n d : Val) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  After (eqV rt d (.int 0) w) R fun r w1 => After (truthV rt r w1) R fun zero w2 =>
    (zero = true → After (pctV rt n w2) R fun s w3 =>
      R = .error (.zeroDivisionError (String.ofList ("Fraction(".toList ++ s ++ ", 0)".toList))) w3) ∧
    (zero = false → After (gcdV rt n d w2) R fun g w3 =>
      After (cmpV rt .lt d (.int 0) w3) R fun r w4 => After (truthV rt r w4) R fun neg w5 =>
        (neg = true → After (negV rt g w5) R fun g' w6 => DivInto g' w6) ∧
        (neg = false → DivInto g w5))
where
  /-- `n //= g`, `d //= g` and the two stores. -/
  DivInto (g : Val) (w : W) : Prop :=
    After (ifloordivV rt n g w) R fun n' w1 => After (ifloordivV rt d g w1) R fun d' w2 => R = stored c n' d' w2

/-- `cls(numerator, denominator)` (fractions.py:237, :289-311) with a denominator that is not
`None`. Two exact ints go straight to the tail. Otherwise both must be `numbers.Rational`, the
second asked only after the first said yes; then `numerator.numerator`,
`denominator.denominator`, `denominator.numerator` and `numerator.denominator` are read in this
order and `n1 * d2` over `n2 * d1`, whatever objects these products are, goes to the tail. -/
def TwoArgIs (f : Rt → DecTwin → Nat → Val → Val → M Val) : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (c : Nat) (w : W), (rt.cls c).abstract = [] →
    (∀ n d : Int, ReducedInto c n d w (f rt D c (.int n) (.int d) w)) ∧
    (∀ x y, y ≠ .none → ¬((∃ n, x = .int n) ∧ (∃ d, y = .int d)) →
      (∀ e w1, isRational rt x w = .error e w1 → f rt D c x y w = .error e w1) ∧
      (∀ w1, isRational rt x w = .ok false w1 →
        f rt D c x y w = .error (.typeError "both arguments should be Rational instances") w1) ∧
      (∀ w1, isRational rt x w = .ok true w1 →
        (∀ e w2, isRational rt y w1 = .error e w2 → f rt D c x y w = .error e w2) ∧
        (∀ w2, isRational rt y w1 = .ok false w2 →
          f rt D c x y w = .error (.typeError "both arguments should be Rational instances") w2) ∧
        (∀ w2, isRational rt y w1 = .ok true w2 →
          (∀ e w3, numeratorOf rt x w2 = .error e w3 → f rt D c x y w = .error e w3) ∧
          (∀ n1 w3, numeratorOf rt x w2 = .ok n1 w3 →
            (∀ e w4, denominatorOf rt y w3 = .error e w4 → f rt D c x y w = .error e w4) ∧
            (∀ d2 w4, denominatorOf rt y w3 = .ok d2 w4 →
              (∀ e w5, mulV rt n1 d2 w4 = .error e w5 → f rt D c x y w = .error e w5) ∧
              (∀ n w5, mulV rt n1 d2 w4 = .ok n w5 →
                (∀ e w6, numeratorOf rt y w5 = .error e w6 → f rt D c x y w = .error e w6) ∧
                (∀ n2 w6, numeratorOf rt y w5 = .ok n2 w6 →
                  (∀ e w7, denominatorOf rt x w6 = .error e w7 → f rt D c x y w = .error e w7) ∧
                  (∀ d1 w7, denominatorOf rt x w6 = .ok d1 w7 →
                    (∀ e w8, mulV rt n2 d1 w7 = .error e w8 → f rt D c x y w = .error e w8) ∧
                    (∀ d w8, mulV rt n2 d1 w7 = .ok d w8 →
                      TailInto rt c n d w8 (f rt D c x y w) ∧
                      (∀ n' d', n = .int n' → d = .int d' →
                        ReducedInto c n' d' w8 (f rt D c x y w))))))))))) ∧
    -- the same for operands that are Fractions with int slots, a bool or an int
    (∀ x y n1 d1 n2 d2, HasSlots w x n1 d1 → HasSlots w y n2 d2 →
      ReducedInto c (n1 * d2) (n2 * d1) w (f rt D c x y w)) ∧
    -- which of the values the model computes are `numbers.Rational`
    (∀ v w', isRational rt v w' = match v with
      | .int _ | .bool _ | .frac _ => .ok true w'
      | .obj ob => rt.isRational ob w'
      | _ => .ok false w')
where
  /-- `v` is an int, a bool, or a Fraction whose slots are the ints `n`, `d`. -/
  HasSlots (w : W) (v : Val) (n d : Int) : Prop :=
    (v = .int n ∧ d = 1) ∨ (∃ b : Bool, v = .bool b ∧ n = (if b then 1 else 0) ∧ d = 1) ∨
    (∃ j o, v = .frac j ∧ w.fracs[j]? = some o ∧ o.num = .int n ∧ o.den = .int d)

/-- `Fraction.__new__` with two arguments. -/
def NewTwoArg : Prop := TwoArgIs @newF

/-- `Fraction.__new__`: an abstract `cls` is refused before any argument is looked at; then the
one-argument and the two-argument forms. -/
def NewBody : Prop :=
  (∀ (rt : Rt) (D : DecTwin) (c : Nat) (x y : Val) (w : W), (rt.cls c).abstract ≠ [] →
    newF rt D c x y w = .error (.typeError (abstractMsg (rt.cls c).name (rt.cls c).abstract)) w) ∧
  NewOneArg ∧ NewTwoArg

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF

theorem newTail_int (rt : Rt) (n d : Int) (w : W) :
    newTail rt (.int n) (.int d) w = match Fractions.normalize n d with
      | .ok r => .ok (.int r.num, .int r.den) w
      | .error e => .error e w := by
  by_cases hd : d = 0
  · subst hd
    by_cases hl : numDigits n.natAbs > maxStrDigits <;>
      simp [newTail, eqV, truthV, pctV, strV, liftPy, strInt, hl, Fractions.normalize, zeroDivMsg,
        Except.bind, Except.pure, MonadExcept.throw, String.append_assoc]
  · have hg : (Int.gcd n d : Int) ≠ 0 := by
      have := Int.gcd_pos_of_ne_zero_right n hd; omega
    have hg' : Int.gcd n d ≠ 0 := by omega
    by_cases hn : d < 0
    · simp [newTail, eqV, truthV, hd, gcdV, cmpV, Op.int, hn, negV, ifloordivV, floordivV, hg',
        Fractions.normalize, Except.pure]
    · simp [newTail, eqV, truthV, hd, gcdV, cmpV, Op.int, hn, ifloordivV, floordivV, hg',
        Fractions.normalize, Except.pure]

theorem tail_mkF (rt : Rt) (c : Nat) (n d : Int) (w : W) :
    ReducedInto c n d w ((do let (n, d) ← newTail rt (.int n) (.int d); mkF c n d : M Val) w) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · subst hd
    simp only [bind, EStateM.bind, newTail_int]
    by_cases hl : numDigits n.natAbs > maxStrDigits <;>
      simp [hl, Fractions.normalize, zeroDivMsg, strInt, Except.bind, Except.pure, decStr, MonadExcept.throw]
  · obtain ⟨r, hr, hrn, hrv⟩ := normalize_ok (n := n) hd
    refine ⟨r.num, r.den, hrn.1, hrn.2, hrv, ?_⟩
    simp [newTail_int, hr, mkF]

theorem tail_into (rt : Rt) (c : Nat) (n d : Val) (w : W) :
    TailInto rt c n d w ((do let (n, d) ← newTail rt n d; mkF c n d : M Val) w) := by
  refine ⟨fun e w1 h1 => ?_, fun r w1 h1 => ⟨fun e w2 h2 => ?_, fun z w2 h2 => ⟨fun hz => ⟨fun e w3 h3 => ?_,
    fun s w3 h3 => ?_⟩, fun hz => ⟨fun e w3 h3 => ?_, fun g w3 h3 => ⟨fun e w4 h4 => ?_, fun r w4 h4 =>
      ⟨fun e w5 h5 => ?_, fun neg w5 h5 => ⟨fun hn => ⟨fun e w6 h6 => ?_, fun g' w6 h6 => ⟨fun e w7 h7 => ?_,
        fun n' w7 h7 => ⟨fun e w8 h8 => ?_, fun d' w8 h8 => ?_⟩⟩⟩, fun hn => ⟨fun e w6 h6 => ?_, fun n' w6 h6 =>
          ⟨fun e w7 h7 => ?_, fun d' w7 h7 => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [newTail, h1]
  · simp [newTail, h1, h2]
  all_goals subst hz
  · simp [newTail, h1, h2, h3]
  · simp [newTail, h1, h2, h3]
  · simp [newTail, h1, h2, h3]
  · simp [newTail, h1, h2, h3, h4]
  · simp [newTail, h1, h2, h3, h4, h5]
  all_goals subst hn
  · simp [newTail, h1, h2, h3, h4, h5, h6]
  · simp [newTail, h1, h2, h3, h4, h5, h6, h7]
  · simp [newTail, h1, h2, h3, h4, h5, h6, h7, h8]
  · simp [newTail, h1, h2, h3, h4, h5, h6, h7, h8, mkF, stored]
  · simp [newTail, h1, h2, h3, h4, h5, h6]
  · simp [newTail, h1, h2, h3, h4, h5, h6, h7]
  · simp [newTail, h1, h2, h3, h4, h5, h6, h7, mkF, stored]

theorem newStr_into (rt : Rt) (c : Nat) (v : Val) (s : List Char) (w : W) (hv : reprV rt v = rt.repr v) :
    StringInto rt c v s w (newStr rt c v s w) := by
  refine ⟨fun hm => ⟨fun e w1 h => ?_, fun r w1 h => ?_⟩, fun m hm => ⟨fun e h => ?_, fun n d h => ?_⟩⟩
  · simp [newStr, hm, hv, h]
  · simp [newStr, hm, hv, h, invalidLiteralMsg]
  · simp [newStr, hm, liftPy, h]
  · have := tail_mkF rt c n d w
    simpa [newStr, hm, liftPy, h] using this

theorem unpack_into (c : Nat) (r : Seq) (w : W) :
    UnpackInto c r w ((do let (n, d) ← unpack2 r; mkF c n d : M Val) w) := by
  rcases r with tn | ⟨l, sz⟩
  · simp [UnpackInto, unpack2]
  · match l with
    | [] => simp [UnpackInto, unpack2]
    | [_] => simp [UnpackInto, unpack2]
    | [a, b] => simp [UnpackInto, unpack2, mkF, stored]
    | _ :: _ :: _ :: _ => cases sz <;> simp [UnpackInto, unpack2]

theorem afterRatio_into (rt : Rt) (c ob : Nat) (w : W) :
    AfterRatioInto rt c ob w (newLate rt c (.obj ob) w) := by
  refine ⟨fun e w1 h1 => ?_, fun s w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_,
    fun w2 h2 => ⟨fun e w3 h3 => ?_, fun n w3 h3 => ⟨fun e w4 h4 => ?_, fun d w4 h4 => ?_⟩⟩⟩⟩
  · simp [newLate, strOf, h1]
  · have := newStr_into rt c (.obj ob) s w1 rfl
    simpa [newLate, strOf, h1] using this
  · simp [newLate, strOf, h1, isRational, h2]
  · simp [newLate, strOf, h1, isRational, h2, ctorTypeErrorMsg]
  · simp [newLate, strOf, h1, isRational, h2, numeratorOf, h3]
  · simp [newLate, strOf, h1, isRational, h2, numeratorOf, h3, denominatorOf, h4]
  · simp [newLate, strOf, h1, isRational, h2, numeratorOf, h3, denominatorOf, h4, mkF, stored]

theorem newOneArg_proven : NewOneArg := by
  intro rt D c w ha
  refine ⟨?_, fun n => ?_, fun b => ?_, fun j o h => ?_, fun x hx => ?_, fun x hi => ?_, fun x hn => ?_,
    fun d => ?_, fun s => ?_, fun v hv => ?_, fun ob e w1 h1 => ?_, fun ob x w1 h1 => ⟨fun e w2 h2 => ?_, fun r w2 h2 => ?_⟩,
    fun ob w1 h1 => ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_, fun w2 h2 => ⟨fun e w3 h3 => ?_, fun w3 h3 => ?_,
      fun w3 h3 => ⟨fun e w4 h4 => ?_, fun r w4 h4 => ?_⟩⟩⟩⟩
  · simp [newF, ha, mkF, stored]
  · simp [newF, ha, mkF, stored]
  · simp [newF, ha, floatOf, isType, hasRatio, ratioSeqOf, ratioOf, unpack2, mkF, stored]
  · simp [newF, ha, floatOf, isType, hasRatio, ratioSeqOf, ratioOf, unpack2, mkF, stored, h]
  · obtain ⟨n, d, hr, hd, hv, hg⟩ := float_ratio_finite hx
    refine ⟨n, d, hd, hv, hg, ?_⟩
    simp [newF, ha, floatOf, ratioSeqOf, ratioOf, pairOf, hr, unpack2, mkF, stored]
  · simp [newF, ha, floatOf, ratioSeqOf, ratioOf, pairOf, float_as_integer_ratio, hi]
  · simp [newF, ha, floatOf, ratioSeqOf, ratioOf, pairOf, float_as_integer_ratio, hn, not_inf_of_nan hn]
  · rcases hr : D.ratio d with e | ⟨p, q⟩
    · simp [newF, ha, floatOf, isType, hasRatio, ratioSeqOf, ratioOf, pairOf, hr]
    · simp [newF, ha, floatOf, isType, hasRatio, ratioSeqOf, ratioOf, pairOf, hr, unpack2, mkF, stored]
  · have := newStr_into rt c (.str s) s w rfl
    simpa [newF, ha, newLate, floatOf, isType, hasRatio, strOf] using this
  · rcases hv with rfl | rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨k, rfl⟩ <;>
      simp [newF, ha, newLate, floatOf, isType, hasRatio, strOf, isRational, ctorTypeErrorMsg]
  · simp [newF, ha, floatOf, h1]
  · simp [newF, ha, floatOf, h1, ratioSeqOf, h2]
  · have := unpack_into c r w2
    simpa [newF, ha, floatOf, h1, ratioSeqOf, h2] using this
  · simp [newF, ha, floatOf, h1, isType, h2]
  · have := afterRatio_into rt c ob w2
    simpa [newF, ha, floatOf, h1, isType, h2] using this
  · simp [newF, ha, floatOf, h1, isType, h2, hasRatio, h3]
  · have := afterRatio_into rt c ob w3
    simpa [newF, ha, floatOf, h1, isType, h2, hasRatio, h3] using this
  · simp [newF, ha, floatOf, h1, isType, h2, hasRatio, h3, ratioSeqOf, h4]
  · have := unpack_into c r w4
    simpa [newF, ha, floatOf, h1, isType, h2, hasRatio, h3, ratioSeqOf, h4] using this

theorem newF_pair (rt : Rt) (D : DecTwin) (c : Nat) (x y : Val) (w : W) (ha : (rt.cls c).abstract = [])
    (hy : y ≠ .none) (hxy : ¬((∃ n, x = .int n) ∧ (∃ d, y = .int d))) :
    newF rt D c x y w = newPair rt c x y w := by
  simp only [newF, ha, hy, ne_eq, not_true_eq_false, ↓reduceIte]
  split
  · exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hxy
  · simp

theorem newF_ints (rt : Rt) (D : DecTwin) (c : Nat) (n d : Int) (w : W) (ha : (rt.cls c).abstract = []) :
    ReducedInto c n d w (newF rt D c (.int n) (.int d) w) := by
  have := tail_mkF rt c n d w
  simpa [newF, ha] using this

theorem newTwoArg_proven : NewTwoArg := by
  intro rt D c w ha
  refine ⟨fun n d => newF_ints rt D c n d w ha, fun x y hy hxy => ?_, fun x y n1 d1 n2 d2 hx hy => ?_, fun v w' => ?_⟩
  · rw [newF_pair rt D c x y w ha hy hxy]
    refine ⟨fun e w1 h1 => ?_, fun w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_,
      fun w2 h2 => ⟨fun e w3 h3 => ?_, fun m1 w3 h3 => ⟨fun e w4 h4 => ?_, fun d2 w4 h4 =>
        ⟨fun e w5 h5 => ?_, fun n w5 h5 => ⟨fun e w6 h6 => ?_, fun n2 w6 h6 => ⟨fun e w7 h7 => ?_,
          fun d1 w7 h7 => ⟨fun e w8 h8 => ?_, fun d w8 h8 => ⟨?_, fun n' d' hn' hd' => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · simp [newPair, h1]
    · simp [newPair, h1, bothRationalMsg]
    · simp [newPair, h1, h2]
    · simp [newPair, h1, h2, bothRationalMsg]
    · simp [newPair, h1, h2, h3]
    · simp [newPair, h1, h2, h3, h4]
    · simp [newPair, h1, h2, h3, h4, h5]
    · simp [newPair, h1, h2, h3, h4, h5, h6]
    · simp [newPair, h1, h2, h3, h4, h5, h6, h7]
    · simp [newPair, h1, h2, h3, h4, h5, h6, h7, h8]
    · have := tail_into rt c n d w8
      simpa [newPair, h1, h2, h3, h4, h5, h6, h7, h8] using this
    · subst hn' hd'
      have := tail_mkF rt c n' d' w8
      simpa [newPair, h1, h2, h3, h4, h5, h6, h7, h8] using this
  · have key : ∀ x n d, TwoArgIs.HasSlots w x n d → isRational rt x = pure true ∧
        numeratorOf rt x w = .ok (.int n) w ∧ denominatorOf rt x w = .ok (.int d) w ∧ x ≠ .none := by
      intro x n d h
      rcases h with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, rfl⟩ | ⟨j, o, rfl, hj, hn, hd⟩
      · exact ⟨rfl, rfl, rfl, by simp⟩
      · exact ⟨rfl, rfl, rfl, by simp⟩
      · exact ⟨rfl, by simp [numeratorOf, hj, hn], by simp [denominatorOf, hj, hd], by simp⟩
    obtain ⟨x1, x2, x3, -⟩ := key x n1 d1 hx
    obtain ⟨y1, y2, y3, y4⟩ := key y n2 d2 hy
    by_cases hxy : (∃ n, x = .int n) ∧ (∃ d, y = .int d)
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hxy
      simp [numeratorOf, denominatorOf] at x2 x3 y2 y3
      subst x2 x3 y2 y3
      simpa using newF_ints rt D c a b w ha
    · rw [newF_pair rt D c x y w ha y4 hxy]
      have := tail_mkF rt c (n1 * d2) (n2 * d1) w
      simpa [newPair, x1, x2, x3, y1, y2, y3, mulV] using this
  · cases v <;> simp [isRational]

theorem newBody_proven : NewBody :=
  ⟨fun rt D c x y w h => by simp [newF, h], newOneArg_proven, newTwoArg_proven⟩

end

end PyLean.Fractions.Obj
