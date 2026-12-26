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

/-- fractions.py:897-909 for `power = p`, any object, and any slots of `a`, step by step.

`p >= 0` and its truth value. When true, `a._numerator ** p` and `a._denominator ** p` are the
slots of a new `Fraction`. Otherwise `a._numerator > 0` and its truth value; when true the slots
are `a._denominator ** -p` and `a._numerator ** -p`. Otherwise `a._numerator == 0` and its truth
value; when true `a._denominator ** -p` is the text in the `ZeroDivisionError`; when false the
slots are `(-a._denominator) ** -p` and `(-a._numerator) ** -p`. Each `-p` is computed anew, and
`a`'s slots are read again after each step. -/
def PowExactInto (rt : Rt) (a : Nat) (p : Val) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  After (geV rt p (.int 0) w) R fun r w1 => After (truthV rt r w1) R fun nonneg w2 =>
    ∀ o2, w2.fracs[a]? = some o2 →
    (nonneg = true → After (powV rt o2.num p w2) R fun n w3 => ∀ o3, w3.fracs[a]? = some o3 →
      After (powV rt o3.den p w3) R fun d w4 => R = newObj rt 0 n d w4) ∧
    (nonneg = false → After (cmpV rt .gt o2.num (.int 0) w2) R fun r w3 => After (truthV rt r w3) R fun pos w4 =>
      ∀ o4, w4.fracs[a]? = some o4 →
      (pos = true → After (negV rt p w4) R fun k w5 => After (powV rt o4.den k w5) R fun n w6 =>
        ∀ o6, w6.fracs[a]? = some o6 →
        After (negV rt p w6) R fun k w7 => After (powV rt o6.num k w7) R fun d w8 => R = newObj rt 0 n d w8) ∧
      (pos = false → After (eqV rt o4.num (.int 0) w4) R fun r w5 => After (truthV rt r w5) R fun zero w6 =>
        ∀ o6, w6.fracs[a]? = some o6 →
        (zero = true → After (negV rt p w6) R fun k w7 => After (powV rt o6.den k w7) R fun x w8 =>
          After (pctV rt x w8) R fun s w9 =>
            R = .error (.zeroDivisionError (String.ofList ("Fraction(".toList ++ s ++ ", 0)".toList))) w9) ∧
        (zero = false → After (negV rt o6.den w6) R fun ad w7 => After (negV rt p w7) R fun k w8 =>
          After (powV rt ad k w8) R fun n w9 => ∀ o9, w9.fracs[a]? = some o9 →
          After (negV rt o9.num w9) R fun an w10 => After (negV rt p w10) R fun k w11 =>
          After (powV rt an k w11) R fun d w12 => R = newObj rt 0 n d w12)))

/-- `R` starts with `float(a)`, for any slots of `a`: `int(a._numerator)`, then
`int(a._denominator)` (read after the first call), each exception propagating, then the true
division of the two ints with its own exceptions; `k` says what `R` is given the float. -/
def FloatInto {β : Type} (rt : Rt) (a : Nat) (w : W) (R : EStateM.Result PyExc W β) (k : F64 → W → Prop) : Prop :=
  ∀ o, w.fracs[a]? = some o → After (toIntV rt o.num w) R fun n w1 =>
    ∀ o1, w1.fracs[a]? = some o1 → After (toIntV rt o1.den w1) R fun d w2 =>
      (∀ e, trueDiv n d = .error e → R = .error e w2) ∧ (∀ x, trueDiv n d = .ok x → k x w2)

/-- `a.__pow__(b, modulo)` with no assumption on `a`'s slots: a modulus, or an operand that is
neither Rational, float nor complex, gives `NotImplemented` without touching the slots; an int or
bool exponent takes the exact branches step by step; the remaining forms start with `float(a)`. -/
def PowSlots (f : Rt → Nat → Val → Val → M Val) : Prop :=
  ∀ (rt : Rt) (a : Nat) (w : W),
    (∀ b m, m ≠ .none → f rt a b m w = .ok .notImpl w) ∧
    (∀ p : Int, PowExactInto rt a (.int p) w (f rt a (.int p) .none w)) ∧
    (∀ b : Bool, PowExactInto rt a (.int (if b then 1 else 0)) w (f rt a (.bool b) .none w)) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → f rt a v .none w = .ok .notImpl w) ∧
    (∀ v, ((∃ x, v = .float x) ∨ (∃ re im, v = .complex re im)) →
      FloatInto rt a w (f rt a v .none w) fun x w1 => f rt a v .none w = rt.binary .pow (.float x) v w1) ∧
    -- a Rational object whose denominator is not 1
    (∀ ob bd r w1 w2 w3 w4, rt.isRational ob w = .ok true w1 → rt.denominator ob w1 = .ok bd w2 →
      eqV rt bd (.int 1) w2 = .ok r w3 → truthV rt r w3 = .ok false w4 →
      FloatInto rt a w4 (f rt a (.obj ob) .none w) fun x w5 =>
        After (rt.toFloat (.obj ob) w5) (f rt a (.obj ob) .none w) fun y w6 =>
          f rt a (.obj ob) .none w = rt.binary .pow (.float x) (.float y) w6) ∧
    -- an instance of a float subclass, then of a complex subclass
    (∀ ob x0 w1 w2, rt.isRational ob w = .ok false w1 → rt.floatOf ob w1 = .ok (some x0) w2 →
      FloatInto rt a w2 (f rt a (.obj ob) .none w) fun x w3 =>
        f rt a (.obj ob) .none w = rt.binary .pow (.float x) (.obj ob) w3) ∧
    (∀ ob w1 w2 w3, rt.isRational ob w = .ok false w1 → rt.floatOf ob w1 = .ok none w2 →
      rt.isComplexTy ob w2 = .ok true w3 →
      FloatInto rt a w3 (f rt a (.obj ob) .none w) fun x w4 =>
        f rt a (.obj ob) .none w = rt.binary .pow (.float x) (.obj ob) w4) ∧
    -- `floatF`, in which the clause of `PowIs` for a Fraction exponent is written
    FloatInto rt a w (floatF rt a w) fun x w1 => floatF rt a w = .ok x w1

/-- `a.__pow__(b, modulo)`, for a Fraction `a` with int slots `n`, `d` where not said otherwise.

A modulus gives `NotImplemented`. A Rational exponent with denominator 1 is an exact power
(`powIntR` for an int `p`, whose slots are again in lowest terms with a positive denominator when
`n`, `d` are, and have the value `(n/d)**p`; `PowExactInto` for any numerator object `p` and any
slots of `a`); any other Rational exponent is `float(a) ** float(b)`; a
float or complex exponent is `float(a) ** b`; anything else is `NotImplemented`. An object is
asked `isinstance(b, numbers.Rational)`, `denominator`, `== 1`, `numerator`, or `isinstance`
against `float` and `complex`, in this order, each exception propagating and `a`'s slots read
afterwards. The last clause, `PowSlots`, covers every operand and modulus for slots of any kind. -/
def PowIs (f : Rt → Nat → Val → Val → M Val) : Prop :=
  (∀ (rt : Rt) (a : Nat) (o : FObj) (w : W) (n d : Int), w.fracs[a]? = some o → o.num = .int n → o.den = .int d →
    (∀ b m, m ≠ .none → f rt a b m w = .ok .notImpl w) ∧
    (∀ p : Int, f rt a (.int p) .none w = powIntR rt n d p w) ∧
    (∀ b : Bool, f rt a (.bool b) .none w = powIntR rt n d (if b then 1 else 0) w) ∧
    (∀ j o' p q, w.fracs[j]? = some o' → o'.num = .int p → o'.den = .int q →
      f rt a (.frac j) .none w = if q = 1 then powIntR rt n d p w
        else match trueDiv n d with
          | .error e => .error e w
          | .ok x => match trueDiv p q with
            | .error e => .error e w
            | .ok y => rt.binary .pow (.float x) (.float y) w) ∧
    (∀ x : F64, f rt a (.float x) .none w = floatPowR rt n d (.float x) w) ∧
    (∀ re im : F64, f rt a (.complex re im) .none w = floatPowR rt n d (.complex re im) w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → f rt a v .none w = .ok .notImpl w)) ∧
  (∀ (rt : Rt) (a ob : Nat) (w : W),
    (∀ e w1, rt.isRational ob w = .error e w1 → f rt a (.obj ob) .none w = .error e w1) ∧
    (∀ w1, rt.isRational ob w = .ok true w1 →
      (∀ e w2, rt.denominator ob w1 = .error e w2 → f rt a (.obj ob) .none w = .error e w2) ∧
      (∀ bd w2, rt.denominator ob w1 = .ok bd w2 →
        (∀ e w3, eqV rt bd (.int 1) w2 = .error e w3 → f rt a (.obj ob) .none w = .error e w3) ∧
        (∀ r w3, eqV rt bd (.int 1) w2 = .ok r w3 →
          (∀ e w4, truthV rt r w3 = .error e w4 → f rt a (.obj ob) .none w = .error e w4) ∧
          (∀ w4, truthV rt r w3 = .ok true w4 →
            (∀ e w5, rt.numerator ob w4 = .error e w5 → f rt a (.obj ob) .none w = .error e w5) ∧
            (∀ p w5, rt.numerator ob w4 = .ok p w5 → PowExactInto rt a p w5 (f rt a (.obj ob) .none w)) ∧
            (∀ p w5 o5 n d, rt.numerator ob w4 = .ok (.int p) w5 → w5.fracs[a]? = some o5 →
              o5.num = .int n → o5.den = .int d → f rt a (.obj ob) .none w = powIntR rt n d p w5)) ∧
          (∀ w4 o4 n d, truthV rt r w3 = .ok false w4 → w4.fracs[a]? = some o4 →
              o4.num = .int n → o4.den = .int d →
            (∀ e, trueDiv n d = .error e → f rt a (.obj ob) .none w = .error e w4) ∧
            (∀ x, trueDiv n d = .ok x →
              (∀ e w5, rt.toFloat (.obj ob) w4 = .error e w5 → f rt a (.obj ob) .none w = .error e w5) ∧
              (∀ y w5, rt.toFloat (.obj ob) w4 = .ok y w5 →
                f rt a (.obj ob) .none w = rt.binary .pow (.float x) (.float y) w5)))))) ∧
    (∀ w1, rt.isRational ob w = .ok false w1 →
      (∀ e w2, rt.floatOf ob w1 = .error e w2 → f rt a (.obj ob) .none w = .error e w2) ∧
      (∀ x w2 o2 n d, rt.floatOf ob w1 = .ok (some x) w2 → w2.fracs[a]? = some o2 →
        o2.num = .int n → o2.den = .int d → f rt a (.obj ob) .none w = floatPowR rt n d (.obj ob) w2) ∧
      (∀ w2, rt.floatOf ob w1 = .ok none w2 →
        (∀ e w3, rt.isComplexTy ob w2 = .error e w3 → f rt a (.obj ob) .none w = .error e w3) ∧
        (∀ w3, rt.isComplexTy ob w2 = .ok false w3 → f rt a (.obj ob) .none w = .ok .notImpl w3) ∧
        (∀ w3 o3 n d, rt.isComplexTy ob w2 = .ok true w3 → w3.fracs[a]? = some o3 →
          o3.num = .int n → o3.den = .int d →
          f rt a (.obj ob) .none w = floatPowR rt n d (.obj ob) w3)))) ∧
  -- a Fraction exponent `b`, whatever its slots and `a`'s: `b._denominator == 1`, its truth value,
  -- then the exact power by `b._numerator`, or `float(a) ** float(b)`
  (∀ (rt : Rt) (a j : Nat) (o' : FObj) (w : W), w.fracs[j]? = some o' →
    After (eqV rt o'.den (.int 1) w) (f rt a (.frac j) .none w) fun r w1 =>
    After (truthV rt r w1) (f rt a (.frac j) .none w) fun one w2 =>
      (one = true → ∀ o2, w2.fracs[j]? = some o2 → PowExactInto rt a o2.num w2 (f rt a (.frac j) .none w)) ∧
      (one = false → After (floatF rt a w2) (f rt a (.frac j) .none w) fun x w3 =>
        After (floatF rt j w3) (f rt a (.frac j) .none w) fun y w4 =>
          f rt a (.frac j) .none w = rt.binary .pow (.float x) (.float y) w4)) ∧
  -- the exact power: lowest terms, positive denominator, value `(n/d)**p`
  (∀ (rt : Rt) (w : W) (n d p : Int), (rt.cls 0).abstract = [] → 0 < d → Int.gcd n d = 1 →
    (0 ≤ p ∨ n ≠ 0) → ∃ r s : Int, powIntR rt n d p w = stored 0 (.int r) (.int s) w ∧
      0 < s ∧ Int.gcd r s = 1 ∧ (0 ≤ p → r * d ^ p.natAbs = n ^ p.natAbs * s) ∧
      (p < 0 → r * n ^ p.natAbs = d ^ p.natAbs * s)) ∧
  (∀ (rt : Rt) (w : W) (p : Int), p < 0 →
    powIntR rt 0 1 p w = .error (.zeroDivisionError "Fraction(1, 0)") w) ∧
  -- any slots of `a`
  PowSlots f

/-- `Fraction.__pow__`. -/
def PowBody : Prop := PowIs @powF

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
            pctV, strV, strInt, liftPy, hl]
        · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, negV, h1, h2, eqV,
            pctV, strV, strInt, liftPy, hl, decStr, String.append_assoc]
      · simp [powInt, powIntR, h, hn, hd, geV, truthV, powV, hp, cmpV, Op.int, hn0, hz, negV, h1, h2, eqV]

theorem floatF_eq (rt : Rt) (a : Nat) (o : FObj) (w : W) (n d : Int) (h : w.fracs[a]? = some o)
    (hn : o.num = .int n) (hd : o.den = .int d) : floatF rt a w = match trueDiv n d with
      | .ok x => .ok x w
      | .error e => .error e w := by
  rcases h1 : trueDiv n d with e | x <;> simp [floatF, h, hn, hd, toIntV, liftPy, h1]

theorem powInt_into (rt : Rt) (a : Nat) (p : Val) (w : W) : PowExactInto rt a p w (powInt rt a p w) := by
  refine ⟨fun e w1 h1 => ?_, fun r w1 h1 => ⟨fun e w2 h2 => ?_, fun z w2 h2 o2 ho2 => ⟨fun hz => ⟨fun e w3 h3 => ?_,
    fun n w3 h3 o3 ho3 => ⟨fun e w4 h4 => ?_, fun d w4 h4 => ?_⟩⟩, fun hz => ⟨fun e w3 h3 => ?_, fun r3 w3 h3 =>
      ⟨fun e w4 h4 => ?_, fun z4 w4 h4 o4 ho4 => ⟨fun hz4 => ⟨fun e w5 h5 => ?_, fun k w5 h5 => ⟨fun e w6 h6 => ?_,
        fun n w6 h6 o6 ho6 => ⟨fun e w7 h7 => ?_, fun k7 w7 h7 => ⟨fun e w8 h8 => ?_, fun d w8 h8 => ?_⟩⟩⟩⟩,
        fun hz4 => ⟨fun e w5 h5 => ?_, fun r5 w5 h5 => ⟨fun e w6 h6 => ?_, fun z6 w6 h6 o6 ho6 =>
          ⟨fun hz6 => ⟨fun e w7 h7 => ?_, fun k w7 h7 => ⟨fun e w8 h8 => ?_, fun x w8 h8 => ⟨fun e w9 h9 => ?_,
            fun s w9 h9 => ?_⟩⟩⟩, fun hz6 => ⟨fun e w7 h7 => ?_, fun ad w7 h7 => ⟨fun e w8 h8 => ?_, fun k w8 h8 =>
              ⟨fun e w9 h9 => ?_, fun n w9 h9 o9 ho9 => ⟨fun e w10 h10 => ?_, fun an w10 h10 => ⟨fun e w11 h11 => ?_,
                fun k11 w11 h11 => ⟨fun e w12 h12 => ?_, fun d w12 h12 => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [powInt, h1]
  · simp [powInt, h1, h2]
  all_goals subst hz
  · simp [powInt, h1, h2, ho2, h3]
  · simp [powInt, h1, h2, ho2, h3, ho3, h4]
  · simp [powInt, h1, h2, ho2, h3, ho3, h4]
  · simp [powInt, h1, h2, ho2, h3]
  · simp [powInt, h1, h2, ho2, h3, h4]
  all_goals subst hz4
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6]
  all_goals subst hz6
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9, ho9, h10]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9, ho9, h10, h11]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9, ho9, h10, h11, h12]
  · simp [powInt, h1, h2, ho2, h3, h4, ho4, h5, h6, ho6, h7, h8, h9, ho9, h10, h11, h12]

theorem powF_frac (rt : Rt) (a j : Nat) (o' : FObj) (w : W) (h : w.fracs[j]? = some o') :
    After (eqV rt o'.den (.int 1) w) (powF rt a (.frac j) .none w) fun r w1 =>
    After (truthV rt r w1) (powF rt a (.frac j) .none w) fun one w2 =>
      (one = true → ∀ o2, w2.fracs[j]? = some o2 → PowExactInto rt a o2.num w2 (powF rt a (.frac j) .none w)) ∧
      (one = false → After (floatF rt a w2) (powF rt a (.frac j) .none w) fun x w3 =>
        After (floatF rt j w3) (powF rt a (.frac j) .none w) fun y w4 =>
          powF rt a (.frac j) .none w = rt.binary .pow (.float x) (.float y) w4) := by
  refine ⟨fun e w1 h1 => ?_, fun r w1 h1 => ⟨fun e w2 h2 => ?_, fun z w2 h2 => ⟨fun hz o2 ho2 => ?_, fun hz =>
    ⟨fun e w3 h3 => ?_, fun x w3 h3 => ⟨fun e w4 h4 => ?_, fun y w4 h4 => ?_⟩⟩⟩⟩⟩
  · simp [powF, isRational, denominatorOf, h, h1]
  · simp [powF, isRational, denominatorOf, h, h1, h2]
  all_goals subst hz
  · have := powInt_into rt a o2.num w2
    simpa [powF, isRational, denominatorOf, h, h1, h2, numeratorOf, ho2] using this
  · simp [powF, isRational, denominatorOf, h, h1, h2, h3]
  · simp [powF, isRational, denominatorOf, h, h1, h2, h3, toFloatV, h4]
  · simp [powF, isRational, denominatorOf, h, h1, h2, h3, toFloatV, h4]

/-- What starts with `float(a)` and goes on with `k`. -/
theorem floatF_into {β : Type} (rt : Rt) (a : Nat) (w : W) (k : F64 → M β) :
    FloatInto rt a w ((floatF rt a >>= k) w) fun x w1 => (floatF rt a >>= k) w = k x w1 := by
  refine fun o ho => ⟨fun e w1 h1 => ?_, fun n w1 h1 o1 ho1 => ⟨fun e w2 h2 => ?_, fun d w2 h2 =>
    ⟨fun e h3 => ?_, fun x h3 => ?_⟩⟩⟩
  · simp [floatF, ho, h1]
  · simp [floatF, ho, h1, ho1, h2]
  · simp [floatF, ho, h1, ho1, h2, liftPy, h3]
  · simp [floatF, ho, h1, ho1, h2, liftPy, h3]

theorem powSlots_proven : PowSlots @powF := by
  intro rt a w
  refine ⟨fun b m hm => ?_, fun p => ?_, fun b => ?_, fun v hv => ?_, fun v hv => ?_,
    fun ob bd r w1 w2 w3 w4 h1 h2 h3 h4 => ?_, fun ob x0 w1 w2 h1 h2 => ?_, fun ob w1 w2 w3 h1 h2 h3 => ?_, ?_⟩
  · simp [powF, hm]
  · have := powInt_into rt a (.int p) w
    simpa [powF, isRational, denominatorOf, numeratorOf, eqV, truthV] using this
  · have := powInt_into rt a (.int (if b then 1 else 0)) w
    simpa [powF, isRational, denominatorOf, numeratorOf, eqV, truthV] using this
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ <;>
      simp [powF, isRational, floatOf, isComplexTy]
  · have e : powF rt a v .none w = (floatF rt a >>= fun x => rt.binary .pow (.float x) v) w := by
      rcases hv with ⟨x, rfl⟩ | ⟨re, im, rfl⟩ <;> simp [powF, isRational, floatOf, isComplexTy]
    rw [e]; exact floatF_into rt a w _
  · have e : powF rt a (.obj ob) .none w =
        (floatF rt a >>= fun x => rt.toFloat (.obj ob) >>= fun y => rt.binary .pow (.float x) (.float y)) w4 := by
      simp [powF, isRational, denominatorOf, h1, h2, h3, h4, toFloatV]
    rw [e]
    intro o ho
    have h := floatF_into rt a w4 (fun x => rt.toFloat (.obj ob) >>= fun y => rt.binary .pow (.float x) (.float y)) o ho
    refine ⟨h.1, fun n w5 h5 o1 ho1 => ⟨((h.2 n w5 h5) o1 ho1).1, fun d w6 h6 => ?_⟩⟩
    have h' := ((h.2 n w5 h5) o1 ho1).2 d w6 h6
    refine ⟨h'.1, fun x hx => ⟨fun e w7 h7 => ?_, fun y w7 h7 => ?_⟩⟩
    · rw [h'.2 x hx]; simp [h7]
    · rw [h'.2 x hx]; simp [h7]
  · have e : powF rt a (.obj ob) .none w = (floatF rt a >>= fun x => rt.binary .pow (.float x) (.obj ob)) w2 := by
      simp [powF, isRational, floatOf, h1, h2]
    rw [e]; exact floatF_into rt a w2 _
  · have e : powF rt a (.obj ob) .none w = (floatF rt a >>= fun x => rt.binary .pow (.float x) (.obj ob)) w3 := by
      simp [powF, isRational, floatOf, isComplexTy, h1, h2, h3]
    rw [e]; exact floatF_into rt a w3 _
  · have h := floatF_into rt a w (pure : F64 → M F64)
    have e : (floatF rt a >>= (pure : F64 → M F64)) w = floatF rt a w := by
      simp only [bind, EStateM.bind]; cases floatF rt a w <;> rfl
    rw [e] at h; exact h

theorem powBody_proven : PowBody := by
  refine ⟨fun rt a o w n d h hn hd => ⟨fun b m hm => ?_, fun p => ?_, fun b => ?_, fun j o' p q hj hp hq => ?_,
      fun x => ?_, fun re im => ?_, fun v hv => ?_⟩, fun rt a ob w => ⟨fun e w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_,
        fun bd w2 h2 => ⟨fun e w3 h3 => ?_, fun r w3 h3 => ⟨fun e w4 h4 => ?_, fun w4 h4 => ⟨fun e w5 h5 => ?_, fun p w5 h5 => ?_,
          fun p w5 o5 n d h5 ho hn hd => ?_⟩, fun w4 o4 n d h4 ho hn hd => ⟨fun e h5 => ?_, fun x h5 =>
            ⟨fun e w5 h6 => ?_, fun y w5 h6 => ?_⟩⟩⟩⟩⟩, fun w1 h1 => ⟨fun e w2 h2 => ?_,
              fun x w2 o2 n d h2 ho hn hd => ?_, fun w2 h2 => ⟨fun e w3 h3 => ?_, fun w3 h3 => ?_,
                fun w3 o3 n d h3 ho hn hd => ?_⟩⟩⟩, powF_frac, fun rt w n d p h0 hd hg hp => ?_, fun rt w p hp => ?_,
                  powSlots_proven⟩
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
  · have := powInt_into rt a p w5
    simpa [powF, isRational, h1, denominatorOf, h2, h3, h4, numeratorOf, h5] using this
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
