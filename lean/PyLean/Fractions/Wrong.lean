import PyLean.Fractions.ObjEq
import PyLean.Fractions.ObjPow
import PyLean.Fractions.ObjLimit
import PyLean.Fractions.FormatText

/-!
Wrong functions that the statements about `_format_general`, `_format_float_style`, `__new__`,
`__eq__`, `__pow__` and `limit_denominator` reject; most of them satisfied an earlier statement.
-/

namespace PyLean.Fractions

open PyLean

/-! ## `_format_general` and `_format_float_style` -/

/-- Twenty nines, as a width or a precision. -/
def nines : List Char := List.replicate 20 '9'

/-- A width with nothing else. -/
def wSpec (l : List Char) : GenSpec := ⟨none, none, [], false, some l, none⟩

/-- `[0][width].[precision]type`. -/
def fSpec (zp : Bool) (w p : Option (List Char)) (t : Char) : FloatSpec :=
  ⟨none, none, [], false, false, zp, w, none, p, none, t⟩

theorem digitsT_of {l : List Char} (h0 : l ≠ []) (h : l.all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) = true) :
    DigitsT l :=
  ⟨h0, fun c hc => by simpa using List.all_eq_true.mp h c hc⟩

theorem wSpec_valid {l : List Char} (h : DigitsT l) (h0 : l.head? ≠ some '0') : (wSpec l).Valid :=
  ⟨fun h => absurd rfl h, fun c hc => (by cases hc), Or.inl rfl, fun l hl => by cases hl; exact ⟨h, Or.inr h0⟩,
    fun c hc => (by cases hc)⟩

theorem fSpec_valid {zp : Bool} {w p : Option (List Char)} {t : Char} (h1 : ∀ l, w = some l → DigitsT l)
    (h2 : zp = true → w ≠ none) (h3 : ∀ l, w = some l → l.head? ≠ some '0') (h4 : ∀ l, p = some l → DigitsT l)
    (h5 : FloatC t) : (fSpec zp w p t).Valid :=
  ⟨fun h => absurd rfl h, fun c hc => (by cases hc), Or.inl rfl, h1, h2, fun _ l hl => Or.inr (h3 l hl),
    fun c hc => (by cases hc), h4, fun c hc => (by cases hc), h5⟩

theorem nines_digits : DigitsT nines := digitsT_of (by decide) (by decide)

/-- Any function that pads without converting the count (here it gives some text). -/
def noOverflow (r : Py (List Char)) : Py (List Char) :=
  match r with
  | .error (.overflowError _) => .ok []
  | r => r

/-- What a statement about `1/3` with a width of twenty nines says. -/
theorem general_nines {f : Frac → GenSpec → Bool → Py (List Char)} (h : GeneralIs f) (warm : Bool) :
    f ⟨1, 3⟩ (wSpec nines) warm = .error (.overflowError (if warm then "Python int too large to convert to C ssize_t"
      else "cannot fit 'int' into an index-sized integer")) :=
  (((h warm 1 3 _ (by decide) (wSpec_valid nines_digits (by decide))).2 (fun l hl => by cases hl; decide)).2
    (by decide) (fun _ => by decide)).1 (by decide)

/-- `sys.maxsize + 1`: more than `sys.maxsize`, but the count of fill characters is not. -/
def maxsize1 : List Char := "9223372036854775808".toList

theorem general_maxsize1 {f : Frac → GenSpec → Bool → Py (List Char)} (h : GeneralIs f) (warm : Bool) :
    ∃ t, f ⟨1, 3⟩ (wSpec maxsize1) warm = .ok t :=
  ⟨_, (((h warm 1 3 _ (by decide) (wSpec_valid (digitsT_of (by decide) (by decide)) (by decide))).2
    (fun l hl => by cases hl; decide)).2 (by decide) (fun _ => by decide)).2 (by decide)⟩

theorem wrongFormatGeneral :
    -- a text for every width; the same exception text for the specialized `*`; every width above
    -- `sys.maxsize` refused, not the count
    ¬GeneralIs (fun x m warm => noOverflow (formatGeneral x m warm)) ∧
    ¬GeneralIs (fun x m _ => formatGeneral x m false) ∧
    ¬GeneralIs (fun x m warm => if numOf m.width 0 > maxsize then .error (.overflowError (repeatMsg warm))
      else formatGeneral x m warm) := by
  have h0 := general_nines formatGeneralText_proven
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := general_nines h false
    simp only [h0, noOverflow] at this
    exact nomatch this
  · have := general_nines h true
    rw [h0] at this
    injection this with this; injection this with this
    exact absurd this (by decide)
  · obtain ⟨t, ht⟩ := general_maxsize1 h false
    rw [ite_eq_left (by decide)] at ht
    exact nomatch ht

/-- `0 <= numDigits` bounds for the small numbers used here. -/
theorem numDigits_small {n : Nat} (h : n < 10 ^ 30) : numDigits n ≤ maxStrDigits := by
  have := (numDigits_le_iff (n := n) (k := 30) (by decide)).mpr h
  unfold maxStrDigits; omega

/-- `format(Fraction(1), '0<nines>.3e')`. -/
theorem float_zeropad {f : Frac → FloatSpec → Bool → Py (List Char)} (h : FloatIs f) (warm : Bool) :
    f ⟨0, 1⟩ (fSpec true (some nines) (some ['3']) 'e') warm =
      .error (.overflowError "Python int too large to convert to C ssize_t") := by
  have hv : (fSpec true (some nines) (some ['3']) 'e').Valid := fSpec_valid (fun l hl => by cases hl; exact nines_digits)
    (fun _ => by decide) (fun l hl => by cases hl; decide)
    (fun l hl => by cases hl; exact digitsT_of (by decide) (by decide)) (by simp [FloatC])
  have h1 := ((((h warm 0 1 _ (by decide) hv).2 (fun l hl => by cases hl; decide)).2
    (fun l hl => by cases hl; decide)).2.1 (Or.inl rfl)).2 false 0 (-3) (by decide)
  exact (((h1.2.2 (by decide)).2 (by decide)).1 (Or.inl rfl)).1 (by decide)

/-- `format(Fraction(0), '.<nines>e')`. -/
theorem float_zero_e {f : Frac → FloatSpec → Bool → Py (List Char)} (h : FloatIs f) (warm : Bool) :
    f ⟨0, 1⟩ (fSpec false none (some nines) 'e') warm =
      .error (.valueError "Too many decimal digits in format string") := by
  have hv : (fSpec false none (some nines) 'e').Valid := fSpec_valid (fun l hl => by cases hl)
    (fun h => by cases h) (fun l hl => by cases hl) (fun l hl => by cases hl; exact nines_digits) (by simp [FloatC])
  have hp : numOf (fSpec false none (some nines) 'e').precision 6 = 99999999999999999999 := by decide
  have h0 := ((((h warm 0 1 _ (by decide) hv).2 (fun l hl => by cases hl)).2
    (fun l hl => by cases hl; decide)).2.1 (Or.inl rfl)).2
  simp only [hp] at h0
  have h1 := h0 false 0 (1 - ((99999999999999999999 + 1 : Nat) : Int)) rfl
  exact h1.2.1 (numDigits_small (by decide)) (by decide)

/-- `sys.maxsize` as a precision. -/
def maxsize0 : List Char := "9223372036854775807".toList

/-- `format(Fraction(0), '.<sys.maxsize>g')`. -/
theorem float_zero_g {f : Frac → FloatSpec → Bool → Py (List Char)} (h : FloatIs f) (warm : Bool) :
    ∃ t, f ⟨0, 1⟩ (fSpec false none (some maxsize0) 'g') warm = .ok t := by
  have hv : (fSpec false none (some maxsize0) 'g').Valid := fSpec_valid (fun l hl => by cases hl)
    (fun h => by cases h) (fun l hl => by cases hl)
    (fun l hl => by cases hl; exact digitsT_of (by decide) (by decide)) (by simp [FloatC])
  have hp : numOf (fSpec false none (some maxsize0) 'g').precision 6 = 9223372036854775807 := by decide
  have hw : numOf (fSpec false none (some maxsize0) 'g').width 0 = 0 := rfl
  have h0 := ((((h warm 0 1 _ (by decide) hv).2 (fun l hl => by cases hl)).2
    (fun l hl => by cases hl; decide)).2.2 (Or.inl rfl)).2
  simp only [hp, hw, show max 9223372036854775807 1 = 9223372036854775807 from rfl] at h0
  have h1 := (h0 false 0 (1 - ((9223372036854775807 : Nat) : Int)) rfl).2 (by omega)
  exact ⟨_, (((h1.2.2 (by decide)).2 (by decide)).2 (by
    rintro (h | ⟨h, -⟩)
    · cases h
    · cases h)).2 (Nat.zero_le _)⟩

theorem wrongFormatFloat :
    -- a text for every width; `fill * count`'s exception text also for `zfill`; `0.000...` for a
    -- zero with a huge precision; 'g' refused from the same precision on as 'e'
    ¬FloatIs (fun x m warm => noOverflow (formatFloat x m warm)) ∧
    ¬FloatIs (fun x m warm => match formatFloat x m warm with
      | .error (.overflowError _) => .error (.overflowError (repeatMsg warm))
      | r => r) ∧
    ¬FloatIs (fun x m warm => match formatFloat x m warm with
      | .error (.valueError "Too many decimal digits in format string") => .ok ['0']
      | r => r) ∧
    ¬FloatIs (fun x m warm => if numOf m.precision 6 ≥ maxsize then
      .error (.valueError "Too many decimal digits in format string") else formatFloat x m warm) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := float_zeropad h false
    simp only [float_zeropad formatFloatText_proven, noOverflow] at this
    exact nomatch this
  · have := float_zeropad h false
    simp only [float_zeropad formatFloatText_proven] at this
    injection this with this; injection this with this
    exact absurd this (by decide)
  · have := float_zero_e h false
    simp only [float_zero_e formatFloatText_proven] at this
    exact nomatch this
  · obtain ⟨t, ht⟩ := float_zero_g h false
    rw [ite_eq_left (by decide)] at ht
    exact nomatch ht

end PyLean.Fractions

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-! ## Objects -/

def noAnswer {α : Type} : M α := throw (.named "NoAnswer" "")

/-- A runtime in which every object is a `numbers.Rational` with numerator `.obj 5` and denominator
`den`, and the operators answer as told. -/
def rtW (den : Val) (binary : BOp → Val → Val → M Val) (gcd : M Val) : Rt where
  cls _ := ⟨[], [], [], fun _ => noAnswer⟩
  richcmpOf _ _ := none
  isRational _ := pure true
  isIntegral _ := noAnswer
  floatOf _ := noAnswer
  isDecimal _ := noAnswer
  isType _ := noAnswer
  hasRatio _ := noAnswer
  ratio _ := noAnswer
  numerator _ := pure (.obj 5)
  denominator _ := pure den
  typeName _ := []
  repr _ := noAnswer
  str _ := pure ['n']
  truth _ := noAnswer
  toInt _ := noAnswer
  unary _ _ := pure (.obj 4)
  binary := binary
  isFraction _ := noAnswer
  isIntTy _ := noAnswer
  isComplexTy _ := noAnswer
  isReal _ := noAnswer
  isComplexABC _ := noAnswer
  strOf _ := noAnswer
  imag _ := noAnswer
  real _ := noAnswer
  toFloat _ := pure (F64.zero false)
  toComplex _ := noAnswer
  ratioSeq _ := noAnswer
  gcd _ _ := gcd
  ctor2 _ _ := noAnswer

/-- What can be compared of a result: the exception's class, the value, the heap. -/
def seen (r : EStateM.Result PyExc W Val) : Option String × Option Val × List FObj :=
  match r with
  | .ok v w => (none, some v, w.fracs)
  | .error e w => (some e.className, none, w.fracs)

/-! ### `__new__` -/

/-- `Fraction(x, y)` with another common tail for products that are not both ints. -/
def pairWith (tail : Rt → Val → Val → M (Val × Val)) (rt : Rt) (D : DecTwin) (c : Nat) (x y : Val) : M Val := do
  match x, y with
  | .obj a, .obj b => do
    let nn ← rt.numerator a
    let dd ← rt.denominator b
    let n ← mulV rt nn dd
    let dn ← rt.numerator b
    let nd ← rt.denominator a
    let d ← mulV rt dn nd
    let (n, d) ← match n, d with
      | .int n, .int d => newTail rt (.int n) (.int d)
      | n, d => tail rt n d
    mkF c n d
  | x, y => newF rt D c x y

/-- Products are `.obj 7`, quotients `.obj 9`; `eq0` is the answer of `== 0`. -/
def binNew (eq0 : Bool) : BOp → Val → Val → M Val
  | .mul, _, _ => pure (.obj 7)
  | .eq, _, _ => pure (.bool eq0)
  | .ifloordiv, _, _ => pure (.obj 9)
  | .floordiv, _, _ => pure (.obj 8)
  | .cmp _, _, _ => pure (.bool false)
  | _, _, _ => noAnswer

def w0 : W := ⟨[], 0⟩

/-- The tail for two objects under `rtW`, from any `TwoArgIs` function. -/
theorem two_tail {f : Rt → DecTwin → Nat → Val → Val → M Val} (h : TwoArgIs f) (eq0 : Bool) (gcd : M Val) :
    TailInto (rtW (.obj 6) (binNew eq0) gcd) 0 (.obj 7) (.obj 7) w0
      (f (rtW (.obj 6) (binNew eq0) gcd) DecTwin.c 0 (.obj 0) (.obj 1) w0) :=
  (((((((((h (rtW (.obj 6) (binNew eq0) gcd) DecTwin.c 0 w0 rfl).2.1 (.obj 0) (.obj 1) (by decide)
    (by rintro ⟨⟨_, h⟩, _⟩; cases h)).2.2 w0 rfl).2.2 w0 rfl).2 _ w0 rfl).2 _ w0 rfl).2 _ w0 rfl).2 _ w0 rfl).2
      _ w0 rfl).2 _ w0 rfl |>.1

theorem wrongNew :
    -- the products stored unreduced; a zero denominator accepted; an exception of `gcd` ignored
    ¬TwoArgIs (pairWith fun _ n d => pure (n, d)) ∧
    ¬TwoArgIs (pairWith fun rt n d => do
      let g ← gcdV rt n d
      return (← ifloordivV rt n g, ← ifloordivV rt d g)) ∧
    ¬TwoArgIs (pairWith fun rt n d => tryCatch (newTail rt n d) fun _ => pure (n, d)) ∧
    -- `//` in place of `//=`
    ¬TwoArgIs (pairWith fun rt n d => do
      if ← truthV rt (← eqV rt d (.int 0)) then
        let s ← pctV rt n
        throw (.zeroDivisionError (String.ofList ("Fraction(".toList ++ s ++ ", 0)".toList)))
      let g ← gcdV rt n d
      let g ← if ← truthV rt (← cmpV rt .lt d (.int 0)) then negV rt g else pure g
      return (← floordivV rt n g, ← floordivV rt d g)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := two_tail h false (pure (.obj 8))
    have h2 := ((((((h1.2 _ w0 rfl).2 _ w0 rfl).2 rfl).2 _ w0 rfl).2 _ w0 rfl).2 _ w0 rfl).2 rfl
    exact absurd (congrArg seen ((h2.2 _ w0 rfl).2 _ w0 rfl)) (by decide)
  · have h1 := two_tail h true (pure (.obj 8))
    exact absurd (congrArg seen ((((h1.2 _ w0 rfl).2 _ w0 rfl).1 rfl).2 _ w0 rfl)) (by decide)
  · have h1 := two_tail h false noAnswer
    exact absurd (congrArg seen ((((h1.2 _ w0 rfl).2 _ w0 rfl).2 rfl).1 _ w0 rfl)) (by decide)
  · have h1 := two_tail h false (pure (.obj 8))
    have h2 := ((((((h1.2 _ w0 rfl).2 _ w0 rfl).2 rfl).2 _ w0 rfl).2 _ w0 rfl).2 _ w0 rfl).2 rfl
    exact absurd (congrArg seen ((h2.2 _ w0 rfl).2 _ w0 rfl)) (by decide)

/-! ### `__eq__` -/

/-- A `Fraction` with an object as numerator and denominator 1, then `1/1` and `1/2`. -/
def wE : W := ⟨[⟨0, .obj 3, .int 1⟩, ⟨0, .int 1, .int 1⟩, ⟨0, .int 1, .int 2⟩], 0⟩

/-- `==` between that object and anything is true. -/
def rtE : Rt := rtW (.int 1) (fun _ _ _ => pure (.bool true)) noAnswer

/-- `g` for a Fraction operand when `a`'s numerator is not an int, else `__eq__`. -/
def eqBut (g : M Val) (rt : Rt) (a : Nat) (b : Val) : M Val := fun w =>
  match (w.fracs[a]?).map FObj.num, b with
  | some (.int _), b => eqF rt a b w
  | _, .frac _ => g w
  | _, b => eqF rt a b w

theorem eq_frac {f : Rt → Nat → Val → M Val} (h : EqIs f) (j : Nat) (o : FObj) (hj : wE.fracs[j]? = some o)
    (d : Int) (hd : o.den = .int d) : f rtE 0 (.frac j) wE = .ok (.bool (1 == d)) wE := by
  have h1 := ((h rtE 0 _ wE rfl).2.2.1 j _ o rfl hj).2 (.bool true) wE (by cases hn : o.num <;> rfl)
  exact (((h1.2 true wE rfl).2 rfl _ o rfl hj).2 _ wE (by rw [hd]; rfl)) trivial

theorem wrongEq :
    -- `NotImplemented`, always `False`, or the denominators ignored for a Fraction operand when a
    -- slot is not an int; `False` for every finite float then
    ¬EqIs (eqBut (pure .notImpl)) ∧
    ¬EqIs (eqBut (pure (.bool false))) ∧
    ¬EqIs (eqBut (pure (.bool true))) ∧
    ¬EqIs (fun rt a b w => match (w.fracs[a]?).map FObj.num, b with
      | some (.obj _), .float _ => .ok (.bool false) w
      | _, b => eqF rt a b w) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg seen (eq_frac h 1 _ rfl 1 rfl)) (by decide)
  · exact absurd (congrArg seen (eq_frac h 1 _ rfl 1 rfl)) (by decide)
  · exact absurd (congrArg seen (eq_frac h 2 _ rfl 2 rfl)) (by decide)
  · obtain ⟨p, q, -, -, -, h1⟩ := ((h rtE 0 _ wE rfl).2.2.2.2.1 F64.one (by decide)).2 rfl
    have h2 := ((h1 _ _ rfl rfl).2 (.bool true) _ rfl).2 true _ rfl
    have h3 := (h2.2 rfl _ _ rfl rfl).2 _ _ rfl (by simp)
    have := congrArg (fun r => (seen r).2.2.length) h3
    exact absurd this (by simp [seen, wE])

/-! ### `__pow__` -/

/-- `2/3`, and a Fraction exponent whose numerator is an object. -/
def wP : W := ⟨[⟨0, .int 2, .int 3⟩, ⟨0, .obj 5, .int 1⟩], 0⟩

/-- The exponent's `>= 0` answers `nonneg`; `x ** y` shows its operands. -/
def rtP (nonneg : Bool) : Rt := rtW (.int 1) (fun op x y => match op with
  | .ge => pure (.bool nonneg)
  | .pow => pure (.pair x y)
  | _ => noAnswer) noAnswer

/-- `g` for an exponent whose numerator is not an int, else `__pow__`. -/
def powBut (g : Rt → Nat → Val → M Val) (rt : Rt) (a : Nat) (b m : Val) : M Val := fun w =>
  match b with
  | .obj ob => match rt.numerator ob w with
    | .ok (.int _) _ => powF rt a b m w
    | _ => g rt a b w
  | b => powF rt a b m w

theorem pow_obj {f : Rt → Nat → Val → Val → M Val} (h : PowIs f) (nonneg : Bool) :
    PowExactInto (rtP nonneg) 0 (.obj 5) wP (f (rtP nonneg) 0 (.obj 0) .none wP) :=
  ((((((h.2.1 (rtP nonneg) 0 0 wP).2.1 wP rfl).2 _ wP rfl).2 _ wP rfl).2.1 wP rfl).2.1 _ wP rfl)

theorem wrongPow :
    -- `float(a) ** float(b)`, or `NotImplemented`, for an object numerator; `p` for `-p`;
    -- `NotImplemented` for a Fraction exponent with such a numerator
    ¬PowIs (powBut fun rt a b => do rt.binary .pow (.float (← floatF rt a)) (.float (← toFloatV rt b))) ∧
    ¬PowIs (powBut fun _ _ _ => pure .notImpl) ∧
    ¬PowIs (powBut fun rt a b => do
      let p ← numeratorOf rt b
      let s ← getF a
      if ← truthV rt (← geV rt p (.int 0)) then
        fromCoprimeInts rt 0 (← powV rt s.num p) (← powV rt s.den p)
      else fromCoprimeInts rt 0 (← powV rt s.den p) (← powV rt s.num p)) ∧
    ¬PowIs (fun rt a b m w => match b with
      | .frac j => match (w.fracs[j]?).map FObj.num with
        | some (.obj _) => .ok .notImpl w
        | _ => powF rt a b m w
      | b => powF rt a b m w) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := (((pow_obj h true).2 _ wP rfl).2 _ wP rfl _ rfl).1 rfl
    exact absurd (congrArg seen ((h1.2 _ wP rfl _ rfl).2 _ wP rfl)) (by decide +kernel)
  · have h1 := (((pow_obj h true).2 _ wP rfl).2 _ wP rfl _ rfl).1 rfl
    exact absurd (congrArg seen ((h1.2 _ wP rfl _ rfl).2 _ wP rfl)) (by decide)
  · have h1 := ((((pow_obj h false).2 _ wP rfl).2 _ wP rfl _ rfl).2 rfl).2 _ wP rfl
    have h2 := (((h1.2 _ wP rfl _ rfl).1 rfl).2 _ wP rfl).2 _ wP rfl _ rfl
    exact absurd (congrArg seen ((h2.2 _ wP rfl).2 _ wP rfl)) (by decide)
  · have h1 := (((h.2.2.1 (rtP true) 0 1 _ wP rfl).2 _ wP rfl).2 _ wP rfl).1 rfl _ rfl
    have h2 := ((h1.2 _ wP rfl).2 _ wP rfl _ rfl).1 rfl
    exact absurd (congrArg seen ((h2.2 _ wP rfl _ rfl).2 _ wP rfl)) (by decide)

/-- A Fraction whose slots are both objects. -/
def wS : W := ⟨[⟨0, .obj 3, .obj 4⟩], 0⟩

/-- `x ** y` shows its operands, or raises an exception that names the slot; `int(slot)` is 1. -/
def rtS (raises : Bool) : Rt := { rtW (.int 1) (fun op x y => match op with
  | .pow => if raises then throw (.named (if x = .obj 3 then "N" else "D") "") else pure (.pair x y)
  | _ => noAnswer) noAnswer with toInt := fun _ => pure 1 }

/-- `g` when `a`'s numerator is an object, else `__pow__`. -/
def slotBut (g : Rt → Nat → Val → Val → M Val) (rt : Rt) (a : Nat) (b m : Val) : M Val := fun w =>
  match (w.fracs[a]?).map FObj.num with
  | some (.obj _) => g rt a b m w
  | _ => powF rt a b m w

/-- `a ** 2` for two object slots that answer, and for two that raise. -/
theorem pow_two {f : Rt → Nat → Val → Val → M Val} (h : PowIs f) :
    f (rtS false) 0 (.int 2) .none wS =
      newObj (rtS false) 0 (.pair (.obj 3) (.int 2)) (.pair (.obj 4) (.int 2)) wS ∧
    f (rtS true) 0 (.int 2) .none wS = .error (.named "N" "") wS := by
  have hs := h.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · have h1 := ((((hs (rtS false) 0 wS).2.1 2).2 _ wS rfl).2 _ wS rfl _ rfl).1 rfl
    exact (h1.2 _ wS rfl _ rfl).2 _ wS rfl
  · have h1 := ((((hs (rtS true) 0 wS).2.1 2).2 _ wS rfl).2 _ wS rfl _ rfl).1 rfl
    exact h1.1 _ wS rfl

theorem wrongPowSlots :
    -- for object slots: `NotImplemented` for an int exponent, or for a bool one
    ¬PowIs (slotBut fun rt a b m => match b with
      | .int _ => pure .notImpl
      | b => powF rt a b m) ∧
    ¬PowIs (slotBut fun rt a b m => match b with
      | .bool _ => pure .notImpl
      | b => powF rt a b m) ∧
    -- the denominator's power taken first
    ¬PowIs (slotBut fun rt a b m => match b with
      | .int (.ofNat p) => do
        let d ← powV rt (← getF a).den (.int p)
        let n ← powV rt (← getF a).num (.int p)
        fromCoprimeInts rt 0 n d
      | b => powF rt a b m) ∧
    -- an exception of a slot's operator answered with `NotImplemented`
    ¬PowIs (slotBut fun rt a b m => tryCatch (powF rt a b m) fun _ => pure .notImpl) ∧
    -- an exception for a modulus, or for `None`
    ¬PowIs (slotBut fun rt a b m => if m ≠ .none then noAnswer else powF rt a b m) ∧
    ¬PowIs (slotBut fun rt a b m => if b = .none then noAnswer else powF rt a b m) ∧
    -- `NotImplemented` for a float exponent
    ¬PowIs (slotBut fun rt a b m => match b with
      | .float _ => pure .notImpl
      | b => powF rt a b m) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg seen (pow_two h).1) (by decide)
  · have h1 := ((((h.2.2.2.2.2 (rtS false) 0 wS).2.2.1 true).2 _ wS rfl).2 _ wS rfl _ rfl).1 rfl
    exact absurd (congrArg seen ((h1.2 _ wS rfl _ rfl).2 _ wS rfl)) (by decide)
  · exact absurd (congrArg seen (pow_two h).2) (by decide)
  · exact absurd (congrArg seen (pow_two h).2) (by decide)
  · exact absurd (congrArg seen ((h.2.2.2.2.2 (rtS false) 0 wS).1 (.int 2) (.int 3) (by decide))) (by decide)
  · exact absurd (congrArg seen ((h.2.2.2.2.2 (rtS false) 0 wS).2.2.2.1 .none (.inl rfl))) (by decide)
  · have h1 := (h.2.2.2.2.2 (rtS false) 0 wS).2.2.2.2.1 (.float F64.one) (.inl ⟨_, rfl⟩) _ rfl
    have hd : trueDiv 1 1 = .ok F64.one := by decide +kernel
    exact absurd (congrArg seen (((h1.2 1 wS rfl _ rfl).2 1 wS rfl).2 _ hd)) (by decide +kernel)

/-! ### `limit_denominator` -/

/-- `1/3`. -/
def wL : W := ⟨[⟨0, .int 1, .int 3⟩], 0⟩

/-- A bound `.obj 0` below no int before the loop, whose `>` in the loop raises, or answers `True`
at once; `(b - 1) // 0` and what follows are objects, and `<=` then answers `False`. -/
def rtL (raises : Bool) : Rt := rtW (.int 1) (fun op _ _ => match op with
  | .cmp .gt => if raises then throw (.named "B" "") else pure (.bool true)
  | .cmp _ => pure (.bool false)
  | .sub => pure (.obj 1)
  | .floordiv => throw (.named "D" "")
  | _ => noAnswer) noAnswer

theorem limit_obj {f : Rt → DecTwin → Nat → Val → M Val} (h : LimitIs f) (raises : Bool) :
    (seen (f (rtL raises) DecTwin.c 0 (.obj 0) wL)).1 = some (if raises then "B" else "D") := by
  have h1 := (h (rtL raises) DecTwin.c 0 _ wL rfl rfl).2.1 (.obj 0)
  obtain ⟨r, hr, h2, h3⟩ :=
    ((((h1.2 _ wL rfl).2 _ wL rfl).2 rfl _ rfl).2 _ wL rfl |>.2 _ wL rfl _ rfl).2 rfl 1 3 rfl rfl
  have hu := hr.unique (ldLoopV_ends (rtL raises) (.obj 0) 4 0 1 1 0 1 3 wL (by decide))
  cases raises
  · rw [((h3 0 1 1 0 1 3 wL (hu.trans rfl)).2 _ wL rfl).1 (.named "D" "") wL rfl]; rfl
  · rw [h2 (.named "B" "") wL (hu.trans rfl)]; rfl

theorem wrongLimit :
    -- `Fraction(self)`, or the `ValueError` of a bound below 1, for a NaN; an exception of the
    -- bound's `>`, or of its `//` after the loop, answered with `Fraction(self)`
    ¬LimitIs (fun rt D i m => match m with
      | .float x => if x.isNaN then newF rt D 0 (.frac i) else limitF rt D i m
      | m => limitF rt D i m) ∧
    ¬LimitIs (fun rt D i m => match m with
      | .float x => if x.isNaN then throw (.valueError limitMsg) else limitF rt D i m
      | m => limitF rt D i m) ∧
    ¬LimitIs (fun rt D i m => tryCatch (limitF rt D i m) fun e =>
      if e.className = "B" then newF rt D 0 (.frac i) else throw e) ∧
    ¬LimitIs (fun rt D i m => tryCatch (limitF rt D i m) fun e =>
      if e.className = "D" then newF rt D 0 (.frac i) else throw e) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg seen ((h (rtL true) DecTwin.c 0 _ wL rfl rfl).2.2 F64.qnan (by decide) 1 3 rfl rfl))
      (by decide)
  · exact absurd (congrArg seen ((h (rtL true) DecTwin.c 0 _ wL rfl rfl).2.2 F64.qnan (by decide) 1 3 rfl rfl))
      (by decide)
  · exact absurd (limit_obj h true) (by decide)
  · exact absurd (limit_obj h false) (by decide)

end PyLean.Fractions.Obj
