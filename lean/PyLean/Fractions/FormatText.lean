import PyLean.Fractions.RoundFig
import PyLean.Fractions.SpecGram

/-!
The full text `Fraction.__format__` produces: `_format_general` (fractions.py:461-493) and
`_format_float_style` (fractions.py:495-597), for every valid spec.
-/

namespace PyLean.Fractions

open PyLean

/-! ## The pieces of the text -/

/-- `s` with `c` before every third character counted from the right: `1234567` gives
`1,234,567`. -/
def grp (c : Char) (s : List Char) : List Char :=
  if _h : s.length ≤ 3 then s else grp c (s.take (s.length - 3)) ++ c :: s.drop (s.length - 3)
termination_by s.length
decreasing_by simp; omega

/-- `s` with `c` after every third character counted from the left: `1234567` gives
`123,456,7`. -/
def fracGrp (c : Char) (s : List Char) : List Char :=
  if _h : s.length ≤ 3 then s else s.take 3 ++ c :: fracGrp c (s.drop 3)
termination_by s.length
decreasing_by simp; omega

/-- Grouping with an optional separator. -/
def grpO (o : Option Char) (s : List Char) : List Char := o.elim s (grp · s)
def fracGrpO (o : Option Char) (s : List Char) : List Char := o.elim s (fracGrp · s)

/-- The last `k` decimal digits of `S`, zeros included. -/
def digitsN : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, S => digitsN k (S / 10) ++ [Nat.digitChar (S % 10)]

/-- `sign ++ body` padded with `fill` to at least `w` characters: on the left for `>`, on the
right for `<`, between sign and body for `=`, on both sides with the odd one on the right
for `^`. -/
def padded (fill align : Char) (w : Nat) (sign body : List Char) : List Char :=
  let k := w - (sign.length + body.length)
  if align = '<' then sign ++ body ++ List.replicate k fill
  else if align = '^' then List.replicate (k / 2) fill ++ sign ++ body ++ List.replicate (k - k / 2) fill
  else if align = '=' then sign ++ List.replicate k fill ++ body
  else List.replicate k fill ++ sign ++ body

/-- The sign text: `-` for a negative number, else the spec's `+` or space. -/
def signText (sg : List Char) (neg : Bool) : List Char :=
  if neg then ['-'] else if sg = ['-'] then [] else sg

/-- The number an optional group of digits spells. -/
def numOf (o : Option (List Char)) (dflt : Nat) : Nat := o.elim dflt digitsValue

/-- `f"{E:+03d}"`: a sign and at least two digits. -/
def expText (E : Int) : List Char :=
  (if E < 0 then '-' else '+') :: ((if E.natAbs < 10 then ['0'] else []) ++ D E.natAbs)

/-- `s` without its trailing zeros. -/
def stripZeros (s : List Char) : List Char := (s.reverse.dropWhile (· = '0')).reverse

/-! ## `_format_general` -/

/-- What `f x m warm` must be to be `_format_general`: for every ratio `n/d` with `d > 0` and
every valid general spec, the digits of `|n|`, then `/` and those of `d` when `d` is not 1 or
`#` is given, each number with its thousands separators, and sign, fill, alignment and minimum
width applied.

A width of more than 4300 digits is `int()`'s `ValueError`, a shown number of more than 4300
digits `str()`'s. A width that asks for more than `sys.maxsize` fill characters is the
`OverflowError` of `fill * count`, whose text depends on `warm` (`repeatMsg`). Memory is
assumed to suffice: a count up to `sys.maxsize` that does not fit is CPython's `MemoryError`. -/
def GeneralIs (f : Frac → GenSpec → Bool → Py (List Char)) : Prop :=
  ∀ (warm : Bool) (n d : Int) (m : GenSpec), 0 < d → m.Valid →
    (∀ l, m.width = some l → l.length > maxStrDigits →
      f ⟨n, d⟩ m warm = .error (.valueError (limitToIntMsg l.length))) ∧
    ((∀ l, m.width = some l → l.length ≤ maxStrDigits) →
      (numDigits n.natAbs > maxStrDigits ∨ ((d ≠ 1 ∨ m.alt = true) ∧ numDigits d.natAbs > maxStrDigits) →
        f ⟨n, d⟩ m warm = .error (.valueError limitToStrMsg)) ∧
      (numDigits n.natAbs ≤ maxStrDigits → ((d ≠ 1 ∨ m.alt = true) → numDigits d.natAbs ≤ maxStrDigits) →
        let w := numOf m.width 0
        let sign := signText m.sign (decide (n < 0))
        let body := grpO m.sep (D n.natAbs) ++
          if d ≠ 1 ∨ m.alt = true then '/' :: grpO m.sep (D d.natAbs) else []
        (w > maxsize + (sign.length + body.length) →
          f ⟨n, d⟩ m warm = .error (.overflowError (if warm then "Python int too large to convert to C ssize_t"
            else "cannot fit 'int' into an index-sized integer"))) ∧
        (w ≤ maxsize + (sign.length + body.length) →
          f ⟨n, d⟩ m warm = .ok (padded (m.fill.getD ' ') (m.align.getD '>') w sign body))))

/-- `_format_general`, fractions.py:461-493. -/
def FormatGeneralText : Prop := GeneralIs @formatGeneral

theorem limitDigits_asc (L : List Char) (hL : DigitsT L) : pyIntOfDigits L =
    if L.length > maxStrDigits then .error (.valueError (limitToIntMsg L.length)) else .ok (digitsValue L) := by
  have hfilter : L.filter isDigit = L :=
    List.filter_eq_self.mpr (fun x hx => (ascii_digit_props (hL.2 x hx)).1)
  have hs := splitSign_asc L [] hL.2 hL.1
  simp only [List.append_nil] at hs
  simp only [pyIntOfDigits, hs, hfilter]
  rfl

theorem specInt_long {o : Option (List Char)} {k : Int} {l : List Char} (hv : ∀ l, o = some l → DigitsT l)
    (h : o = some l) (hl : l.length > maxStrDigits) :
    specInt o k = .error (.valueError (limitToIntMsg l.length)) := by
  subst h; simp only [specInt, limitDigits_asc l (hv l rfl), hl, ↓reduceIte]

theorem specInt_ok {o : Option (List Char)} {k : Nat} (hv : ∀ l, o = some l → DigitsT l)
    (hl : ∀ l, o = some l → l.length ≤ maxStrDigits) : specInt o k = .ok (numOf o k : Int) := by
  cases o with
  | none => rfl
  | some l => simp only [specInt, limitDigits_asc l (hv l rfl), Nat.not_lt.mpr (hl l rfl), ↓reduceIte]; rfl

theorem strInt_nat (S : Nat) : strInt (S : Int) =
    if numDigits S > maxStrDigits then .error (.valueError limitToStrMsg) else .ok (D S) := by
  simp only [strInt, Int.natAbs_natCast, show ¬ ((S : Int) < 0) by omega, ↓reduceIte, List.nil_append]

/-! ### Grouping -/

theorem chunks3_append (t : List Char) (ht : t.length = 3) : ∀ (k : Nat) (v : List Char), v.length = 3 * k →
    chunks3 (v ++ t) = chunks3 v ++ [t] := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    match t, ht with
    | [a, b, c], _ => rfl
  | succ k ih =>
    intro v hv
    match v, hv with
    | a :: b :: c :: v', hv =>
      have hv' : v'.length = 3 * k := by simp at hv; omega
      have h1 := ih v' hv'
      cases hvt : v' ++ t with
      | nil => simp at hvt; rw [hvt.2] at ht; cases ht
      | cons d r =>
        rw [List.cons_append, List.cons_append, List.cons_append, hvt, chunks3, ← hvt, h1]
        cases v' with
        | nil => rfl
        | cons d' r' => rfl

theorem groupLeft_short (c : Char) (s : List Char) (h : s.length ≤ 3) : groupLeft c s = s := by
  match s, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

theorem groupLeft_append (c : Char) (u t : List Char) (hu : u ≠ []) (ht : t.length = 3) :
    groupLeft c (u ++ t) = groupLeft c u ++ c :: t := by
  have hu0 : 0 < u.length := List.length_pos_iff.mpr hu
  have hk : 1 + ((u ++ t).length - 1) % 3 = 1 + (u.length - 1) % 3 := by
    rw [List.length_append, ht]; omega
  have hle : 1 + (u.length - 1) % 3 ≤ u.length := by omega
  simp only [groupLeft, hk]
  rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
    chunks3_append t ht ((u.length - 1) / 3) _ (by rw [List.length_drop]; omega), List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, List.append_nil, List.append_assoc]
  congr 1
  generalize chunks3 (u.drop (1 + (u.length - 1) % 3)) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append] at ih
    simp only [List.foldr_cons, List.cons_append, ih, List.append_assoc]

theorem groupLeft_eq (c : Char) : ∀ (k : Nat) (s : List Char), s.length ≤ k → groupLeft c s = grp c s := by
  intro k
  induction k with
  | zero => intro s h; rw [groupLeft_short c s (by omega), grp, dite_eq_left (by omega)]
  | succ k ih =>
    intro s h
    by_cases h3 : s.length ≤ 3
    · rw [groupLeft_short c s h3, grp, dite_eq_left h3]
    · rw [grp, dite_eq_right h3, ← ih (s.take (s.length - 3)) (by rw [List.length_take]; omega),
        ← groupLeft_append c _ _ (by intro h0; have := congrArg List.length h0; simp at this; omega)
          (by rw [List.length_drop]; omega), List.take_append_drop]

theorem grp_length (c : Char) : ∀ (k : Nat) (s : List Char), s.length ≤ k →
    (grp c s).length = s.length + (s.length - 1) / 3 := by
  intro k
  induction k with
  | zero => intro s h; rw [grp, dite_eq_left (by omega)]; omega
  | succ k ih =>
    intro s h
    by_cases h3 : s.length ≤ 3
    · rw [grp, dite_eq_left h3]; omega
    · rw [grp, dite_eq_right h3, List.length_append, ih _ (by rw [List.length_take]; omega), List.length_cons,
        List.length_take, List.length_drop]
      omega

theorem joinChunks_eq (c : Char) : ∀ (k : Nat) (s : List Char), s.length ≤ k →
    joinWith [c] (chunks3 s) = fracGrp c s := by
  intro k
  induction k with
  | zero =>
    intro s h
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rw [fracGrp, dite_eq_left (by simp)]; rfl
  | succ k ih =>
    intro s h
    match s, h with
    | [], _ => rw [fracGrp, dite_eq_left (by simp)]; rfl
    | [_], _ => rw [fracGrp, dite_eq_left (by simp)]; rfl
    | [_, _], _ => rw [fracGrp, dite_eq_left (by simp)]; rfl
    | [_, _, _], _ => rw [fracGrp, dite_eq_left (by simp)]; rfl
    | x :: y :: z :: d :: r, h =>
      rw [fracGrp, dite_eq_right (by simp)]
      have h1 := ih (d :: r) (by simp at h ⊢; omega)
      have hne : ∃ p ps, chunks3 (d :: r) = p :: ps := by
        match r with
        | [] => exact ⟨_, _, rfl⟩
        | [_] => exact ⟨_, _, rfl⟩
        | [_, _] => exact ⟨_, _, rfl⟩
        | _ :: _ :: _ :: _ => exact ⟨_, _, rfl⟩
      obtain ⟨p, ps, hp⟩ := hne
      rw [chunks3, hp, joinWith, ← hp, h1]
      · simp
      · intro h; cases h

/-! ### Digits -/

theorem digitsN_length (k S : Nat) : (digitsN k S).length = k := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => simp [digitsN, ih]

theorem D_small {S : Nat} (h : S < 10) : D S = [Nat.digitChar S] := Nat.toDigits_of_lt_base h
theorem D_big {S : Nat} (h : 10 ≤ S) : D S = D (S / 10) ++ [Nat.digitChar (S % 10)] :=
  Nat.toDigits_of_base_le (by decide) h

/-- The zero-filled digits of `S` split at `p` digits from the right. -/
theorem zfill_digits (p S : Nat) : zfill (D S) ((p : Int) + 1) = D (S / 10 ^ p) ++ digitsN p S := by
  induction p generalizing S with
  | zero =>
    have := numDigits_pos S
    have h : (((0 : Nat) : Int) + 1).toNat - (D S).length = 0 := by
      change 1 - numDigits S = 0; omega
    simp [zfill, digitsN]
    omega
  | succ p ih =>
    have e : ((((p + 1 : Nat) : Int) + 1)).toNat = p + 2 := by omega
    have e' : ((p : Int) + 1).toNat = p + 1 := by omega
    have ih := ih (S / 10)
    simp only [zfill, e'] at ih
    rw [digitsN, ← List.append_assoc, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← ih]
    simp only [zfill, e]
    by_cases h : S < 10
    · rw [D_small h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, D_small (by decide)]
      simp only [List.length_singleton]
      have : p + 2 - 1 = (p + 1 - 1) + 1 := by omega
      rw [this, List.replicate_succ']
      rfl
    · rw [D_big (S := S) (by omega)]
      simp only [List.length_append, List.length_singleton, List.append_assoc]
      congr 2
      omega

theorem fmtExp_eq (E : Int) (h : numDigits E.natAbs ≤ maxStrDigits) : fmtExp E = .ok (expText E) := by
  have hs := strInt_nat E.natAbs
  rw [ite_eq_right (by omega)] at hs
  simp only [fmtExp, hs, bind, Except.bind, pure, Except.pure, expText, zfill]
  congr 3
  by_cases h10 : E.natAbs < 10
  · rw [D_small h10]; simp [h10]
  · have : 2 ≤ (D E.natAbs).length := by
      rw [D_big (by omega)]
      have := numDigits_pos (E.natAbs / 10)
      have : 0 < (D (E.natAbs / 10)).length := this
      simp only [List.length_append, List.length_singleton]; omega
    have h0 : (2 : Int).toNat - (D E.natAbs).length = 0 := by
      have : (2 : Int).toNat = 2 := rfl
      omega
    rw [h0]; simp [h10]

/-! ### Padding -/

theorem alignPad_eq (fill align : Char) (ha : AlignC align) (w : Nat) (sign body : List Char) :
    alignPad fill align w sign body = padded fill align w sign body := by
  have hk : ((w : Int) - sign.length - body.length).toNat = w - (sign.length + body.length) := by omega
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [alignPad, alignWith, padded, rep, hk]
  congr 1
  omega

theorem alignPad_full (fill align : Char) (w : Int) (sign body : List Char)
    (h : w ≤ sign.length + body.length) : alignPad fill align w sign body = sign ++ body := by
  have hk : (w - sign.length - body.length).toNat = 0 := by omega
  simp only [alignPad, alignWith, rep, hk, List.replicate_zero]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

/-- The padding and the alignment, with the conversion of the padding count. -/
def finish (warm : Bool) (fill align : Char) (w : Int) (sign body : List Char) : Py (List Char) :=
  (repeatChar warm fill (w - sign.length - body.length)).bind fun p => .ok (alignWith align p sign body)

theorem finish_err (warm : Bool) (fill align : Char) (w : Nat) (sign body : List Char)
    (h : w > maxsize + (sign.length + body.length)) : finish warm fill align w sign body =
      .error (.overflowError (if warm then "Python int too large to convert to C ssize_t"
            else "cannot fit 'int' into an index-sized integer")) := by
  have : (w : Int) - sign.length - body.length > maxsize := by omega
  simp only [finish, repeatChar, this, ↓reduceIte, Except.bind, repeatMsg, toSsizeMsg]

theorem finish_ok (warm : Bool) (fill align : Char) (ha : AlignC align) (w : Nat) (sign body : List Char)
    (h : w ≤ maxsize + (sign.length + body.length)) : finish warm fill align w sign body =
      .ok (padded fill align w sign body) := by
  have : ¬ (w : Int) - sign.length - body.length > maxsize := by omega
  simp only [finish, repeatChar, this, ↓reduceIte, Except.bind]
  rw [← alignPad_eq fill align ha]; rfl

theorem finish_full (warm : Bool) (fill align : Char) (w : Int) (sign body : List Char)
    (h : w ≤ sign.length + body.length) : finish warm fill align w sign body = .ok (sign ++ body) := by
  simp only [finish, repeatChar_nonpos warm fill _ (show w - sign.length - body.length ≤ 0 by omega), Except.bind,
    alignWith_nil]

theorem alignD_valid {o : Option Char} (h : ∀ c, o = some c → AlignC c) : AlignC (o.getD '>') := by
  cases o with
  | none => simp [AlignC]
  | some c => exact h c rfl

theorem fmtIntSep_eq (S : Nat) (o : Option Char) : fmtIntSep S o =
    if numDigits S > maxStrDigits then .error (.valueError limitToStrMsg) else .ok (grpO o (D S)) := by
  simp only [fmtIntSep, strInt_nat]
  split
  · rfl
  · cases o with
    | none => rfl
    | some c => simp only [bind, Except.bind, pure, Except.pure, grpO, Option.elim]; rw [groupLeft_eq c _ _ (Nat.le_refl _)]

theorem formatGeneralText_proven : FormatGeneralText := by
  intro warm n d m hd ⟨v1, v2, v3, v4, v5⟩
  have hw : ∀ l, m.width = some l → DigitsT l := fun l hl => (v4 l hl).1
  obtain ⟨b, rfl⟩ : ∃ b : Nat, d = b := ⟨d.natAbs, by omega⟩
  refine ⟨fun l h1 h2 => ?_, fun hl => ⟨fun h => ?_, fun h1 h2 => ?_⟩⟩
  · simp only [formatGeneral, specInt_long hw h1 h2, bind, Except.bind]
  · have hsp := specInt_ok (k := 0) hw hl
    simp only [Int.natCast_zero] at hsp
    simp only [formatGeneral, hsp, bind, Except.bind, fmtIntSep_eq]
    by_cases hn : numDigits n.natAbs > maxStrDigits
    · simp only [hn, ↓reduceIte]
    · have hb : (((b : Int) ≠ 1 ∨ m.alt = true) ∧ numDigits b > maxStrDigits) := by simpa [hn] using h
      have hc : (b : Int) > 1 ∨ m.alt = true := by rcases hb.1 with h | h; left; omega; right; exact h
      simp only [hn, hc, hb.2, ↓reduceIte]
  · have hsp := specInt_ok (k := 0) hw hl
    simp only [Int.natCast_zero] at hsp
    simp only [formatGeneral, hsp, bind, Except.bind, fmtIntSep_eq, Nat.not_lt.mpr h1, ↓reduceIte, pure, Except.pure,
      Int.natAbs_natCast] at h2 ⊢
    have hsg : (if n < 0 then ['-'] else if m.sign = ['-'] then [] else m.sign) = signText m.sign (decide (n < 0)) := by
      by_cases hn : n < 0 <;> simp [signText, hn]
    by_cases hc : (b : Int) ≠ 1 ∨ m.alt = true
    · have hc' : (b : Int) > 1 ∨ m.alt = true := by rcases hc with h | h; left; omega; right; exact h
      simp only [hc, hc', Nat.not_lt.mpr (h2 hc), ↓reduceIte, hsg, List.append_assoc, List.singleton_append]
      exact ⟨fun h => finish_err warm (m.fill.getD ' ') (m.align.getD '>') _ _ _ h,
        fun h => finish_ok warm (m.fill.getD ' ') _ (alignD_valid v2) _ _ _ h⟩
    · have hc' : ¬((b : Int) > 1 ∨ m.alt = true) := by
        rintro (h | h); exact hc (Or.inl (by omega)); exact hc (Or.inr h)
      simp only [hc, hc', ↓reduceIte, hsg, List.append_nil]
      exact ⟨fun h => finish_err warm (m.fill.getD ' ') (m.align.getD '>') _ _ _ h,
        fun h => finish_ok warm (m.fill.getD ' ') _ (alignD_valid v2) _ _ _ h⟩

/-! ## `_format_float_style` -/

/-- Zero padding is asked for by the `0` flag or by fill `0` with alignment `=`. -/
def ZeroPadded (m : FloatSpec) : Prop := m.zeropad = true ∨ (m.align = some '=' ∧ m.fill = some '0')

/-- `R` is the answer for the digits `S`, `k` of them after the point, followed by `suffix`: the
text, or the exception of a conversion.

The text is the sign; the integer part `S / 10**k` with thousands separators; the point, unless
no digit follows it and `#` is absent; the `k` digits after the point, without trailing zeros if
`trim`, with their own separators; the suffix. With zero padding the integer part gets the least
number of zeros in front that makes the text, its separators included, at least `w` long;
without it the text is padded with the fill.

The exceptions, in the order they are met: `k + 1` is written into a format spec, so more than
4300 digits of it is `str()`'s `ValueError` and a value above `sys.maxsize` the format parser's;
then an `S` of more than 4300 digits; then the argument of `zfill`, or the count of fill
characters, above `sys.maxsize`. -/
def FloatOut (m : FloatSpec) (warm : Bool) (w : Nat) (neg : Bool) (S k : Nat) (suffix : List Char) (trim : Bool)
    (R : Py (List Char)) : Prop :=
  let sign := signText m.sign neg
  let frac := if trim then stripZeros (digitsN k S) else digitsN k S
  let tail := (if frac = [] ∧ m.alt = false then [] else ['.']) ++ fracGrpO m.fracSep frac ++ suffix
  let whole := fun j => grpO m.sep (List.replicate j '0' ++ D (S / 10 ^ k)) ++ tail
  let room := w - (sign.length + tail.length)
  let lead := if m.sep.isSome then 3 * room / 4 + 1 else room
  (numDigits (k + 1) > maxStrDigits → R = .error (.valueError limitToStrMsg)) ∧
  (numDigits (k + 1) ≤ maxStrDigits → k + 1 > maxsize →
    R = .error (.valueError "Too many decimal digits in format string")) ∧
  (k + 1 ≤ maxsize →
    (numDigits S > maxStrDigits → R = .error (.valueError limitToStrMsg)) ∧
    (numDigits S ≤ maxStrDigits →
      (ZeroPadded m →
        (lead > maxsize → R = .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
        (lead ≤ maxsize → ∃ j, R = .ok (sign ++ whole j) ∧ w ≤ (sign ++ whole j).length ∧
          ∀ i, i < j → (sign ++ whole i).length < w)) ∧
      (¬ZeroPadded m →
        (w > maxsize + (sign.length + (whole 0).length) →
          R = .error (.overflowError (if warm then "Python int too large to convert to C ssize_t"
            else "cannot fit 'int' into an index-sized integer"))) ∧
        (w ≤ maxsize + (sign.length + (whole 0).length) →
          R = .ok (padded (m.fill.getD ' ') (m.align.getD '>') w sign (whole 0))))))

/-- The `e` or `E` of the exponent. -/
def expChar (t : Char) : Char := if t = 'E' ∨ t = 'F' ∨ t = 'G' then 'E' else 'e'

/-- What `f x m warm` must be to be `_format_float_style`: for every ratio `n/d` with `d > 0` and
every valid float spec, with `w` the minimum width (0 if absent) and `p` the precision (6 if
absent); either with more than 4300 digits is `int()`'s `ValueError`. `FloatOut` says what the
digits below become, and which conversions refuse a huge width or precision.

* `f`, `F`, `%`: `R` is `n/d * 10**p` (`10**(p+2)` for `%`) rounded to an int, ties to even;
  the text is that of `|R| / 10**p`, negative when `n` is, or with `z` when `R` is. For
  `p >= sys.maxsize`, where CPython would first have to compute `10**p`, only that no text comes
  back is stated.
* `e`, `E`: `_round_to_figures(n, d, p + 1)` (whose exception propagates) gives sign, `S` and
  `e`; the text is that of `S / 10**p` with the exponent `e + p`.
* `g`, `G`: with `P = max(p, 1)`, `_round_to_figures(n, d, P)` gives sign, `S` and `e`; when
  `e > 0` or `e + P <= -4` the text is that of `S / 10**(P-1)` with the exponent `e + P - 1`,
  otherwise that of `S / 10**-e`; trailing zeros go unless `#` is given.

Time and memory are assumed to suffice (a text or a power of ten that does not fit is CPython's
`MemoryError`). -/
def FloatIs (f : Frac → FloatSpec → Bool → Py (List Char)) : Prop :=
  ∀ (warm : Bool) (n d : Int) (m : FloatSpec), 0 < d → m.Valid →
    (∀ l, m.width = some l → l.length > maxStrDigits →
      f ⟨n, d⟩ m warm = .error (.valueError (limitToIntMsg l.length))) ∧
    ((∀ l, m.width = some l → l.length ≤ maxStrDigits) →
      (∀ l, m.precision = some l → l.length > maxStrDigits →
        f ⟨n, d⟩ m warm = .error (.valueError (limitToIntMsg l.length))) ∧
      ((∀ l, m.precision = some l → l.length ≤ maxStrDigits) →
        let w := numOf m.width 0
        let p := numOf m.precision 6
        ((m.type = 'f' ∨ m.type = 'F' ∨ m.type = '%') →
          (p < maxsize → ∃ R : Int, HalfEven R (n * 10 ^ (p + if m.type = '%' then 2 else 0)) d ∧
            FloatOut m warm w (if m.noNegZero then decide (R < 0) else decide (n < 0)) R.natAbs p
              (if m.type = '%' then ['%'] else []) false (f ⟨n, d⟩ m warm)) ∧
          (p ≥ maxsize → ∀ t, f ⟨n, d⟩ m warm ≠ .ok t)) ∧
        ((m.type = 'e' ∨ m.type = 'E') →
          (∀ e, roundToFigures n d (p + 1) = .error e → f ⟨n, d⟩ m warm = .error e) ∧
          (∀ neg S e, roundToFigures n d (p + 1) = .ok (neg, S, e) →
            FloatOut m warm w neg S.natAbs p (expChar m.type :: expText (e + p)) false (f ⟨n, d⟩ m warm))) ∧
        ((m.type = 'g' ∨ m.type = 'G') →
          (∀ e, roundToFigures n d (max p 1) = .error e → f ⟨n, d⟩ m warm = .error e) ∧
          (∀ neg S e, roundToFigures n d (max p 1) = .ok (neg, S, e) →
            (e > 0 ∨ e + (max p 1 : Nat) ≤ -4 →
              FloatOut m warm w neg S.natAbs (max p 1 - 1)
                (expChar m.type :: expText (e + (max p 1 - 1 : Nat))) (!m.alt) (f ⟨n, d⟩ m warm)) ∧
            (¬(e > 0 ∨ e + (max p 1 : Nat) ≤ -4) →
              FloatOut m warm w neg S.natAbs (-e).toNat [] (!m.alt) (f ⟨n, d⟩ m warm))))))

/-- `_format_float_style`, fractions.py:495-597. -/
def FormatFloatText : Prop := FloatIs @formatFloat

/-- The end of `_format_float_style` (fractions.py:560-597), from the digits on. -/
def floatTail (m : FloatSpec) (warm : Bool) (width : Int) (negative : Bool) (digits : List Char) (pp : Nat)
    (suffix : List Char) (trimZeros : Bool) : Py (List Char) := do
  let fill := m.fill.getD ' '
  let align := m.align.getD '>'
  let posSign := if m.sign = ['-'] then [] else m.sign
  let zeropad := m.zeropad || decide (align = '=' ∧ fill = '0')
  let sign := if negative then ['-'] else posSign
  let leading := digits.take (digits.length - pp)
  let frac := digits.drop (digits.length - pp)
  let frac := if trimZeros then (frac.reverse.dropWhile (· = '0')).reverse else frac
  let separator := if (!m.alt) ∧ frac = [] then [] else ['.']
  let frac := match m.fracSep with
    | some c => joinWith [c] (chunks3 frac)
    | none => frac
  let trailing := separator ++ frac ++ suffix
  let leading ← if zeropad then
      let minLeading := width - sign.length - trailing.length
      zfillZ leading (if m.sep.isSome then pyDiv (3 * minLeading) 4 + 1 else minLeading)
    else pure leading
  let leading := match m.sep with
    | some c => groupLeft c leading
    | none => leading
  finish warm fill align width sign (leading ++ trailing)

/-- The digits (fractions.py:552) and then the end of the function. -/
def digitsTail (m : FloatSpec) (warm : Bool) (width : Int) (negative : Bool) (S pointPos : Int)
    (suffix : List Char) (trimZeros : Bool) : Py (List Char) := do
  let digits ← fmtZeroPad S (pointPos + 1)
  floatTail m warm width negative digits pointPos.toNat suffix trimZeros

theorem digitsTail_out (m : FloatSpec) (hv : m.Valid) (warm : Bool) (w : Nat) (neg : Bool) (S k : Nat)
    (suffix : List Char) (trim : Bool) : FloatOut m warm w neg S k suffix trim
      (digitsTail m warm w neg S k suffix trim) := by
  have hk1 : strInt ((k : Int) + 1) = if numDigits (k + 1) > maxStrDigits then .error (.valueError limitToStrMsg)
      else .ok (D (k + 1)) := strInt_nat (k + 1)
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ⟨fun hS => ?_, fun hS => ?_⟩⟩
  · simp only [digitsTail, fmtZeroPad, hk1, h, ↓reduceIte, bind, Except.bind]
  · have h2 : (k : Int) + 1 > maxsize := by omega
    simp only [digitsTail, fmtZeroPad, hk1, Nat.not_lt.mpr h, h2, ↓reduceIte, bind, Except.bind]
  all_goals
    have h2 : ¬ (k : Int) + 1 > maxsize := by omega
    have h3 : ¬ numDigits (k + 1) > maxStrDigits := by
      have := (numDigits_le_iff (n := k + 1) (k := 19) (by decide)).mpr (by unfold maxsize at h; omega)
      unfold maxStrDigits; omega
  · simp only [digitsTail, fmtZeroPad, hk1, h3, h2, strInt_nat, hS, ↓reduceIte, bind, Except.bind]
  have hd : digitsTail m warm w neg S k suffix trim =
      floatTail m warm w neg (zfill (D S) ((k : Int) + 1)) k suffix trim := by
    simp only [digitsTail, fmtZeroPad, hk1, h3, h2, strInt_nat, Nat.not_lt.mpr hS, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, Int.toNat_natCast]
  rw [hd]
  obtain ⟨v1, v2, -⟩ := hv
  have hlen := digitsN_length k S
  have htake : (D (S / 10 ^ k) ++ digitsN k S).take ((D (S / 10 ^ k) ++ digitsN k S).length - k) = D (S / 10 ^ k) := by
    rw [List.length_append, hlen, Nat.add_sub_cancel]; exact List.take_left
  have hdrop : (D (S / 10 ^ k) ++ digitsN k S).drop ((D (S / 10 ^ k) ++ digitsN k S).length - k) = digitsN k S := by
    rw [List.length_append, hlen, Nat.add_sub_cancel]; exact List.drop_left
  have hL := numDigits_pos (S / 10 ^ k)
  have hsg : (if neg then ['-'] else if m.sign = ['-'] then [] else m.sign) = signText m.sign neg := rfl
  have hfr : ∀ s : List Char, (match m.fracSep with | some c => joinWith [c] (chunks3 s) | none => s) = fracGrpO m.fracSep s := by
    intro s
    cases m.fracSep with
    | none => rfl
    | some c => exact joinChunks_eq c _ s (Nat.le_refl _)
  have hgr : ∀ s : List Char, (match m.sep with | some c => groupLeft c s | none => s) = grpO m.sep s := by
    intro s
    cases m.sep with
    | none => rfl
    | some c => exact groupLeft_eq c _ s (Nat.le_refl _)
  have hsep : ∀ s : List Char, (if (!m.alt) = true ∧ s = [] then ([] : List Char) else ['.']) =
      (if s = [] ∧ m.alt = false then [] else ['.']) := by
    intro s; by_cases h1 : s = [] <;> cases m.alt <;> simp [h1]
  unfold floatTail
  simp only [zfill_digits, htake, hdrop, hsg, hfr, hgr, hsep]
  have hst : (if trim = true then ((digitsN k S).reverse.dropWhile (· = '0')).reverse else digitsN k S) =
      (if trim = true then stripZeros (digitsN k S) else digitsN k S) := rfl
  rw [hst]
  generalize (if trim = true then stripZeros (digitsN k S) else digitsN k S) = frac
  generalize (if frac = [] ∧ m.alt = false then [] else ['.']) ++ fracGrpO m.fracSep frac ++ suffix = tail
  generalize signText m.sign neg = sign
  generalize hLd : D (S / 10 ^ k) = lead
  have hL' : 0 < lead.length := by rw [← hLd]; exact hL
  have hz : (m.zeropad || decide (m.align.getD '>' = '=' ∧ m.fill.getD ' ' = '0')) = true ↔ ZeroPadded m := by
    unfold ZeroPadded
    cases ha : m.align <;> cases hf : m.fill <;> simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := hz.mpr h
    simp only [h', ↓reduceIte]
    generalize hT : (if m.sep.isSome = true then pyDiv (3 * ((w : Int) - sign.length - tail.length)) 4 + 1
      else (w : Int) - sign.length - tail.length) = T
    have hTn : (T > maxsize ↔ (if m.sep.isSome = true then 3 * (w - (sign.length + tail.length)) / 4 + 1
        else w - (sign.length + tail.length)) > maxsize) := by
      unfold maxsize
      cases hs : m.sep with
      | none => simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT ⊢; omega
      | some c =>
        simp only [hs, Option.isSome_some, ↓reduceIte] at hT ⊢
        rw [pyDiv_of_nonneg _ (by decide)] at hT; omega
    have hz1 : zfill lead T = List.replicate (T.toNat - lead.length) '0' ++ lead := rfl
    have hglen : ∀ i, (grpO m.sep (List.replicate i '0' ++ lead)).length =
        i + lead.length + (if m.sep.isSome then (i + lead.length - 1) / 3 else 0) := by
      intro i
      cases m.sep with
      | none => simp [grpO]
      | some c =>
        simp only [grpO, Option.elim, Option.isSome_some, ↓reduceIte]
        rw [grp_length c _ _ (Nat.le_refl _)]; simp
    have hge : w ≤ sign.length + (grpO m.sep (List.replicate (T.toNat - lead.length) '0' ++ lead) ++ tail).length := by
      rw [List.length_append, hglen]
      cases hs : m.sep with
      | none => simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT ⊢; omega
      | some c =>
        simp only [hs, Option.isSome_some, ↓reduceIte] at hT ⊢
        rw [pyDiv_of_nonneg _ (by decide)] at hT; omega
    refine ⟨fun hb => ?_, fun hb => ⟨T.toNat - lead.length, ?_, ?_, ?_⟩⟩
    · simp only [zfillZ, hTn.mpr hb, ↓reduceIte, bind, Except.bind, toSsizeMsg]
    · have hb' : ¬ T > maxsize := fun h => absurd (hTn.mp h) (by omega)
      simp only [zfillZ, hb', ↓reduceIte, bind, Except.bind, hz1]
      exact finish_full _ _ _ _ _ _ (by omega)
    · rw [List.length_append]; exact hge
    · intro i hi
      rw [List.length_append, List.length_append, hglen]
      cases hs : m.sep with
      | none => simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT ⊢; omega
      | some c =>
        simp only [hs, Option.isSome_some, ↓reduceIte] at hT ⊢
        rw [pyDiv_of_nonneg _ (by decide)] at hT; omega
  · have h' : ¬ (m.zeropad || decide (m.align.getD '>' = '=' ∧ m.fill.getD ' ' = '0')) = true := fun h0 => h (hz.mp h0)
    simp only [h', Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append, bind, Except.bind, pure,
      Except.pure]
    exact ⟨finish_err _ _ _ _ _ _, finish_ok _ _ _ (alignD_valid v2) _ _ _⟩

theorem formatFloat_fixed (x : Frac) (m : FloatSpec) (warm : Bool) (h : m.type = 'f' ∨ m.type = 'F' ∨ m.type = '%') :
    formatFloat x m warm = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r := roundToExponent x.num x.den (if m.type = '%' then -precision - 2 else -precision) m.noNegZero
      digitsTail m warm width r.1 r.2 precision
        (if m.type = '%' then ['%'] else []) false) := by
  obtain ⟨fill, align, sign, z, alt, zp, width, sep, prec, fsep, t⟩ := m
  dsimp only at h
  rcases h with rfl | rfl | rfl
  all_goals
    unfold formatFloat
    dsimp only
    cases specInt width 0 with
    | error e => rfl
    | ok w =>
      cases specInt prec 6 with
      | error e => rfl
      | ok p =>
        simp only [bind, Except.bind, pure, Except.pure, Char.reduceBEq, Char.reduceEq, Bool.or_false, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte]
        generalize roundToExponent x.num x.den _ z = r
        cases strInt r.2 <;> rfl

theorem formatFloat_e (x : Frac) (m : FloatSpec) (warm : Bool) (h : m.type = 'e' ∨ m.type = 'E') :
    formatFloat x m warm = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r ← roundToFigures x.num x.den (precision + 1).toNat
      let ex ← fmtExp (r.2.2 + (precision + 1 - 1))
      digitsTail m warm width r.1 r.2.1 (precision + 1 - 1)
        (expChar m.type :: ex) false) := by
  obtain ⟨fill, align, sign, z, alt, zp, width, sep, prec, fsep, t⟩ := m
  dsimp only at h
  rcases h with rfl | rfl
  all_goals
    unfold formatFloat
    dsimp only
    cases specInt width 0 with
    | error e => rfl
    | ok w =>
      cases specInt prec 6 with
      | error e => rfl
      | ok p =>
        simp only [bind, Except.bind, pure, Except.pure, Char.reduceBEq, Bool.or_false, Bool.or_true, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte]
        cases roundToFigures x.num x.den (p + 1).toNat with
        | error e => rfl
        | ok r =>
          obtain ⟨neg, S, e⟩ := r
          dsimp only
          cases fmtExp (e + (p + 1 - 1)) with
          | error e => rfl
          | ok ex => cases strInt S <;> rfl

theorem formatFloat_g (x : Frac) (m : FloatSpec) (warm : Bool) (h : m.type = 'g' ∨ m.type = 'G') :
    formatFloat x m warm = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r ← roundToFigures x.num x.den (max precision 1).toNat
      if r.2.2 > 0 ∨ r.2.2 + max precision 1 ≤ -4 then
        let ex ← fmtExp (r.2.2 + (max precision 1 - 1))
        digitsTail m warm width r.1 r.2.1 (max precision 1 - 1)
          (expChar m.type :: ex) (!m.alt)
      else
        digitsTail m warm width r.1 r.2.1 (-r.2.2) [] (!m.alt)) := by
  obtain ⟨fill, align, sign, z, alt, zp, width, sep, prec, fsep, t⟩ := m
  dsimp only at h
  rcases h with rfl | rfl
  all_goals
    unfold formatFloat
    dsimp only
    cases specInt width 0 with
    | error e => rfl
    | ok w =>
      cases specInt prec 6 with
      | error e => rfl
      | ok p =>
        simp only [bind, Except.bind, pure, Except.pure, Char.reduceBEq, Bool.or_false, Bool.or_true, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte]
        cases roundToFigures x.num x.den (max p 1).toNat with
        | error e => rfl
        | ok r =>
          obtain ⟨neg, S, e⟩ := r
          dsimp only
          by_cases hc : e > 0 ∨ e + max p 1 ≤ -4
          · have hc' : (false || decide (e > 0) || decide (e + max p 1 ≤ -4)) = true := by simpa using hc
            simp only [Bool.false_or] at hc'
            simp only [hc, hc', Bool.false_or, ↓reduceIte]
            cases fmtExp (e + (max p 1 - 1)) with
            | error e => rfl
            | ok ex => cases strInt S <;> rfl
          · have hc' : (decide (e > 0) || decide (e + max p 1 ≤ -4)) = false := by simpa using hc
            simp only [hc, hc', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            cases strInt S <;> rfl

theorem small_digits {E : Int} (h : E.natAbs ≤ 4400) : numDigits E.natAbs ≤ maxStrDigits := by
  have := (numDigits_le_iff (n := E.natAbs) (k := 4) (by decide)).mpr (by omega)
  unfold maxStrDigits; omega

/-- Digits that would need a format width above `sys.maxsize` never give a text. -/
theorem digitsTail_huge (m : FloatSpec) (warm : Bool) (w : Int) (neg : Bool) (S : Int) (k : Nat) (suffix : List Char)
    (trim : Bool) (h : k ≥ maxsize) (t : List Char) : digitsTail m warm w neg S k suffix trim ≠ .ok t := by
  have hk1 : strInt ((k : Int) + 1) = if numDigits (k + 1) > maxStrDigits then .error (.valueError limitToStrMsg)
      else .ok (D (k + 1)) := strInt_nat (k + 1)
  have h2 : (k : Int) + 1 > maxsize := by omega
  by_cases h3 : numDigits (k + 1) > maxStrDigits <;>
    simp [digitsTail, fmtZeroPad, hk1, h3, h2, bind, Except.bind]

theorem formatFloatText_proven : FormatFloatText := by
  intro warm n d m hd hv
  have ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := hv
  refine ⟨fun l h1 h2 => ?_, fun hw => ⟨fun l h1 h2 => ?_, fun hp => ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩⟩⟩
  · simp only [formatFloat, specInt_long v4 h1 h2, bind, Except.bind]
  · have hsp := specInt_ok (k := 0) v4 hw
    simp only [Int.natCast_zero] at hsp
    simp only [formatFloat, hsp, specInt_long v8 h1 h2, bind, Except.bind]
  all_goals
    have hsp := specInt_ok (k := 0) v4 hw
    simp only [Int.natCast_zero] at hsp
    have hpp : specInt m.precision 6 = .ok (numOf m.precision 6 : Int) := specInt_ok (k := 6) v8 hp
    generalize hP : numOf m.precision 6 = p at *
  · refine ⟨fun _ => ?_, fun hbig t => ?_⟩
    · obtain ⟨R, h1, h2⟩ := roundToExponentExact_proven n d
        (if m.type = '%' then -(p : Int) - 2 else -(p : Int)) m.noNegZero hd
      have e1 : (-(if m.type = '%' then -(p : Int) - 2 else -(p : Int))).toNat = p + (if m.type = '%' then 2 else 0) := by
        split <;> omega
      have e2 : (if m.type = '%' then -(p : Int) - 2 else -(p : Int)).toNat = 0 := by split <;> omega
      rw [e1, e2, Int.pow_zero, Int.mul_one] at h1
      refine ⟨R, h1, ?_⟩
      rw [formatFloat_fixed _ _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, h2]
      exact digitsTail_out m hv warm (numOf m.width 0) _ R.natAbs p _ false
    · rw [formatFloat_fixed _ _ _ ht]
      simp only [hsp, hpp, bind, Except.bind]
      exact digitsTail_huge _ _ _ _ _ _ _ _ hbig t
  · have hf : ((p : Int) + 1).toNat = p + 1 := by omega
    have hs : (p : Int) + 1 - 1 = p := by omega
    refine ⟨fun e h1 => ?_, fun neg S e h1 => ?_⟩
    · rw [formatFloat_e _ _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hf, h1]
    · obtain ⟨a1, a2, a3⟩ := roundToFigures_ok hd (by omega) h1
      rw [formatFloat_e _ _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hf, h1, hs, fmtExp_eq _ (small_digits (E := e + p) (by omega))]
      have := digitsTail_out m hv warm (numOf m.width 0) neg S.natAbs p (expChar m.type :: expText (e + p)) false
      rwa [show ((S.natAbs : Nat) : Int) = S by omega] at this
  · have hmx : max (p : Int) 1 = ((max p 1 : Nat) : Int) := by omega
    generalize hq : max p 1 = q at *
    have hq1 : 1 ≤ q := by omega
    have hs : (q : Int) - 1 = ((q - 1 : Nat) : Int) := by omega
    refine ⟨fun e h1 => ?_, fun neg S e h1 => ?_⟩
    · rw [formatFloat_g _ _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1]
    · obtain ⟨a1, a2, a3⟩ := roundToFigures_ok hd hq1 h1
      have hSn : ((S.natAbs : Nat) : Int) = S := by omega
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [formatFloat_g _ _ _ ht]
        simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1, hc, ↓reduceIte, hs,
          fmtExp_eq _ (small_digits (E := e + ((q - 1 : Nat) : Int)) (by omega))]
        have := digitsTail_out m hv warm (numOf m.width 0) neg S.natAbs (q - 1)
          (expChar m.type :: expText (e + ((q - 1 : Nat) : Int))) (!m.alt)
        rwa [hSn] at this
      · have hk : (((-e).toNat : Nat) : Int) = -e := by omega
        rw [formatFloat_g _ _ _ ht]
        simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1, hc, ↓reduceIte]
        have := digitsTail_out m hv warm (numOf m.width 0) neg S.natAbs (-e).toNat [] (!m.alt)
        rwa [hSn, hk] at this

/-! ## The text of the padding's `OverflowError` -/

/-- `format(x, spec)` does not depend on how often the function ran before: the adaptive
interpreter's specialized `*` (`warm`) answers like the general one. -/
def PaddingWarmAgrees : Prop :=
  ∀ (x : Frac) (m : GenSpec), x.Normal → m.Valid → formatGeneral x m true = formatGeneral x m false

/-- `format(Fraction(1, 3), '99999999999999999999')`. -/
theorem paddingWarmAgrees_refuted : ¬PaddingWarmAgrees := by
  intro h
  have hv : (⟨none, none, [], false, some (List.replicate 20 '9'), none⟩ : GenSpec).Valid := by
    refine ⟨fun h => absurd rfl h, fun c hc => (by cases hc), Or.inl rfl, fun l hl => ?_, fun c hc => (by cases hc)⟩
    cases hl
    exact ⟨⟨by decide, fun c hc => by rw [List.eq_of_mem_replicate hc]; decide⟩, Or.inr (by decide)⟩
  have key : ∀ warm, formatGeneral ⟨1, 3⟩ ⟨none, none, [], false, some (List.replicate 20 '9'), none⟩ warm =
      .error (.overflowError (if warm then "Python int too large to convert to C ssize_t"
        else "cannot fit 'int' into an index-sized integer")) := fun warm =>
    (((formatGeneralText_proven warm 1 3 _ (by decide) hv).2 (fun l hl => by cases hl; decide)).2
      (by decide) (fun _ => by decide)).1 (by decide)
  have := h ⟨1, 3⟩ _ ⟨by decide, by decide⟩ hv
  rw [key, key] at this
  injection this with this
  injection this with this
  exact absurd this (by decide)

end PyLean.Fractions
