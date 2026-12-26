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

/-- `_format_general` for every ratio `n/d` with `d > 0` and every valid general spec: the
digits of `|n|`, then `/` and those of `d` when `d` is not 1 or `#` is given, each number with
its thousands separators, and sign, fill, alignment and minimum width applied. A width of more
than 4300 digits is `int()`'s `ValueError`, a shown number of more than 4300 digits `str()`'s. -/
def FormatGeneralText : Prop :=
  ∀ (n d : Int) (m : GenSpec), 0 < d → m.Valid →
    (∀ l, m.width = some l → l.length > maxStrDigits →
      formatGeneral ⟨n, d⟩ m = .error (.valueError (limitToIntMsg l.length))) ∧
    ((∀ l, m.width = some l → l.length ≤ maxStrDigits) →
      (numDigits n.natAbs > maxStrDigits ∨ ((d ≠ 1 ∨ m.alt = true) ∧ numDigits d.natAbs > maxStrDigits) →
        formatGeneral ⟨n, d⟩ m = .error (.valueError limitToStrMsg)) ∧
      (numDigits n.natAbs ≤ maxStrDigits → ((d ≠ 1 ∨ m.alt = true) → numDigits d.natAbs ≤ maxStrDigits) →
        formatGeneral ⟨n, d⟩ m = .ok (padded (m.fill.getD ' ') (m.align.getD '>') (numOf m.width 0)
          (signText m.sign (decide (n < 0)))
          (grpO m.sep (D n.natAbs) ++ if d ≠ 1 ∨ m.alt = true then '/' :: grpO m.sep (D d.natAbs) else []))))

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
    simp [alignPad, padded, rep, hk]
  congr 1
  omega

theorem alignPad_full (fill align : Char) (w : Int) (sign body : List Char)
    (h : w ≤ sign.length + body.length) : alignPad fill align w sign body = sign ++ body := by
  have hk : (w - sign.length - body.length).toNat = 0 := by omega
  simp only [alignPad, rep, hk, List.replicate_zero]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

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
  intro n d m hd ⟨v1, v2, v3, v4, v5⟩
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
    by_cases hc : (b : Int) ≠ 1 ∨ m.alt = true
    · have hc' : (b : Int) > 1 ∨ m.alt = true := by rcases hc with h | h; left; omega; right; exact h
      simp only [hc, hc', Nat.not_lt.mpr (h2 hc), ↓reduceIte]
      rw [alignPad_eq _ _ (alignD_valid v2)]
      by_cases hn : n < 0 <;> simp [signText, hn]
    · have hc' : ¬((b : Int) > 1 ∨ m.alt = true) := by
        rintro (h | h); exact hc (Or.inl (by omega)); exact hc (Or.inr h)
      simp only [hc, hc', ↓reduceIte]
      rw [alignPad_eq _ _ (alignD_valid v2)]
      by_cases hn : n < 0 <;> simp [signText, hn]

/-! ## `_format_float_style` -/

/-- Zero padding is asked for by the `0` flag or by fill `0` with alignment `=`. -/
def ZeroPadded (m : FloatSpec) : Prop := m.zeropad = true ∨ (m.align = some '=' ∧ m.fill = some '0')

/-- `t` is the text for `S / 10**k` followed by `suffix`: the sign; the integer part with
thousands separators; the point, unless no digit follows it and `#` is absent; the `k` digits
after the point, without trailing zeros if `trim`, with their own separators; the suffix. With
zero padding the integer part gets the least number of zeros in front that makes the text, its
separators included, at least `w` long; without it the text is padded with the fill. -/
def FloatText (m : FloatSpec) (w : Nat) (neg : Bool) (S k : Nat) (suffix : List Char) (trim : Bool)
    (t : List Char) : Prop :=
  let sign := signText m.sign neg
  let frac := if trim then stripZeros (digitsN k S) else digitsN k S
  let tail := (if frac = [] ∧ m.alt = false then [] else ['.']) ++ fracGrpO m.fracSep frac ++ suffix
  let whole := fun j => grpO m.sep (List.replicate j '0' ++ D (S / 10 ^ k)) ++ tail
  (ZeroPadded m → ∃ j, t = sign ++ whole j ∧ w ≤ t.length ∧ ∀ i, i < j → (sign ++ whole i).length < w) ∧
  (¬ZeroPadded m → t = padded (m.fill.getD ' ') (m.align.getD '>') w sign (whole 0))

/-- The `e` or `E` of the exponent. -/
def expChar (t : Char) : Char := if t = 'E' ∨ t = 'F' ∨ t = 'G' then 'E' else 'e'

/-- `_format_float_style` for every ratio `n/d` with `d > 0` and every valid float spec, with
`w` the minimum width (0 if absent) and `p` the precision (6 if absent); either with more than
4300 digits is `int()`'s `ValueError`.

* `f`, `F`, `%`: `R` is `n/d * 10**p` (`10**(p+2)` for `%`) rounded to an int, ties to even;
  the text is that of `|R| / 10**p`, negative when `n` is, or with `z` when `R` is. An `|R|` of
  more than 4300 digits is `str()`'s `ValueError`.
* `e`, `E`: `_round_to_figures(n, d, p + 1)` (whose exception propagates) gives sign, `S` and
  `e`; the text is that of `S / 10**p` with the exponent `e + p`.
* `g`, `G`: with `P = max(p, 1)`, `_round_to_figures(n, d, P)` gives sign, `S` and `e`; when
  `e > 0` or `e + P <= -4` the text is that of `S / 10**(P-1)` with the exponent `e + P - 1`,
  otherwise that of `S / 10**-e`; trailing zeros go unless `#` is given. -/
def FormatFloatText : Prop :=
  ∀ (n d : Int) (m : FloatSpec), 0 < d → m.Valid →
    (∀ l, m.width = some l → l.length > maxStrDigits →
      formatFloat ⟨n, d⟩ m = .error (.valueError (limitToIntMsg l.length))) ∧
    ((∀ l, m.width = some l → l.length ≤ maxStrDigits) →
      (∀ l, m.precision = some l → l.length > maxStrDigits →
        formatFloat ⟨n, d⟩ m = .error (.valueError (limitToIntMsg l.length))) ∧
      ((∀ l, m.precision = some l → l.length ≤ maxStrDigits) →
        let w := numOf m.width 0
        let p := numOf m.precision 6
        ((m.type = 'f' ∨ m.type = 'F' ∨ m.type = '%') →
          ∃ R : Int, HalfEven R (n * 10 ^ (p + if m.type = '%' then 2 else 0)) d ∧
            (numDigits R.natAbs > maxStrDigits → formatFloat ⟨n, d⟩ m = .error (.valueError limitToStrMsg)) ∧
            (numDigits R.natAbs ≤ maxStrDigits → ∃ t, formatFloat ⟨n, d⟩ m = .ok t ∧
              FloatText m w (if m.noNegZero then decide (R < 0) else decide (n < 0)) R.natAbs p
                (if m.type = '%' then ['%'] else []) false t)) ∧
        ((m.type = 'e' ∨ m.type = 'E') →
          (∀ e, roundToFigures n d (p + 1) = .error e → formatFloat ⟨n, d⟩ m = .error e) ∧
          (∀ neg S e, roundToFigures n d (p + 1) = .ok (neg, S, e) → ∃ t, formatFloat ⟨n, d⟩ m = .ok t ∧
            FloatText m w neg S.natAbs p (expChar m.type :: expText (e + p)) false t)) ∧
        ((m.type = 'g' ∨ m.type = 'G') →
          (∀ e, roundToFigures n d (max p 1) = .error e → formatFloat ⟨n, d⟩ m = .error e) ∧
          (∀ neg S e, roundToFigures n d (max p 1) = .ok (neg, S, e) → ∃ t, formatFloat ⟨n, d⟩ m = .ok t ∧
            (e > 0 ∨ e + (max p 1 : Nat) ≤ -4 →
              FloatText m w neg S.natAbs (max p 1 - 1)
                (expChar m.type :: expText (e + (max p 1 - 1 : Nat))) (!m.alt) t) ∧
            (¬(e > 0 ∨ e + (max p 1 : Nat) ≤ -4) →
              FloatText m w neg S.natAbs (-e).toNat [] (!m.alt) t)))))

/-- The end of `_format_float_style` (fractions.py:560-597), from the digits on. -/
def floatTail (m : FloatSpec) (width : Int) (negative : Bool) (digits : List Char) (pp : Nat)
    (suffix : List Char) (trimZeros : Bool) : List Char :=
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
  let leading := if zeropad then
      let minLeading := width - sign.length - trailing.length
      zfill leading (if m.sep.isSome then pyDiv (3 * minLeading) 4 + 1 else minLeading)
    else leading
  let leading := match m.sep with
    | some c => groupLeft c leading
    | none => leading
  alignPad fill align width sign (leading ++ trailing)

theorem floatTail_text (m : FloatSpec) (hv : m.Valid) (w : Nat) (neg : Bool) (S k : Nat) (suffix : List Char)
    (trim : Bool) : FloatText m w neg S k suffix trim
      (floatTail m w neg (zfill (D S) ((k : Int) + 1)) k suffix trim) := by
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
  unfold FloatText
  simp only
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
    refine ⟨T.toNat - lead.length, ?_, ?_, ?_⟩
    · rw [hz1, alignPad_full _ _ _ _ _ (by omega)]
    · rw [hz1, alignPad_full _ _ _ _ _ (by omega), List.length_append]; exact hge
    · intro i hi
      rw [List.length_append, List.length_append, hglen]
      cases hs : m.sep with
      | none => simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT ⊢; omega
      | some c =>
        simp only [hs, Option.isSome_some, ↓reduceIte] at hT ⊢
        rw [pyDiv_of_nonneg _ (by decide)] at hT; omega
  · have h' : ¬ (m.zeropad || decide (m.align.getD '>' = '=' ∧ m.fill.getD ' ' = '0')) = true := fun h0 => h (hz.mp h0)
    simp only [h', Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append]
    exact alignPad_eq _ _ (alignD_valid v2) _ _ _

theorem formatFloat_fixed (x : Frac) (m : FloatSpec) (h : m.type = 'f' ∨ m.type = 'F' ∨ m.type = '%') :
    formatFloat x m = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r := roundToExponent x.num x.den (if m.type = '%' then -precision - 2 else -precision) m.noNegZero
      let ds ← strInt r.2
      return floatTail m width r.1 (zfill ds (precision + 1)) precision.toNat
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

theorem formatFloat_e (x : Frac) (m : FloatSpec) (h : m.type = 'e' ∨ m.type = 'E') :
    formatFloat x m = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r ← roundToFigures x.num x.den (precision + 1).toNat
      let ex ← fmtExp (r.2.2 + (precision + 1 - 1))
      let ds ← strInt r.2.1
      return floatTail m width r.1 (zfill ds (precision + 1 - 1 + 1)) (precision + 1 - 1).toNat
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

theorem formatFloat_g (x : Frac) (m : FloatSpec) (h : m.type = 'g' ∨ m.type = 'G') :
    formatFloat x m = (do
      let width ← specInt m.width 0
      let precision ← specInt m.precision 6
      let r ← roundToFigures x.num x.den (max precision 1).toNat
      if r.2.2 > 0 ∨ r.2.2 + max precision 1 ≤ -4 then
        let ex ← fmtExp (r.2.2 + (max precision 1 - 1))
        let ds ← strInt r.2.1
        return floatTail m width r.1 (zfill ds (max precision 1 - 1 + 1)) (max precision 1 - 1).toNat
          (expChar m.type :: ex) (!m.alt)
      else
        let ds ← strInt r.2.1
        return floatTail m width r.1 (zfill ds (-r.2.2 + 1)) (-r.2.2).toNat [] (!m.alt)) := by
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

theorem formatFloatText_proven : FormatFloatText := by
  intro n d m hd hv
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
  · obtain ⟨R, h1, h2⟩ := roundToExponentExact_proven n d
      (if m.type = '%' then -(p : Int) - 2 else -(p : Int)) m.noNegZero hd
    have e1 : (-(if m.type = '%' then -(p : Int) - 2 else -(p : Int))).toNat = p + (if m.type = '%' then 2 else 0) := by
      split <;> omega
    have e2 : (if m.type = '%' then -(p : Int) - 2 else -(p : Int)).toNat = 0 := by split <;> omega
    rw [e1, e2, Int.pow_zero, Int.mul_one] at h1
    refine ⟨R, h1, fun hR => ?_, fun hR => ⟨_, ?_, floatTail_text m hv (numOf m.width 0) _ R.natAbs p _ false⟩⟩
    · rw [formatFloat_fixed _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, h2, strInt_nat, hR, ↓reduceIte]
    · rw [formatFloat_fixed _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, h2, strInt_nat, Nat.not_lt.mpr hR, ↓reduceIte, pure, Except.pure, Int.toNat_natCast]
  · have hf : ((p : Int) + 1).toNat = p + 1 := by omega
    have hs : (p : Int) + 1 - 1 = p := by omega
    refine ⟨fun e h1 => ?_, fun neg S e h1 => ⟨_, ?_, floatTail_text m hv (numOf m.width 0) _ S.natAbs p _ false⟩⟩
    · rw [formatFloat_e _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hf, h1]
    · obtain ⟨a1, a2, a3⟩ := roundToFigures_ok hd (by omega) h1
      have hS := strInt_nat S.natAbs
      rw [ite_eq_right (Nat.not_lt.mpr a2), show ((S.natAbs : Nat) : Int) = S by omega] at hS
      rw [formatFloat_e _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hf, h1, hs, fmtExp_eq _ (small_digits (E := e + p) (by omega)), hS,
        pure, Except.pure, Int.toNat_natCast]
  · have hmx : max (p : Int) 1 = ((max p 1 : Nat) : Int) := by omega
    generalize hq : max p 1 = q at *
    have hq1 : 1 ≤ q := by omega
    have hs : (q : Int) - 1 = ((q - 1 : Nat) : Int) := by omega
    refine ⟨fun e h1 => ?_, fun neg S e h1 => ?_⟩
    · rw [formatFloat_g _ _ ht]
      simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1]
    · obtain ⟨a1, a2, a3⟩ := roundToFigures_ok hd hq1 h1
      have hS := strInt_nat S.natAbs
      rw [ite_eq_right (Nat.not_lt.mpr a2), show ((S.natAbs : Nat) : Int) = S by omega] at hS
      by_cases hc : e > 0 ∨ e + (q : Int) ≤ -4
      · refine ⟨_, ?_, fun _ => floatTail_text m hv (numOf m.width 0) _ S.natAbs (q - 1) _ _, fun h => absurd hc h⟩
        rw [formatFloat_g _ _ ht]
        simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1, hc, ↓reduceIte, hs,
          fmtExp_eq _ (small_digits (E := e + ((q - 1 : Nat) : Int)) (by omega)), hS, pure, Except.pure]
      · refine ⟨_, ?_, fun h => absurd h hc, fun _ => floatTail_text m hv (numOf m.width 0) _ S.natAbs (-e).toNat _ _⟩
        have hk : (((-e).toNat : Nat) : Int) = -e := by omega
        rw [formatFloat_g _ _ ht]
        simp only [hsp, hpp, bind, Except.bind, hmx, Int.toNat_natCast, h1, hc, ↓reduceIte, hS, pure, Except.pure, hk]

end PyLean.Fractions
