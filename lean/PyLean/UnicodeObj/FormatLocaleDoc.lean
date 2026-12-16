import PyLean.UnicodeObj.FormatLocale
import PyLean.UnicodeObj.FormatGroupLocale
import PyLean.UnicodeObj.IntFormatDoc

/-!
`get_locale_info` (unicode_formatter.c:1021-1081) against the docs, for every locale:
Doc/library/string.rst, type `'n'`: "the same as 'd' [for integers] / 'g' [for floats], except
that it uses the current locale setting to insert the appropriate number separator characters",
which C defines as `localeconv()`'s `decimal_point`, `thousands_sep` and `grouping` (C11 7.11.2.1).
The other locale types are the fixed `,` and `_` groupings, which the C-locale models pin; the
statements show the general functions are those models whenever the type is not `n`.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## `get_locale_info`, branch by branch -/

/-- The fixed locales (`LT_NO_LOCALE`, `,`, `_`, `_` for b/o/x/X) do not read the environment: they
are the C-locale `localeInfoFull`. -/
theorem getLocaleInfo_fixed (env : LocaleEnv) (t ft : Nat) (ht : t = 0 ∨ t = 44 ∨ t = 95 ∨ t = 96) :
    getLocaleInfo env t ft = .ok (localeInfoFull t ft) := by
  rcases ht with rfl | rfl | rfl | rfl <;>
    by_cases hf : ft = 0 <;>
    simp [getLocaleInfo, localeInfoFull, localeInfo, hf, LT_CURRENT_LOCALE, LT_NO_LOCALE,
      LT_DEFAULT_LOCALE, LT_UNDERSCORE_LOCALE, LT_UNDER_FOUR_LOCALE, bind, Except.bind, pure,
      Except.pure]

/-- `LT_CURRENT_LOCALE` with no fraction separator (the only way `n` reaches it): the decoded
decimal point and separator, and the grouping bytes as they are. -/
theorem getLocaleInfo_current (env : LocaleEnv) :
    getLocaleInfo env LT_CURRENT_LOCALE LT_NO_LOCALE =
      getLocaleconvNumeric env >>= fun p =>
        .ok { decimal := p.1, sep := p.2, fracSep := [], grouping := env.grouping } := by
  unfold getLocaleInfo
  cases getLocaleconvNumeric env with
  | error e => rfl
  | ok p => rfl

/-! ## Grouping under any locale, as the layout uses it -/

theorem insert_docB (ds : Str) (hne : ds ≠ []) (mw : Int) (gr : List Nat) (sep : Str) :
    ∃ it, insertThousandsGrouping ds mw gr sep =
      .ok ((zeroGroupedB gr sep ds mw).length, zeroGroupedB gr sep ds mw, it) := by
  obtain ⟨⟨k, it, h, h1, h2⟩, -⟩ := groupingLocaleDoc_proven gr sep ds mw hne
  have hk := zerosForB_unique gr sep ds mw k h1 h2
  exact ⟨it, by rw [h, zeroGroupedB, hk]; rfl⟩

theorem docGroupR_nil : ∀ (gr : List Nat) (last : Nat) (sep : Str), docGroupR gr last sep [] = []
  | [], last, sep => groupFR_nil last sep
  | b :: gs, last, sep => by
    simp only [docGroupR]
    split
    · exact groupFR_nil last sep
    · split <;> simp

/-- A number laid out as the docs describe, with the grouping string `gr`: `docNumber` with
`docGroupR` for the grouping by one size. -/
def docNumberB (sg pfx ds : Str) (gr : List Nat) (sep tail : Str) (f : FormatSpec) : Str :=
  if f.fillChar = 48 ∧ f.align = 61 ∧ ds ≠ [] then
    sg ++ pfx ++ zeroGroupedB gr sep ds (f.width - sg.length - pfx.length - tail.length) ++ tail
  else padLayout f sg pfx (docGroupR gr 0 sep ds) tail

/-- `calc_number_widths` and `fill_number` for an int with any grouping (no `toupper`). -/
theorem calc_docB (nPrefix signChar : Nat) (ds sep : Str) (gr : List Nat) (f : FormatSpec) (pfx : Str)
    (hds : ds ≠ []) (hpfx : pfx.length = nPrefix) (hsc : signChar = 0 ∨ signChar = 45)
    (hal : f.align = 60 ∨ f.align = 62 ∨ f.align = 61 ∨ f.align = 94)
    (hsg : f.sign = 0 ∨ f.sign = 32 ∨ f.sign = 43 ∨ f.sign = 45) :
    ∃ l sign s r text, calcNumberWidths nPrefix signChar ds 0 sep gr f = .ok (l, sign, s, r, text) ∧
      fillNumber l sign pfx s text [] r f.fillChar false =
        docNumberB (signStr f.sign (signChar = 45)) pfx ds gr sep [] f := by
  obtain ⟨nS, so, hS, hso, hnS⟩ : ∃ (nS : Nat) (so : Option Nat),
      (if f.sign == 43 then ((1 : Nat), some (if signChar == 45 then 45 else 43))
        else if f.sign == 32 then (1, some (if signChar == 45 then 45 else 32))
        else if signChar == 45 then (1, some 45) else (0, none)) = (nS, so) ∧
      so.toList = signStr f.sign (signChar = 45) ∧ nS = (signStr f.sign (signChar = 45)).length := by
    rcases hsc with rfl | rfl <;> rcases hsg with h | h | h | h <;> rw [h] <;>
      exact ⟨_, _, rfl, by decide, by decide⟩
  generalize hsgS : signStr f.sign (signChar = 45) = sgS at hso hnS
  have hdl : ¬ ds.length = 0 := fun h => hds (List.eq_nil_of_length_eq_zero h)
  generalize hmw : (if (f.fillChar == 48 && f.align == 61) = true then
      f.width - ((nS : Int) + (nPrefix : Int) + ((0 : Nat) : Int)) else 0) = mw
  obtain ⟨it, hins⟩ := insert_docB ds hds mw gr sep
  generalize hzg : zeroGroupedB gr sep ds mw = zg at hins
  refine ⟨(padFields (f.width - ((nS : Int) + nPrefix + ((0 : Nat) : Int) + zg.length)) f.align).1, so,
    (padFields (f.width - ((nS : Int) + nPrefix + ((0 : Nat) : Int) + zg.length)) f.align).2.1,
    (padFields (f.width - ((nS : Int) + nPrefix + ((0 : Nat) : Int) + zg.length)) f.align).2.2, zg, ?_, ?_⟩
  · simp only [calcNumberWidths, hS, hdl, if_false, bind, Except.bind, pure, Except.pure, hmw, hins]
    rfl
  · simp only [fillNumber, Bool.false_eq_true, ↓reduceIte]
    unfold docNumberB
    by_cases hz : f.fillChar = 48 ∧ f.align = 61
    · have hz' : (f.fillChar == 48 && f.align == 61) = true := by simp [hz.1, hz.2]
      rw [if_pos ⟨hz.1, hz.2, hds⟩]
      have hmwv : mw = f.width - ((nS : Int) + nPrefix) := by rw [← hmw, if_pos hz']; omega
      have hreach : mw ≤ zg.length := by rw [← hzg]; exact zerosForB_reach gr sep ds mw
      rw [padFields_nonpos _ _ (by omega)]
      have : f.width - (sgS.length : Int) - pfx.length - (([] : Str).length : Int) = mw := by
        rw [hmwv, hpfx, ← hnS]; simp; omega
      rw [this, hzg, ← hso]
      simp
    · have hz' : (f.fillChar == 48 && f.align == 61) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hm0 : mw = 0 := by rw [← hmw, if_neg (by simp [hz'])]
      rw [if_neg (by intro h; exact hz ⟨h.1, h.2.1⟩)]
      have hb : zg = docGroupR gr 0 sep ds := by
        rw [← hzg, hm0, zeroGroupedB_nonpos _ _ _ _ (Int.le_refl 0)]
      rw [hb, hso]
      exact padLayout_eq f sgS pfx (docGroupR gr 0 sep ds) [] _ (by rw [hpfx, ← hnS]; simp) hal

/-- `calc_number_widths` and `fill_number` for a float part under any locale with no fraction
separator (`n`): the decimal point `dp`, the separator `ts`, the grouping string `gr`. -/
theorem fullCoreN (sc : Nat) (digits : Str) (hd : Bool) (frac rem : Str) (f : FormatSpec)
    (gr : List Nat) (dp ts : Str)
    (hsc : sc = 0 ∨ sc = 45) (hsg : f.sign = 0 ∨ f.sign = 32 ∨ f.sign = 43 ∨ f.sign = 45)
    (hal : f.align = 60 ∨ f.align = 62 ∨ f.align = 61 ∨ f.align = 94) :
    (calcNumberWidthsFull sc digits hd frac rem { decimal := dp, sep := ts, fracSep := [], grouping := gr } f >>=
        fun n => (.ok (fillNumberFull n f.fillChar) : Py Str)) =
      .ok (docNumberB (signStr f.sign (sc = 45)) [] digits gr ts
        ((if hd then dp else []) ++ frac ++ rem) f) := by
  generalize hloc : ({ decimal := dp, sep := ts, fracSep := [], grouping := gr } : LocaleFull) = loc
  have hdec : loc.decimal = dp := by rw [← hloc]
  obtain ⟨nF, hF⟩ : ∃ nF, groupedFrac frac loc = .ok (nF, frac) := by
    by_cases h : frac = []
    · subst h; exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := (groupingLocaleDoc_proven gr [] frac frac.length h).2
      rw [docGroupL_nosep] at hn
      refine ⟨n, ?_⟩
      rw [groupedFrac, if_neg (show ¬ frac.length = 0 by simpa using h), ← hloc]
      exact hn
  have hfl : frac.length = nF := groupedFrac_len hF
  have hso : (signField f.sign sc).toList = signStr f.sign (sc = 45) := signField_toList _ _ hsg hsc
  generalize hsgS : signStr f.sign (sc = 45) = sgS at hso
  generalize hdD : (if hd = true then dp else []) = dD
  have hdD' : (if hd = true then loc.decimal else []) = dD := by rw [hdec, hdD]
  have hnd : nonDigitOf (signField f.sign sc) (if hd = true then loc.decimal else []) frac rem =
      (sgS.length : Int) + dD.length + frac.length + rem.length := by
    rw [nonDigitOf, hdD', hso]
  generalize hmw : minWidthOf f (nonDigitOf (signField f.sign sc) (if hd = true then loc.decimal else [])
    frac rem) frac.length nF = mw
  have hmwv : mw = if f.fillChar = 48 ∧ f.align = 61 then
      f.width - ((sgS.length : Int) + dD.length + frac.length + rem.length) else 0 := by
    rw [← hmw, minWidthOf, hnd]
    by_cases hz : f.fillChar = 48 ∧ f.align = 61
    · rw [if_pos (by simp [hz.1, hz.2]), if_pos hz]; omega
    · rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact hz), if_neg hz]
  obtain ⟨it, hG⟩ : ∃ it, groupedDigits digits mw loc =
      .ok ((if digits = [] then [] else zeroGroupedB gr ts digits mw).length,
        if digits = [] then [] else zeroGroupedB gr ts digits mw, it) := by
    by_cases h : digits = []
    · subst h; exact ⟨0, by simp [groupedDigits, pure, Except.pure]⟩
    · obtain ⟨it, hi⟩ := insert_docB digits h mw gr ts
      refine ⟨it, ?_⟩
      rw [groupedDigits, if_neg (show ¬ digits.length = 0 by simpa using h), ← hloc, if_neg h]
      exact hi
  rw [← hmw] at hG
  rw [calc_ok hF hG, hmw, hnd, hdD']
  simp only [bind, Except.bind, fillNumberFull, hso]
  generalize hGD : (if digits = [] then [] else zeroGroupedB gr ts digits mw) = G
  unfold docNumberB
  by_cases hz : f.fillChar = 48 ∧ f.align = 61 ∧ digits ≠ []
  · rw [if_pos hz]
    have hG' : G = zeroGroupedB gr ts digits mw := by rw [← hGD, if_neg hz.2.2]
    have hmw' : mw = f.width - (sgS.length : Int) - (([] : Str).length : Int) -
        ((dD ++ frac ++ rem).length : Int) := by
      rw [hmwv, if_pos ⟨hz.1, hz.2.1⟩]; simp only [List.length_append, List.length_nil]; push_cast; omega
    have hreach := zerosForB_reach gr ts digits mw
    have hl3 : ((dD ++ frac ++ rem).length : Int) = dD.length + frac.length + rem.length := by
      simp only [List.length_append]; push_cast; omega
    rw [padFields_nonpos _ _ (by rw [hG']; simp only [List.length_nil] at hmw'; omega)]
    rw [← hmw', hG']
    simp [List.append_assoc]
  · rw [if_neg hz]
    have hG' : G = docGroupR gr 0 ts digits := by
      rw [← hGD]
      by_cases h : digits = []
      · subst h; rw [if_pos rfl, docGroupR_nil]
      · rw [if_neg h]
        have hm0 : mw = 0 := by
          rw [hmwv, if_neg (fun h2 => hz ⟨h2.1, h2.2, h⟩)]
        rw [hm0, zeroGroupedB_nonpos _ _ _ _ (Int.le_refl 0)]
    rw [hG']
    rw [← padLayout_eq f sgS [] (docGroupR gr 0 ts digits) (dD ++ frac ++ rem)
      (f.width - ((sgS.length : Int) + dD.length + frac.length + rem.length + (docGroupR gr 0 ts digits).length +
        nF - frac.length))
      (by simp only [List.length_append, List.length_nil]; push_cast; omega) hal]
    simp [List.append_assoc]

/-- A `PyOS_double_to_string` buffer laid out under a locale with decimal point `dp`, separator
`ts` and grouping string `gr`, as `docFloatLayout` does for the fixed separators: the sign, the
integer digits grouped as `gr` says, the locale's decimal point for the `.`, the fraction as it is
and the rest. One exception, which C11 rules out (`decimal_point` is the one `lconv` string that
may not be empty) but a locale file can still give: with an empty decimal point the text after
the digits is read from the buffer's `.` on, so the `.` stays and the last character is lost. -/
def docFloatLayoutN (dp ts : Str) (gr : List Nat) (buf : Str) (f : FormatSpec) : Str :=
  let neg := buf.head? = some 45
  let body := if neg then buf.tail else buf
  let ip := body.takeWhile asciiDigit
  let rest := body.dropWhile asciiDigit
  let dot := rest.head? = some 46
  let r2 := if dot then rest.tail else rest
  let frac := r2.takeWhile asciiDigit
  let rem := r2.dropWhile asciiDigit
  let shifted := dot ∧ dp = []
  let fr := if shifted then (46 :: (frac ++ rem)).take frac.length else frac
  let rm := if shifted then ((46 :: (frac ++ rem)).drop frac.length).take rem.length else rem
  docNumberB (signStr f.sign neg) [] ip gr ts ((if dot then dp else []) ++ fr ++ rm) f

theorem splitSign_eq (buf : Str) : splitSign buf = (if buf.head? = some 45 then 45 else 0,
    if buf.head? = some 45 then buf.tail else buf) := by
  unfold splitSign
  cases buf with
  | nil => rfl
  | cons c t => by_cases h : c = 45 <;> simp [h]

theorem numberWith_n (buf : Str) (f : FormatSpec) (dp ts : Str) (gr : List Nat)
    (hsg : f.sign = 0 ∨ f.sign = 32 ∨ f.sign = 43 ∨ f.sign = 45)
    (hal : f.align = 60 ∨ f.align = 62 ∨ f.align = 61 ∨ f.align = 94) :
    numberWith { decimal := dp, sep := ts, fracSep := [], grouping := gr } buf f =
      .ok (docFloatLayoutN dp ts gr buf f) := by
  unfold numberWith docFloatLayoutN
  rw [splitSign_eq]
  simp only [splitNumber_eq, restOf, asciiDigit_eq]
  generalize hB : (if buf.head? = some 45 then buf.tail else buf) = B
  have hsc : (if buf.head? = some 45 then (45 : Nat) else 0) = 0 ∨
      (if buf.head? = some 45 then (45 : Nat) else 0) = 45 := by split <;> simp
  unfold calcFrom
  rw [fullCoreN _ _ _ _ _ f gr dp ts hsc hsg hal]
  have hneg : ((if buf.head? = some 45 then (45 : Nat) else 0) = 45) = (buf.head? = some 45) := by
    split <;> simp_all
  simp only [hneg, beq_iff_eq, fracSource]
  generalize List.dropWhile pyDigit B = R
  by_cases hdot : R.head? = some 46 <;> by_cases hdp : dp = [] <;> simp [hdot, hdp]

/-- `formatFloatSlow` (the C-locale model) is `numberWith` at the C-locale `LocaleInfo`. -/
theorem formatFloatSlow_eq (buf : Str) (f : FormatSpec) :
    formatFloatSlow buf f =
      numberWith (localeInfoFull (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands)
        f.fracThousands) buf f := by
  have h : ∀ t ft hd (frac rem : Str), fracSource hd (localeInfoFull t ft).decimal frac rem = (frac, rem) := by
    intro t ft hd frac rem
    have hd46 : (localeInfoFull t ft).decimal = [46] := by
      unfold localeInfoFull; split; split <;> rfl
    rw [hd46]; unfold fracSource; cases hd <;> rfl
  simp only [numberWith, calcFrom, h]
  rfl

/-! ## The decimal point and separator as text -/

/-- A field `_Py_GetLocaleconvNumeric` can decode in any `LC_CTYPE`: empty or one ASCII byte. -/
def plainField (s : List Nat) : Prop := s.length ≤ 1 ∧ ∀ b ∈ s, b < 128

instance (s : List Nat) : Decidable (plainField s) := by unfold plainField; infer_instance

/-- How the docs of `locale.localeconv` and `PyUnicode_DecodeLocale` say the two fields become
text: decoded strictly in the current `LC_CTYPE` (decimal point first, its error first); when either
is not a plain ASCII byte, under the `LC_NUMERIC` locale instead if that one differs, and a
`RuntimeWarning` when the `LC_CTYPE` locale cannot be read. -/
def docLocaleStrings (env : LocaleEnv) : Py (Str × Str) :=
  if plainField env.decimalPoint ∧ plainField env.thousandsSep then
    env.decCtype env.decimalPoint >>= fun a => env.decCtype env.thousandsSep >>= fun b => .ok (a, b)
  else if env.ctypeKnown = false then .error (.named "RuntimeWarning" "failed to get LC_CTYPE locale")
  else
    let dec := if env.numericDiffers then env.decNumeric else env.decCtype
    dec env.decimalPoint >>= fun a => dec env.thousandsSep >>= fun b => .ok (a, b)

theorem change_plain (s : List Nat) :
    (decide (s.length > 1) || decide (s.headD 0 > 127)) = !decide (plainField s) := by
  unfold plainField
  match s with
  | [] => decide
  | [b] => by_cases h : b < 128 <;> simp [h] <;> omega
  | b :: c :: t => simp

theorem localeStrings_doc (env : LocaleEnv) : getLocaleconvNumeric env = docLocaleStrings env := by
  unfold getLocaleconvNumeric docLocaleStrings
  have h1 := change_plain env.decimalPoint
  have h2 := change_plain env.thousandsSep
  have hc : (decide (env.decimalPoint.length > 1) || decide (env.decimalPoint.headD 0 > 127) ||
      decide (env.thousandsSep.length > 1) || decide (env.thousandsSep.headD 0 > 127)) =
      (!decide (plainField env.decimalPoint) || !decide (plainField env.thousandsSep)) := by
    rw [← h1, ← h2]; simp only [Bool.or_assoc]
  rw [hc]
  by_cases ha : plainField env.decimalPoint <;> by_cases hb : plainField env.thousandsSep <;>
    cases hk : env.ctypeKnown <;> cases hn : env.numericDiffers <;>
    simp [ha, hb, hk, hn, bind, Except.bind, pure, Except.pure]

/-! ## The `n` type under every locale -/

/-- `format(v, spec)` for an int with the `n` type, as the docs describe it: no precision and no
`z`; the decimal digits of `|v|` within the 4300-digit limit of `str(int)`; then the locale's
separator, decoded as `_Py_GetLocaleconvNumeric` decodes it (its error raised instead), between
groups of digits as the locale's grouping string says, zero padded and laid out by `docNumberB`. -/
def docIntN (env : LocaleEnv) (v : Int) (f : FormatSpec) : Py Str :=
  if f.precision ≠ -1 then .error (.valueError "Precision not allowed in integer format specifier")
  else if f.noNeg0 then
    .error (.valueError "Negative zero coercion (z) not allowed in integer format specifier")
  else
    let digits := Nat.toDigits 10 v.natAbs
    if 4300 < digits.length then .error (.valueError intLimitMessage)
    else
      docLocaleStrings env >>= fun p =>
        .ok (docNumberB (signStr f.sign (v < 0)) [] (digits.map Char.toNat) env.grouping p.2 [] f)

/-- `format(x, spec)` for a float with the `n` type: `g` (`docFloatBuf`), laid out with the
locale's decimal point, separator and grouping string. -/
def docFloatN (env : LocaleEnv) (x : F64) (f : FormatSpec) : Py Str :=
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  else
    docFloatBuf x f >>= fun buf => docLocaleStrings env >>= fun p =>
      .ok (docFloatLayoutN p.1 p.2 env.grouping buf f)

theorem thousands_fixed {f : FormatSpec} (hf : SpecInv f) :
    f.thousands = 0 ∨ f.thousands = 44 ∨ f.thousands = 95 ∨ f.thousands = 96 := by
  rcases hf.thousands with h | ⟨h | h, -⟩ | ⟨h, -⟩ <;> omega

theorem frac_n {f : FormatSpec} (hf : SpecInv f) (hn : f.type = 110) : f.fracThousands = LT_NO_LOCALE := by
  rcases hf.frac with h | ⟨-, h⟩
  · exact h
  · exact absurd hn h

theorem thousands_n {f : FormatSpec} (hf : SpecInv f) (hn : f.type = 110) : f.thousands = 0 := by
  rcases hf.thousands with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · simp [hn] at h
  · simp [hn] at h

/-- Not `n`: `format_long_internal` does not read the environment. -/
theorem longL_fixed (env : LocaleEnv) (v : Int) (f : FormatSpec) (exact : Bool) (hf : SpecInv f)
    (h110 : f.type ≠ 110) : formatLongInternalL env v f exact = formatLongInternal v f exact := by
  have hli : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = f.thousands := by simp [h110]
  have hloc := getLocaleInfo_fixed env f.thousands LT_NO_LOCALE (thousands_fixed hf)
  unfold formatLongInternalL formatLongSlowL formatLongInternal formatLongSlow
  rw [hli, hloc]
  rfl

/-- Not `n`: `format_float_internal` does not read the environment. -/
theorem floatL_fixed (env : LocaleEnv) (x : F64) (f : FormatSpec) (hf : SpecInv f)
    (h110 : f.type ≠ 110) : formatFloatInternalL env x f = formatFloatInternal x f := by
  have hli : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = f.thousands := by simp [h110]
  have hloc := getLocaleInfo_fixed env f.thousands f.fracThousands (thousands_fixed hf)
  unfold formatFloatInternalL formatFloatInternal
  simp only [formatFloatSlow_eq]
  rw [hli, hloc]
  rfl

theorem hLF10 (v : Int) : longFormat v 10 =
    if 4300 < (Nat.toDigits 10 v.natAbs).length then .error (.valueError intLimitMessage)
    else .ok ((if v < 0 then [45] else []) ++ (Nat.toDigits 10 v.natAbs).map Char.toNat) := by
  have hdig := digitsOf_eq 10 v.natAbs (by omega) (by omega)
  unfold longFormat
  by_cases h : 4300 < (Nat.toDigits 10 v.natAbs).length <;> simp [h, hdig, intLimitMessage]

/-- The general path of `format_long_internal` for `n`, unicode_formatter.c:1312-1368. -/
theorem longSlowN (env : LocaleEnv) (v : Int) (f : FormatSpec) (hf : SpecInv f) (hn : f.type = 110) :
    formatLongSlowL env v f 10 0 =
      (if 4300 < (Nat.toDigits 10 v.natAbs).length then .error (.valueError intLimitMessage)
       else getLocaleconvNumeric env >>= fun p =>
        .ok (docNumberB (signStr f.sign (v < 0)) [] ((Nat.toDigits 10 v.natAbs).map Char.toNat)
          env.grouping p.2 [] f)) := by
  have hdig := digitsOf_eq 10 v.natAbs (by omega) (by omega)
  have hne := toDigits_ne 10 v.natAbs
  have hD45 : ∀ c ∈ (Nat.toDigits 10 v.natAbs).map Char.toNat, c ≠ 45 := by
    rw [← hdig]; exact (digitsOf_spec 10 v.natAbs).2
  have h97 : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = LT_CURRENT_LOCALE := by
    simp [hn]
  unfold formatLongSlowL
  rw [hLF10, h97, getLocaleInfo_current]
  by_cases hlim : 4300 < (Nat.toDigits 10 v.natAbs).length
  · simp [hlim, bind, Except.bind]
  simp only [hlim, ↓reduceIte]
  generalize hDs : (Nat.toDigits 10 v.natAbs).map Char.toNat = ds at hD45
  have hdsne : ds ≠ [] := by rw [← hDs]; simpa using hne
  have hsplit : (if (((if v < 0 then [45] else []) ++ ds).head? == some 45) = true then
      ((45 : Nat), ((if v < 0 then [45] else []) ++ ds).tail)
      else (0, (if v < 0 then [45] else []) ++ ds)) = (if v < 0 then 45 else 0, ds) := by
    by_cases hv : v < 0
    · simp [hv]
    · simp only [hv, if_false, List.nil_append]
      have : (ds.head? == some 45) = false := by
        cases ds with
        | nil => exact absurd rfl hdsne
        | cons c t => simpa using hD45 c (by simp)
      rw [this]; rfl
  cases hg : getLocaleconvNumeric env with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨l, sign, s, r, text, hc, hfill⟩ := calc_docB 0 (if v < 0 then 45 else 0) ds p.2 env.grouping f []
      hdsne rfl (by by_cases hv : v < 0 <;> simp [hv]) hf.align hf.sign
    have hdec : decide ((if v < 0 then (45 : Nat) else 0) = 45) = decide (v < 0) := by
      by_cases hv : v < 0 <;> simp [hv]
    rw [hdec] at hfill
    simp only [bind, Except.bind, hsplit, ite_self, List.take_zero, List.drop_zero, hc, hn, hlim,
      ↓reduceIte, hg]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hfill]

/-! ## The whole of `get_locale_info` as `format` shows it -/

/-- `get_locale_info` for every locale: `localeconv()`'s decimal point and separator become text as
`docLocaleStrings` says; with them, `format(v, spec)` of an int and `format(x, spec)` of a float with
the `n` type are `docIntN` and `docFloatN` (the locale's grouping string read as C11 defines it); and
every other integer or float type gives the C-locale result the docs describe (`docInt`, and
`docFloatBuf` with `docFloatLayout`), whatever the locale is. `SpecInv` holds of every spec
`parse_internal_render_format_spec` returns. -/
def GetLocaleInfoDoc : Prop :=
  ∀ env : LocaleEnv, getLocaleconvNumeric env = docLocaleStrings env ∧
    ∀ (v : Int) (x : F64) (f : FormatSpec) (exact : Bool), SpecInv f →
      (f.type = 110 →
        formatLongInternalL env v f exact = docIntN env v f ∧
        formatFloatInternalL env x f = docFloatN env x f) ∧
      (f.type ∈ [98, 99, 100, 111, 120, 88] → formatLongInternalL env v f exact = docInt v f) ∧
      (f.type ∈ [0, 101, 69, 102, 70, 103, 71, 37] →
        formatFloatInternalL env x f =
          if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
          else docFloatBuf x f >>= fun buf => .ok (docFloatLayout buf f))

theorem longN (env : LocaleEnv) (v : Int) (f : FormatSpec) (exact : Bool) (hf : SpecInv f)
    (hn : f.type = 110) : formatLongInternalL env v f exact = docIntN env v f := by
  unfold formatLongInternalL docIntN
  by_cases hp : f.precision = -1
  · simp only [hp, bne_self_eq_false, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false]
    by_cases hz : f.noNeg0 = true
    · simp [hz]
    simp only [hz, Bool.false_eq_true, if_false, hn, Nat.reduceBEq, Bool.or_false, bne_self_eq_false,
      Bool.and_false]
    rw [longSlowN env v f hf hn, localeStrings_doc]
    simp
  · simp [hp]

theorem floatN (env : LocaleEnv) (x : F64) (f : FormatSpec) (hf : SpecInv f) (hn : f.type = 110) :
    formatFloatInternalL env x f = docFloatN env x f := by
  unfold formatFloatInternalL docFloatN
  by_cases hp : f.precision > 2 ^ 31 - 1
  · rw [if_pos hp, if_pos hp]
  rw [if_neg hp, if_neg hp, floatBufDoc_proven x f (by simp [hn])]
  have hfp : floatFastPath f = false := by simp [floatFastPath, hn]
  have h97 : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = LT_CURRENT_LOCALE := by
    simp [hn]
  rw [h97, frac_n hf hn, getLocaleInfo_current, localeStrings_doc]
  cases docFloatBuf x f with
  | error e => rfl
  | ok buf =>
    simp only [bind, Except.bind, hfp, Bool.false_eq_true, if_false]
    cases docLocaleStrings env with
    | error e => rfl
    | ok p =>
      have h := numberWith_n buf f p.1 p.2 env.grouping hf.sign hf.align
      unfold numberWith at h
      simpa only [bind, Except.bind] using h

theorem getLocaleInfoDoc_proven : GetLocaleInfoDoc := by
  intro env
  refine ⟨localeStrings_doc env, fun v x f exact hf => ⟨fun hn => ⟨longN env v f exact hf hn,
    floatN env x f hf hn⟩, fun ht => ?_, fun ht => ?_⟩⟩
  · have h110 : f.type ≠ 110 := by simp at ht; omega
    rw [longL_fixed env v f exact hf h110]
    exact intFormatDoc_proven v f exact hf (by simp at ht ⊢; omega)
  · have h110 : f.type ≠ 110 := by simp at ht; omega
    rw [floatL_fixed env x f hf h110]
    exact floatFormatDoc_proven x f hf (by simp at ht ⊢; omega)

end PyLean.UnicodeObj
