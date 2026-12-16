import PyLean.UnicodeObj.TextProps

/-!
`_PyUnicode_IsAlpha`, `_PyUnicode_IsPrintable` and `_PyUnicode_IsCaseIgnorable`
(`Objects/unicodectype.c:151-156`, `:272-277`, `:282-287`): one flag of the type record that
`gettyperecord` finds, `ALPHA_MASK` 0x01, `PRINTABLE_MASK` 0x400 and `CASE_IGNORABLE_MASK`
0x1000 (`:14`, `:22`, `:24`). The model (`Ctype.lean`) reads the generated tables of
`unicodetype_db.h` as the C code does.

What pins each flag test. `Tools/unicode/makeunicodedata.py` sets ALPHA for the categories
`Lm Lt Lu Ll Lo` (the comment at `:279-280` and the `str.isalpha` docs), PRINTABLE for every
character outside the categories `C*` and `Z*` and for the ASCII space (`str.isprintable` docs),
and CASE_IGNORABLE for the derived property Case_Ignorable. The model has no category table, so
each predicate is compared with an independent definition on all of Latin-1 (the ranges of the
Unicode charts), with the other flags of the same record on every code point (letters and
numbers are printable, every whitespace or line break but the space is not, a titlecase letter is
a letter, a letter is no digit, uppercase, titlecase and numeric characters are not
case-ignorable), and at code points where the flag differs from each neighbouring flag (a letter
with a numeric value, cased non-letters, XID_Start non-letters). The all-code-point equality with
`str.isalpha`, `str.isprintable` and the Final_Sigma context of `str.lower` is the difftest's
(`text_sweep`, every code point).
-/

namespace PyLean.UnicodeObj

open Tables

/-- How ALPHA, PRINTABLE and CASE_IGNORABLE relate to the other flags of a record. -/
def recFlags (r : TypeRecord) : Bool :=
  let f := fun m => hasFlag r m
  (!f TITLE_MASK || f ALPHA_MASK) && (!f ALPHA_MASK || f PRINTABLE_MASK) &&
  (!f ALPHA_MASK || (!f DECIMAL_MASK && !f DIGIT_MASK)) &&
  (!f NUMERIC_MASK || f PRINTABLE_MASK) && (!f CASED_MASK || f PRINTABLE_MASK) &&
  (!f UPPER_MASK || !f CASE_IGNORABLE_MASK) && (!f TITLE_MASK || !f CASE_IGNORABLE_MASK) &&
  (!f NUMERIC_MASK || !f CASE_IGNORABLE_MASK)

def blockFlags (b : Nat) : Bool :=
  decide (blockCount ≤ b) || rangeAll (fun j => recFlags (recInBlock b j)) 7 0

theorem blockFlags_ok0 : rangeAll blockFlags 7 0 = true := by decide +kernel
theorem blockFlags_ok1 : rangeAll blockFlags 7 128 = true := by decide +kernel
theorem blockFlags_ok2 : rangeAll blockFlags 7 256 = true := by decide +kernel

theorem blockFlags_ok {b : Nat} (h : b < 384) : blockFlags b = true := by
  by_cases h0 : b < 128
  · exact rangeAll_spec _ _ _ blockFlags_ok0 b (Nat.zero_le _) (by omega)
  by_cases h1 : b < 256
  · exact rangeAll_spec _ _ _ blockFlags_ok1 b (by omega) (by omega)
  · exact rangeAll_spec _ _ _ blockFlags_ok2 b (by omega) (by omega)

theorem recFlags_all {c : Nat} (h : c ≤ maxUnicode) : recFlags (gettyperecord c) = true := by
  obtain ⟨h1, h2, -⟩ := c_parts h
  rw [gettyperecord_eq h]
  have hhi := rangeAll_spec _ _ _ his_ok (c >>> 7) (Nat.zero_le _) (by
    have : (2 : Nat) ^ 15 = 32768 := by decide
    omega)
  simp only [hiCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hhi
  rcases hhi with hhi | ⟨hlt, -⟩
  · omega
  · have hbl := blockFlags_ok (b := idx1 (c >>> 7)) (by
      have : blockCount ≤ 384 := by decide
      omega)
    simp only [blockFlags, Bool.or_eq_true, decide_eq_true_eq] at hbl
    rcases hbl with hbl | hbl
    · omega
    · exact rangeAll_spec _ _ _ hbl (c &&& 127) (Nat.zero_le _) (by
        have : (2 : Nat) ^ 7 = 128 := by decide
        omega)

/-- Above U+10FFFF `gettyperecord` returns record 0 (`unicodectype.c:49-50`), which has no flag. -/
theorem flags_above {c : Nat} (h : 0x110000 ≤ c) (m : Nat) : hasFlag (gettyperecord c) m = false := by
  have : gettyperecord c = recordAt 0 := by simp [gettyperecord, h]
  rw [this]
  have : (recordAt 0).flags = 0 := by decide +kernel
  simp [hasFlag, this]

/-- Latin-1 letters: `A-Z`, `a-z`, U+00AA, U+00B5, U+00BA, U+00C0-U+00FF but U+00D7 and U+00F7
(categories `L*` in the Unicode charts). -/
def latin1Letter (c : Nat) : Bool :=
  decide ((65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ c = 0xAA ∨ c = 0xB5 ∨ c = 0xBA ∨
    (0xC0 ≤ c ∧ c ≤ 0xFF ∧ c ≠ 0xD7 ∧ c ≠ 0xF7))

/-- Latin-1 printable characters: U+0020-U+007E and U+00A1-U+00FF but the soft hyphen U+00AD
(everything else is `Cc`, `Zs` U+00A0 or `Cf` U+00AD). -/
def latin1Printable (c : Nat) : Bool :=
  decide ((0x20 ≤ c ∧ c < 0x7F) ∨ (0xA0 < c ∧ c ≤ 0xFF ∧ c ≠ 0xAD))

/-- Latin-1 Case_Ignorable characters (DerivedCoreProperties.txt): `'` `.` `:` (Word_Break
MidNumLet, MidLetter), `^` `` ` `` U+00A8 U+00AF U+00B4 U+00B8 (`Sk`), U+00AD (`Cf`), U+00B7
(MidLetter). -/
def latin1Ignorable : List Nat := [0x27, 0x2E, 0x3A, 0x5E, 0x60, 0xA8, 0xAD, 0xAF, 0xB4, 0xB7, 0xB8]

theorem latin1_alpha : ∀ c, c < 256 → isAlpha c = latin1Letter c := by
  intro c h
  have : ∀ i, i < 256 → isAlpha i = latin1Letter i := by decide +kernel
  exact this c h

theorem latin1_printable : ∀ c, c < 256 → isPrintable c = latin1Printable c := by
  intro c h
  have : ∀ i, i < 256 → isPrintable i = latin1Printable i := by decide +kernel
  exact this c h

theorem latin1_ignorable : ∀ c, c < 256 → isCaseIgnorable c = decide (c ∈ latin1Ignorable) := by
  intro c h
  have : ∀ i, i < 256 → isCaseIgnorable i = decide (i ∈ latin1Ignorable) := by decide +kernel
  exact this c h

theorem space_printable : ∀ c, isSpace c = true → (isPrintable c = true ↔ c = 0x20) := by
  intro c h
  have ha : asciiWhitespace.all (fun x => isPrintable x == (x == 0x20)) = true := by decide +kernel
  have hw : Tables.whitespace.all (fun x => isPrintable x == (x == 0x20)) = true := by
    decide +kernel
  have key : (isPrintable c == (c == 0x20)) = true := by
    unfold isSpace at h
    split at h
    · exact List.all_eq_true.1 ha c (by simpa using h)
    · exact List.all_eq_true.1 hw c (by simpa [isWhitespaceDb] using h)
  cases hp : isPrintable c <;> by_cases hc : c = 0x20 <;> simp_all

theorem linebreak_printable : ∀ c, isLinebreak c = true → isPrintable c = false := by
  intro c h
  have hl : Tables.linebreak.all (fun x => !isPrintable x) = true := by decide +kernel
  have := List.all_eq_true.1 hl c (by simpa [isLinebreak] using h)
  simpa using this

/-- `_PyUnicode_IsAlpha`, `unicodectype.c:282-287`. For every code point: a titlecase letter is a
letter; a letter is printable, not a space, and has no decimal or digit value. On all of Latin-1
it is the set of letters. It is not the CASED flag (U+4E00 is a letter with a numeric value and
uncased, U+2170 SMALL ROMAN NUMERAL ONE is cased and no letter), nor XID_Start (U+2160 is
XID_Start and no letter, U+0E33 a letter and not XID_Start), nor 0 above U+10FFFF only; and
`str.isalpha` is "non-empty and every character a letter". -/
def IsAlphaFlag : Prop :=
  (∀ c, c ≤ maxUnicode →
    (isTitlecase c = true → isAlpha c = true) ∧
    (isAlpha c = true →
      isPrintable c = true ∧ isSpace c = false ∧ isDecimalDigit c = false ∧ isDigit c = false)) ∧
  (∀ c, c < 256 → isAlpha c = latin1Letter c) ∧
  (∀ c, 0x110000 ≤ c → isAlpha c = false) ∧
  (isAlpha 0x4E00 = true ∧ isNumeric 0x4E00 = true ∧ isCased 0x4E00 = false) ∧
  (isAlpha 0x2170 = false ∧ isCased 0x2170 = true) ∧
  (isAlpha 0x2160 = false ∧ isXidStart 0x2160 = true) ∧
  (isAlpha 0xE33 = true ∧ isXidStart 0xE33 = false) ∧
  (∀ s : Str, unicodeIsAlpha s = true ↔ s ≠ [] ∧ ∀ c ∈ s, isAlpha c = true)

theorem isAlphaFlag_proven : IsAlphaFlag := by
  refine ⟨?_, latin1_alpha, fun c h => flags_above h _, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · intro c h
    have r := recFlags_all h
    simp only [recFlags, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at r
    have hdec := isDecimalDigit_flag c
    have hdig := isDigit_flag c
    simp only [isAlpha, isTitlecase, isPrintable] at *
    obtain ⟨⟨⟨⟨⟨⟨⟨t, a⟩, d⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := r
    refine ⟨fun ht => ?_, fun ha => ?_⟩
    · rcases t with t | t
      · simp [t] at ht
      · exact t
    · have hp : hasFlag (gettyperecord c) PRINTABLE_MASK = true := by
        rcases a with a | a
        · simp [a] at ha
        · exact a
      have hdd : hasFlag (gettyperecord c) DECIMAL_MASK = false ∧
          hasFlag (gettyperecord c) DIGIT_MASK = false := by
        rcases d with d | ⟨d1, d2⟩
        · simp [d] at ha
        · exact ⟨d1, d2⟩
      refine ⟨hp, ?_, by rw [hdec]; exact hdd.1, by rw [hdig]; exact hdd.2⟩
      cases hs : isSpace c with
      | false => rfl
      | true =>
        have := (space_printable c hs).1 hp
        subst this
        have : hasFlag (gettyperecord 0x20) ALPHA_MASK = false := by decide +kernel
        simp [this] at ha
  · intro s
    show allShape isAlpha s = true ↔ _
    rw [allShape_eq]
    simp [List.all_eq_true]

/-- `_PyUnicode_IsPrintable`, `unicodectype.c:151-156`. For every code point: letters, numbers
and cased characters are printable; a whitespace character is printable exactly when it is the
ASCII space, and no line break is. On all of Latin-1 it is U+0020-U+007E and U+00A1-U+00FF but
U+00AD. Surrogates and the BMP private use area are not printable, nor anything above U+10FFFF.
`str.isprintable` is "every character printable", true for the empty string. -/
def IsPrintableFlag : Prop :=
  (∀ c, c ≤ maxUnicode →
    (isAlpha c = true ∨ isNumeric c = true ∨ isCased c = true → isPrintable c = true)) ∧
  (∀ c, isSpace c = true → (isPrintable c = true ↔ c = 0x20)) ∧
  (∀ c, isLinebreak c = true → isPrintable c = false) ∧
  (∀ c, c < 256 → isPrintable c = latin1Printable c) ∧
  (∀ c, 0xD800 ≤ c → c ≤ 0xF8FF → isPrintable c = false) ∧
  (∀ c, 0x110000 ≤ c → isPrintable c = false) ∧
  (∀ s : Str, unicodeIsPrintable s = true ↔ ∀ c ∈ s, isPrintable c = true)

theorem cs_co_unprintable : rangeAll (fun i => !isPrintable i) 11 0xD800 = true ∧
    rangeAll (fun i => !isPrintable i) 11 0xE000 = true ∧
    rangeAll (fun i => !isPrintable i) 11 0xE800 = true ∧
    rangeAll (fun i => !isPrintable i) 11 0xF000 = true ∧
    rangeAll (fun i => !isPrintable i) 8 0xF800 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem isPrintableFlag_proven : IsPrintableFlag := by
  refine ⟨?_, space_printable, linebreak_printable, latin1_printable, ?_,
    fun c h => flags_above h _, ?_⟩
  · intro c h hc
    have r := recFlags_all h
    simp only [recFlags, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at r
    simp only [isAlpha, isNumeric, isCased, isPrintable] at *
    obtain ⟨⟨⟨⟨⟨⟨⟨-, a⟩, -⟩, n⟩, cs⟩, -⟩, -⟩, -⟩ := r
    rcases hc with hc | hc | hc
    · rcases a with a | a
      · simp [a] at hc
      · exact a
    · rcases n with n | n
      · simp [n] at hc
      · exact n
    · rcases cs with cs | cs
      · simp [cs] at hc
      · exact cs
  · intro c h1 h2
    obtain ⟨a, b, d, e, f⟩ := cs_co_unprintable
    have hd : 0xD800 + 2 ^ 11 = 0xE000 := by decide
    have go : ∀ (k lo : Nat), rangeAll (fun i => !isPrintable i) k lo = true →
        lo ≤ c → c < lo + 2 ^ k → isPrintable c = false := by
      intro k lo hr hl hu
      simpa using rangeAll_spec _ _ _ hr c hl hu
    have p11 : (2 : Nat) ^ 11 = 2048 := by decide
    have p8 : (2 : Nat) ^ 8 = 256 := by decide
    by_cases c1 : c < 0xE000
    · exact go 11 0xD800 a h1 (by omega)
    by_cases c2 : c < 0xE800
    · exact go 11 0xE000 b (by omega) (by omega)
    by_cases c3 : c < 0xF000
    · exact go 11 0xE800 d (by omega) (by omega)
    by_cases c4 : c < 0xF800
    · exact go 11 0xF000 e (by omega) (by omega)
    · exact go 8 0xF800 f (by omega) (by omega)
  · intro s
    match s with
    | [] => simp [unicodeIsPrintable]
    | [c] => simp [unicodeIsPrintable]
    | a :: b :: t => simp [unicodeIsPrintable, List.all_eq_true]

/-- `_PyUnicode_IsCaseIgnorable`, `unicodectype.c:272-277`. For every code point: uppercase,
titlecase and numeric characters are not case-ignorable. On all of Latin-1 it is the eleven
characters of `latin1Ignorable`. U+02B0 is both case-ignorable and cased (the overlap behind
`unicodeobj-text-final-sigma-cased-ignorable`), U+0300 case-ignorable; nothing above U+10FFFF is.
Its use, `handle_capital_sigma` through `lower_ucs4`: `"A" + c + "Σ"` lowers the sigma to final ς
exactly when `c` is case-ignorable or cased, and `"AΣ" + c` exactly when `c` is case-ignorable
or not cased. -/
def IsCaseIgnorableFlag : Prop :=
  (∀ c, c ≤ maxUnicode →
    (isUppercase c = true ∨ isTitlecase c = true ∨ isNumeric c = true →
      isCaseIgnorable c = false)) ∧
  (∀ c, c < 256 → isCaseIgnorable c = decide (c ∈ latin1Ignorable)) ∧
  (∀ c, 0x110000 ≤ c → isCaseIgnorable c = false) ∧
  (isCaseIgnorable 0x2B0 = true ∧ isCased 0x2B0 = true ∧ isCaseIgnorable 0x300 = true) ∧
  (∀ c, lowerUcs4 [c, 0x41] 0x3A3 [] =
    [if isCaseIgnorable c || isCased c then 0x3C2 else 0x3C3]) ∧
  (∀ c, lowerUcs4 [0x41] 0x3A3 [c] =
    [if isCaseIgnorable c || !isCased c then 0x3C2 else 0x3C3])

theorem isCaseIgnorableFlag_proven : IsCaseIgnorableFlag := by
  have h1 : isCased 0x41 = true := by decide +kernel
  have h2 : isCaseIgnorable 0x41 = false := by decide +kernel
  refine ⟨?_, latin1_ignorable, fun c h => flags_above h _, by decide +kernel, ?_, ?_⟩
  · intro c h hc
    have r := recFlags_all h
    simp only [recFlags, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at r
    simp only [isUppercase, isTitlecase, isNumeric, isCaseIgnorable] at *
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, u⟩, t⟩, n⟩ := r
    rcases hc with hc | hc | hc
    · rcases u with u | u
      · simp [u] at hc
      · exact u
    · rcases t with t | t
      · simp [t] at hc
      · exact t
    · rcases n with n | n
      · simp [n] at hc
      · exact n
  · intro c
    have e : lowerUcs4 [c, 0x41] 0x3A3 [] = [handleCapitalSigma [c, 0x41] []] := rfl
    rw [e]
    cases hi : isCaseIgnorable c <;> cases hc : isCased c <;>
      simp [handleCapitalSigma, finalSigma, firstNotIgnorable, hi, hc, h1, h2]
  · intro c
    have e : lowerUcs4 [0x41] 0x3A3 [c] = [handleCapitalSigma [0x41] [c]] := rfl
    rw [e]
    cases hi : isCaseIgnorable c <;> cases hc : isCased c <;>
      simp [handleCapitalSigma, finalSigma, firstNotIgnorable, hi, hc, h1, h2]

end PyLean.UnicodeObj
