import PyLean.TextLibs.ReSreRepr

/-!
The character helpers of `Modules/_sre/sre.c`, CPython 3.15.2, whole: `sre_category`, `char_loc_ignore`,
`_sre.ascii_iscased` and `_sre.ascii_tolower`.

The locale is a parameter: `CLoc` holds the three C library functions that `sre_isalnum`, `sre_tolower` and `sre_toupper`
call (`isalnum`, `tolower`, `toupper` for the current `LC_CTYPE`; on macOS their `wctype.h` siblings after `btowc`), each
any function from `int` to `int`. `cLoc` is the C locale, which the engine model (`TextLibs/ReEngine.lean`) fixes.
An `SRE_CODE` and an `unsigned int` are 32 bits.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-- The `ctype.h` functions of the current locale. -/
structure CLoc where
  isalnum : Int → Int
  tolower : Int → Int
  toupper : Int → Int

/-- `sre_isalnum`, `Modules/_sre/sre.c:61-67`: `(unsigned int)isalnum((int)ch)`. -/
def sreIsalnum (L : CLoc) (ch : Nat) : Nat := cUint (L.isalnum (cInt ch))
/-- `sre_tolower`, `Modules/_sre/sre.c:69-75`. -/
def sreTolower (L : CLoc) (ch : Nat) : Nat := cUint (L.tolower (cInt ch))
/-- `sre_toupper`, `Modules/_sre/sre.c:77-83`. -/
def sreToupper (L : CLoc) (ch : Nat) : Nat := cUint (L.toupper (cInt ch))

/-- `Py_CHARMASK`, under `Py_ISDIGIT`, `Py_ISSPACE`, `Py_ISALNUM` and `Py_ISALPHA`. -/
def charmask (c : Nat) : Nat := c % 256

/-- `SRE_IS_DIGIT`, `SRE_IS_SPACE`, `SRE_IS_LINEBREAK`, `SRE_IS_WORD`, `Modules/_sre/sre.c:135-142`. -/
def isDigitM (ch : Nat) : Bool := decide (ch ≤ 57) && isDigit (charmask ch)
def isSpaceM (ch : Nat) : Bool := decide (ch ≤ 32) && isSpaceAscii (charmask ch)
def isLinebreakM (ch : Nat) : Bool := ch == 10
def isWordM (ch : Nat) : Bool := decide (ch ≤ 122) && (isAlnumAscii (charmask ch) || ch == 95)

/-- `SRE_LOC_IS_ALNUM`, `Modules/_sre/sre.c:152`: `!(ch & ~255) ? sre_isalnum(ch) : 0`. -/
def locIsAlnum (L : CLoc) (ch : Nat) : Bool := if ch &&& 0xFFFFFF00 = 0 then sreIsalnum L ch != 0 else false
/-- `SRE_LOC_IS_WORD`, `Modules/_sre/sre.c:153`. -/
def locIsWord (L : CLoc) (ch : Nat) : Bool := locIsAlnum L ch || ch == 95

/-- `sre_lower_locale` and `sre_upper_locale`, `Modules/_sre/sre.c:155-163`. -/
def sreLowerLocale (L : CLoc) (ch : Nat) : Nat := if ch < 256 then sreTolower L ch else ch
def sreUpperLocale (L : CLoc) (ch : Nat) : Nat := if ch < 256 then sreToupper L ch else ch

/-- `sre_category`, `Modules/_sre/sre.c:183-228`, with the numbers of the `SRE_CATEGORY_` constants
(`Modules/_sre/sre_constants.h`); the callers use the result as a truth value. -/
def sreCategoryL (L : CLoc) (category ch : Nat) : Bool :=
  match category with
  | 0 => isDigitM ch
  | 1 => !isDigitM ch
  | 2 => isSpaceM ch
  | 3 => !isSpaceM ch
  | 4 => isWordM ch
  | 5 => !isWordM ch
  | 6 => isLinebreakM ch
  | 7 => !isLinebreakM ch
  | 8 => locIsWord L ch
  | 9 => !locIsWord L ch
  | 10 => PyLean.UnicodeObj.isDecimalDigit ch
  | 11 => !PyLean.UnicodeObj.isDecimalDigit ch
  | 12 => PyLean.UnicodeObj.isSpace ch
  | 13 => !PyLean.UnicodeObj.isSpace ch
  | 14 => isWordUni ch
  | 15 => !isWordUni ch
  | 16 => PyLean.UnicodeObj.isLinebreak ch
  | 17 => !PyLean.UnicodeObj.isLinebreak ch
  | _ => false

/-- `char_loc_ignore`, `Modules/_sre/sre.c:230-236`. -/
def charLocIgnoreL (L : CLoc) (pattern ch : Nat) : Bool :=
  ch == pattern || sreLowerLocale L ch == pattern || sreUpperLocale L ch == pattern

/-- The C locale: ASCII letters and digits, and the ASCII case pairs. -/
def cLoc : CLoc where
  isalnum c := if (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) then 8 else 0
  tolower c := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
  toupper c := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

/-! ### `sre_category` -/

/-- The 29 characters `str.isspace` accepts. -/
def uniSpaces : List Nat :=
  [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201,
    8202, 8232, 8233, 8239, 8287, 12288]

/-- The 10 characters after which `str.splitlines` splits. -/
def uniLinebreaks : List Nat := [10, 11, 12, 13, 28, 29, 30, 133, 8232, 8233]

/-- The characters of each even category code; the odd code after it is the complement. -/
def CatSet (L : CLoc) (code ch : Nat) : Prop :=
  match code with
  | 0 => 48 ≤ ch ∧ ch ≤ 57
  | 2 => ch = 32 ∨ (9 ≤ ch ∧ ch ≤ 13)
  | 4 => (48 ≤ ch ∧ ch ≤ 57) ∨ (65 ≤ ch ∧ ch ≤ 90) ∨ (97 ≤ ch ∧ ch ≤ 122) ∨ ch = 95
  | 6 => ch = 10
  | 8 => (ch < 256 ∧ cUint (L.isalnum ch) ≠ 0) ∨ ch = 95
  | 10 => 0 ≤ PyLean.UnicodeObj.toDecimalDigit ch
  | 12 => ch ∈ uniSpaces
  | 14 => PyLean.UnicodeObj.isAlnum ch = true ∨ ch = 95
  | 16 => ch ∈ uniLinebreaks
  | _ => False

/-- **`sre_category`**, for every category code, every character (any `unsigned int`) and every locale: the codes 0, 2, ...,
16 accept exactly the characters of `CatSet` (ASCII digit, space, word, line feed; `isalnum` of the locale below 256, or
`_`; the Unicode decimal digits, white space, alphanumerics or `_`, and line boundaries), each odd code accepts exactly
the others, and a code that is none of the 18 accepts nothing. In the C locale the function is the one the engine model
runs. -/
def CategoryExact : Prop := ∀ (L : CLoc) (ch : Nat), ch < 2 ^ 32 →
  (∀ k < 9, (sreCategoryL L (2 * k) ch = true ↔ CatSet L (2 * k) ch) ∧
    (sreCategoryL L (2 * k + 1) ch = true ↔ ¬ CatSet L (2 * k) ch)) ∧
  (∀ code, 18 ≤ code → sreCategoryL L code ch = false) ∧
  (∀ code, sreCategoryL cLoc code ch = sreCategory code ch)

theorem highbits (ch : Nat) (h : ch < 2 ^ 32) : ch &&& 0xFFFFFF00 = 0 ↔ ch < 256 := by
  constructor
  · intro h0
    rcases Nat.lt_or_ge ch 256 with hl | hl
    · exact hl
    obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 8) hl
    have hi2 : i < 32 := by
      rcases Nat.lt_or_ge i 32 with h' | h'
      · exact h'
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h'))
      rw [this] at hb; exact nomatch hb
    have hm : ∀ j < 32, 8 ≤ j → Nat.testBit 0xFFFFFF00 j = true := by decide
    have := congrArg (fun x => Nat.testBit x i) h0
    simp only [Nat.testBit_and, hb, hm i hi2 hi, Nat.zero_testBit] at this
    exact nomatch this
  · intro hl
    have : ∀ c < 256, c &&& 0xFFFFFF00 = 0 := by decide +kernel
    exact this ch hl

theorem cInt_small (ch : Nat) (h : ch < 256) : cInt ch = ch := by
  unfold cInt; rw [if_neg (by omega)]

theorem locIsWord_iff (L : CLoc) (ch : Nat) (h : ch < 2 ^ 32) :
    locIsWord L ch = true ↔ (ch < 256 ∧ cUint (L.isalnum ch) ≠ 0) ∨ ch = 95 := by
  unfold locIsWord locIsAlnum
  by_cases hl : ch < 256
  · rw [if_pos ((highbits ch h).2 hl)]
    simp [sreIsalnum, cInt_small ch hl, hl]
  · rw [if_neg (fun h0 => hl ((highbits ch h).1 h0))]
    simp [hl]

theorem uniSpace_iff (ch : Nat) : PyLean.UnicodeObj.isSpace ch = true ↔ ch ∈ uniSpaces := by
  unfold PyLean.UnicodeObj.isSpace PyLean.UnicodeObj.isWhitespaceDb PyLean.UnicodeObj.Tables.whitespace
    PyLean.UnicodeObj.asciiWhitespace uniSpaces
  split <;> simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem isDigitM_iff (ch : Nat) : isDigitM ch = true ↔ 48 ≤ ch ∧ ch ≤ 57 := by
  unfold isDigitM isDigit charmask
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem isSpaceM_iff (ch : Nat) : isSpaceM ch = true ↔ ch = 32 ∨ (9 ≤ ch ∧ ch ≤ 13) := by
  unfold isSpaceM isSpaceAscii charmask
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem isWordM_iff (ch : Nat) : isWordM ch = true ↔
    (48 ≤ ch ∧ ch ≤ 57) ∨ (65 ≤ ch ∧ ch ≤ 90) ∨ (97 ≤ ch ∧ ch ≤ 122) ∨ ch = 95 := by
  unfold isWordM isAlnumAscii isDigit isLetter charmask
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem cat_iff (L : CLoc) (ch : Nat) (h : ch < 2 ^ 32) : ∀ k < 9, sreCategoryL L (2 * k) ch = true ↔ CatSet L (2 * k) ch
  | 0, _ => isDigitM_iff ch
  | 1, _ => isSpaceM_iff ch
  | 2, _ => isWordM_iff ch
  | 3, _ => by show (ch == 10) = true ↔ ch = 10; exact beq_iff_eq
  | 4, _ => locIsWord_iff L ch h
  | 5, _ => by
    show PyLean.UnicodeObj.isDecimalDigit ch = true ↔ 0 ≤ PyLean.UnicodeObj.toDecimalDigit ch
    unfold PyLean.UnicodeObj.isDecimalDigit
    simp
  | 6, _ => uniSpace_iff ch
  | 7, _ => by show (_ || ch == 95) = true ↔ _ ∨ ch = 95; rw [Bool.or_eq_true, beq_iff_eq]
  | 8, _ => by
    show PyLean.UnicodeObj.Tables.linebreak.contains ch = true ↔ ch ∈ uniLinebreaks
    simp only [List.contains_eq_mem, decide_eq_true_eq]; rfl
  | k + 9, h => absurd h (by omega)

theorem cat_neg (L : CLoc) (ch : Nat) : ∀ k < 9, sreCategoryL L (2 * k + 1) ch = !sreCategoryL L (2 * k) ch
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  | k + 9, h => absurd h (by omega)

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by cases a <;> cases b <;> simp_all

theorem cloc_word (ch : Nat) (h : ch < 2 ^ 32) : locIsWord cLoc ch = isWordLoc ch := by
  apply bool_ext
  rw [locIsWord_iff _ _ h]
  unfold isWordLoc isAlnumAscii isDigit isLetter cLoc cUint
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split <;> simp <;> omega

theorem categoryExact_proven : CategoryExact := by
  intro L ch h
  refine ⟨fun k hk => ⟨cat_iff L ch h k hk, ?_⟩, fun code hc => ?_, fun code => ?_⟩
  · rw [cat_neg L ch k hk, ← cat_iff L ch h k hk]; simp
  · obtain ⟨n, rfl⟩ : ∃ n, code = n + 18 := ⟨code - 18, by omega⟩
    rfl
  · have hd : isDigitM ch = isDigit ch := bool_ext (by
      rw [isDigitM_iff]; unfold isDigit; simp only [Bool.and_eq_true, decide_eq_true_eq])
    have hs : isSpaceM ch = isSpaceAscii ch := bool_ext (by
      rw [isSpaceM_iff]; unfold isSpaceAscii; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq])
    have hw : isWordM ch = isWordAscii ch := bool_ext (by
      rw [isWordM_iff]; unfold isWordAscii isAlnumAscii isDigit isLetter
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
    have hl := cloc_word ch h
    unfold sreCategoryL sreCategory
    split <;> simp only [hd, hs, hw, hl, isLinebreakM, bne]

/-! ### `char_loc_ignore` -/

/-- **`char_loc_ignore`**, for every locale, pattern character and character (any two `SRE_CODE`s): they match exactly when
they are the same, or the character is below 256 and the locale's `tolower` or `toupper` of it is the pattern character;
so at 256 and above only the character itself matches. In the C locale a character matches itself, and two different ones
match exactly when they are the two cases of one ASCII letter, and the function is the one the engine model runs. -/
def CharLocIgnoreExact : Prop := ∀ (pattern ch : Nat),
  (∀ L : CLoc, charLocIgnoreL L pattern ch = true ↔
    ch = pattern ∨ (ch < 256 ∧ (cUint (L.tolower ch) = pattern ∨ cUint (L.toupper ch) = pattern))) ∧
  (charLocIgnoreL cLoc pattern ch = true ↔
    ch = pattern ∨ (65 ≤ ch ∧ ch ≤ 90 ∧ pattern = ch + 32) ∨ (97 ≤ ch ∧ ch ≤ 122 ∧ pattern + 32 = ch)) ∧
  charLocIgnoreL cLoc pattern ch = charLocIgnore pattern ch

theorem charLocIgnore_iff (L : CLoc) (pattern ch : Nat) : charLocIgnoreL L pattern ch = true ↔
    ch = pattern ∨ (ch < 256 ∧ (cUint (L.tolower ch) = pattern ∨ cUint (L.toupper ch) = pattern)) := by
  unfold charLocIgnoreL sreLowerLocale sreUpperLocale sreTolower sreToupper
  by_cases hl : ch < 256
  · simp only [if_pos hl, cInt_small ch hl, Bool.or_eq_true, beq_iff_eq, hl, true_and, or_assoc, ite_true]
  · simp only [if_neg hl, Bool.or_eq_true, beq_iff_eq, hl, false_and, or_false, or_self, ite_false]

theorem charLocIgnoreExact_proven : CharLocIgnoreExact := by
  intro pattern ch
  have hc : charLocIgnoreL cLoc pattern ch = true ↔
      ch = pattern ∨ (65 ≤ ch ∧ ch ≤ 90 ∧ pattern = ch + 32) ∨ (97 ≤ ch ∧ ch ≤ 122 ∧ pattern + 32 = ch) := by
    rw [charLocIgnore_iff]
    simp only [cLoc, cUint]
    by_cases h1 : (65 ≤ (ch : Int) ∧ (ch : Int) ≤ 90)
    · rw [if_pos h1, if_neg (by omega)]; omega
    · by_cases h2 : (97 ≤ (ch : Int) ∧ (ch : Int) ≤ 122)
      · rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; omega
  refine ⟨fun L => charLocIgnore_iff L pattern ch, hc, bool_ext (hc.trans ?_)⟩
  simp only [charLocIgnore, lowerLocale, lowerAscii, upperLocale, Bool.or_eq_true, beq_iff_eq]
  split <;> split <;> omega

/-! ### `_sre.ascii_iscased` and `_sre.ascii_tolower` -/

/-- `_sre_ascii_iscased_impl`, `Modules/_sre/sre.c:433-439`: the C `int` as `unsigned int`, then
`ch < 128 && Py_ISALPHA(ch)`. -/
def asciiIscasedImpl (character : Int) : Bool :=
  let ch := cUint character
  decide (ch < 128) && isLetter (charmask ch)

/-- `sre_lower_ascii`, `Modules/_sre/sre.c:144-147`. -/
def sreLowerAscii (ch : Nat) : Nat := if ch < 128 then lowerAscii (charmask ch) else ch

/-- `_sre_ascii_tolower_impl`, `Modules/_sre/sre.c:465-470`: the C `int` goes to an `unsigned int` parameter, and the
`unsigned int` result back to a C `int`. -/
def asciiTolowerImpl (character : Int) : Int := cInt (sreLowerAscii (cUint character))

/-- The two functions with their clinic wrappers (`PyLong_AsInt`; `Modules/_sre/clinic/sre.c.h`). -/
def asciiIscasedF (a : IArg) : Py Bool := do return asciiIscasedImpl (← intArg a)
def asciiTolowerF (a : IArg) : Py Int := do return asciiTolowerImpl (← intArg a)

/-- **`_sre.ascii_iscased(x)` and `_sre.ascii_tolower(x)`**, for every argument: what `x.__index__()` raises goes out (a
`TypeError` for an object without `__index__` or whose `__index__` gives no `int`, `numberIndex`); an integer outside the C
`int` range is `OverflowError`; any other integer, negative ones included, is cased exactly when it is the code of an ASCII
letter, and is mapped to itself, or 32 more for `A` to `Z`. -/
def AsciiCaseExact : Prop := ∀ a : IArg,
  asciiIscasedF a = (numberIndex a).bind (fun v =>
    if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then .ok (decide ((65 ≤ v ∧ v ≤ 90) ∨ (97 ≤ v ∧ v ≤ 122)))
    else .error (.overflowError "Python int too large to convert to C int")) ∧
  asciiTolowerF a = (numberIndex a).bind (fun v =>
    if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then .ok (if 65 ≤ v ∧ v ≤ 90 then v + 32 else v)
    else .error (.overflowError "Python int too large to convert to C int"))

theorem iscased_int (v : Int) (h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    asciiIscasedImpl v = decide ((65 ≤ v ∧ v ≤ 90) ∨ (97 ≤ v ∧ v ≤ 122)) := by
  apply bool_ext
  unfold asciiIscasedImpl isLetter charmask cUint
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem tolower_int (v : Int) (h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    asciiTolowerImpl v = if 65 ≤ v ∧ v ≤ 90 then v + 32 else v := by
  unfold asciiTolowerImpl sreLowerAscii lowerAscii charmask cUint cInt
  repeat' split
  all_goals omega

theorem asciiCaseExact_proven : AsciiCaseExact := by
  intro a
  unfold asciiIscasedF asciiTolowerF intArg
  cases numberIndex a with
  | error e => exact ⟨rfl, rfl⟩
  | ok v =>
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
    · have h' : ¬ (v < -2 ^ 31 ∨ v > 2 ^ 31 - 1) := by omega
      simp only [if_pos h, if_neg h', iscased_int v h, tolower_int v h, and_self]
    · have h' : v < -2 ^ 31 ∨ v > 2 ^ 31 - 1 := by omega
      simp only [if_neg h, if_pos h', and_self]

/-! ### Wrong functions -/

/-- `CategoryExact` for another function. -/
def CategoryIs (f : CLoc → Nat → Nat → Bool) : Prop := ∀ (L : CLoc) (ch : Nat), ch < 2 ^ 32 →
  (∀ k < 9, (f L (2 * k) ch = true ↔ CatSet L (2 * k) ch) ∧ (f L (2 * k + 1) ch = true ↔ ¬ CatSet L (2 * k) ch)) ∧
  (∀ code, 18 ≤ code → f L code ch = false) ∧ (∀ code, f cLoc code ch = sreCategory code ch)

theorem category_is : CategoryIs sreCategoryL := categoryExact_proven

/-- Nothing but the mirror satisfies the statement. -/
theorem category_unique {f : CLoc → Nat → Nat → Bool} (hf : CategoryIs f) (L : CLoc) (code ch : Nat) (h : ch < 2 ^ 32) :
    f L code ch = sreCategoryL L code ch := by
  obtain ⟨f1, f2, _⟩ := hf L ch h
  obtain ⟨m1, m2, _⟩ := category_is L ch h
  rcases Nat.lt_or_ge code 18 with hc | hc
  · obtain ⟨k, hk, hk'⟩ : ∃ k, k < 9 ∧ (code = 2 * k ∨ code = 2 * k + 1) := ⟨code / 2, by omega, by omega⟩
    rcases hk' with rfl | rfl
    · exact bool_ext ((f1 k hk).1.trans (m1 k hk).1.symm)
    · exact bool_ext ((f1 k hk).2.trans (m1 k hk).2.symm)
  · rw [f2 code hc, m2 code hc]

theorem wrongCategory :
    -- true for every even code; the ASCII digits for the Unicode category; an unknown code accepts; the locale ignored
    ¬ CategoryIs (fun _ code _ => code % 2 == 0) ∧
    ¬ CategoryIs (fun L code ch => sreCategoryL L (if code = 10 then 0 else code) ch) ∧
    ¬ CategoryIs (fun L code ch => if code ≥ 18 then true else sreCategoryL L code ch) ∧
    ¬ CategoryIs (fun _ code ch => sreCategoryL cLoc code ch) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (category_unique h cLoc 0 97 (by decide)) (by decide +kernel)
  · exact absurd (category_unique h cLoc 10 0x660 (by decide)) (by decide +kernel)
  · exact absurd (category_unique h cLoc 18 97 (by decide)) (by decide +kernel)
  · exact absurd (category_unique h ⟨fun _ => 1, id, id⟩ 8 0xe9 (by decide)) (by decide +kernel)

/-- `CharLocIgnoreExact` for another function. -/
def CharLocIgnoreIs (f : CLoc → Nat → Nat → Bool) : Prop := ∀ (pattern ch : Nat) (L : CLoc), f L pattern ch = true ↔
  ch = pattern ∨ (ch < 256 ∧ (cUint (L.tolower ch) = pattern ∨ cUint (L.toupper ch) = pattern))

theorem wrongCharLocIgnore :
    -- everything matches; a digit does not match itself; only the lower case tried; the locale not asked above 127
    ¬ CharLocIgnoreIs (fun _ _ _ => true) ∧
    ¬ CharLocIgnoreIs (fun L p c => isLetter p && charLocIgnoreL L p c) ∧
    ¬ CharLocIgnoreIs (fun L p c => c == p || sreLowerLocale L c == p) ∧
    ¬ CharLocIgnoreIs (fun L p c => c == p || (decide (c < 128) && charLocIgnoreL L p c)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h 48 49 cLoc).1 rfl) (by decide)
  · exact absurd ((h 48 48 cLoc).2 (.inl rfl)) (by decide)
  · exact absurd ((h 65 97 cLoc).2 (by decide)) (by decide)
  · exact absurd ((h 0xe9 0xc9 ⟨id, fun c => if c = 0xc9 then 0xe9 else c, id⟩).2 (by decide)) (by decide)

/-- `AsciiCaseExact` for other functions. -/
def AsciiIscasedIs (f : IArg → Py Bool) : Prop := ∀ a : IArg, f a = (numberIndex a).bind fun v =>
  if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then .ok (decide ((65 ≤ v ∧ v ≤ 90) ∨ (97 ≤ v ∧ v ≤ 122)))
  else .error (.overflowError "Python int too large to convert to C int")
def AsciiTolowerIs (f : IArg → Py Int) : Prop := ∀ a : IArg, f a = (numberIndex a).bind fun v =>
  if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then .ok (if 65 ≤ v ∧ v ≤ 90 then v + 32 else v)
  else .error (.overflowError "Python int too large to convert to C int")

theorem wrongAsciiIscased :
    -- -1 raises; -1 is cased; the low byte only; a large int wraps
    ¬ AsciiIscasedIs (fun a => do let v ← intArg a; if v < 0 then .error (.valueError "x") else asciiIscasedF a) ∧
    ¬ AsciiIscasedIs (fun a => do let v ← intArg a; if v < 0 then .ok true else asciiIscasedF a) ∧
    ¬ AsciiIscasedIs (fun a => do let v ← intArg a; .ok (isLetter (charmask (cUint v)))) ∧
    ¬ AsciiIscasedIs (fun a => do let v ← numberIndex a; .ok (asciiIscasedImpl v)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h (.int (-1))) (by decide)
  · exact absurd (h (.int (-1))) (by decide)
  · exact absurd (h (.int 321)) (by decide)
  · exact absurd (h (.int (2 ^ 32 + 65))) (by decide)

theorem wrongAsciiTolower :
    -- 0 for 200; -1 comes back unsigned; the low byte only; an error of `__index__` swallowed
    ¬ AsciiTolowerIs (fun a => do let v ← intArg a; .ok (if v ≥ 128 then 0 else asciiTolowerImpl v)) ∧
    ¬ AsciiTolowerIs (fun a => do let v ← intArg a; .ok (sreLowerAscii (cUint v))) ∧
    ¬ AsciiTolowerIs (fun a => do let v ← intArg a; .ok (lowerAscii (charmask (cUint v)))) ∧
    ¬ AsciiTolowerIs (fun a => match asciiTolowerF a with
      | .error _ => .ok 0
      | r => r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h (.int 200)) (by decide)
  · exact absurd (h (.int (-1))) (by decide)
  · exact absurd (h (.int 321)) (by decide)
  · exact absurd (h (.index (.error (.valueError "u")))) (by decide)

end PyLean.TextLibs.Re.Sre
