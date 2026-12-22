import PyLean.UnicodeObj.TextProps
import PyLean.UnicodeObj.TextCtypeAnchors

/-!
`str.isspace`, `str.isalpha`, `str.isalnum` and `str.istitle`: `unicode_isspace_impl`
(Objects/unicodeobject.c:11942-11968), `unicode_isalpha_impl` (:11980-12005),
`unicode_isalnum_impl` (:12018-12045) and `unicode_istitle_impl` (:11886-11930), modelled in
`TextCase.lean` (`unicodeIsSpace`, `unicodeIsAlpha`, `unicodeIsAlnum`: the one-character
shortcut, the empty case and the loop of `allShape`; `unicodeIsTitle`: the shortcut, the empty
case and `isTitleLoop`). The character predicates read the generated tables of
`unicodetype_db.h` (`Ctype.lean`); `Py_UNICODE_ISSPACE` is the `_Py_ascii_whitespace` table below
128 and `_PyUnicode_IsWhitespace` above, `Py_UNICODE_ISALNUM` the disjunction of
Include/cpython/unicodeobject.h.
-/

namespace PyLean.UnicodeObj.RepTab

open PyLean PyLean.UnicodeObj

/-- The Latin-1 whitespace (Unicode general category Zs or bidirectional class WS, B or S): TAB,
LF, VT, FF, CR, the four information separators U+001C..U+001F, SPACE, NEL, NO-BREAK SPACE. -/
def latin1Space : List Nat := [9, 10, 11, 12, 13, 0x1C, 0x1D, 0x1E, 0x1F, 0x20, 0x85, 0xA0]

/-- The Latin-1 letters (general categories Lu, Ll, Lt, Lm, Lo): A-Z, a-z, ª, µ, º, À-Ö, Ø-ö,
ø-ÿ. -/
def latin1Letter (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 0xAA || c == 0xB5 || c == 0xBA ||
  (0xC0 ≤ c && c ≤ 0xD6) || (0xD8 ≤ c && c ≤ 0xF6) || (0xF8 ≤ c && c ≤ 0xFF)

/-- The Latin-1 characters with a numeric value: 0-9, ², ³, ¹, ¼, ½, ¾. -/
def latin1Numeric (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || c == 0xB2 || c == 0xB3 || c == 0xB9 || c == 0xBC || c == 0xBD || c == 0xBE

/-- **`str.isspace` is its docstring** ("True if all characters in the string are whitespace and
there is at least one character"), through the one-character shortcut, the empty case and the
loop, for every string; and the whitespace test is the Unicode one on all of Latin-1 (TAB to CR,
the four separators U+001C..U+001F, SPACE, NEL, NO-BREAK SPACE). Wrong functions it rejects: the
loop alone (`''.isspace()` is `False`), any instead of all, C's `isspace` (`'\x1c'`, `'\x85'`,
`'\xa0'` are whitespace), `Py_UNICODE_ISALPHA` in the shortcut. -/
def IsSpaceDoc : Prop :=
  (∀ s : Str, unicodeIsSpace s = true ↔ s ≠ [] ∧ ∀ c ∈ s, isSpace c = true) ∧
  (∀ c, c < 256 → isSpace c = decide (c ∈ latin1Space))

/-- **`str.isalpha` is its docstring** ("all characters alphabetic and at least one"), for every
string; and the letter test is the Unicode one on all of Latin-1. Wrong functions it rejects:
the loop alone (`''.isalpha()`), any instead of all, ASCII letters only (`'é'.isalpha()`), a
test that takes `µ`, `ª`, `º` for non-letters or `×`, `÷` for letters. -/
def IsAlphaDoc : Prop :=
  (∀ s : Str, unicodeIsAlpha s = true ↔ s ≠ [] ∧ ∀ c ∈ s, isAlpha c = true) ∧
  (∀ c, c < 256 → isAlpha c = latin1Letter c)

/-- **`str.isalnum` is its docstring** ("all characters alphanumeric and at least one"; a
character is alphanumeric when one of `c.isalpha()`, `c.isdecimal()`, `c.isdigit()`,
`c.isnumeric()` holds), for every string; on Latin-1 that is the letters and the characters with
a numeric value. Wrong functions it rejects: the loop alone, letters or decimals only
(`'²'.isalnum()`, `'½'.isalnum()`), any instead of all. -/
def IsAlnumDoc : Prop :=
  (∀ s : Str, unicodeIsAlnum s = true ↔
    s ≠ [] ∧ ∀ c ∈ s, (isAlpha c || isDecimalDigit c || isDigit c || isNumeric c) = true) ∧
  (∀ c, c < 256 → isAlnum c = (latin1Letter c || latin1Numeric c))

theorem allShape_iff (p : Nat → Bool) (s : Str) :
    allShape p s = true ↔ s ≠ [] ∧ ∀ c ∈ s, p c = true := by
  rw [allShape_eq]; simp [List.all_eq_true]

theorem isSpaceDoc_proven : IsSpaceDoc :=
  ⟨fun s => allShape_iff isSpace s, by decide +kernel⟩

theorem isAlphaDoc_proven : IsAlphaDoc :=
  ⟨fun s => allShape_iff isAlpha s, by decide +kernel⟩

theorem isAlnumDoc_proven : IsAlnumDoc :=
  ⟨fun s => allShape_iff isAlnum s, by decide +kernel⟩

/-! ## `str.istitle` -/

/-- The condition `istitle` puts on each character, given whether the character before it is
cased: an upper- or titlecase character may not follow a cased one, a lowercase one must. -/
def titleOk (prev : Bool) : List Nat → Prop
  | [] => True
  | c :: cs =>
    ((isUppercase c = true ∨ isTitlecase c = true) → prev = false) ∧
    (isLowercase c = true → prev = true) ∧ titleOk (isCased c) cs

/-- The casedness of the last character of `pre`, `prev` when `pre` is empty. -/
def lastCased (prev : Bool) (pre : List Nat) : Bool := (pre.getLast?.map isCased).getD prev

theorem isTitleLoop_iff : ∀ (cs : Str) (cased prev : Bool), (∀ c ∈ cs, c ≤ maxUnicode) →
    (isTitleLoop cs cased prev = true ↔
      titleOk prev cs ∧ (cased = true ∨ ∃ c ∈ cs, isCased c = true)) := by
  intro cs
  induction cs with
  | nil => intro cased prev _; simp [isTitleLoop, titleOk]
  | cons c cs ih =>
    intro cased prev hv
    have hcs : ∀ x ∈ cs, x ≤ maxUnicode := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    obtain ⟨n1, n2, n3, hc⟩ := case_facts (hv c List.mem_cons_self)
    simp only [isTitleLoop, titleOk, List.mem_cons, exists_eq_or_imp]
    by_cases hu : (isUppercase c || isTitlecase c) = true
    · rw [if_pos hu]
      have hu' : isUppercase c = true ∨ isTitlecase c = true := by simpa using hu
      have hl : isLowercase c = false := by
        cases hlc : isLowercase c
        · rfl
        · rcases hu' with h | h
          · exact absurd ⟨hlc, h⟩ n1
          · exact absurd ⟨hlc, h⟩ n2
      have hcd : isCased c = true := hc.2 (Or.inr hu')
      cases prev
      · rw [if_neg (by simp), ih _ _ hcs, hcd]
        simp [hu', hl]
      · simp [hu']
    · rw [if_neg hu]
      have hu' : isUppercase c = false ∧ isTitlecase c = false := by simpa using hu
      by_cases hl : isLowercase c = true
      · rw [if_pos hl]
        have hcd : isCased c = true := hc.2 (Or.inl hl)
        cases prev
        · simp [hl]
        · rw [if_neg (by simp), ih _ _ hcs, hcd]
          simp [hu'.1, hu'.2, hl]
      · rw [if_neg hl, ih _ _ hcs]
        have hcd : isCased c = false := by
          cases h : isCased c
          · rfl
          · rcases hc.1 h with h' | h' | h'
            · exact absurd h' hl
            · exact absurd h' (by simp [hu'.1])
            · exact absurd h' (by simp [hu'.2])
        simp [hu'.1, hu'.2, hl, hcd]

theorem lastCased_cons (prev : Bool) (x : Nat) (pre : List Nat) :
    lastCased prev (x :: pre) = lastCased (isCased x) pre := by
  unfold lastCased
  rw [List.getLast?_cons]
  cases h : pre.getLast? <;> simp

theorem titleOk_iff : ∀ (cs : Str) (prev : Bool),
    titleOk prev cs ↔ ∀ pre c post, cs = pre ++ c :: post →
      ((isUppercase c = true ∨ isTitlecase c = true) → lastCased prev pre = false) ∧
      (isLowercase c = true → lastCased prev pre = true) := by
  intro cs
  induction cs with
  | nil =>
    intro prev
    simp only [titleOk, true_iff]
    intro pre c post h
    exact absurd h.symm (by simp)
  | cons x xs ih =>
    intro prev
    simp only [titleOk]
    rw [ih]
    constructor
    · rintro ⟨h1, h2, h3⟩ pre c post he
      match pre, he with
      | [], he =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨fun h => by simpa [lastCased] using h1 h, fun h => by simpa [lastCased] using h2 h⟩
      | y :: pre', he =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        rw [lastCased_cons]
        exact h3 pre' c post he
    · intro h
      refine ⟨fun hu => ?_, fun hl => ?_, fun pre c post he => ?_⟩
      · simpa [lastCased] using (h [] x xs rfl).1 hu
      · simpa [lastCased] using (h [] x xs rfl).2 hl
      · have := h (x :: pre) c post (by rw [he]; rfl)
        rwa [lastCased_cons] at this

/-- **`str.istitle` is its docstring**: "Return True if the string is a title-cased string ...
In a title-cased string, upper- and title-case characters may only follow uncased characters
and lowercase characters only cased ones", and (as `''.istitle()` and `'1'.istitle()` are
`False`) at least one character is cased. For every string: `s.istitle()` holds exactly when some
character is cased and, at every position, an upper- or titlecase character does not follow a
cased one and a lowercase character follows a cased one (so cannot come first); through the
one-character shortcut, the empty case and the loop. Type invariant: `Str.Valid` (the case flags
then exclude each other, `TextTable.lean`). Wrong functions it rejects: no cased character
required (`'1 2'.istitle()` is `False`), titlecase letters treated as uncased (`'ǅa'.istitle()` is
`True`, `'aǅ'.istitle()` is `False`), the previous-cased state kept across an uncased character
(`'A A'.istitle()` is `True`), a lowercase start allowed (`'a'.istitle()` is `False`), the
shortcut testing only uppercase (`'ǅ'.istitle()` is `True`). -/
def IsTitleDoc : Prop :=
  ∀ s : Str, Str.Valid s →
    (unicodeIsTitle s = true ↔
      (∃ c ∈ s, isCased c = true) ∧
      ∀ pre c post, s = pre ++ c :: post →
        ((isUppercase c = true ∨ isTitlecase c = true) → pre.getLast?.map isCased ≠ some true) ∧
        (isLowercase c = true → pre.getLast?.map isCased = some true))

theorem isTitleDoc_proven : IsTitleDoc := by
  intro s hv
  rw [(isCaseDoc_proven s hv).2.2, isTitleLoop_iff s false false hv, titleOk_iff]
  simp only [Bool.false_eq_true, false_or]
  have e : ∀ pre : List Nat, (lastCased false pre = false ↔ pre.getLast?.map isCased ≠ some true) ∧
      (lastCased false pre = true ↔ pre.getLast?.map isCased = some true) := by
    intro pre
    unfold lastCased
    cases pre.getLast? with
    | none => simp
    | some x => cases isCased x <;> simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun pre c post he => ?_⟩
    obtain ⟨a, b⟩ := h1 pre c post he
    exact ⟨fun h => (e pre).1.1 (a h), fun h => (e pre).2.1 (b h)⟩
  · rintro ⟨h2, h1⟩
    refine ⟨fun pre c post he => ?_, h2⟩
    obtain ⟨a, b⟩ := h1 pre c post he
    exact ⟨fun h => (e pre).1.2 (a h), fun h => (e pre).2.2 (b h)⟩

end PyLean.UnicodeObj.RepTab
