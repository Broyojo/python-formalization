import PyLean.Fractions.FormatF

/-!
The two format-spec regexes of `Fraction.__format__` (fractions.py:142-179) as grammars: a spec
matches with given groups exactly when it is the text those groups spell.
-/

namespace PyLean.Fractions

open PyLean

/-- An optional character as text. -/
def optText (o : Option Char) : List Char := o.elim [] (fun c => [c])

/-- `[<>=^]`, `[-+ ]`, `[,_]`, `[0-9]`, `[eEfFgG%]` as sets. -/
def AlignC (c : Char) : Prop := c = '<' ∨ c = '>' ∨ c = '=' ∨ c = '^'
def SignT (s : List Char) : Prop := s = [] ∨ s = ['-'] ∨ s = ['+'] ∨ s = [' ']
def SepC (c : Char) : Prop := c = ',' ∨ c = '_'
def FloatC (c : Char) : Prop := c = 'e' ∨ c = 'E' ∨ c = 'f' ∨ c = 'F' ∨ c = 'g' ∨ c = 'G' ∨ c = '%'
/-- One or more ASCII digits. -/
def DigitsT (l : List Char) : Prop := l ≠ [] ∧ Asc l

/-- `[[fill]align][sign][#][width][sep]`. -/
def GenSpec.text (m : GenSpec) : List Char :=
  optText m.fill ++ optText m.align ++ m.sign ++ (if m.alt then ['#'] else []) ++ m.width.getD [] ++ optText m.sep

/-- What each group of the general spec may be: a fill (any character) only before an
alignment, a width `0` or without a leading zero. -/
def GenSpec.Valid (m : GenSpec) : Prop :=
  (m.fill ≠ none → m.align ≠ none) ∧ (∀ c, m.align = some c → AlignC c) ∧ SignT m.sign ∧
  (∀ l, m.width = some l → DigitsT l ∧ (l = ['0'] ∨ l.head? ≠ some '0')) ∧ (∀ c, m.sep = some c → SepC c)

/-- `[[fill]align][sign][z][#][0][width][sep][.precision[fracsep]]type`. -/
def FloatSpec.text (m : FloatSpec) : List Char :=
  optText m.fill ++ optText m.align ++ m.sign ++ (if m.noNegZero then ['z'] else []) ++
  (if m.alt then ['#'] else []) ++ (if m.zeropad then ['0'] else []) ++ m.width.getD [] ++ optText m.sep ++
  (if m.precision = none ∧ m.fracSep = none then [] else '.' :: (m.precision.getD [] ++ optText m.fracSep)) ++
  [m.type]

/-- What each group of the float spec may be. A `0` followed by another digit is the zeropad
flag, so with the flag a width follows and without it a width longer than `0` does not start
with `0`. -/
def FloatSpec.Valid (m : FloatSpec) : Prop :=
  (m.fill ≠ none → m.align ≠ none) ∧ (∀ c, m.align = some c → AlignC c) ∧ SignT m.sign ∧
  (∀ l, m.width = some l → DigitsT l) ∧ (m.zeropad = true → m.width ≠ none) ∧
  (m.zeropad = false → ∀ l, m.width = some l → l = ['0'] ∨ l.head? ≠ some '0') ∧
  (∀ c, m.sep = some c → SepC c) ∧ (∀ l, m.precision = some l → DigitsT l) ∧
  (∀ c, m.fracSep = some c → SepC c) ∧ FloatC m.type

/-- A spec matches `_GENERAL_FORMAT_SPECIFICATION_MATCHER` with groups `m` iff it spells valid
groups `m`, and the same for `_FLOAT_FORMAT_SPECIFICATION_MATCHER`; so the groups are determined
by the spec, and no string matches both. -/
def SpecGrammar : Prop :=
  (∀ s m, matchGeneral s = some m ↔ m.Valid ∧ s = m.text) ∧
  (∀ s m, matchFloat s = some m ↔ m.Valid ∧ s = m.text) ∧
  (∀ s m m', matchGeneral s = some m → matchFloat s = some m' → False)

/-! ## The pieces -/

theorem isAlign_iff (c : Char) : isAlign c = true ↔ AlignC c := by simp [isAlign, AlignC, or_assoc]
theorem isAlign_false (c : Char) : isAlign c = false ↔ ¬AlignC c := by
  rw [← isAlign_iff]; simp
theorem asciiDigit_iff (c : Char) : isAsciiDigit c = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
  exact Iff.rfl

theorem fillAlign_sound (s : List Char) : ∀ f a r, fillAlign s = (f, a, r) →
    s = optText f ++ optText a ++ r ∧ (f ≠ none → a ≠ none) ∧ (∀ c, a = some c → AlignC c) := by
  intro f a r h
  unfold fillAlign at h
  split at h
  · split at h
    · rename_i h1; cases h
      exact ⟨rfl, by simp, by intro c hc; cases hc; exact (isAlign_iff _).mp h1⟩
    · split at h
      · rename_i h1; cases h
        exact ⟨rfl, by simp, by intro c hc; cases hc; exact (isAlign_iff _).mp h1⟩
      · cases h; exact ⟨rfl, by simp, by simp⟩
  · split at h
    · rename_i h1; cases h
      exact ⟨rfl, by simp, by intro c hc; cases hc; exact (isAlign_iff _).mp h1⟩
    · cases h; exact ⟨rfl, by simp, by simp⟩
  · cases h; exact ⟨rfl, by simp, by simp⟩

theorem fillAlign_complete (f a : Option Char) (r : List Char) (h1 : f ≠ none → a ≠ none)
    (h2 : ∀ c, a = some c → AlignC c) (hr : ∀ c ∈ r, ¬AlignC c) :
    fillAlign (optText f ++ optText a ++ r) = (f, a, r) := by
  cases a with
  | none =>
    cases f with
    | some _ => exact absurd rfl (h1 (by simp))
    | none =>
      match r, hr with
      | [], _ => rfl
      | [x], hr => simp [optText, fillAlign, (isAlign_false x).mpr (hr x (by simp))]
      | x :: y :: t, hr =>
        simp [optText, fillAlign, (isAlign_false x).mpr (hr x (by simp)), (isAlign_false y).mpr (hr y (by simp))]
  | some c =>
    have hc := (isAlign_iff c).mpr (h2 c rfl)
    cases f with
    | some x => simp [optText, fillAlign, hc]
    | none =>
      match r, hr with
      | [], _ => simp [optText, fillAlign, hc]
      | x :: t, hr => simp [optText, fillAlign, hc, (isAlign_false x).mpr (hr x (by simp))]

theorem signPart_sound (s : List Char) : ∀ a r, signPart s = (a, r) → s = a ++ r ∧ SignT a := by
  intro a r h
  unfold signPart at h
  split at h
  · split at h
    · rename_i h1; cases h
      refine ⟨rfl, ?_⟩
      simp at h1; rcases h1 with (rfl | rfl) | rfl <;> simp [SignT]
    · cases h; exact ⟨rfl, Or.inl rfl⟩
  · cases h; exact ⟨rfl, Or.inl rfl⟩

/-- `r` does not start with a character of `p`. -/
def NoHead (p : Char → Prop) (r : List Char) : Prop := ∀ c t, r = c :: t → ¬ p c

theorem signPart_complete (a r : List Char) (ha : SignT a)
    (hr : NoHead (fun c => c = '-' ∨ c = '+' ∨ c = ' ') r) : signPart (a ++ r) = (a, r) := by
  rcases ha with rfl | rfl | rfl | rfl
  · cases r with
    | nil => rfl
    | cons c t =>
      have := hr c t rfl
      simp only [not_or] at this
      simp [signPart, this]
  all_goals simp [signPart]

theorem optChar_sound (x : Char) (s : List Char) : ∀ b r, optChar x s = (b, r) →
    s = (if b then [x] else []) ++ r := by
  intro b r h
  unfold optChar at h
  split at h
  · split at h
    · rename_i h1; cases h; simp [h1]
    · cases h; rfl
  · cases h; rfl

theorem optChar_complete (x : Char) (b : Bool) (r : List Char) (hr : b = false → NoHead (· = x) r) :
    optChar x ((if b then [x] else []) ++ r) = (b, r) := by
  cases b
  · cases r with
    | nil => rfl
    | cons c t => have := hr rfl c t rfl; simp [optChar, this]
  · simp [optChar]

theorem sepPart_sound (s : List Char) : ∀ o r, sepPart s = (o, r) →
    s = optText o ++ r ∧ (∀ c, o = some c → SepC c) := by
  intro o r h
  unfold sepPart at h
  split at h
  · split at h
    · rename_i h1; cases h
      refine ⟨rfl, ?_⟩
      intro c hc; cases hc; simpa [SepC] using h1
    · cases h; exact ⟨rfl, by simp⟩
  · cases h; exact ⟨rfl, by simp⟩

theorem sepPart_complete (o : Option Char) (r : List Char) (ho : ∀ c, o = some c → SepC c)
    (hr : o = none → NoHead SepC r) : sepPart (optText o ++ r) = (o, r) := by
  cases o with
  | none =>
    cases r with
    | nil => rfl
    | cons c t =>
      have := hr rfl c t rfl
      simp only [SepC, not_or] at this
      simp [optText, sepPart, this]
  | some c =>
    rcases ho c rfl with rfl | rfl <;> simp [optText, sepPart]

theorem asciiDigits_sound (s : List Char) : s = (asciiDigits s).1 ++ (asciiDigits s).2 ∧ Asc (asciiDigits s).1 ∧
    NoHead (fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) (asciiDigits s).2 := by
  induction s with
  | nil => exact ⟨rfl, by intro c hc; simp [asciiDigits] at hc, by intro c t h; simp [asciiDigits] at h⟩
  | cons c r ih =>
    by_cases h : isAsciiDigit c = true
    · simp only [asciiDigits, h, ↓reduceIte, List.cons_append]
      refine ⟨by rw [← ih.1], ?_, ih.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (asciiDigit_iff _).mp h
      · exact ih.2.1 x hx
    · simp only [asciiDigits, h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      refine ⟨trivial, by intro c hc; simp at hc, ?_⟩
      intro x t hx; cases hx
      exact fun h' => h ((asciiDigit_iff _).mpr h')

theorem asciiDigits_complete (l r : List Char) (hl : Asc l)
    (hr : NoHead (fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) r) : asciiDigits (l ++ r) = (l, r) := by
  apply asciiDigits_asc l r hl
  intro c t h
  have : ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57) := hr c t h
  rw [← asciiDigit_iff] at this
  simpa using this

/-- The width of the general spec, as a function. -/
def genWidth : List Char → Option (List Char) × List Char
  | '0' :: r => (some ['0'], r)
  | c :: r => if isAsciiDigit c then
                let (ds, r') := asciiDigits r; (some (c :: ds), r')
              else (none, c :: r)
  | [] => (none, [])

theorem genWidth_sound (s : List Char) : ∀ o r, genWidth s = (o, r) → s = o.getD [] ++ r ∧
    (∀ l, o = some l → DigitsT l ∧ (l = ['0'] ∨ l.head? ≠ some '0')) := by
  intro o r h
  unfold genWidth at h
  split at h
  · cases h
    refine ⟨rfl, ?_⟩
    intro l hl; cases hl
    exact ⟨⟨by simp, by intro c hc; simp at hc; subst hc; decide⟩, Or.inl rfl⟩
  · rename_i c t hc0
    split at h
    · rename_i hd
      have hs := asciiDigits_sound t
      cases h
      refine ⟨by simp only [Option.getD_some, List.cons_append]; rw [← hs.1], ?_⟩
      intro l hl; cases hl
      refine ⟨⟨by simp, ?_⟩, Or.inr ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (asciiDigit_iff _).mp hd
        · exact hs.2.1 x hx
      · simp only [List.head?_cons, ne_eq, Option.some.injEq]
        intro h0; subst h0; exact hc0 rfl
    · cases h; exact ⟨rfl, by simp⟩
  · cases h; exact ⟨rfl, by simp⟩

theorem genWidth_complete (o : Option (List Char)) (r : List Char)
    (ho : ∀ l, o = some l → DigitsT l ∧ (l = ['0'] ∨ l.head? ≠ some '0'))
    (hr : NoHead (fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) r) : genWidth (o.getD [] ++ r) = (o, r) := by
  cases o with
  | none =>
    cases r with
    | nil => rfl
    | cons c t =>
      have h : ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57) := hr c t rfl
      rw [← asciiDigit_iff] at h
      simp only [Option.getD_none, List.nil_append]
      unfold genWidth
      split
      · rename_i h1; cases h1; exact absurd (by decide) h
      · rename_i h1; cases h1; simp [h]
      · rename_i h1; cases h1
  | some l =>
    obtain ⟨⟨hne, ha⟩, h0⟩ := ho l rfl
    rcases h0 with rfl | h0
    · rfl
    · cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        have hc := (asciiDigit_iff c).mpr (ha c (by simp))
        have hc0 : c ≠ '0' := by simpa using h0
        have := asciiDigits_complete t r (fun x hx => ha x (by simp [hx])) hr
        simp only [Option.getD_some, List.cons_append]
        unfold genWidth
        split
        · rename_i h1; cases h1; exact absurd rfl hc0
        · rename_i h1; cases h1; simp [hc, this]
        · rename_i h1; cases h1

/-! ## The general spec -/

theorem matchGeneral_eq (s : List Char) : matchGeneral s =
    let (fill, align, r1) := fillAlign s
    let (sign, r2) := signPart r1
    let (alt, r3) := optChar '#' r2
    let (width, r4) := genWidth r3
    let (sep, r5) := sepPart r4
    if r5 = [] then some ⟨fill, align, sign, alt, width, sep⟩ else none := rfl

theorem not_align_of {c : Char} (h : c = '-' ∨ c = '+' ∨ c = ' ' ∨ c = '#' ∨ c = 'z' ∨ c = '.' ∨ SepC c ∨ FloatC c ∨
    (48 ≤ c.toNat ∧ c.toNat ≤ 57)) : ¬AlignC c := by
  intro ha
  simp only [SepC, FloatC] at h
  rcases ha with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem mem_sign {a : List Char} (h : SignT a) {c : Char} (hc : c ∈ a) : c = '-' ∨ c = '+' ∨ c = ' ' := by
  rcases h with rfl | rfl | rfl | rfl <;> simp at hc <;> simp [hc]

theorem mem_optText {o : Option Char} {c : Char} (hc : c ∈ optText o) : o = some c := by
  cases o <;> simp [optText] at hc ⊢; exact hc.symm

theorem mem_ite {b : Bool} {x c : Char} (hc : c ∈ (if b then [x] else [])) : c = x := by
  cases b <;> simp at hc; exact hc

theorem mem_width {o : Option (List Char)} {c : Char} (h : ∀ l, o = some l → DigitsT l) (hc : c ∈ o.getD []) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  cases o with
  | none => simp at hc
  | some l => exact (h l rfl).2 c hc

theorem noHead_of_mem {p : Char → Prop} {r : List Char} (h : ∀ c ∈ r, ¬p c) : NoHead p r := by
  intro c t e; subst e; exact h c (by simp)

theorem matchGeneral_iff (s : List Char) (m : GenSpec) : matchGeneral s = some m ↔ m.Valid ∧ s = m.text := by
  rw [matchGeneral_eq]
  constructor
  · intro h
    rcases h1 : fillAlign s with ⟨f, a, r1⟩
    rcases h2 : signPart r1 with ⟨sg, r2⟩
    rcases h3 : optChar '#' r2 with ⟨al, r3⟩
    rcases h4 : genWidth r3 with ⟨wd, r4⟩
    rcases h5 : sepPart r4 with ⟨sp, r5⟩
    simp only [h1, h2, h3, h4, h5] at h
    split at h
    · rename_i hr; cases h; subst hr
      obtain ⟨a1, a2, a3⟩ := fillAlign_sound _ _ _ _ h1
      obtain ⟨b1, b2⟩ := signPart_sound _ _ _ h2
      have c1 := optChar_sound _ _ _ _ h3
      obtain ⟨d1, d2⟩ := genWidth_sound _ _ _ h4
      obtain ⟨e1, e2⟩ := sepPart_sound _ _ _ h5
      refine ⟨⟨a2, a3, b2, d2, e2⟩, ?_⟩
      rw [a1, b1, c1, d1, e1]
      simp [GenSpec.text, List.append_assoc]
    · cases h
  · rintro ⟨⟨v1, v2, v3, v4, v5⟩, rfl⟩
    have w4 : ∀ l, m.width = some l → DigitsT l := fun l hl => (v4 l hl).1
    have h1 := fillAlign_complete m.fill m.align
      (m.sign ++ ((if m.alt then ['#'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ [])))) v1 v2 (by
        intro c hc
        simp only [List.mem_append, List.append_nil] at hc
        rcases hc with hc | hc | hc | hc
        · have := mem_sign v3 hc; exact not_align_of (by rcases this with h | h | h <;> simp [h])
        · exact not_align_of (by simp [mem_ite hc])
        · exact not_align_of (by have := mem_width w4 hc; simp [this])
        · exact not_align_of (by have := v5 c (mem_optText hc); simp [this]))
    have h2 := signPart_complete m.sign ((if m.alt then ['#'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ []))) v3 (by
        apply noHead_of_mem
        intro c hc
        simp only [List.mem_append, List.append_nil] at hc
        rcases hc with hc | hc | hc
        · rw [mem_ite hc]; decide
        · have := mem_width w4 hc; rintro (rfl | rfl | rfl) <;> revert this <;> decide
        · have := v5 c (mem_optText hc); rcases this with rfl | rfl <;> decide)
    have h3 := optChar_complete '#' m.alt (m.width.getD [] ++ (optText m.sep ++ [])) (by
        intro _
        apply noHead_of_mem
        intro c hc
        simp only [List.mem_append, List.append_nil] at hc
        rcases hc with hc | hc
        · have := mem_width w4 hc; rintro rfl; revert this; decide
        · have := v5 c (mem_optText hc); rcases this with rfl | rfl <;> decide)
    have h4 := genWidth_complete m.width (optText m.sep ++ []) v4 (by
        apply noHead_of_mem
        intro c hc
        simp only [List.append_nil] at hc
        have := v5 c (mem_optText hc); rcases this with rfl | rfl <;> decide)
    have h5 := sepPart_complete m.sep [] v5 (by intro _ c t h; cases h)
    have ht : m.text = optText m.fill ++ optText m.align ++ (m.sign ++ ((if m.alt then ['#'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ [])))) := by
      simp [GenSpec.text, List.append_assoc]
    rw [ht, h1]
    simp only [h2, h3, h4, h5, ↓reduceIte]

/-! ## The float spec -/

/-- The zeropad flag, as a function. -/
def zeroFlag : List Char → Bool × List Char
  | '0' :: d :: r => if isAsciiDigit d then (true, d :: r) else (false, '0' :: d :: r)
  | r => (false, r)

/-- The `.precision` part, as a function. -/
def precPart : List Char → Option (List Char) × Option Char × List Char
  | '.' :: c :: r =>
    if isAsciiDigit c || c == ',' || c == '_' then
      let (pd, r') := asciiDigits (c :: r)
      let (fs, r'') := sepPart r'
      (if pd = [] then none else some pd, fs, r'')
    else (none, none, '.' :: c :: r)
  | r => (none, none, r)

theorem matchFloat_eq (s : List Char) : matchFloat s =
    let (fill, align, r1) := fillAlign s
    let (sign, r2) := signPart r1
    let (z, r3) := optChar 'z' r2
    let (alt, r4) := optChar '#' r3
    let (zp, r5) := zeroFlag r4
    let (wd, r6) := asciiDigits r5
    let width := if wd = [] then none else some wd
    let (sep, r7) := sepPart r6
    let (prec, fsep, r8) := precPart r7
    match r8 with
    | [t] => if isFloatType t then some ⟨fill, align, sign, z, alt, zp, width, sep, prec, fsep, t⟩ else none
    | _ => none := rfl

theorem optDigits_getD (l : List Char) : (if l = [] then none else some l).getD [] = l := by
  by_cases h : l = [] <;> simp [h]

theorem optDigits_valid {l l' : List Char} (hl : Asc l) (h : (if l = [] then none else some l) = some l') :
    DigitsT l' := by
  by_cases h0 : l = []
  · simp [h0] at h
  · simp [h0] at h; subst h; exact ⟨h0, hl⟩

theorem zeroFlag_sound (s : List Char) : ∀ b r, zeroFlag s = (b, r) → s = (if b then ['0'] else []) ++ r ∧
    (b = true → ∃ d t, r = d :: t ∧ isAsciiDigit d = true) ∧
    (b = false → ∀ d t, r = '0' :: d :: t → isAsciiDigit d = false) := by
  intro b r h
  unfold zeroFlag at h
  split at h
  · split at h
    · rename_i h1; cases h; exact ⟨rfl, fun _ => ⟨_, _, rfl, h1⟩, by simp⟩
    · rename_i h1; cases h
      refine ⟨rfl, by simp, ?_⟩
      intro _ d t e; cases e; simpa using h1
  · rename_i h1; cases h
    exact ⟨rfl, by simp, fun _ d t e => absurd e (h1 d t)⟩

theorem zeroFlag_complete (b : Bool) (r : List Char) (h1 : b = true → ∃ d t, r = d :: t ∧ isAsciiDigit d = true)
    (h2 : b = false → ∀ d t, r = '0' :: d :: t → isAsciiDigit d = false) :
    zeroFlag ((if b then ['0'] else []) ++ r) = (b, r) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    unfold zeroFlag
    split
    · rename_i d t; simp [h2 rfl d t rfl]
    · rfl
  · obtain ⟨d, t, rfl, hd⟩ := h1 rfl
    simp [zeroFlag, hd]

theorem precPart_sound (s : List Char) : ∀ p f r, precPart s = (p, f, r) →
    s = (if p = none ∧ f = none then [] else '.' :: (p.getD [] ++ optText f)) ++ r ∧
    (∀ l, p = some l → DigitsT l) ∧ (∀ c, f = some c → SepC c) := by
  intro p f r h
  unfold precPart at h
  split at h
  · rename_i c t
    split at h
    · rename_i hc
      have hs := asciiDigits_sound (c :: t)
      rcases h1 : sepPart (asciiDigits (c :: t)).2 with ⟨fs, r''⟩
      obtain ⟨e1, e2⟩ := sepPart_sound _ _ _ h1
      simp only [h1] at h
      cases h
      refine ⟨?_, fun l hl => optDigits_valid hs.2.1 hl, e2⟩
      have hne : ¬((if (asciiDigits (c :: t)).1 = [] then none else some (asciiDigits (c :: t)).1) = none ∧ f = none) := by
        rintro ⟨h2, rfl⟩
        have h3 : (asciiDigits (c :: t)).1 = [] := by
          by_cases h : (asciiDigits (c :: t)).1 = []
          · exact h
          · simp [h] at h2
        by_cases hd : isAsciiDigit c = true
        · simp [asciiDigits, hd] at h3
        · have hc' : c = ',' ∨ c = '_' := by simpa [hd] using hc
          simp only [asciiDigits, hd, Bool.false_eq_true, ↓reduceIte] at h1
          rcases hc' with rfl | rfl <;> simp [sepPart] at h1
      rw [ite_eq_right hne, optDigits_getD, List.cons_append, List.append_assoc, ← e1, ← hs.1]
    · cases h; exact ⟨rfl, by simp, by simp⟩
  · cases h; exact ⟨rfl, by simp, by simp⟩

theorem precPart_complete (p : Option (List Char)) (f : Option Char) (t : Char)
    (hp : ∀ l, p = some l → DigitsT l) (hf : ∀ c, f = some c → SepC c) (ht : FloatC t) :
    precPart ((if p = none ∧ f = none then [] else '.' :: (p.getD [] ++ optText f)) ++ [t]) = (p, f, [t]) := by
  have ht1 : NoHead SepC [t] := by
    intro c r h; cases h; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SepC]
  have ht2 : NoHead (fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) [t] := by
    intro c r h; cases h; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases hn : p = none ∧ f = none
  · obtain ⟨rfl, rfl⟩ := hn
    simp only [and_self, ↓reduceIte, List.nil_append]
    unfold precPart; split
    · rename_i h; cases h
    · rfl
  · simp only [hn, ↓reduceIte, List.cons_append]
    have hs := sepPart_complete f [t] hf (fun _ => ht1)
    have ha := asciiDigits_complete (p.getD []) (optText f ++ [t]) (fun c hc => mem_width hp hc) (by
      cases f with
      | none => exact ht2
      | some x => intro c r h; cases h; rcases hf x rfl with rfl | rfl <;> decide)
    have hgo : ∀ c r, p.getD [] ++ (optText f ++ [t]) = c :: r → (isAsciiDigit c || c == ',' || c == '_') = true := by
      intro c r h
      cases p with
      | some l =>
        cases l with
        | nil => exact absurd rfl (hp _ rfl).1
        | cons x y => cases h; simp [(asciiDigit_iff c).mpr ((hp _ rfl).2 c (by simp))]
      | none =>
        cases f with
        | none => exact absurd ⟨rfl, rfl⟩ hn
        | some x => cases h; rcases hf c rfl with rfl | rfl <;> simp
    have hpd : (if p.getD [] = [] then none else some (p.getD [])) = p := by
      cases p with
      | none => simp
      | some l => simp [(hp l rfl).1]
    rw [List.append_assoc]
    rcases hL : p.getD [] ++ (optText f ++ [t]) with _ | ⟨c, r⟩
    · simp at hL
    · have hg := hgo c r hL
      rw [hL] at ha
      simp only [precPart, hg, ↓reduceIte, ha, hs, hpd]

theorem isFloatType_iff (c : Char) : isFloatType c = true ↔ FloatC c := by simp [isFloatType, FloatC, or_assoc]

theorem matchFloat_iff (s : List Char) (m : FloatSpec) : matchFloat s = some m ↔ m.Valid ∧ s = m.text := by
  rw [matchFloat_eq]
  constructor
  · intro h
    rcases h1 : fillAlign s with ⟨f, a, r1⟩
    rcases h2 : signPart r1 with ⟨sg, r2⟩
    rcases h3 : optChar 'z' r2 with ⟨z, r3⟩
    rcases h4 : optChar '#' r3 with ⟨al, r4⟩
    rcases h5 : zeroFlag r4 with ⟨zp, r5⟩
    have h6 := asciiDigits_sound r5
    rcases h7 : sepPart (asciiDigits r5).2 with ⟨sp, r7⟩
    rcases h8 : precPart r7 with ⟨pr, fs, r8⟩
    simp only [h1, h2, h3, h4, h5, h7, h8] at h
    split at h
    · split at h
      · rename_i ht; cases h
        obtain ⟨a1, a2, a3⟩ := fillAlign_sound _ _ _ _ h1
        obtain ⟨b1, b2⟩ := signPart_sound _ _ _ h2
        have c1 := optChar_sound _ _ _ _ h3
        have d1 := optChar_sound _ _ _ _ h4
        obtain ⟨e1, e2, e3⟩ := zeroFlag_sound _ _ _ h5
        obtain ⟨g1, g2⟩ := sepPart_sound _ _ _ h7
        obtain ⟨k1, k2, k3⟩ := precPart_sound _ _ _ _ h8
        refine ⟨⟨a2, a3, b2, fun l hl => optDigits_valid h6.2.1 hl, ?_, ?_, g2, k2, k3, (isFloatType_iff _).mp ht⟩, ?_⟩
        · intro hz
          obtain ⟨d, t, rfl, hd⟩ := e2 hz
          simp [asciiDigits, hd]
        · intro hz l hl
          have hw : (asciiDigits r5).1 = l := by
            by_cases h0 : (asciiDigits r5).1 = []
            · simp [h0] at hl
            · simpa [h0] using hl
          rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
          · right; simp
          · by_cases hx : x = '0'
            · left; rw [hx]
            · right; simpa using hx
          · right
            simp only [List.head?_cons, ne_eq, Option.some.injEq]
            rintro rfl
            have h9 := h6.1
            rw [hw] at h9
            have := e3 hz y _ h9
            have h10 := h6.2.1 y (by rw [hw]; simp)
            rw [(asciiDigit_iff y).mpr h10] at this
            cases this
        · clear e2 e3 h1 h2 h3 h4 h5 h7 h8
          generalize asciiDigits r5 = q at *
          rw [a1, b1, c1, d1, e1, h6.1, g1, k1]
          simp only [FloatSpec.text, optDigits_getD, List.append_assoc]
      · cases h
    · cases h
  · rintro ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩, rfl⟩
    let P := (if m.precision = none ∧ m.fracSep = none then [] else '.' :: (m.precision.getD [] ++ optText m.fracSep)) ++ [m.type]
    have hP : ∀ c ∈ P, c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
      intro c hc
      simp only [P, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · split at hc
        · simp at hc
        · simp only [List.mem_cons, List.mem_append] at hc
          rcases hc with rfl | hc | hc
          · simp
          · have := mem_width v8 hc; simp [this]
          · have := v9 c (mem_optText hc); simp [this]
      · simp [v10]
    have hPh : NoHead (fun c => SepC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) P := by
      intro c t h
      simp only [P] at h
      split at h
      · cases h; rcases v10 with h | h | h | h | h | h | h <;> rw [h] <;> simp [SepC]
      · cases h; simp [SepC]
    have hS : ∀ c ∈ optText m.sep ++ P, c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have := v7 c (mem_optText hc); simp [this]
      · exact hP c hc
    have hSh : NoHead (fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57) (optText m.sep ++ P) := by
      cases hs : m.sep with
      | none => intro c t h; exact fun h' => hPh c t h (Or.inr h')
      | some x => intro c t h; cases h; rcases v7 x hs with rfl | rfl <;> decide
    have hW : ∀ c ∈ m.width.getD [] ++ (optText m.sep ++ P), c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have := mem_width v4 hc; simp [this]
      · exact hS c hc
    have hZ : ∀ c ∈ (if m.zeropad then ['0'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ P)),
        c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [mem_ite hc]; simp
      · exact hW c hc
    have excl : ∀ {c x : Char}, (c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) →
        (x = '-' ∨ x = '+' ∨ x = ' ' ∨ x = '#' ∨ x = 'z') → c ≠ x := by
      intro c x h hx e
      subst e
      simp only [SepC, FloatC] at h
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide
    let A := (if m.alt then ['#'] else []) ++ ((if m.zeropad then ['0'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ P)))
    have hA : ∀ c ∈ A, c = '#' ∨ (c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (mem_ite hc)
      · exact Or.inr (hZ c hc)
    have hN : ∀ c ∈ (if m.noNegZero then ['z'] else []) ++ A, c = 'z' ∨ c = '#' ∨
        (c = '.' ∨ SepC c ∨ FloatC c ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (mem_ite hc)
      · exact Or.inr (hA c hc)
    have h1 := fillAlign_complete m.fill m.align (m.sign ++ ((if m.noNegZero then ['z'] else []) ++ A)) v1 v2 (by
      intro c hc
      apply not_align_of
      rcases List.mem_append.mp hc with hc | hc
      · rcases mem_sign v3 hc with h | h | h <;> simp [h]
      · rcases hN c hc with h | h | h | h | h | h <;> simp [h])
    have h2 := signPart_complete m.sign ((if m.noNegZero then ['z'] else []) ++ A) v3 (by
      apply noHead_of_mem
      intro c hc
      rcases hN c hc with rfl | rfl | h
      · decide
      · decide
      · rintro (e | e | e)
        · exact excl h (by simp) e
        · exact excl h (by simp) e
        · exact excl h (by simp) e)
    have h3 := optChar_complete 'z' m.noNegZero A (by
      intro _
      apply noHead_of_mem
      intro c hc
      rcases hA c hc with rfl | h
      · decide
      · exact excl h (by simp))
    have h4 := optChar_complete '#' m.alt ((if m.zeropad then ['0'] else []) ++ (m.width.getD [] ++ (optText m.sep ++ P))) (by
      intro _
      apply noHead_of_mem
      intro c hc
      exact excl (hZ c hc) (by simp))
    have h5 := zeroFlag_complete m.zeropad (m.width.getD [] ++ (optText m.sep ++ P)) (by
        intro hz
        cases hw : m.width with
        | none => exact absurd hw (v5 hz)
        | some l =>
          obtain ⟨hne, ha⟩ := v4 l hw
          cases l with
          | nil => exact absurd rfl hne
          | cons x t => exact ⟨x, _, rfl, (asciiDigit_iff x).mpr (ha x (by simp))⟩) (by
        intro hz d t e
        rw [← Bool.not_eq_true, asciiDigit_iff]
        cases hw : m.width with
        | none =>
          rw [hw] at e
          exact absurd (by decide) (hSh '0' (d :: t) e)
        | some l =>
          rw [hw] at e
          obtain ⟨hne, ha⟩ := v4 l hw
          rcases v6 hz l hw with rfl | h0
          · simp only [Option.getD_some, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
            exact hSh d t e
          · cases l with
            | nil => exact absurd rfl hne
            | cons x y =>
              simp only [Option.getD_some, List.cons_append, List.cons.injEq] at e
              exact absurd (by simp [e.1]) h0)
    have h6 := asciiDigits_complete (m.width.getD []) (optText m.sep ++ P) (fun c hc => mem_width v4 hc) hSh
    have h7 := sepPart_complete m.sep P v7 (fun _ c t h h' => hPh c t h (Or.inl h'))
    have h8 : precPart P = _ := precPart_complete m.precision m.fracSep m.type v8 v9 v10
    have hwd : (if m.width.getD [] = [] then none else some (m.width.getD [])) = m.width := by
      cases hw : m.width with
      | none => simp
      | some l => simp [(v4 l hw).1]
    have ht : m.text = optText m.fill ++ optText m.align ++ (m.sign ++ ((if m.noNegZero then ['z'] else []) ++ A)) := by
      simp only [FloatSpec.text, A, P, List.append_assoc]
    rw [ht, h1]
    simp only [h2, h3]
    simp only [A, h4, h5, h6, h7, h8, hwd, (isFloatType_iff _).mpr v10, ↓reduceIte]

theorem specGrammar_proven : SpecGrammar := by
  refine ⟨matchGeneral_iff, matchFloat_iff, fun s m m' h h' => ?_⟩
  obtain ⟨⟨-, v2, v3, v4, v5⟩, h1⟩ := (matchGeneral_iff s m).mp h
  obtain ⟨hv, h2⟩ := (matchFloat_iff s m').mp h'
  have hl : s.getLast? = some m'.type := by rw [h2]; simp [FloatSpec.text]
  have hf := hv.2.2.2.2.2.2.2.2.2
  -- the last character of a general spec is never a presentation type
  have key : ∀ (l : List Char), (∀ c ∈ l, ¬FloatC c) → ∀ l0 : List Char, l ≠ [] → l0 ++ l = s → False := by
    intro l hl0 l0 hne e
    rw [← e, List.getLast?_append, List.getLast?_eq_some_getLast hne] at hl
    simp only [Option.some_or, Option.some.injEq] at hl
    exact hl0 _ (List.getLast_mem hne) (by rw [hl]; exact hf)
  let T := m.sign ++ ((if m.alt then ['#'] else []) ++ (m.width.getD [] ++ optText m.sep))
  have hT : ∀ c ∈ T, ¬FloatC c := by
    intro c hc hfc
    simp only [T, List.mem_append] at hc
    simp only [FloatC] at hfc
    rcases hc with hc | hc | hc | hc
    · rcases mem_sign v3 hc with rfl | rfl | rfl <;> revert hfc <;> decide
    · rw [mem_ite hc] at hfc; revert hfc; decide
    · have := mem_width (fun l hl => (v4 l hl).1) hc
      rcases hfc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert this <;> decide
    · rcases v5 c (mem_optText hc) with rfl | rfl <;> revert hfc <;> decide
  have hs : s = optText m.fill ++ (optText m.align ++ T) := by rw [h1]; simp [GenSpec.text, T, List.append_assoc]
  cases ha : m.align with
  | some a =>
    refine key (optText m.align ++ T) ?_ (optText m.fill) (by simp [ha, optText]) hs.symm
    intro c hc hfc
    rcases List.mem_append.mp hc with hc | hc
    · rcases v2 c (mem_optText hc) with rfl | rfl | rfl | rfl <;> revert hfc <;> simp [FloatC]
    · exact hT c hc hfc
  | none =>
    by_cases hTn : T = []
    · have hfil : m.fill = none := by
        cases hf' : m.fill with
        | none => rfl
        | some x => exact absurd ha ((matchGeneral_iff s m).mp h |>.1.1 (by simp [hf']))
      rw [hs, ha, hfil, hTn] at hl
      simp [optText] at hl
    · exact key T hT (optText m.fill ++ optText m.align) hTn (by rw [hs, List.append_assoc])

end PyLean.Fractions
