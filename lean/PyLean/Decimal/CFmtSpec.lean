import PyLean.Decimal.CFmtHelpers

/-!
`mpd_parse_fmt_str` (Modules/_decimal/libmpdec/io.c:796-915, the libmpdec 2.5.1 bundled with CPython
3.15.2), the parser `_decimal`'s `Decimal.__format__` calls, in full: every field of `mpd_spec_t`. C
strings are lists of bytes without the terminator. `ParseFmtExact` states its grammar.
-/

namespace PyLean.Decimal

open PyLean

/-- `mpd_spec_t`, libmpdec/mpdecimal.h: `prec = none` is -1. -/
structure MpdSpec where
  minWidth : Nat
  prec : Option Nat
  type : Nat
  align : Nat
  sign : Nat
  dot : List Nat
  sep : List Nat
  grouping : List Nat
  fill : List Nat
  deriving Repr, DecidableEq

/-- `localeconv()`'s three C strings (bytes in the locale's encoding; a `grouping` byte `>= 128` is a
negative `char`). -/
structure CLconv where
  dot : List Nat
  sep : List Nat
  grouping : List Nat
  deriving Repr, DecidableEq

/-- `mpd_validate_lconv`, io.c:773-794: no negative group length, 1 to 4 bytes of decimal point, at most
4 bytes of separator. -/
def mpdValidateLconv (dot sep grouping : List Nat) : Bool :=
  if grouping.any (· ≥ 128) then false
  else if dot.length = 0 ∨ dot.length > 4 then false
  else if sep.length > 4 then false
  else true

/-- The lead byte of a multibyte UTF-8 character, io.c:711-749: the range of the second byte and the
length. -/
def utf8Lead (b : Nat) : Option (Nat × Nat × Nat) :=
  if 0xc2 ≤ b ∧ b ≤ 0xdf then some (0x80, 0xbf, 2)
  else if b = 0xe0 then some (0xa0, 0xbf, 3)
  else if b ≤ 0xec then some (0x80, 0xbf, 3)
  else if b = 0xed then some (0x80, 0x9f, 3)
  else if b ≤ 0xef then some (0x80, 0xbf, 3)
  else if b = 0xf0 then some (0x90, 0xbf, 4)
  else if b ≤ 0xf3 then some (0x80, 0xbf, 4)
  else if b = 0xf4 then some (0x80, 0x8f, 4)
  else none

/-- `_mpd_copy_utf8`, io.c:697-771: the first character of the C string, `none` for -1. (A byte `0x80..0xc1`
falls into the `<= 0xec` branch, as in C; no str encodes to a string that starts with one.) -/
def mpdCopyUtf8 : List Nat → Option (List Nat)
  | [] => some []
  | b :: r =>
    if b ≤ 0x7f then some [b]
    else
      match utf8Lead b with
      | none => none
      | some (lb, ub, count) =>
        match r with
        | [] => none
        | b1 :: r1 =>
          if b1 < lb ∨ ub < b1 then none
          else
            let t := r1.take (count - 2)
            if t.length = count - 2 ∧ t.all (fun x => 0x80 ≤ x && x ≤ 0xbf) then some (b :: b1 :: t) else none

/-- The default fill, and an alignment without a fill character (io.c:826-834). -/
def fmtNoFill : List Nat → List Nat × Option Nat × List Nat
  | a :: r => if isAlignCp a then ([32], some a, r) else ([32], none, a :: r)
  | [] => ([32], none, [])

/-- Fill and alignment, io.c:813-834: the first character is a fill only when an alignment follows. -/
def fmtFillAlign (s : List Nat) : Option (List Nat × Option Nat × List Nat) :=
  match mpdCopyUtf8 s with
  | none => none
  | some f =>
    match s.drop f.length with
    | a :: r => if isAlignCp a then some (f, some a, r) else some (fmtNoFill s)
    | [] => some (fmtNoFill s)

/-- Sign, io.c:837-839. -/
def fmtSign : List Nat → Nat × List Nat
  | c :: r => if isSignCp c then (c, r) else (cp '-', c :: r)
  | [] => (cp '-', [])

/-- Zero padding, io.c:842-851. -/
def fmtZero (fill : List Nat) (align : Option Nat) : List Nat → Option (List Nat × Nat × List Nat)
  | c :: r =>
    if c = cp '0' then (if align.isSome then none else some ([cp '0'], cp 'z', r))
    else some (fill, align.getD (cp '>'), c :: r)
  | [] => some (fill, align.getD (cp '>'), [])

/-- Minimum width, io.c:854-863; `mpd_strtossize` is `strtoll` with `ERANGE`. -/
def fmtWidth (s : List Nat) : Option (Nat × List Nat) :=
  match s with
  | c :: _ =>
    if isAsciiDigitCp c then
      if c = cp '0' then none
      else
        match strtollDigits (s.takeWhile isAsciiDigitCp) with
        | none => none
        | some w => some (w, s.dropWhile isAsciiDigitCp)
    else some (0, s)
  | [] => some (0, [])

/-- Thousands separator, io.c:866-871. -/
def fmtComma : List Nat → Bool × List Nat
  | c :: r => if c = cp ',' then (true, r) else (false, c :: r)
  | [] => (false, [])

/-- Precision, io.c:874-884. -/
def fmtPrec : List Nat → Option (Option Nat × List Nat)
  | c :: r =>
    if c = cp '.' then
      match r with
      | d :: _ =>
        if isAsciiDigitCp d then
          match strtollDigits (r.takeWhile isAsciiDigitCp) with
          | none => none
          | some p => some (some p, r.dropWhile isAsciiDigitCp)
        else none
      | [] => none
    else some (none, c :: r)
  | [] => some (none, [])

/-- The type characters other than `n` and `N`. -/
def isPlainType (c : Nat) : Bool := ("EeFfGg%".toList.map cp).contains c

/-- `mpd_parse_fmt_str(spec, fmt, caps)`, io.c:796-915; `none` is 0. -/
def mpdParseFmtStr (caps : Bool) (lc : CLconv) (fmt : List Nat) : Option MpdSpec := do
  let (fill, align, s) ← fmtFillAlign fmt
  let (sign, s) := fmtSign s
  let (fill, align, s) ← fmtZero fill align s
  let (minWidth, s) ← fmtWidth s
  let (comma, s) := fmtComma s
  let (prec, s) ← fmtPrec s
  let sp : MpdSpec :=
    { minWidth := minWidth, prec := prec, type := if caps then cp 'G' else cp 'g', align := align, sign := sign
      dot := if comma then [cp '.'] else [], sep := if comma then [cp ','] else []
      grouping := if comma then [3, 3] else [], fill := fill }
  let (sp, s) ← match s with
    | c :: r =>
      if isPlainType c then some ({ sp with type := c }, r)
      else if c = cp 'N' ∨ c = cp 'n' then
        if sp.sep ≠ [] then none
        else if mpdValidateLconv lc.dot lc.sep lc.grouping then
          some ({ sp with type := if c = cp 'N' then cp 'G' else cp 'g', dot := lc.dot, sep := lc.sep,
                          grouping := lc.grouping }, r)
        else none
      else some (sp, c :: r)
    | [] => some (sp, [])
  if s ≠ [] then none else some sp

/-! ## The grammar -/

/-- The parts of a specifier: `[[fill]align][sign][0][width][,][.prec][type]`. `width` is its digits, `[]`
when absent. -/
structure FmtParts where
  fill : Option (List Nat) := none
  align : Option Nat := none
  sign : Option Nat := none
  zero : Bool := false
  width : List Nat := []
  comma : Bool := false
  prec : Option (List Nat) := none
  type : Option Nat := none

def FmtParts.typeS (p : FmtParts) : List Nat := p.type.toList
def FmtParts.precS (p : FmtParts) : List Nat := (match p.prec with | some ds => cp '.' :: ds | none => []) ++ p.typeS
def FmtParts.commaS (p : FmtParts) : List Nat := (if p.comma then [cp ','] else []) ++ p.precS
def FmtParts.widthS (p : FmtParts) : List Nat := p.width ++ p.commaS
def FmtParts.zeroS (p : FmtParts) : List Nat := (if p.zero then [cp '0'] else []) ++ p.widthS
def FmtParts.signS (p : FmtParts) : List Nat := p.sign.toList ++ p.zeroS
/-- The specifier with these parts. -/
def FmtParts.render (p : FmtParts) : List Nat := p.fill.getD [] ++ (p.align.toList ++ p.signS)

/-- The parts libmpdec takes. A fill is one character and needs an alignment; `0` excludes an alignment;
a width does not start with 0; width and precision fit `ssize_t`; `n` and `N` exclude `,` and need a
usable `localeconv()`. There is no `_`, no `z`, no `#` and no fraction separator. -/
structure FmtParts.WF (p : FmtParts) (lc : CLconv) : Prop where
  fill : ∀ f, p.fill = some f → f ≠ [] ∧ mpdCopyUtf8 f = some f ∧ p.align.isSome = true
  align : ∀ a, p.align = some a → isAlignCp a = true
  sign : ∀ c, p.sign = some c → isSignCp c = true
  zero : p.zero = true → p.align = none
  width : p.width.all isAsciiDigitCp = true ∧ p.width.head? ≠ some (cp '0') ∧ (strtollDigits p.width).isSome = true
  prec : ∀ ds, p.prec = some ds → ds ≠ [] ∧ ds.all isAsciiDigitCp = true ∧ (strtollDigits ds).isSome = true
  type : ∀ t, p.type = some t → isPlainType t = true ∨
    ((t = cp 'n' ∨ t = cp 'N') ∧ p.comma = false ∧ mpdValidateLconv lc.dot lc.sep lc.grouping = true)

/-- `n` or `N`. -/
def FmtParts.isLoc (p : FmtParts) : Bool := p.type == some (cp 'n') || p.type == some (cp 'N')

/-- The `mpd_spec_t` of the parts. -/
def FmtParts.spec (p : FmtParts) (caps : Bool) (lc : CLconv) : MpdSpec :=
  { minWidth := (strtollDigits p.width).getD 0
    prec := p.prec.bind strtollDigits
    type := match p.type with
      | none => if caps then cp 'G' else cp 'g'
      | some t => if t = cp 'n' then cp 'g' else if t = cp 'N' then cp 'G' else t
    align := if p.zero then cp 'z' else p.align.getD (cp '>')
    sign := p.sign.getD (cp '-')
    dot := if p.isLoc then lc.dot else if p.comma then [cp '.'] else []
    sep := if p.isLoc then lc.sep else if p.comma then [cp ','] else []
    grouping := if p.isLoc then lc.grouping else if p.comma then [3, 3] else []
    fill := if p.zero then [cp '0'] else p.fill.getD [32] }

/-- `mpd_parse_fmt_str`, for every C string, `capitals` and `localeconv()`: it succeeds exactly for
`[[fill]align][sign][0][width][,][.prec][type]` with the parts `WF` admits, and then every field of the
result is the one of the parts: fill `' '`, alignment `'>'`, sign `'-'`, no precision, no separators by
default; type `G` or `g` by the context's `capitals`; `0` is fill `'0'` with alignment `'z'`; `,` is groups
of three with `','` and `'.'`; `n` and `N` are `g` and `G` with the locale's strings. Everything else is refused
(and formatted by `_pydecimal`).

Wrong functions that fail: accepting `_` or `z`, `<05` or `007`, a fill without an alignment, `n` read as `N`,
an `E` lowered, the default type `g` for `capitals = 1`, ignoring what follows the type, a width past
`ssize_t` wrapped. -/
def ParseFmtExact : Prop :=
  ∀ (caps : Bool) (lc : CLconv) (s : List Nat) (sp : MpdSpec),
    mpdParseFmtStr caps lc s = some sp ↔ ∃ p : FmtParts, p.WF lc ∧ s = p.render ∧ sp = p.spec caps lc

/-! ## Proof -/

theorem isAlignCp_iff (a : Nat) : isAlignCp a = true ↔ a = 60 ∨ a = 62 ∨ a = 61 ∨ a = 94 := by
  simp [isAlignCp, or_assoc]

theorem isSignCp_iff (a : Nat) : isSignCp a = true ↔ a = 45 ∨ a = 43 ∨ a = 32 := by
  simp [isSignCp, cp, or_assoc]

theorem isAsciiDigitCp_iff (a : Nat) : isAsciiDigitCp a = true ↔ 48 ≤ a ∧ a ≤ 57 := by
  simp [isAsciiDigitCp]

theorem isPlainType_iff (a : Nat) :
    isPlainType a = true ↔ a = 69 ∨ a = 101 ∨ a = 70 ∨ a = 102 ∨ a = 71 ∨ a = 103 ∨ a = 37 := by
  simp [isPlainType, cp]

/-- A fill character read back, whatever follows it. -/
theorem copyUtf8_append (f r : List Nat) (hf : f ≠ []) (h : mpdCopyUtf8 f = some f) : mpdCopyUtf8 (f ++ r) = some f := by
  cases f with
  | nil => exact absurd rfl hf
  | cons b f =>
    simp only [mpdCopyUtf8, List.cons_append] at h ⊢
    split at h
    · rename_i hb
      simp only [hb, ↓reduceIte]
      exact h
    · rename_i hb
      simp only [hb, ↓reduceIte]
      cases hl : utf8Lead b with
      | none => rw [hl] at h; cases h
      | some t =>
        obtain ⟨lb, ub, count⟩ := t
        rw [hl] at h
        simp only at h ⊢
        cases f with
        | nil => cases h
        | cons b1 f =>
          simp only [List.cons_append] at h ⊢
          split at h
          · cases h
          · rename_i hr
            simp only [hr, ↓reduceIte]
            split at h
            · rename_i ht
              simp only [Option.some.injEq, List.cons.injEq, true_and] at h
              have hlen : f.length = count - 2 := by rw [← ht.1, h]
              have : (f ++ r).take (count - 2) = f := by rw [← hlen]; simp
              rw [this]
              rw [h] at ht
              simp [ht.1, ht.2]
            · cases h

theorem copyUtf8_prefix (s f : List Nat) (h : mpdCopyUtf8 s = some f) :
    s = f ++ s.drop f.length ∧ (s ≠ [] → f ≠ [] ∧ mpdCopyUtf8 f = some f) := by
  cases s with
  | nil => simp only [mpdCopyUtf8, Option.some.injEq] at h; subst h; simp
  | cons b r =>
    simp only [mpdCopyUtf8] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h; subst h
      simp [mpdCopyUtf8, hb]
    · rename_i hb
      cases hl : utf8Lead b with
      | none => rw [hl] at h; cases h
      | some t =>
        obtain ⟨lb, ub, count⟩ := t
        rw [hl] at h
        simp only at h
        cases r with
        | nil => cases h
        | cons b1 r1 =>
          simp only at h
          split at h
          · cases h
          · rename_i hr
            split at h
            · rename_i ht
              simp only [Option.some.injEq] at h; subst h
              refine ⟨?_, fun _ => ⟨by simp, ?_⟩⟩
              · simp only [List.length_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq, true_and]
                rw [ht.1]; exact (List.take_append_drop _ _).symm
              · have h2 : (r1.take (count - 2)).take (count - 2) = r1.take (count - 2) := by simp [List.take_take]
                simp only [mpdCopyUtf8, hb, ↓reduceIte, hl, hr, h2, ht, and_self]
            · cases h

/-- Digits followed by something that does not start with one. -/
theorem digits_split (ds r : List Nat) (hd : ds.all isAsciiDigitCp = true) (hr : ∀ x t, r = x :: t → isAsciiDigitCp x = false) :
    (ds ++ r).takeWhile isAsciiDigitCp = ds ∧ (ds ++ r).dropWhile isAsciiDigitCp = r := by
  induction ds with
  | nil =>
    cases r with
    | nil => simp
    | cons x t => simp [hr x t rfl]
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd
    have := ih hd.2
    simp [hd.1, this.1, this.2]

theorem takeWhile_all (s : List Nat) : (s.takeWhile isAsciiDigitCp).all isAsciiDigitCp = true := by
  induction s with
  | nil => rfl
  | cons x r ih =>
    by_cases h : isAsciiDigitCp x = true
    · simp [List.takeWhile_cons, h, ih]
    · simp [List.takeWhile_cons, h]

section
variable (p : FmtParts) (lc : CLconv) (hw : p.WF lc)
include hw

theorem typeS_mem : ∀ x ∈ p.typeS, isPlainType x = true ∨ x = 110 ∨ x = 78 := by
  intro x hx
  simp only [FmtParts.typeS, Option.mem_toList, Option.mem_def] at hx
  rcases hw.type x hx with h | ⟨h | h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem typeS_mem' : ∀ x ∈ p.typeS, x ≠ 46 ∧ x ≠ 44 ∧ isAsciiDigitCp x = false ∧ isSignCp x = false ∧ isAlignCp x = false ∧ x ≤ 0x7f := by
  intro x hx
  have h := typeS_mem p lc hw x hx
  rw [isPlainType_iff] at h
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩ <;> rw [Bool.eq_false_iff] <;> intro hc
  · rw [isAsciiDigitCp_iff] at hc; omega
  · rw [isSignCp_iff] at hc; omega
  · rw [isAlignCp_iff] at hc; omega

theorem fmtPrec_render : fmtPrec p.precS = some (p.prec.bind strtollDigits, p.typeS) := by
  have ht := typeS_mem' p lc hw
  cases hp : p.prec with
  | none =>
    simp only [FmtParts.precS, hp, List.nil_append]
    cases hs : p.typeS with
    | nil => rfl
    | cons x t =>
      have := ht x (by rw [hs]; simp)
      simp [fmtPrec, cp, this.1]
  | some ds =>
    obtain ⟨h1, h2, h3⟩ := hw.prec ds hp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h3
    have hsp := digits_split ds p.typeS h2 (fun x t e => (ht x (by rw [e]; simp)).2.2.1)
    cases ds with
    | nil => exact absurd rfl h1
    | cons d ds =>
      have hd : isAsciiDigitCp d = true := by simp only [List.all_cons, Bool.and_eq_true] at h2; exact h2.1
      simp only [FmtParts.precS, hp, List.cons_append, fmtPrec, ↓reduceIte, hd]
      simp only [List.cons_append] at hsp
      rw [hsp.1, hsp.2, hv]
      simp [hv]

theorem precS_head : ∀ x t, p.precS = x :: t → x ≠ 44 ∧ isAsciiDigitCp x = false ∧ isSignCp x = false := by
  intro x t h
  cases hp : p.prec with
  | none =>
    simp only [FmtParts.precS, hp, List.nil_append] at h
    have := typeS_mem' p lc hw x (by rw [h]; simp)
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩
  | some ds =>
    simp only [FmtParts.precS, hp, List.cons_append, List.cons.injEq] at h
    rw [← h.1]; decide

theorem fmtComma_render : fmtComma p.commaS = (p.comma, p.precS) := by
  cases hc : p.comma
  · simp only [FmtParts.commaS, hc, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    cases hs : p.precS with
    | nil => rfl
    | cons x t => simp [fmtComma, cp, (precS_head p lc hw x t hs).1]
  · simp [FmtParts.commaS, hc, fmtComma]

theorem commaS_head : ∀ x t, p.commaS = x :: t → isAsciiDigitCp x = false ∧ isSignCp x = false := by
  intro x t h
  cases hc : p.comma
  · simp only [FmtParts.commaS, hc, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
    exact (precS_head p lc hw x t h).2
  · simp only [FmtParts.commaS, hc, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [← h.1]; decide

theorem fmtWidth_render : fmtWidth p.widthS = some ((strtollDigits p.width).getD 0, p.commaS) := by
  obtain ⟨h1, h2, h3⟩ := hw.width
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h3
  have hsp := digits_split p.width p.commaS h1 (fun x t e => (commaS_head p lc hw x t e).1)
  cases hd : p.width with
  | nil =>
    simp only [FmtParts.widthS, hd, List.nil_append]
    have h0 : (strtollDigits []).getD 0 = 0 := by decide
    rw [h0]
    cases hs : p.commaS with
    | nil => rfl
    | cons x t => simp [fmtWidth, (commaS_head p lc hw x t hs).1]
  | cons d ds =>
    rw [hd] at h1 h2 hv hsp
    simp only [List.all_cons, Bool.and_eq_true] at h1
    have h0 : d ≠ cp '0' := by simpa using h2
    simp only [List.cons_append] at hsp
    simp only [FmtParts.widthS, hd, List.cons_append, fmtWidth, h1.1, ↓reduceIte, h0, hsp.1, hsp.2, hv, Option.getD_some]

theorem widthS_head : ∀ x t, p.widthS = x :: t → x ≠ 48 ∧ isSignCp x = false := by
  intro x t h
  cases hd : p.width with
  | nil =>
    simp only [FmtParts.widthS, hd, List.nil_append] at h
    have := commaS_head p lc hw x t h
    refine ⟨?_, this.2⟩
    intro e; subst e; exact absurd this.1 (by decide)
  | cons d ds =>
    simp only [FmtParts.widthS, hd, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2, -⟩ := hw.width
    rw [hd] at h1 h2
    simp only [List.all_cons, Bool.and_eq_true] at h1
    have hx := (isAsciiDigitCp_iff d).mp h1.1
    rw [← h.1]
    refine ⟨by simpa [cp] using h2, ?_⟩
    rw [Bool.eq_false_iff]; intro hc; rw [isSignCp_iff] at hc; omega

theorem fmtZero_render (fill : List Nat) : fmtZero fill p.align p.zeroS =
    some (if p.zero then [cp '0'] else fill, if p.zero then cp 'z' else p.align.getD (cp '>'), p.widthS) := by
  cases hz : p.zero
  · simp only [FmtParts.zeroS, hz, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    cases hs : p.widthS with
    | nil => rfl
    | cons x t => simp [fmtZero, cp, (widthS_head p lc hw x t hs).1]
  · simp [FmtParts.zeroS, hz, fmtZero, hw.zero hz]

theorem zeroS_head : ∀ x t, p.zeroS = x :: t → isSignCp x = false := by
  intro x t h
  cases hz : p.zero
  · simp only [FmtParts.zeroS, hz, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
    exact (widthS_head p lc hw x t h).2
  · simp only [FmtParts.zeroS, hz, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [← h.1]; decide

theorem fmtSign_render : fmtSign p.signS = (p.sign.getD (cp '-'), p.zeroS) := by
  cases hs : p.sign with
  | none =>
    simp only [FmtParts.signS, hs, Option.toList_none, List.nil_append, Option.getD_none]
    cases h : p.zeroS with
    | nil => rfl
    | cons x t => simp [fmtSign, zeroS_head p lc hw x t h]
  | some c => simp [FmtParts.signS, hs, fmtSign, hw.sign c hs]

theorem signS_mem : ∀ x ∈ p.signS, isAlignCp x = false ∧ x ≤ 0x7f := by
  have hdig : ∀ ds : List Nat, ds.all isAsciiDigitCp = true → ∀ x ∈ ds, isAlignCp x = false ∧ x ≤ 0x7f := by
    intro ds h x hx
    have := (isAsciiDigitCp_iff x).mp (List.all_eq_true.mp h x hx)
    refine ⟨?_, by omega⟩
    rw [Bool.eq_false_iff]; intro hc; rw [isAlignCp_iff] at hc; omega
  intro x hx
  simp only [FmtParts.signS, FmtParts.zeroS, FmtParts.widthS, FmtParts.commaS, FmtParts.precS, List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · simp only [Option.mem_toList, Option.mem_def] at hx
    have := (isSignCp_iff x).mp (hw.sign x hx)
    refine ⟨?_, by omega⟩
    rw [Bool.eq_false_iff]; intro hc; rw [isAlignCp_iff] at hc; omega
  · split at hx
    · simp only [List.mem_singleton] at hx; subst hx; decide
    · simp at hx
  · exact hdig _ hw.width.1 x hx
  · split at hx
    · simp only [List.mem_singleton] at hx; subst hx; decide
    · simp at hx
  · cases hp : p.prec with
    | none => rw [hp] at hx; simp at hx
    | some ds =>
      rw [hp] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · decide
      · exact hdig _ (hw.prec ds hp).2.1 x hx
  · have := typeS_mem' p lc hw x hx
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩

theorem fmtFillAlign_render : fmtFillAlign p.render = some (p.fill.getD [32], p.align, p.signS) := by
  have hm := signS_mem p lc hw
  cases hf : p.fill with
  | some f =>
    obtain ⟨h1, h2, h3⟩ := hw.fill f hf
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h3
    simp [FmtParts.render, hf, ha, fmtFillAlign, copyUtf8_append f _ h1 h2, hw.align a ha]
  | none =>
    simp only [FmtParts.render, hf, Option.getD_none, List.nil_append]
    cases ha : p.align with
    | some a =>
      have h := hw.align a ha
      have h7 : a ≤ 0x7f := by rw [isAlignCp_iff] at h; omega
      simp only [Option.toList_some, List.cons_append, List.nil_append, fmtFillAlign, mpdCopyUtf8, h7, ↓reduceIte,
        List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, fmtNoFill, h]
      cases hs : p.signS with
      | nil => rfl
      | cons x t => simp [(hm x (by rw [hs]; simp)).1]
    | none =>
      simp only [Option.toList_none, List.nil_append]
      cases hs : p.signS with
      | nil => rfl
      | cons x t =>
        rw [hs] at hm
        have hx := hm x (by simp)
        simp only [fmtFillAlign, mpdCopyUtf8, hx.2, ↓reduceIte, List.length_cons, List.length_nil, List.drop_succ_cons,
          List.drop_zero, fmtNoFill, hx.1, Bool.false_eq_true]
        cases t with
        | nil => rfl
        | cons y t => simp [(hm y (by simp)).1]

theorem parse_render (caps : Bool) : mpdParseFmtStr caps lc p.render = some (p.spec caps lc) := by
  simp only [mpdParseFmtStr, fmtFillAlign_render p lc hw, fmtSign_render p lc hw, fmtZero_render p lc hw,
    fmtWidth_render p lc hw, fmtComma_render p lc hw, fmtPrec_render p lc hw, Option.bind_eq_bind, Option.bind_some]
  cases ht : p.type with
  | none => simp [FmtParts.typeS, ht, FmtParts.spec, FmtParts.isLoc]
  | some t =>
    rcases hw.type t ht with h | ⟨h, hc, hl⟩
    · have hn : t ≠ 110 ∧ t ≠ 78 := by rw [isPlainType_iff] at h; omega
      simp [FmtParts.typeS, ht, FmtParts.spec, FmtParts.isLoc, h, cp, hn.1, hn.2]
    · have h1 : isPlainType 110 = false := by decide
      have h2 : isPlainType 78 = false := by decide
      rcases h with h | h <;> subst h <;>
        simp [FmtParts.typeS, ht, FmtParts.spec, FmtParts.isLoc, h1, h2, hc, hl, cp]
end

theorem fmtNoFill_inv (s : List Nat) : ∃ al : Option Nat, (fmtNoFill s).1 = [32] ∧ (fmtNoFill s).2.1 = al ∧
    s = al.toList ++ (fmtNoFill s).2.2 ∧ ∀ a, al = some a → isAlignCp a = true := by
  cases s with
  | nil => exact ⟨none, rfl, rfl, rfl, by simp⟩
  | cons a r =>
    by_cases h : isAlignCp a = true
    · exact ⟨some a, by simp [fmtNoFill, h], by simp [fmtNoFill, h], by simp [fmtNoFill, h], by simp [h]⟩
    · exact ⟨none, by simp [fmtNoFill, h], by simp [fmtNoFill, h], by simp [fmtNoFill, h], by simp⟩

theorem fmtFillAlign_inv (s fill r : List Nat) (al : Option Nat) (h : fmtFillAlign s = some (fill, al, r)) :
    ∃ f : Option (List Nat), fill = f.getD [32] ∧ s = f.getD [] ++ (al.toList ++ r) ∧
      (∀ x, f = some x → x ≠ [] ∧ mpdCopyUtf8 x = some x ∧ al.isSome = true) ∧ (∀ a, al = some a → isAlignCp a = true) := by
  have nofill : some (fmtNoFill s) = some (fill, al, r) → ∃ f : Option (List Nat), fill = f.getD [32] ∧ s = f.getD [] ++ (al.toList ++ r) ∧
      (∀ x, f = some x → x ≠ [] ∧ mpdCopyUtf8 x = some x ∧ al.isSome = true) ∧ (∀ a, al = some a → isAlignCp a = true) := by
    intro h
    simp only [Option.some.injEq] at h
    obtain ⟨al', h1, h2, h3, h4⟩ := fmtNoFill_inv s
    rw [h] at h1 h2 h3
    simp only at h1 h2 h3
    subst h2
    exact ⟨none, h1, by simpa using h3, by simp, h4⟩
  simp only [fmtFillAlign] at h
  split at h
  · cases h
  · rename_i f hf
    obtain ⟨hp, hq⟩ := copyUtf8_prefix s f hf
    split at h
    · rename_i a r' hd
      split at h
      · rename_i ha
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hs : s ≠ [] := by intro e; subst e; simp at hd
        refine ⟨some f, rfl, ?_, fun x hx => ?_, fun x hx => ?_⟩
        · rw [hd] at hp; simpa using hp
        · simp only [Option.some.injEq] at hx; subst hx; exact ⟨(hq hs).1, (hq hs).2, rfl⟩
        · simp only [Option.some.injEq] at hx; subst hx; exact ha
      · exact nofill h
    · exact nofill h

theorem fmtSign_inv (s : List Nat) : ∃ sg : Option Nat, (fmtSign s).1 = sg.getD (cp '-') ∧ s = sg.toList ++ (fmtSign s).2 ∧
    ∀ c, sg = some c → isSignCp c = true := by
  cases s with
  | nil => exact ⟨none, rfl, rfl, by simp⟩
  | cons a r =>
    by_cases h : isSignCp a = true
    · exact ⟨some a, by simp [fmtSign, h], by simp [fmtSign, h], by simp [h]⟩
    · exact ⟨none, by simp [fmtSign, h], by simp [fmtSign, h], by simp⟩

theorem fmtZero_inv (fill : List Nat) (al : Option Nat) (s fill' r : List Nat) (a' : Nat)
    (h : fmtZero fill al s = some (fill', a', r)) : ∃ z : Bool, s = (if z then [cp '0'] else []) ++ r ∧
      (z = true → al = none) ∧ fill' = (if z then [cp '0'] else fill) ∧ a' = (if z then cp 'z' else al.getD (cp '>')) := by
  cases s with
  | nil =>
    simp only [fmtZero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨false, by simp⟩
  | cons c t =>
    simp only [fmtZero] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i ha
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨true, by simpa using hc, fun _ => by simpa using ha, by simp⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨false, by simp⟩

theorem fmtWidth_inv (s r : List Nat) (w : Nat) (h : fmtWidth s = some (w, r)) : ∃ ds : List Nat, s = ds ++ r ∧
    ds.all isAsciiDigitCp = true ∧ ds.head? ≠ some (cp '0') ∧ strtollDigits ds = some w := by
  cases s with
  | nil =>
    simp only [fmtWidth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, by simp, by decide⟩
  | cons c t =>
    simp only [fmtWidth] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i h0
        split at h
        · cases h
        · rename_i v hv
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨(c :: t).takeWhile isAsciiDigitCp, (List.takeWhile_append_dropWhile).symm, takeWhile_all _, ?_, hv⟩
          simp [List.takeWhile_cons, hc, h0]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl, by simp, by decide⟩

theorem fmtComma_inv (s : List Nat) : s = (if (fmtComma s).1 then [cp ','] else []) ++ (fmtComma s).2 := by
  cases s with
  | nil => rfl
  | cons c t => by_cases h : c = cp ',' <;> simp [fmtComma, h]

theorem fmtPrec_inv (s r : List Nat) (v : Option Nat) (h : fmtPrec s = some (v, r)) : ∃ q : Option (List Nat),
    s = (match q with | some ds => cp '.' :: ds | none => []) ++ r ∧ v = q.bind strtollDigits ∧
    ∀ ds, q = some ds → ds ≠ [] ∧ ds.all isAsciiDigitCp = true ∧ (strtollDigits ds).isSome = true := by
  cases s with
  | nil =>
    simp only [fmtPrec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨none, rfl, rfl, by simp⟩
  | cons c t =>
    simp only [fmtPrec] at h
    split at h
    · rename_i hc
      cases t with
      | nil => cases h
      | cons d t =>
        simp only at h
        split at h
        · rename_i hd
          split at h
          · cases h
          · rename_i p hp
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨some ((d :: t).takeWhile isAsciiDigitCp), ?_, by simp [hp], fun ds e => ?_⟩
            · simp only [List.cons_append, List.cons.injEq]
              exact ⟨hc, (List.takeWhile_append_dropWhile).symm⟩
            · simp only [Option.some.injEq] at e; subst e
              exact ⟨by simp [List.takeWhile_cons, hd], takeWhile_all _, by simp [hp]⟩
        · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨none, rfl, rfl, by simp⟩

theorem parseFmtExact_proven : ParseFmtExact := by
  intro caps lc s sp
  constructor
  · intro h
    simp only [mpdParseFmtStr, bind, Option.bind] at h
    split at h
    · cases h
    rename_i x1 h1
    obtain ⟨fill, al, s1⟩ := x1
    obtain ⟨f, f1, f2, f3, f4⟩ := fmtFillAlign_inv _ _ _ _ h1
    obtain ⟨sg, g1, g2, g3⟩ := fmtSign_inv s1
    simp only at h
    split at h
    · cases h
    rename_i x2 h2
    obtain ⟨fill', a', s2⟩ := x2
    obtain ⟨z, z1, z2, z3, z4⟩ := fmtZero_inv _ _ _ _ _ _ h2
    simp only at h
    split at h
    · cases h
    rename_i x3 h3
    obtain ⟨w, s3⟩ := x3
    obtain ⟨ds, w1, w2, w3, w4⟩ := fmtWidth_inv _ _ _ h3
    have c1 := fmtComma_inv s3
    simp only at h
    generalize fmtComma s3 = cm at *
    obtain ⟨comma, s4⟩ := cm
    simp only at h c1
    split at h
    · cases h
    rename_i x4 h4
    obtain ⟨v, s5⟩ := x4
    obtain ⟨q, q1, q2, q3⟩ := fmtPrec_inv _ _ _ h4
    simp only at h
    -- the type
    have fin : ∀ ty : Option Nat, s5 = ty.toList →
        (∀ t, ty = some t → isPlainType t = true ∨
          ((t = cp 'n' ∨ t = cp 'N') ∧ comma = false ∧ mpdValidateLconv lc.dot lc.sep lc.grouping = true)) →
        ∃ p : FmtParts, p.WF lc ∧ s = p.render ∧ p = ⟨f, al, sg, z, ds, comma, q, ty⟩ := by
      intro ty e1 e2
      refine ⟨⟨f, al, sg, z, ds, comma, q, ty⟩, ⟨f3, f4, g3, z2, ⟨w2, w3, by simp [w4]⟩, q3, e2⟩, ?_, rfl⟩
      rw [f2, g2, z1, w1, c1, q1, e1]
      simp [FmtParts.render, FmtParts.signS, FmtParts.zeroS, FmtParts.widthS, FmtParts.commaS, FmtParts.precS, FmtParts.typeS]
    cases s5 with
    | nil =>
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨p, hp, hs, he⟩ := fin none rfl (by simp)
      refine ⟨p, hp, hs, ?_⟩
      subst he
      rw [← h]
      simp [FmtParts.spec, FmtParts.isLoc, f1, g1, z3, z4, w4, q2]
    | cons c r =>
      simp only at h
      by_cases hc : isPlainType c = true
      · simp only [hc, ↓reduceIte] at h
        cases r with
        | cons _ _ => simp at h
        | nil =>
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq] at h
          obtain ⟨p, hp, hs, he⟩ := fin (some c) rfl (fun t e => by simp only [Option.some.injEq] at e; subst e; exact .inl hc)
          refine ⟨p, hp, hs, ?_⟩
          subst he
          have hn : c ≠ 110 ∧ c ≠ 78 := by rw [isPlainType_iff] at hc; omega
          rw [← h]
          simp [FmtParts.spec, FmtParts.isLoc, f1, g1, z3, z4, w4, q2, cp, hn.1, hn.2]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn : c = cp 'N' ∨ c = cp 'n'
        · simp only [hn, ↓reduceIte] at h
          cases comma with
          | true => simp at h
          | false =>
            by_cases hl : mpdValidateLconv lc.dot lc.sep lc.grouping = true
            · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hl] at h
              cases r with
              | cons _ _ => simp at h
              | nil =>
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq] at h
                obtain ⟨p, hp, hs, he⟩ := fin (some c) rfl
                  (fun t e => by simp only [Option.some.injEq] at e; subst e; exact .inr ⟨hn.symm, rfl, hl⟩)
                refine ⟨p, hp, hs, ?_⟩
                subst he
                rw [← h]
                rcases hn with hn | hn <;> subst hn <;>
                  simp [FmtParts.spec, FmtParts.isLoc, f1, g1, z3, z4, w4, q2, cp]
            · simp [hl] at h
        · simp only [hn, ↓reduceIte] at h
          simp at h
  · rintro ⟨p, hp, rfl, rfl⟩
    exact parse_render p lc hp caps

end PyLean.Decimal
