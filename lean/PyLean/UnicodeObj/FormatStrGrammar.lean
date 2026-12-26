import PyLean.UnicodeObj.FormatStrMap
import PyLean.UnicodeObj.FormatStrName

/-!
`field_name_split`, `parse_field` and `MarkupIterator_next` (Objects/stringlib/unicode_format.h,
CPython 3.15.2) for every input: the grammar of a format string written as relations between the
text, the result and the text left, apart from the scanners of `FormatStr.lean`. Each relation has a
result for every text, and the function gives that result, so each statement fixes its function.
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (decValue decPrefix)

/-! ## `field_name_split` -/

def eManualToAuto : PyExc :=
  .valueError "cannot switch from manual field specification to automatic field numbering"
def eAutoToManual : PyExc :=
  .valueError "cannot switch from automatic field numbering to manual field specification"

/-- `field_name_split` with an `auto_number`, for every field name and state. A name is a first part
`f` with no `.` or `[` and a rest `ts` that is empty or starts with one of them. `Too many decimal
digits` comes first (`firstOutcome`), whatever the state. A first part that is a number is that
index: refused once numbering is automatic, else numbering is manual from now on and the counter
stays. An empty first part is refused once numbering is manual; else it takes the next number, and
the counter, a C `int`, moves by one: this is stated for the numbers below `INT_MAX`, the limit of
that `int`, and nothing is stated at it. Any other first part has no index and leaves the state
alone. -/
def FieldNameSplitIs (split : Str → FSt → Py (Str × Option Nat × Str × FSt)) : Prop :=
  (∀ s : Str, ∃ f ts, (∀ c ∈ f, c ≠ 46 ∧ c ≠ 91) ∧ (ts = [] ∨ ∃ c r, ts = c :: r ∧ (c = 46 ∨ c = 91)) ∧
    s = f ++ ts) ∧
  ∀ (f ts : Str) (st : FSt), (∀ c ∈ f, c ≠ 46 ∧ c ≠ 91) →
    (ts = [] ∨ ∃ c r, ts = c :: r ∧ (c = 46 ∨ c = 91)) →
    (∀ e, firstOutcome f = .error e → split (f ++ ts) st = .error e) ∧
    (∀ k, firstOutcome f = .ok (.inl k) →
      (st.an = .auto → split (f ++ ts) st = .error eAutoToManual) ∧
      (st.an ≠ .auto → split (f ++ ts) st = .ok (f, some k, ts, { st with an := .manual }))) ∧
    (∀ g, firstOutcome f = .ok (.inr g) →
      (f = [] → st.an = .manual → split (f ++ ts) st = .error eManualToAuto) ∧
      (f = [] → st.an ≠ .manual → st.n < anMax →
        split (f ++ ts) st = .ok ([], some st.n, ts, { st with an := .auto, n := st.n + 1 })) ∧
      (f ≠ [] → split (f ++ ts) st = .ok (f, Option.none, ts, st)))

def FieldNameSplitBody : Prop := FieldNameSplitIs fieldNameSplit

theorem fieldNameSplitBody_proven : FieldNameSplitBody := by
  constructor
  · intro s
    refine ⟨s.takeWhile (fun c => !isFieldStop c), s.dropWhile (fun c => !isFieldStop c), ?_, ?_, (tw_dw _ s).symm⟩
    · intro c hc
      have := mem_takeWhile_uo hc
      simp [isFieldStop] at this
      omega
    · rcases stop_rest s with h | ⟨c, r, h, hc⟩
      · exact .inl h
      · refine .inr ⟨c, r, h, ?_⟩
        simp [isFieldStop] at hc
        omega
  · intro f ts st hf hts
    obtain ⟨h1, h2⟩ := split_stop f ts (notStop_of f hf) (by
      rcases hts with h | ⟨c, r, h, hc⟩
      · exact .inl h
      · exact .inr ⟨c, r, h, by simp only [isFieldStop]; rcases hc with rfl | rfl <;> rfl⟩)
    have hi := fieldInteger_spec f
    unfold firstOutcome
    by_cases ho : decValue 0 (decPrefix f) > ssizeMax
    · rw [ite_eq_left ho] at hi
      simp only [ho, ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true, Except.error.injEq]
      rintro e rfl
      simp only [fieldNameSplit, h1, hi, bind, Except.bind]
    · rw [ite_eq_right ho] at hi
      by_cases hd : f ≠ [] ∧ (decPrefix f).length = f.length
      · rw [ite_eq_left hd] at hi
        have hemp : f.isEmpty = false := by cases f <;> simp_all
        simp only [ho, hd, ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true, true_and,
          Except.ok.injEq, Sum.inl.injEq, and_self, ne_eq, not_false_eq_true]
        rintro k rfl
        simp only [fieldNameSplit, h1, h2, hi, hemp, bind, Except.bind]
        cases han : st.an <;> simp [han, autonumberStateError, eAutoToManual, pure, Except.pure]
      · rw [ite_eq_right hd] at hi
        simp only [ho, hd, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq]
        intro g _
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl hm
          simp only [fieldNameSplit, h1, h2, hi, bind, Except.bind]
          simp [hm, autonumberStateError, eManualToAuto]
        · rintro rfl hm hn
          simp only [fieldNameSplit, h1, h2, hi, bind, Except.bind]
          cases han : st.an
          · simp [han, autonumberStateError, hn, pure, Except.pure]
          · simp [han, autonumberStateError, hn, pure, Except.pure]
          · exact absurd han hm
        · intro hne
          have hemp : f.isEmpty = false := by cases f <;> simp_all
          simp only [fieldNameSplit, h1, h2, hi, hemp, bind, Except.bind]
          simp [pure, Except.pure]

/-! ## The grammar of a replacement field -/

/-- Reading `s` from inside a field never closes the field: no beginning of `s` has more `}` than
`{`. -/
def StaysOpen (s : Str) : Prop := ∀ p q, s = p ++ q → p.count 125 ≤ p.count 123

/-- The text of a format spec up to the `}` that closes the field: its braces are balanced. -/
def SpecOK (s : Str) : Prop := StaysOpen s ∧ s.count 125 = s.count 123

/-- `FieldIs t r rest`: on the text `t` after the `{` of a field, `parse_field` gives the field or
the exception `r` and leaves `rest` unread. The field name is `NameOK` (`[...]` skipped whole, so
`:`, `!` and braces are plain inside it); the conversion is the one character after `!`, NUL being
the same as none; the spec has balanced braces and needs expanding when it has a `{`. -/
inductive FieldIs : Str → Py MField → Str → Prop
  /-- `name}` -/
  | plain (nm r : Str) (hn : NameOK nm) : FieldIs (nm ++ 125 :: r) (.ok ⟨nm, Option.none, 0, false⟩) r
  /-- `name:spec}` -/
  | spec (nm sp r : Str) (hn : NameOK nm) (hs : SpecOK sp) :
      FieldIs (nm ++ 58 :: (sp ++ 125 :: r)) (.ok ⟨nm, some sp, 0, sp.contains 123⟩) r
  /-- `name!c}` -/
  | conv (nm : Str) (c : Nat) (r : Str) (hn : NameOK nm) :
      FieldIs (nm ++ 33 :: c :: 125 :: r) (.ok ⟨nm, Option.none, c, false⟩) r
  /-- `name!c:spec}` -/
  | convSpec (nm : Str) (c : Nat) (sp r : Str) (hn : NameOK nm) (hs : SpecOK sp) :
      FieldIs (nm ++ 33 :: c :: 58 :: (sp ++ 125 :: r)) (.ok ⟨nm, some sp, c, sp.contains 123⟩) r
  /-- `name{` -/
  | openInName (nm r : Str) (hn : NameOK nm) :
      FieldIs (nm ++ 123 :: r) (.error (.valueError "unexpected '{' in field name")) r
  /-- the text ends in the name -/
  | nameEnd (nm : Str) (hn : NameOK nm) :
      FieldIs nm (.error (.valueError "expected '}' before end of string")) []
  /-- the text ends in a `[` with no `]` -/
  | bracketEnd (nm inner : Str) (hn : NameOK nm) (hi : ∀ c ∈ inner, c ≠ 93) :
      FieldIs (nm ++ 91 :: inner) (.error (.valueError "expected '}' before end of string")) []
  /-- the text ends after the `!` -/
  | convEnd (nm : Str) (hn : NameOK nm) :
      FieldIs (nm ++ [33]) (.error (.valueError "end of string while looking for conversion specifier")) []
  /-- the text ends after the conversion character -/
  | convOnly (nm : Str) (c : Nat) (hn : NameOK nm) :
      FieldIs (nm ++ [33, c]) (.error (.valueError "unmatched '{' in format spec")) []
  /-- `name!cd` with `d` neither `:` nor `}` -/
  | convMore (nm : Str) (c d : Nat) (r : Str) (hn : NameOK nm) (h1 : d ≠ 125) (h2 : d ≠ 58) :
      FieldIs (nm ++ 33 :: c :: d :: r) (.error (.valueError "expected ':' after conversion specifier")) r
  /-- the text ends in the spec -/
  | specEnd (nm sp : Str) (hn : NameOK nm) (hs : StaysOpen sp) :
      FieldIs (nm ++ 58 :: sp) (.error (.valueError "unmatched '{' in format spec")) []
  | convSpecEnd (nm : Str) (c : Nat) (sp : Str) (hn : NameOK nm) (hs : StaysOpen sp) :
      FieldIs (nm ++ 33 :: c :: 58 :: sp) (.error (.valueError "unmatched '{' in format spec")) []

/-! ### The scanners on the grammar -/

/-- The scan reads a well-formed name whole and is where the rest starts. -/
theorem scan_name {nm : Str} (h : NameOK nm) : ∀ (fuel : Nat) (acc : Str) (c0 : Nat) (R : Str),
    (nm ++ R).length < fuel → (c0 ≠ 33 ∧ c0 ≠ 58 ∧ c0 ≠ 125) →
    ∃ fuel' c1, R.length < fuel' ∧ (c1 ≠ 33 ∧ c1 ≠ 58 ∧ c1 ≠ 125) ∧
      fieldNameScan fuel (nm ++ R) acc c0 = fieldNameScan fuel' R (acc ++ nm) c1 ∧
      fieldNameBraceRest fuel (nm ++ R) = fieldNameBraceRest fuel' R := by
  induction h with
  | nil => intro fuel acc c0 R hl hc; exact ⟨fuel, c0, by simpa using hl, hc, by simp, rfl⟩
  | chr x t h1 h2 h3 h4 h5 _ ih =>
    intro fuel acc c0 R hl _
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨f', c1, a, b, c, d⟩ := ih g (acc ++ [x]) x R (by simp at hl ⊢; omega) ⟨h4, h3, h2⟩
    refine ⟨f', c1, a, b, ?_, ?_⟩
    · simp only [List.cons_append, fieldNameScan]
      simp only [beq_iff_eq, h1, h2, h3, h4, h5, ↓reduceIte, Bool.or_eq_true, or_self]
      rw [c]; simp
    · simp only [List.cons_append, fieldNameBraceRest]
      simp only [beq_iff_eq, h1, h2, h3, h4, h5, ↓reduceIte, Bool.or_eq_true, or_self]
      exact d
  | brk inner t hi _ ih =>
    intro fuel acc c0 R hl _
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp at hl; omega⟩
    obtain ⟨f', c1, a, b, c, d⟩ := ih g (acc ++ 91 :: inner ++ [93]) 93 R (by simp at hl ⊢; omega) (by decide)
    obtain ⟨t1, t2⟩ := tw_app (· != 93) inner 93 (t ++ R) (fun c hc => by simpa using hi c hc) (by decide)
    refine ⟨f', c1, a, b, ?_, ?_⟩
    · have e : (91 :: (inner ++ 93 :: t) ++ R : Str) = 91 :: (inner ++ 93 :: (t ++ R)) := by simp
      rw [e]
      simp only [fieldNameScan, t1, t2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
      rw [c]; simp
    · have e : (91 :: (inner ++ 93 :: t) ++ R : Str) = 91 :: (inner ++ 93 :: (t ++ R)) := by simp
      rw [e]
      simp only [fieldNameBraceRest, t2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
      exact d

/-- The scan from the start of the text, on a well-formed name and what follows. -/
theorem scan_start {nm : Str} (h : NameOK nm) (R : Str) : ∃ fuel c1, R.length < fuel + 1 ∧
    (c1 ≠ 33 ∧ c1 ≠ 58 ∧ c1 ≠ 125) ∧
    fieldNameScan ((nm ++ R).length + 1) (nm ++ R) [] 0 = fieldNameScan (fuel + 1) R nm c1 ∧
    fieldNameBraceRest ((nm ++ R).length + 1) (nm ++ R) = fieldNameBraceRest (fuel + 1) R := by
  obtain ⟨f, c1, a, b, c, d⟩ := scan_name h ((nm ++ R).length + 1) [] 0 R (by omega) (by decide)
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact ⟨g, c1, a, b, by simpa using c, d⟩

/-- The scan stops at `}`, `:` or `!`. -/
theorem scan_stop {nm : Str} (h : NameOK nm) (c : Nat) (r : Str) (hc : c = 125 ∨ c = 58 ∨ c = 33) :
    fieldNameScan ((nm ++ c :: r).length + 1) (nm ++ c :: r) [] 0 = .ok (nm, c, r) ∧
    fieldNameBraceRest ((nm ++ c :: r).length + 1) (nm ++ c :: r) = Option.none := by
  obtain ⟨f, c1, -, -, e1, e2⟩ := scan_start h (c :: r)
  rw [e1, e2]
  rcases hc with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem specScan_closed : ∀ (s : Str) (n : Nat) (acc : Str) (e : Bool) (r : Str),
    (∀ p q, s = p ++ q → p.count 125 < n + p.count 123) → n + s.count 123 = s.count 125 + 1 →
    specScan (s ++ 125 :: r) n acc e = .ok (acc ++ s, e || s.contains 123, r)
  | [], n, acc, e, r, _, h => by
    have : n = 1 := by simpa using h
    subst this
    simp [specScan]
  | x :: t, n, acc, e, r, hp, h => by
    have step : ∀ m, (∀ p : Str, m + p.count 123 + (x :: p).count 125 = n + (x :: p).count 123 + p.count 125) →
        ∀ e', specScan (t ++ 125 :: r) m (acc ++ [x]) e' = .ok (acc ++ x :: t, e' || t.contains 123, r) := by
      intro m hm e'
      rw [specScan_closed t m (acc ++ [x]) e' r]
      · simp
      · intro p q hq
        have := hp (x :: p) q (by rw [hq]; rfl)
        have := hm p
        omega
      · have := hm t; omega
    simp only [List.cons_append, specScan]
    by_cases h1 : x = 123
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [step (n + 1) (by intro p; simp [List.count_cons]; omega)]
      simp
    · have e1 : (x == 123) = false := by simpa using h1
      have e1' : (123 == x) = false := by simpa using Ne.symm h1
      by_cases h2 : x = 125
      · subst h2
        have h0 := hp [125] t rfl
        simp at h0
        have hn : ¬ n = 1 := by omega
        simp only [e1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq, hn]
        rw [step (n - 1) (by intro p; simp [List.count_cons]; omega)]
        simp
      · have e2 : (x == 125) = false := by simpa using h2
        simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
        rw [step n (by intro p; simp [List.count_cons, e1, e2] <;> omega)]
        simp only [List.contains_cons, e1', Bool.false_or]

theorem specScan_open : ∀ (s : Str) (n : Nat) (acc : Str) (e : Bool),
    (∀ p q, s = p ++ q → p.count 125 < n + p.count 123) → specScan s n acc e = .error eUnmatched
  | [], _, _, _, _ => rfl
  | x :: t, n, acc, e, hp => by
    have step : ∀ m, (∀ p : Str, m + p.count 123 + (x :: p).count 125 = n + (x :: p).count 123 + p.count 125) →
        ∀ e', specScan t m (acc ++ [x]) e' = .error eUnmatched := by
      intro m hm e'
      refine specScan_open t m _ _ fun p q hq => ?_
      have := hp (x :: p) q (by rw [hq]; rfl)
      have := hm p
      omega
    simp only [specScan]
    by_cases h1 : x = 123
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte]
      exact step (n + 1) (by intro p; simp [List.count_cons]; omega) _
    · have e1 : (x == 123) = false := by simpa using h1
      by_cases h2 : x = 125
      · subst h2
        have h0 := hp [125] t rfl
        simp at h0
        have hn : ¬ n = 1 := by omega
        simp only [e1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq, hn]
        exact step (n - 1) (by intro p; simp [List.count_cons]; omega) _
      · have e2 : (x == 125) = false := by simpa using h2
        simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
        exact step n (by intro p; simp [List.count_cons, e1, e2] <;> omega) _

theorem spec_scan {sp : Str} (h : SpecOK sp) (r : Str) :
    specScan (sp ++ 125 :: r) 1 [] false = .ok (sp, sp.contains 123, r) := by
  have := specScan_closed sp 1 [] false r (fun p q hq => by have := h.1 p q hq; omega) (by have := h.2; omega)
  simpa using this

theorem spec_scan_open {sp : Str} (h : StaysOpen sp) : specScan sp 1 [] false = .error eUnmatched :=
  specScan_open sp 1 [] false (fun p q hq => by have := h p q hq; omega)

/-- Every text closes a spec or stays open. -/
theorem spec_total : ∀ (s : Str) (n : Nat), 1 ≤ n →
    (∃ sp r, s = sp ++ 125 :: r ∧ (∀ p q, sp = p ++ q → p.count 125 < n + p.count 123) ∧
      n + sp.count 123 = sp.count 125 + 1) ∨
    (∀ p q, s = p ++ q → p.count 125 < n + p.count 123)
  | [], n, hn => .inr (by intro p q h; have := List.append_eq_nil_iff.1 h.symm; simp [this.1]; omega)
  | x :: t, n, hn => by
    by_cases h0 : x = 125 ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := h0
      refine .inl ⟨[], t, rfl, ?_, rfl⟩
      intro p q h; have := List.append_eq_nil_iff.1 h.symm; simp [this.1]
    · obtain ⟨m, hm, hmc⟩ : ∃ m, 1 ≤ m ∧
          ∀ p : Str, m + p.count 123 + (x :: p).count 125 = n + (x :: p).count 123 + p.count 125 := by
        by_cases h1 : x = 123
        · subst h1; exact ⟨n + 1, by omega, by intro p; simp [List.count_cons]; omega⟩
        · by_cases h2 : x = 125
          · subst h2; exact ⟨n - 1, by omega, by intro p; simp [List.count_cons]; omega⟩
          · exact ⟨n, hn, by intro p; simp [List.count_cons, h1, h2] <;> omega⟩
      have lift : ∀ u : Str, (∀ p q, u = p ++ q → p.count 125 < m + p.count 123) →
          ∀ p q, x :: u = p ++ q → p.count 125 < n + p.count 123 := by
        intro u hu p q h
        cases p with
        | nil => simp; omega
        | cons y p =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have := hu p q h
          have := hmc p
          omega
      rcases spec_total t m hm with ⟨sp, r, rfl, h1, h2⟩ | h
      · refine .inl ⟨x :: sp, r, rfl, lift sp h1, ?_⟩
        have := hmc sp; omega
      · exact .inr (lift t h)

theorem spec_cases (s : Str) : (∃ sp r, s = sp ++ 125 :: r ∧ SpecOK sp) ∨ StaysOpen s := by
  rcases spec_total s 1 (by omega) with ⟨sp, r, h, h1, h2⟩ | h
  · exact .inl ⟨sp, r, h, fun p q hq => by have := h1 p q hq; omega, by omega⟩
  · exact .inr fun p q hq => by have := h p q hq; omega

/-- Every text is a well-formed name and then its end, one of `{`, `}`, `:`, `!`, or a `[` with no
`]`. -/
theorem name_total : ∀ (k : Nat) (t : Str), t.length ≤ k → ∃ nm R, NameOK nm ∧ t = nm ++ R ∧
    (R = [] ∨ (∃ c r, R = c :: r ∧ (c = 123 ∨ c = 125 ∨ c = 58 ∨ c = 33)) ∨
      ∃ inner, R = 91 :: inner ∧ ∀ c ∈ inner, c ≠ 93)
  | _, [], _ => ⟨[], [], .nil, rfl, .inl rfl⟩
  | 0, _ :: _, h => by simp at h
  | k + 1, x :: t, h => by
    by_cases hs : x = 123 ∨ x = 125 ∨ x = 58 ∨ x = 33
    · exact ⟨[], x :: t, .nil, rfl, .inr (.inl ⟨x, t, rfl, hs⟩)⟩
    · by_cases h91 : x = 91
      · subst h91
        have htw := tw_dw (· != 93) t
        have hin : ∀ c ∈ t.takeWhile (· != 93), c ≠ 93 := fun c hc => by simpa using mem_takeWhile_uo hc
        rcases hd : t.dropWhile (· != 93) with _ | ⟨y, u⟩
        · exact ⟨[], 91 :: t, .nil, rfl, .inr (.inr ⟨t, rfl, fun c hc => by simpa using dw_nil_all _ t hd c hc⟩)⟩
        · have hy : y = 93 := by simpa using dw_head (· != 93) t y u hd
          subst hy
          rw [hd] at htw
          have hl : u.length ≤ k := by
            have := congrArg List.length htw
            simp at this h; omega
          obtain ⟨nm, R, hn, rfl, hR⟩ := name_total k u hl
          refine ⟨91 :: (t.takeWhile (· != 93) ++ 93 :: nm), R, .brk _ _ hin hn, ?_, hR⟩
          simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
          exact htw.symm
      · obtain ⟨nm, R, hn, rfl, hR⟩ := name_total k t (by simp at h; omega)
        exact ⟨x :: nm, R, .chr _ _ (by omega) (by omega) (by omega) (by omega) h91 hn, rfl, hR⟩

/-- Every text has a result. -/
theorem fieldIs_total (t : Str) : ∃ r rest, FieldIs t r rest := by
  obtain ⟨nm, R, hn, rfl, hR⟩ := name_total _ t (Nat.le_refl _)
  rcases hR with rfl | ⟨c, r, rfl, rfl | rfl | rfl | rfl⟩ | ⟨inner, rfl, hi⟩
  · exact ⟨_, _, by simpa using FieldIs.nameEnd nm hn⟩
  · exact ⟨_, _, .openInName nm r hn⟩
  · exact ⟨_, _, .plain nm r hn⟩
  · rcases spec_cases r with ⟨sp, r, rfl, h⟩ | h
    · exact ⟨_, _, .spec nm sp r hn h⟩
    · exact ⟨_, _, .specEnd nm r hn h⟩
  · rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩
    · exact ⟨_, _, .convEnd nm hn⟩
    · exact ⟨_, _, .convOnly nm c hn⟩
    · by_cases h1 : d = 125
      · subst h1; exact ⟨_, _, .conv nm c r hn⟩
      · by_cases h2 : d = 58
        · subst h2
          rcases spec_cases r with ⟨sp, r, rfl, h⟩ | h
          · exact ⟨_, _, .convSpec nm c sp r hn h⟩
          · exact ⟨_, _, .convSpecEnd nm c r hn h⟩
        · exact ⟨_, _, .convMore nm c d r hn h1 h2⟩
  · exact ⟨_, _, .bracketEnd nm inner hn hi⟩

/-! ### `parse_field` -/

/-- `parse_field`, unicode_format.h:555-650, with the input it leaves, also when it raises. -/
def parseFieldSt (t : Str) : Py MField × Str :=
  match parseField t with
  | .ok (f, rest) => (.ok f, rest)
  | .error e => (.error e, parseFieldErrRest t)

/-- `parse_field` on every text after a `{`: `FieldIs` has a result for it (the field's name, spec,
conversion and needs-expanding flag, or the exact `ValueError`, and the text left), and that is what
the function gives. -/
def ParseFieldIs (f : Str → Py MField × Str) : Prop :=
  ∀ t : Str, (∃ r rest, FieldIs t r rest) ∧ ∀ r rest, FieldIs t r rest → f t = (r, rest)

def ParseFieldBody : Prop := ParseFieldIs parseFieldSt

theorem parse_ok {t : Str} {f : MField} {r : Str} (h : parseField t = .ok (f, r)) : parseFieldSt t = (.ok f, r) := by
  simp only [parseFieldSt, h]

theorem parse_err {t : Str} {e : PyExc} {r : Str} (h : parseField t = .error e) (hr : parseFieldErrRest t = r) :
    parseFieldSt t = (.error e, r) := by
  simp only [parseFieldSt, h, hr]

theorem fieldIs_parse {t : Str} {r : Py MField} {rest : Str} (h : FieldIs t r rest) : parseFieldSt t = (r, rest) := by
  cases h with
  | plain nm r hn =>
    obtain ⟨h1, -⟩ := scan_stop hn 125 rest (by decide)
    exact parse_ok (by simp only [parseField, h1, bind, Except.bind]; rfl)
  | spec nm sp r hn hs =>
    obtain ⟨h1, -⟩ := scan_stop hn 58 (sp ++ 125 :: rest) (by decide)
    exact parse_ok (by simp only [parseField, h1, bind, Except.bind, spec_scan hs rest]; rfl)
  | conv nm c r hn =>
    obtain ⟨h1, -⟩ := scan_stop hn 33 (c :: 125 :: rest) (by decide)
    exact parse_ok (by simp only [parseField, h1, bind, Except.bind]; rfl)
  | convSpec nm c sp r hn hs =>
    obtain ⟨h1, -⟩ := scan_stop hn 33 (c :: 58 :: (sp ++ 125 :: rest)) (by decide)
    exact parse_ok (by simp only [parseField, h1, bind, Except.bind, spec_scan hs rest]; rfl)
  | openInName nm r hn =>
    obtain ⟨f, c1, -, -, e1, e2⟩ := scan_start hn (123 :: rest)
    have h1 : fieldNameScan (f + 1) (123 :: rest) nm c1 = .error (.valueError "unexpected '{' in field name") := rfl
    have h2 : fieldNameBraceRest (f + 1) (123 :: rest) = some rest := rfl
    exact parse_err (by simp only [parseField, e1, h1, bind, Except.bind])
      (by simp only [parseFieldErrRest, e2, h2])
  | nameEnd _ hn =>
    obtain ⟨f, c1, -, hc, e1, e2⟩ := scan_start hn []
    have h1 : fieldNameScan (f + 1) [] t c1 = .ok (t, c1, []) := rfl
    have h2 : fieldNameBraceRest (f + 1) [] = Option.none := rfl
    simp only [List.append_nil] at e1 e2
    refine parse_err ?_ ?_
    · simp only [parseField, e1, h1, bind, Except.bind]
      simp [hc.1, hc.2.1, hc.2.2]
    · simp only [parseFieldErrRest, e2, h2, e1, h1]
  | bracketEnd nm inner hn hi =>
    obtain ⟨f, c1, hl, -, e1, e2⟩ := scan_start hn (91 :: inner)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hl; omega⟩
    have hd : inner.dropWhile (· != 93) = [] := dw_all _ inner (fun c hc => by simpa using hi c hc)
    have ht : inner.takeWhile (· != 93) = inner := tw_all _ inner (fun c hc => by simpa using hi c hc)
    have h1 : fieldNameScan (g + 1 + 1) (91 :: inner) nm c1 = .ok (nm ++ 91 :: inner, 91, []) := by
      simp [fieldNameScan, hd, ht]
    have h2 : fieldNameBraceRest (g + 1 + 1) (91 :: inner) = Option.none := by
      simp [fieldNameBraceRest, hd]
    refine parse_err ?_ ?_
    · simp only [parseField, e1, h1, bind, Except.bind]; rfl
    · simp only [parseFieldErrRest, e2, h2, e1, h1]
  | convEnd nm hn =>
    obtain ⟨h1, h2⟩ := scan_stop hn 33 [] (by decide)
    exact parse_err (by simp only [parseField, h1, bind, Except.bind]; rfl) (by simp only [parseFieldErrRest, h1, h2])
  | convOnly nm c hn =>
    obtain ⟨h1, h2⟩ := scan_stop hn 33 [c] (by decide)
    exact parse_err (by simp only [parseField, h1, bind, Except.bind]; rfl) (by simp only [parseFieldErrRest, h1, h2])
  | convMore nm c d r hn hd1 hd2 =>
    obtain ⟨h1, h2⟩ := scan_stop hn 33 (c :: d :: rest) (by decide)
    exact parse_err (by simp only [parseField, h1, bind, Except.bind]; simp [hd1, hd2])
      (by simp only [parseFieldErrRest, h1, h2]; simp [hd1, hd2])
  | specEnd nm sp hn hs =>
    obtain ⟨h1, h2⟩ := scan_stop hn 58 sp (by decide)
    exact parse_err (by simp only [parseField, h1, bind, Except.bind, spec_scan_open hs]; rfl)
      (by simp only [parseFieldErrRest, h1, h2])
  | convSpecEnd nm c sp hn hs =>
    obtain ⟨h1, h2⟩ := scan_stop hn 33 (c :: 58 :: sp) (by decide)
    exact parse_err (by simp only [parseField, h1, bind, Except.bind, spec_scan_open hs]; rfl)
      (by simp only [parseFieldErrRest, h1, h2]; rfl)

theorem parseFieldBody_proven : ParseFieldBody := fun t => ⟨fieldIs_total t, fun _ _ h => fieldIs_parse h⟩

/-! ## `MarkupIterator_next` -/

/-- `MarkupIs s r rest`: with `s` unread, `MarkupIterator_next` gives `r` (`none` at the end, else
the literal text and the field, if there is one) or the exception, and leaves `rest` unread. -/
inductive MarkupIs : Str → Py (Option (Str × Option MField)) → Str → Prop
  | done : MarkupIs [] (.ok Option.none) []
  /-- no brace is left -/
  | text (s : Str) (hne : s ≠ []) (hb : BraceFree s) : MarkupIs s (.ok (some (s, Option.none))) []
  /-- `{{` or `}}`: the literal ends with one brace, and there is no field -/
  | double (lit : Str) (b : Nat) (r : Str) (hl : BraceFree lit) (hb : b = 123 ∨ b = 125) :
      MarkupIs (lit ++ b :: b :: r) (.ok (some (lit ++ [b], Option.none))) r
  /-- a `}` with no `}` after it -/
  | loneClose (lit r : Str) (hl : BraceFree lit) (hr : r.head? ≠ some 125) :
      MarkupIs (lit ++ 125 :: r) (.error (.valueError "Single '}' encountered in format string")) r
  /-- a `{` at the end -/
  | loneOpen (lit : Str) (hl : BraceFree lit) :
      MarkupIs (lit ++ [123]) (.error (.valueError "Single '{' encountered in format string")) []
  /-- a field after the literal -/
  | field (lit t : Str) (f : MField) (rest : Str) (hl : BraceFree lit) (hne : t ≠ [])
      (hr : t.head? ≠ some 123) (h : FieldIs t (.ok f) rest) :
      MarkupIs (lit ++ 123 :: t) (.ok (some (lit, some f))) rest
  | fieldErr (lit t : Str) (e : PyExc) (rest : Str) (hl : BraceFree lit) (hne : t ≠ [])
      (hr : t.head? ≠ some 123) (h : FieldIs t (.error e) rest) :
      MarkupIs (lit ++ 123 :: t) (.error e) rest

theorem markupIs_total (s : Str) : ∃ r rest, MarkupIs s r rest := by
  have bf : ∀ l : Str, (∀ c ∈ l, (!isBrace c) = true) → BraceFree l := by
    intro l h c hc
    have := h c hc
    simp [isBrace] at this
    omega
  rcases split_brace s with h | ⟨pre, b, r, rfl, hp, hb⟩
  · by_cases hne : s = []
    · subst hne; exact ⟨_, _, .done⟩
    · exact ⟨_, _, .text s hne (bf s h)⟩
  · have hl := bf pre hp
    have hb : b = 123 ∨ b = 125 := by simpa [isBrace] using hb
    by_cases hd : r.head? = some b
    · obtain ⟨r', rfl⟩ : ∃ r', r = b :: r' := by
        cases r with
        | nil => simp at hd
        | cons x r' => simp at hd; subst hd; exact ⟨r', rfl⟩
      exact ⟨_, _, .double pre b r' hl hb⟩
    · rcases hb with rfl | rfl
      · by_cases hr : r = []
        · subst hr; exact ⟨_, _, .loneOpen pre hl⟩
        · obtain ⟨res, rest, h⟩ := fieldIs_total r
          rcases res with e | f
          · exact ⟨_, _, .fieldErr pre r e rest hl hr hd h⟩
          · exact ⟨_, _, .field pre r f rest hl hr hd h⟩
      · exact ⟨_, _, .loneClose pre r hl hd⟩

/-- `MarkupIterator_next` on every unread text: `MarkupIs` has a result for it, and that is what the
function gives and leaves. -/
def MarkupNextIs (f : Str → Py (Option (Str × Option MField)) × Str) : Prop :=
  ∀ s : Str, (∃ r rest, MarkupIs s r rest) ∧ ∀ r rest, MarkupIs s r rest → f s = (r, rest)

/-- The iterator, and the same calls as `do_markup` makes them (`markupNext`, where an error ends the
string and what it leaves is not kept). -/
def MarkupNextBody : Prop :=
  MarkupNextIs markupNextSt ∧
  ∀ s : Str, markupNext s =
    (match markupNextSt s with
      | (.error e, _) => .error e
      | (.ok Option.none, _) => .ok Option.none
      | (.ok (some (lit, f)), rest) => .ok (some (lit, f, rest)))

/-- Both `markupNextSt` and `markupNext` after the literal. -/
theorem markupSt_brace (lit : Str) (b n : Nat) (r : Str) (hl : BraceFree lit) (hb : b = 123 ∨ b = 125) :
    markupNextSt (lit ++ b :: n :: r) =
      if b == 125 && b != n then (.error eSingleClose, n :: r)
      else if b == n then (.ok (some (lit ++ [b], Option.none)), r)
      else match parseFieldSt (n :: r) with
        | (.ok f, rest) => (.ok (some (lit, some f)), rest)
        | (.error e, rest) => (.error e, rest) := by
  obtain ⟨h1, h2⟩ := tw_app (fun c => !isBrace c) lit b (n :: r)
    (fun c hc => by have := hl c hc; simp [isBrace, this.1, this.2]) (by rcases hb with rfl | rfl <;> rfl)
  have h3 : (lit ++ b :: n :: r).isEmpty = false := by simp
  simp only [markupNextSt, h3, h1, h2, Bool.false_eq_true, ↓reduceIte, parseFieldSt]
  split
  · rfl
  · split
    · rfl
    · rcases parseField (n :: r) with e | ⟨f, rest⟩ <;> rfl

theorem markupIs_next {s : Str} {r : Py (Option (Str × Option MField))} {rest : Str} (h : MarkupIs s r rest) :
    markupNextSt s = (r, rest) := by
  have plain : ∀ l : Str, BraceFree l → ∀ c ∈ l, (!isBrace c) = true := by
    intro l h c hc; have := h c hc; simp [isBrace, this.1, this.2]
  cases h with
  | done => rfl
  | text _ hne hb =>
    have h1 := tw_all _ s (plain s hb)
    have h2 := dw_all _ s (plain s hb)
    have h3 : s.isEmpty = false := by cases s <;> simp_all
    simp only [markupNextSt, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  | double lit b r hl hb =>
    rw [markupSt_brace lit b b _ hl hb]
    simp
  | loneClose lit r hl hr =>
    cases rest with
    | nil =>
      obtain ⟨h1, h2⟩ := tw_app (fun c => !isBrace c) lit 125 [] (plain lit hl) rfl
      have h3 : (lit ++ [125]).isEmpty = false := by simp
      simp only [markupNextSt, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl
    | cons n r =>
      rw [markupSt_brace lit 125 n r hl (.inr rfl)]
      have : n ≠ 125 := by simpa using hr
      simp [Ne.symm this, eSingleClose]
  | loneOpen lit hl =>
    obtain ⟨h1, h2⟩ := tw_app (fun c => !isBrace c) lit 123 [] (plain lit hl) rfl
    have h3 : (lit ++ [123]).isEmpty = false := by simp
    simp only [markupNextSt, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl
  | field lit t f rest hl hne hr h =>
    obtain ⟨n, t, rfl⟩ : ∃ n u, t = n :: u := by cases t with | nil => exact absurd rfl hne | cons n u => exact ⟨n, u, rfl⟩
    have : n ≠ 123 := by simpa using hr
    rw [markupSt_brace lit 123 n t hl (.inl rfl), fieldIs_parse h]
    simp [Ne.symm this]
  | fieldErr lit t e rest hl hne hr h =>
    obtain ⟨n, t, rfl⟩ : ∃ n u, t = n :: u := by cases t with | nil => exact absurd rfl hne | cons n u => exact ⟨n, u, rfl⟩
    have : n ≠ 123 := by simpa using hr
    rw [markupSt_brace lit 123 n t hl (.inl rfl), fieldIs_parse h]
    simp [Ne.symm this]

theorem markupNextBody_proven : MarkupNextBody := by
  refine ⟨fun s => ⟨markupIs_total s, fun _ _ h => markupIs_next h⟩, fun s => ?_⟩
  unfold markupNext markupNextSt
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rcases s.dropWhile (fun c => !isBrace c) with _ | ⟨c, _ | ⟨n, r⟩⟩
    · rfl
    · simp only; split <;> rfl
    · simp only
      split
      · rfl
      · split
        · rfl
        · rcases parseField (n :: r) with e | ⟨f, rest⟩ <;> rfl

/-! ## Nothing else satisfies the statements -/

theorem ParseFieldIs.unique {f} (h : ParseFieldIs f) (t : Str) : f t = parseFieldSt t := by
  obtain ⟨r, rest, hr⟩ := (h t).1
  rw [(h t).2 r rest hr, fieldIs_parse hr]

theorem MarkupNextIs.unique {f} (h : MarkupNextIs f) (s : Str) : f s = markupNextSt s := by
  obtain ⟨r, rest, hr⟩ := (h s).1
  rw [(h s).2 r rest hr, markupIs_next hr]

/-- `field_name_split` is fixed at every state whose number is below `INT_MAX`. -/
theorem FieldNameSplitIs.unique {f} (h : FieldNameSplitIs f) (s : Str) (st : FSt) (hn : st.n < anMax) :
    f s st = fieldNameSplit s st := by
  obtain ⟨g, ts, hg, hts, rfl⟩ := h.1 s
  obtain ⟨a1, a2, a3⟩ := h.2 g ts st hg hts
  obtain ⟨b1, b2, b3⟩ := fieldNameSplitBody_proven.2 g ts st hg hts
  rcases ho : firstOutcome g with e | k | n
  · rw [a1 e ho, b1 e ho]
  · by_cases ha : st.an = .auto
    · rw [(a2 k ho).1 ha, (b2 k ho).1 ha]
    · rw [(a2 k ho).2 ha, (b2 k ho).2 ha]
  · obtain ⟨c1, c2, c3⟩ := a3 n ho
    obtain ⟨d1, d2, d3⟩ := b3 n ho
    by_cases hg0 : g = []
    · by_cases ha : st.an = .manual
      · rw [c1 hg0 ha, d1 hg0 ha]
      · rw [c2 hg0 ha hn, d2 hg0 ha hn]
    · rw [c3 hg0, d3 hg0]

end PyLean.UnicodeObj
