import PyLean.PyGrammar.Check.Props
import PyLean.UnicodeObj.FormatParseDoc
import PyLean.UnicodeObj.ObjectFromFormatProps

/-!
The `'...' % (a, b)` fold of `fold_binop` (`Python/ast_preprocess.c:170-393`) against the run-time
`str.__mod__`, `PyUnicode_Format` (`Objects/unicode_format.c`, modelled as
`UnicodeObj.pyUnicodeFormat`).

When the fold happens, the `JoinedStr` it builds, evaluated the way the compiler and the
interpreter evaluate an f-string (`evalJoined`), gives what `fmt % (a, b)` gives, for every format
and every tuple of built-in values (`int`, `bool`, `float`, `str`, `None`): the same text or the
same exception. The run time's writer limit (`MemoryError` past 2**47 characters, a stated limit of
the machine in `UnicodeObj`) is not modelled on the f-string side, so a run-time `MemoryError` is
set aside.

The parts are twin statements of their own: `simple_format_arg_parse` reads a conversion as
`unicode_format_arg_parse` does (`parse_agree`), `parse_literal` gives the text the run-time loop
writes up to the next lone `%` (`lit_agree`), and the format spec `parse_format` writes makes
`str.__format__` pad and cut as `unicode_format_arg_output` does (`output_agree`).
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-! ### Results equal up to the run-time writer's `MemoryError` -/

/-- `a` is `b`, or `a` is the run-time writer's `MemoryError`. -/
def Agree {α : Type} (a b : Py α) : Prop := a = b ∨ a = .error UnicodeObj.writerNoMemory

theorem Agree.refl {α : Type} (a : Py α) : Agree a a := .inl rfl

theorem Agree.mem {α : Type} (b : Py α) : Agree (.error UnicodeObj.writerNoMemory) b := .inr rfl

theorem Agree.trans {α : Type} {a b c : Py α} (h1 : Agree a b) (h2 : Agree b c) : Agree a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact .inr h1

theorem Agree.bind {α β : Type} {a b : Py α} {f g : α → Py β} (h : Agree a b)
    (hf : ∀ x, Agree (f x) (g x)) : Agree (a >>= f) (b >>= g) := by
  rcases h with rfl | h
  · cases a with
    | error e => exact .inl rfl
    | ok x => exact hf x
  · subst h
    exact .inr rfl

/-! ### `simple_format_arg_parse` reads as `unicode_format_arg_parse` -/

theorem flags_agree : ∀ (s : List Nat) (fuel : Nat) (a : UnicodeObj.FArg) (ctx : UnicodeObj.FCtx)
    (lj : Bool) (c : Nat) (r : List Nat), s.length < fuel →
    flagsLoop s a.flags.ljust = some (lj, c, r) →
    ∃ fl : UnicodeObj.FFlags, fl.ljust = lj ∧
      UnicodeObj.parseFlagsLoop fuel ⟨a, s, false, ctx⟩ = ⟨{ a with ch := c, flags := fl }, r, false, ctx⟩
  | [], _, _, _, _, _, _, _, h => by simp [flagsLoop] at h
  | _ :: _, 0, _, _, _, _, _, hl, _ => by simp at hl
  | c0 :: t, fuel + 1, a, ctx, lj, c, r, hl, h => by
    have hl' : t.length < fuel := by simp at hl; omega
    unfold flagsLoop at h
    rw [UnicodeObj.parseFlagsLoop]
    simp only [UnicodeObj.FParse.next, Bool.false_eq_true, ↓reduceIte]
    by_cases h45 : c0 = 45
    · subst h45
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact flags_agree t fuel { a with ch := 45, flags := { a.flags with ljust := true } } ctx lj c r hl' h
    have n45 : (c0 == 45) = false := by simp [h45]
    simp only [n45, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h43 : c0 = 43
    · subst h43
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at h ⊢
      exact flags_agree t fuel { a with ch := 43, flags := { a.flags with sign := true } } ctx lj c r hl' h
    have n43 : (c0 == 43) = false := by simp [h43]
    simp only [n43, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h32 : c0 = 32
    · subst h32
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at h ⊢
      exact flags_agree t fuel { a with ch := 32, flags := { a.flags with blank := true } } ctx lj c r hl' h
    have n32 : (c0 == 32) = false := by simp [h32]
    simp only [n32, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h35 : c0 = 35
    · subst h35
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at h ⊢
      exact flags_agree t fuel { a with ch := 35, flags := { a.flags with alt := true } } ctx lj c r hl' h
    have n35 : (c0 == 35) = false := by simp [h35]
    simp only [n35, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h48 : c0 = 48
    · subst h48
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact flags_agree t fuel { a with ch := 48, flags := { a.flags with zero := true } } ctx lj c r hl' h
    have n48 : (c0 == 48) = false := by simp [h48]
    simp only [n48, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a.flags, rfl, rfl⟩

theorem flags_len : ∀ (s : List Nat) (lj lj' : Bool) (c : Nat) (r : List Nat),
    flagsLoop s lj = some (lj', c, r) → r.length < s.length ∧ c ≠ 45 ∧ c ≠ 43 ∧ c ≠ 32 ∧ c ≠ 35 ∧ c ≠ 48
  | [], _, _, _, _, h => by simp [flagsLoop] at h
  | c0 :: t, lj, lj', c, r, h => by
    unfold flagsLoop at h
    split at h
    · have := flags_len t _ _ _ _ h; exact ⟨by simp; omega, this.2⟩
    · split at h
      · have := flags_len t _ _ _ _ h; exact ⟨by simp; omega, this.2⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp_all)

/-- The digit bound of `MAXDIGITS`: `d` digits read so far, value `v`. -/
def DigBound (v d : Nat) : Prop := (d = 0 ∧ v = 0) ∨ (d = 1 ∧ v < 10) ∨ (d = 2 ∧ v < 100)

theorem digits_facts : ∀ (F c : Nat) (r : List Nat) (v d w c' : Nat) (r' : List Nat),
    isD c = true → DigBound v d → digitsLoop c r v d F = some (w, c', r') →
    r'.length < r.length + 1 ∧ v * 10 + (c - 48) ≤ w ∧ w < 100 ∧ isD c' = false
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [digitsLoop] at h
  | F + 1, c, r, v, d, w, c', r', hc, hb, h => by
    unfold digitsLoop at h
    rw [if_pos hc] at h
    cases r with
    | nil => simp at h
    | cons c2 r2 =>
      simp only at h
      split at h
      · simp at h
      · rename_i hd
        have hc48 : 48 ≤ c ∧ c ≤ 57 := by simpa [isD] using hc
        by_cases hc2 : isD c2 = true
        · have hb' : DigBound (v * 10 + (c - 48)) (d + 1) := by
            unfold DigBound at hb ⊢; omega
          have := digits_facts F c2 r2 _ _ w c' r' hc2 hb' h
          simp only [List.length_cons]
          have hc248 : 48 ≤ c2 ∧ c2 ≤ 57 := by simpa [isD] using hc2
          exact ⟨by omega, by omega, this.2.2.1, this.2.2.2⟩
        · cases F with
          | zero => simp [digitsLoop] at h
          | succ F =>
            unfold digitsLoop at h
            rw [if_neg hc2] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            unfold DigBound at hb
            simp only [List.length_cons]
            refine ⟨by omega, by omega, by omega, by simpa using hc2⟩

theorem digits_agree : ∀ (F c : Nat) (r : List Nat) (v d : Nat) (F' : Nat) (a : UnicodeObj.FArg)
    (ctx : UnicodeObj.FCtx) (L : Int) (msg : String) (w c' : Nat) (r' : List Nat),
    isD c = true → r.length < F' → 2 ^ 31 - 1 ≤ L → DigBound v d →
    digitsLoop c r v d F = some (w, c', r') →
    UnicodeObj.digitsLoop L msg F' ((v : Int) * 10 + ((c : Int) - 48)) ⟨a, r, false, ctx⟩ =
      .ok ((w : Int), ⟨{ a with ch := c' }, r', false, ctx⟩)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [digitsLoop] at h
  | F + 1, c, r, v, d, F', a, ctx, L, msg, w, c', r', hc, hl, hL, hb, h => by
    have hc48 : 48 ≤ c ∧ c ≤ 57 := by simpa [isD] using hc
    have h0 := h
    unfold digitsLoop at h
    rw [if_pos hc] at h
    cases r with
    | nil => simp at h
    | cons c2 r2 =>
      simp only at h
      split at h
      · simp at h
      · cases F' with
        | zero => simp at hl
        | succ F'' =>
          have hl' : r2.length < F'' := by simp at hl; omega
          rw [UnicodeObj.digitsLoop]
          simp only [UnicodeObj.FParse.next, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : isD c2 = true
          · have hd2 : UnicodeObj.isAsciiDigit c2 = true := hc2
            have hc248 : 48 ≤ c2 ∧ c2 ≤ 57 := by simpa [isD] using hc2
            have hb' : DigBound (v * 10 + (c - 48)) (d + 1) := by
              unfold DigBound at hb ⊢; omega
            have hno : ¬ ((v : Int) * 10 + ((c : Int) - 48) > (L - ((c2 : Int) - 48)) / 10) := by
              unfold DigBound at hb; omega
            simp only [hd2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hno]
            have ih := digits_agree F c2 r2 (v * 10 + (c - 48)) (d + 1) F'' { a with ch := c2 } ctx L msg
              w c' r' hc2 hl' hL hb' h
            have e : (((v * 10 + (c - 48) : Nat)) : Int) = (v : Int) * 10 + ((c : Int) - 48) := by omega
            rw [e] at ih
            exact ih
          · have hd2 : UnicodeObj.isAsciiDigit c2 = false := by
              have : isD c2 = false := by simpa using hc2
              exact this
            simp only [hd2, Bool.not_false, ↓reduceIte]
            cases F with
            | zero => simp [digitsLoop] at h
            | succ F =>
              unfold digitsLoop at h
              rw [if_neg hc2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have e : (((v * 10 + (c - 48) : Nat)) : Int) = (v : Int) * 10 + ((c : Int) - 48) := by omega
              rw [e]

theorem width_agree (ch1 : Nat) (rest1 : List Nat) (a : UnicodeObj.FArg) (ctx : UnicodeObj.FCtx)
    (fuel : Nat) (wv : Int) (ch2 : Nat) (rest2 : List Nat) (ha : a.ch = ch1) (hw : a.width = -1)
    (h42 : ch1 ≠ 42) (hl : rest1.length < fuel) (h : widthPart ch1 rest1 = some (wv, ch2, rest2)) :
    UnicodeObj.parseWidthArg fuel ⟨a, rest1, false, ctx⟩ =
      .ok ⟨{ a with ch := ch2, width := wv }, rest2, false, ctx⟩ := by
  unfold widthPart at h
  unfold UnicodeObj.parseWidthArg
  have n42 : (a.ch == 42) = false := by simp [ha, h42]
  simp only [n42, Bool.false_eq_true, ↓reduceIte]
  by_cases hd : isD ch1 = true
  · rw [if_pos hd] at h
    cases hdl : digitsLoop ch1 rest1 0 0 5 with
    | none => rw [hdl] at h; simp at h
    | some t =>
      obtain ⟨v, c, r⟩ := t
      rw [hdl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hda : UnicodeObj.isAsciiDigit a.ch = true := by rw [ha]; exact hd
      simp only [hda, ↓reduceIte]
      have := digits_agree 5 ch1 rest1 0 0 fuel a ctx ssizeMax
        s!"width too big at position {a.fmtstart}" v c r hd hl (by unfold ssizeMax; omega)
        (Or.inl ⟨rfl, rfl⟩) hdl
      simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add] at this
      rw [ha, this]
      rfl
  · rw [if_neg hd] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hda : UnicodeObj.isAsciiDigit a.ch = false := by
      rw [ha]; have : isD ch1 = false := by simpa using hd
      exact this
    simp only [hda, Bool.false_eq_true, ↓reduceIte]
    cases a
    simp_all

theorem prec_agree (ch2 : Nat) (rest2 : List Nat) (a : UnicodeObj.FArg) (ctx : UnicodeObj.FCtx)
    (fuel : Nat) (pv : Int) (ch3 : Nat) (rest3 : List Nat) (ha : a.ch = ch2) (hp : a.prec = -1)
    (h42 : ch3 ≠ 42) (hl : rest2.length < fuel) (h : precPart ch2 rest2 = some (pv, ch3, rest3)) :
    UnicodeObj.parsePrecArg fuel ⟨a, rest2, false, ctx⟩ =
      .ok ⟨{ a with ch := ch3, prec := pv }, rest3, false, ctx⟩ := by
  unfold precPart at h
  unfold UnicodeObj.parsePrecArg
  by_cases h46 : ch2 = 46
  · subst h46
    have e : (a.ch != 46) = false := by simp [ha]
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    simp only [beq_self_eq_true, ↓reduceIte] at h
    cases rest2 with
    | nil => simp at h
    | cons c r =>
      simp only at h
      dsimp only [UnicodeObj.FParse.next]
      by_cases hd : isD c = true
      · rw [if_pos hd] at h
        cases hdl : digitsLoop c r 0 0 5 with
        | none => rw [hdl] at h; simp at h
        | some t =>
          obtain ⟨v, c', r'⟩ := t
          rw [hdl] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hc : c ≠ 42 := by intro e; subst e; simp [isD] at hd
          have n42 : (c == 42) = false := by simp [hc]
          have hda : UnicodeObj.isAsciiDigit c = true := hd
          simp only [n42, Bool.false_eq_true, ↓reduceIte, hda]
          have := digits_agree 5 c r 0 0 fuel { a with prec := 0, ch := c } ctx (2 ^ 31 - 1)
            s!"precision too big at position {a.fmtstart}" v c' r' hd
            (by simp at hl; omega) (by omega) (Or.inl ⟨rfl, rfl⟩) hdl
          simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add] at this
          rw [this]
          rfl
      · rw [if_neg hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have n42 : (c == 42) = false := by simp [h42]
        have hda : UnicodeObj.isAsciiDigit c = false := by
          have : isD c = false := by simpa using hd
          exact this
        simp only [n42, Bool.false_eq_true, ↓reduceIte, hda]
  · have e : (a.ch != 46) = true := by simp [ha, h46]
    simp only [e, ↓reduceIte]
    have n46 : (ch2 == 46) = false := by simp [h46]
    simp only [n46, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases a
    simp_all

theorem widthPart_facts (c : Nat) (r : List Nat) (w : Int) (c2 : Nat) (r2 : List Nat)
    (h : widthPart c r = some (w, c2, r2)) :
    r2.length ≤ r.length ∧ ((isD c = true ∧ (c : Int) - 48 ≤ w ∧ w < 100) ∨
      (isD c = false ∧ w = -1 ∧ c2 = c ∧ r2 = r)) := by
  unfold widthPart at h
  by_cases hd : isD c = true
  · rw [if_pos hd] at h
    cases hdl : digitsLoop c r 0 0 5 with
    | none => rw [hdl] at h; simp at h
    | some t =>
      obtain ⟨v, c', r'⟩ := t
      rw [hdl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := digits_facts 5 c r 0 0 v c' r' hd (Or.inl ⟨rfl, rfl⟩) hdl
      have hc : 48 ≤ c := by simp [isD] at hd; omega
      exact ⟨by omega, .inl ⟨hd, by omega, by omega⟩⟩
  · rw [if_neg hd] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, .inr ⟨by simpa using hd, rfl, rfl, rfl⟩⟩

theorem precPart_facts (c : Nat) (r : List Nat) (p : Int) (c3 : Nat) (r3 : List Nat)
    (h : precPart c r = some (p, c3, r3)) :
    r3.length ≤ r.length ∧ ((c = 46 ∧ 0 ≤ p ∧ p < 100) ∨ (c ≠ 46 ∧ p = -1 ∧ c3 = c ∧ r3 = r)) := by
  unfold precPart at h
  by_cases h46 : c = 46
  · subst h46
    simp only [beq_self_eq_true, ↓reduceIte] at h
    cases r with
    | nil => simp at h
    | cons c' r' =>
      simp only at h
      by_cases hd : isD c' = true
      · rw [if_pos hd] at h
        cases hdl : digitsLoop c' r' 0 0 5 with
        | none => rw [hdl] at h; simp at h
        | some t =>
          obtain ⟨v, c'', r''⟩ := t
          rw [hdl] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := digits_facts 5 c' r' 0 0 v c'' r'' hd (Or.inl ⟨rfl, rfl⟩) hdl
          exact ⟨by simp; omega, .inl ⟨rfl, by omega, by omega⟩⟩
      · rw [if_neg hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, .inl ⟨rfl, by omega, by omega⟩⟩
  · have n46 : (c == 46) = false := by simp [h46]
    simp only [n46, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, .inr ⟨h46, rfl, rfl, rfl⟩⟩

theorem flags_first : ∀ (c0 : Nat) (t : List Nat) (lj lj' : Bool) (c : Nat) (r : List Nat),
    flagsLoop (c0 :: t) lj = some (lj', c, r) →
    c0 = c ∨ c0 = 45 ∨ c0 = 43 ∨ c0 = 32 ∨ c0 = 35 ∨ c0 = 48 := by
  intro c0 t lj lj' c r h
  unfold flagsLoop at h
  split at h
  · rename_i h1; simp at h1; omega
  · split at h
    · rename_i h1 h2; simp at h2; omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact .inl h.2.1

/-- What `simple_format_arg_parse` can return: a width of 1 to 99 (a leading `0` is a flag) or
none, a precision of 0 to 99 or none, and it reads at least one character. -/
theorem simple_facts (s : List Nat) (spec : Nat) (lj : Bool) (w pr : Int) (r : List Nat)
    (h : simpleFormatArgParse s = some (spec, lj, w, pr, r)) :
    (w = -1 ∨ (1 ≤ w ∧ w < 100)) ∧ (pr = -1 ∨ (0 ≤ pr ∧ pr < 100)) ∧ r.length < s.length := by
  unfold simpleFormatArgParse at h
  cases hf : flagsLoop s false with
  | none => rw [hf] at h; simp at h
  | some t =>
    obtain ⟨lj1, ch1, rest1⟩ := t
    rw [hf] at h
    simp only at h
    cases hw : widthPart ch1 rest1 with
    | none => rw [hw] at h; simp at h
    | some t2 =>
      obtain ⟨wv, ch2, rest2⟩ := t2
      rw [hw] at h
      simp only at h
      cases hp : precPart ch2 rest2 with
      | none => rw [hp] at h; simp at h
      | some t3 =>
        obtain ⟨pv, ch3, rest3⟩ := t3
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        have h1 := flags_len s false lj1 ch1 rest1 hf
        have h2 := widthPart_facts ch1 rest1 wv ch2 rest2 hw
        have h3 := precPart_facts ch2 rest2 pv ch3 rest3 hp
        refine ⟨?_, ?_, by omega⟩
        · rcases h2.2 with ⟨_, h4, h5⟩ | ⟨_, h4, _⟩
          · rename_i hx
            have : 48 ≤ ch1 ∧ ch1 ≤ 57 := by simpa [isD] using hx
            exact .inr ⟨by omega, h5⟩
          · exact .inl h4
        · rcases h3.2 with ⟨_, h4, h5⟩ | ⟨_, h4, _⟩
          · exact .inr ⟨h4, h5⟩
          · exact .inl h4

theorem parse_agree (s : List Nat) (spec : Nat) (lj : Bool) (w pr : Int) (r : List Nat)
    (h : simpleFormatArgParse s = some (spec, lj, w, pr, r))
    (hs : spec = 115 ∨ spec = 114 ∨ spec = 97) (ctx : UnicodeObj.FCtx) (hctx : ctx.arglen ≥ 0)
    (start : Nat) :
    ∃ fl : UnicodeObj.FFlags, fl.ljust = lj ∧
      UnicodeObj.formatArgParse ⟨{ ch := s.headD 0, fmtstart := start }, s, false, ctx⟩ =
        .ok ⟨{ ch := spec, flags := fl, width := w, prec := pr, fmtstart := start }, r, false, ctx⟩ := by
  unfold simpleFormatArgParse at h
  cases hf : flagsLoop s false with
  | none => rw [hf] at h; simp at h
  | some t =>
    obtain ⟨lj1, ch1, rest1⟩ := t
    rw [hf] at h
    simp only at h
    cases hw : widthPart ch1 rest1 with
    | none => rw [hw] at h; simp at h
    | some t2 =>
      obtain ⟨wv, ch2, rest2⟩ := t2
      rw [hw] at h
      simp only at h
      cases hp : precPart ch2 rest2 with
      | none => rw [hp] at h; simp at h
      | some t3 =>
        obtain ⟨pv, ch3, rest3⟩ := t3
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        have h1 := flags_len s false lj1 ch1 rest1 hf
        have h2 := widthPart_facts ch1 rest1 wv ch2 rest2 hw
        have h3 := precPart_facts ch2 rest2 pv ch3 rest3 hp
        -- the conversion character is never `(` or `*`, nor anything the flags, width and
        -- precision read past
        have hs' : ch3 ≠ 40 ∧ ch3 ≠ 42 ∧ ch3 ≠ 104 ∧ ch3 ≠ 108 ∧ ch3 ≠ 76 := by omega
        have hc1 : ch1 ≠ 40 ∧ ch1 ≠ 42 := by
          constructor <;> intro e <;> subst e
          · rcases h2.2 with ⟨hd, _⟩ | ⟨_, _, rfl, rfl⟩
            · simp [isD] at hd
            · rcases h3.2 with ⟨e, _⟩ | ⟨_, _, rfl, _⟩
              · simp at e
              · exact hs'.1 rfl
          · rcases h2.2 with ⟨hd, _⟩ | ⟨_, _, rfl, rfl⟩
            · simp [isD] at hd
            · rcases h3.2 with ⟨e, _⟩ | ⟨_, _, rfl, _⟩
              · simp at e
              · exact hs'.2.1 rfl
        have hhead : s.headD 0 ≠ 40 := by
          cases s with
          | nil => simp [flagsLoop] at hf
          | cons c0 t =>
            have := flags_first c0 t false lj1 ch1 rest1 hf
            simp only [List.headD_cons]
            omega
        obtain ⟨fl, hfl, hF⟩ := flags_agree s (s.length + 1) { ch := s.headD 0, fmtstart := start } ctx
          lj1 ch1 rest1 (by omega) hf
        refine ⟨fl, hfl, ?_⟩
        unfold UnicodeObj.formatArgParse
        have hK : UnicodeObj.parseKey (s.length + 1) start
            ⟨{ ch := s.headD 0, fmtstart := start }, s, false, ctx⟩ =
            .ok ⟨{ ch := s.headD 0, fmtstart := start }, s, false, ctx⟩ := by
          unfold UnicodeObj.parseKey
          have n40 : (s.headD 0 == 40) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; exact hhead
          have hn : ¬ ctx.arglen < -1 := by omega
          simp only [n40, Bool.false_eq_true, ↓reduceIte, hn]
        simp only [hK, bind, Except.bind]
        rw [hF]
        rw [width_agree ch1 rest1 _ ctx _ wv ch2 rest2 rfl rfl hc1.2 (by omega) hw]
        dsimp only
        rw [prec_agree ch2 rest2 _ ctx _ pv ch3 rest3 rfl rfl hs'.2.1 (by omega) hp]
        dsimp only
        unfold UnicodeObj.parseEnd
        have e1 : (ch3 == 104 || ch3 == 108 || ch3 == 76) = false := by simp; omega
        simp only [Bool.not_false, e1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### The format spec `parse_format` writes, read by `str.__format__` -/

/-- The decimal digits of `n < 100`, as `toString` writes them. -/
def decD (n : Nat) : List Nat := if n < 10 then [48 + n] else [48 + n / 10, 48 + n % 10]

theorem toString_decD : ∀ n : Nat, n < 100 →
    (toString (n : Int)).toList.map Char.toNat = decD n := by
  decide +kernel

theorem tdd : ∀ c : Nat, c < 10 → UnicodeObj.toDecimalDigit (48 + c) = c := by
  decide +kernel

theorem decD_facts (n : Nat) (hn : n < 100) :
    (∀ c ∈ decD n, 0 ≤ UnicodeObj.toDecimalDigit c) ∧ UnicodeObj.decVal (decD n) 0 = n ∧
      (1 ≤ n → (decD n).head? ≠ some 48) ∧ decD n ≠ [] := by
  unfold decD
  split
  · rename_i h
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro c hc; simp at hc; subst hc; rw [tdd n h]; omega
    · simp [UnicodeObj.decVal, tdd n h]
    · intro h1; simp; omega
  · rename_i h
    have h1 : n / 10 < 10 := by omega
    have h2 : n % 10 < 10 := Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro c hc; simp at hc
      rcases hc with rfl | rfl
      · rw [tdd _ h1]; omega
      · rw [tdd _ h2]; omega
    · simp only [UnicodeObj.decVal, tdd _ h1, tdd _ h2]; omega
    · intro _; simp; omega

/-- The spec fields of what `parse_format` writes (`Python/ast_preprocess.c:284-308`): `>` when
the width is positive and `-` was not given, the width, `.` and the precision. -/
def specFields (lj : Bool) (w p : Int) : UnicodeObj.SpecFields where
  fill := none
  align := if !lj && decide (w > 0) then some 62 else none
  sign := none
  z := false
  alt := false
  zero := false
  width := if w ≥ 0 then decD w.toNat else []
  grouping := []
  precision := if p ≥ 0 then some (decD p.toNat, []) else none
  tail := []

/-- The spec text `parse_format` builds, as characters. -/
def specText (lj : Bool) (w p : Int) : String :=
  let s := if !lj && w > 0 then ">" else ""
  let s := if w ≥ 0 then s ++ toString w else s
  if p ≥ 0 then s ++ "." ++ toString p else s

theorem toString_nonneg (w : Int) (h0 : 0 ≤ w) (h1 : w < 100) :
    (toString w).toList.map Char.toNat = decD w.toNat := by
  have := toString_decD w.toNat (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

theorem repr_nonneg (w : Int) (h0 : 0 ≤ w) (h1 : w < 100) :
    (w.repr).toList.map Char.toNat = decD w.toNat := toString_nonneg w h0 h1

theorem specText_render (lj : Bool) (w p : Int) (hw : w = -1 ∨ (1 ≤ w ∧ w < 100))
    (hp : p = -1 ∨ (0 ≤ p ∧ p < 100)) :
    (specText lj w p).toList.map Char.toNat = UnicodeObj.renderSpec (specFields lj w p) := by
  unfold specText UnicodeObj.renderSpec specFields
  rcases hw with rfl | ⟨hw1, hw2⟩ <;> rcases hp with rfl | ⟨hp1, hp2⟩
  · simp
  · simp [repr_nonneg p hp1 hp2, hp1]
  · cases lj <;> simp [repr_nonneg w (by omega) hw2, show 0 ≤ w by omega, show 0 < w by omega]
  · cases lj <;> simp [repr_nonneg w (by omega) hw2, repr_nonneg p hp1 hp2, hp1,
      show 0 ≤ w by omega, show 0 < w by omega]

theorem specFields_wf (lj : Bool) (w p : Int) (hw : w = -1 ∨ (1 ≤ w ∧ w < 100))
    (hp : p = -1 ∨ (0 ≤ p ∧ p < 100)) : (specFields lj w p).WF where
  fill := by simp [specFields]
  align := by
    intro a ha; simp only [specFields] at ha; split at ha
    · cases ha; omega
    · cases ha
  sign := by simp [specFields]
  width := by
    intro c hc; simp only [specFields] at hc; split at hc
    · exact (decD_facts w.toNat (by omega)).1 c hc
    · cases hc
  zero := by
    intro _ _; simp only [specFields]; split
    · exact (decD_facts w.toNat (by omega)).2.2.1 (by omega)
    · simp
  grouping := .inl rfl
  doubled := by simp [specFields]
  precision := by
    intro q g hq; simp only [specFields] at hq; split at hq
    · cases hq; exact ⟨(decD_facts p.toNat (by omega)).1, .inl rfl⟩
    · cases hq
  tail := by simp [specFields]

theorem optDigits_decD (n : Int) (h0 : 0 ≤ n) (h1 : n < 100) :
    UnicodeObj.optDigits (decD n.toNat) = .ok n := by
  have hf := decD_facts n.toNat (by omega)
  unfold UnicodeObj.optDigits UnicodeObj.specDigitsValue
  rw [if_neg hf.2.2.2, hf.2.1]
  rw [if_pos (by unfold ssizeMax; omega)]
  simp [Int.toNat_of_nonneg h0]

/-- `str.__format__` reads the spec `parse_format` writes as its width, precision and
alignment. -/
theorem parse_spec (lj : Bool) (w p : Int) (hw : w = -1 ∨ (1 ≤ w ∧ w < 100))
    (hp : p = -1 ∨ (0 ≤ p ∧ p < 100)) :
    UnicodeObj.parseFormatSpec "str" ((specText lj w p).toList.map Char.toNat) 115 60 =
      .ok { fillChar := 32, align := if !lj && decide (w > 0) then 62 else 60, width := w,
            precision := p, type := 115 } := by
  rw [specText_render lj w p hw hp, UnicodeObj.parseDoc_proven _ _ _ _ (specFields_wf lj w p hw hp)]
  unfold UnicodeObj.docParse
  have hW : UnicodeObj.optDigits (UnicodeObj.widthDigits (specFields lj w p)) = .ok w := by
    unfold UnicodeObj.widthDigits specFields
    rcases hw with rfl | ⟨h1, h2⟩
    · simp [UnicodeObj.optDigits]
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
        show w ≥ 0 by omega]
      exact optDigits_decD w (by omega) h2
  have hP : UnicodeObj.precisionValue (specFields lj w p).precision = .ok (p, 0) := by
    unfold specFields
    rcases hp with rfl | ⟨h1, h2⟩
    · simp [UnicodeObj.precisionValue]
    · simp only [show p ≥ 0 by omega, ↓reduceIte, UnicodeObj.precisionValue]
      rw [optDigits_decD p h1 h2]
      simp [UnicodeObj.groupingValue, bind, Except.bind, pure, Except.pure,
        (decD_facts p.toNat (by omega)).2.2.2]
  simp only [hW, hP, bind, Except.bind]
  simp only [specFields, UnicodeObj.groupingValue, UnicodeObj.dblOf, pure, Except.pure]
  cases lj <;> by_cases hw0 : w > 0 <;> simp [hw0, UnicodeObj.LT_NO_LOCALE]

/-- `%`'s padding of a string and `str.__format__`'s, for the specs both take: the text cut to
the precision, then padded with spaces to the width, on the right with `-`. -/
def pctPad (lj : Bool) (w p : Int) (s : List Nat) : List Nat :=
  let c := if 0 ≤ p ∧ (s.length : Int) > p then s.take p.toNat else s
  if (c.length : Int) < w then
    if lj then c ++ List.replicate (w - c.length).toNat 32
    else List.replicate (w - c.length).toNat 32 ++ c
  else c

theorem output_pad (arg : UnicodeObj.FArg) (s : List Nat)
    (hc : arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97) (hw : arg.width = -1 ∨ 0 ≤ arg.width)
    (hp : arg.prec = -1 ∨ 0 ≤ arg.prec) :
    UnicodeObj.formatArgOutput arg false s = pctPad arg.flags.ljust arg.width arg.prec s := by
  obtain ⟨ch, ⟨lj, sg, bl, al, zr⟩, w, p, sign, fs, key⟩ := arg
  simp only at hc hw hp ⊢
  have hstr : (ch == 115 || ch == 114 || ch == 97) = true := by
    rcases hc with rfl | rfl | rfl <;> rfl
  have halt : (ch == 120 || ch == 88 || ch == 111) = false := by
    rcases hc with rfl | rfl | rfl <;> rfl
  unfold UnicodeObj.formatArgOutput UnicodeObj.formatArgTail pctPad
  simp only [hstr, halt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    List.nil_append, List.drop_zero, List.replicate_zero, List.append_nil, true_and]
  by_cases hfast : (w == -1 ∨ w ≤ (s.length : Int)) ∧ (p == -1 ∨ p ≥ (s.length : Int)) ∧
      (!sg) = true ∧ (!bl) = true
  · rw [if_pos hfast]
    obtain ⟨h1, h2, -⟩ := hfast
    have hp' : ¬ (0 ≤ p ∧ (s.length : Int) > p) := by
      simp only [beq_iff_eq] at h2; omega
    rw [if_neg hp']
    have hw' : ¬ ((s.length : Int) < w) := by simp only [beq_iff_eq] at h1; omega
    rw [if_neg hw']
  · rw [if_neg hfast]
    by_cases ht : 0 ≤ p ∧ (s.length : Int) > p
    · have ht' : p ≥ 0 ∧ (s.length : Int) > p := ⟨ht.1, ht.2⟩
      simp only [ht', and_self, ↓reduceIte, ht]
      have hl : ((s.take p.toNat).length : Int) = p := by
        simp only [List.length_take]; omega
      rw [hl]
      cases lj <;> by_cases h1 : p < w <;> by_cases h2 : w < p <;>
        simp [h1, h2, Int.lt_irrefl] <;> omega
    · have ht' : ¬ (p ≥ 0 ∧ (s.length : Int) > p) := ht
      simp only [ht', ↓reduceIte, ht]
      cases lj <;> by_cases h1 : (s.length : Int) < w <;> by_cases h2 : w < (s.length : Int) <;>
        simp [h1, h2, Int.lt_irrefl] <;> omega

theorem internal_pad (s : List Nat) (lj : Bool) (w p : Int) (hw : w = -1 ∨ 1 ≤ w)
    (hp : p = -1 ∨ 0 ≤ p) :
    UnicodeObj.formatStringInternal s
      { fillChar := 32, align := if !lj && decide (w > 0) then 62 else 60, width := w,
        precision := p, type := 115 } = .ok (pctPad lj w p s) := by
  unfold UnicodeObj.formatStringInternal pctPad
  have ha : ((if !lj && decide (w > 0) then 62 else 60 : Nat) == 61) = false := by
    split <;> rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ha]
  by_cases hfast : (w == -1 ∨ w ≤ (s.length : Int)) ∧ (p == -1 ∨ p ≥ (s.length : Int))
  · rw [if_pos hfast]
    obtain ⟨h1, h2⟩ := hfast
    have hp' : ¬ (0 ≤ p ∧ (s.length : Int) > p) := by simp only [beq_iff_eq] at h2; omega
    have hw' : ¬ ((s.length : Int) < w) := by simp only [beq_iff_eq] at h1; omega
    rw [if_neg hp', if_neg hw']
  · rw [if_neg hfast]
    unfold UnicodeObj.calcPadding UnicodeObj.fillPadding
    simp only [beq_iff_eq] at hfast
    by_cases ht : 0 ≤ p ∧ (s.length : Int) > p
    · have ht' : p ≥ 0 ∧ (s.length : Nat) ≥ p := ⟨ht.1, by omega⟩
      simp only [ht', and_self, ↓reduceIte, ht]
      have hl : ((s.take p.toNat).length : Int) = p := by simp only [List.length_take]; omega
      have hl' : (s.take p.toNat).length = p.toNat := by simp only [List.length_take]; omega
      rw [hl, hl']
      rcases hw with rfl | hw1
      · cases lj <;> simp <;> omega
      have hw0 : 0 ≤ w := by omega
      have hw2 : w > 0 := by omega
      cases lj <;> by_cases h1 : p < w <;>
        simp [h1, hw0, hw2] <;> by_cases h2 : w < p <;> simp [h2] <;> omega
    · by_cases he : p ≥ 0 ∧ (s.length : Int) ≥ p
      · have he' : p = s.length := by omega
        subst he'
        simp only [ge_iff_le, Int.natCast_nonneg, Int.le_refl, and_self, ↓reduceIte, Int.toNat_natCast,
          List.take_length, ht]
        rcases hw with rfl | hw1
        · cases lj <;> simp <;> omega
        have hw0 : 0 ≤ w := by omega
        have hw2 : w > 0 := by omega
        cases lj <;> by_cases h1 : (s.length : Int) < w <;>
          simp [h1, hw0, hw2] <;> by_cases h2 : w < (s.length : Int) <;> simp [h2] <;> omega
      · have he2 : ¬ (p ≥ 0 ∧ s.length ≥ p) := by omega
        simp only [he2, ↓reduceIte, ht]
        rcases hw with rfl | hw1
        · cases lj <;> simp <;> omega
        have hw0 : 0 ≤ w := by omega
        have hw2 : w > 0 := by omega
        cases lj <;> by_cases h1 : (s.length : Int) < w <;>
          simp [h1, hw0, hw2] <;> by_cases h2 : w < (s.length : Int) <;> simp [h2] <;> omega

/-! ### `parse_literal` writes what the run-time loop writes up to the next lone `%` -/

theorem rdp_cons_ne (c : Nat) (r : List Nat) (h : c ≠ 37) :
    replaceDblPercent (c :: r) = c :: replaceDblPercent r := by
  rw [replaceDblPercent.eq_def]
  split
  · rename_i h1; cases h1; exact absurd rfl h
  · rename_i h1; cases h1; rfl
  · cases ‹c :: r = []›

theorem rdp_append (u v : List Nat) (hu : ∀ c ∈ u, c ≠ 37) :
    replaceDblPercent (u ++ v) = u ++ replaceDblPercent v := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [List.cons_append]
    rw [rdp_cons_ne c _ (hu c (by simp)), ih (fun x hx => hu x (by simp [hx]))]

theorem ls_cons_ne (c : Nat) (r : List Nat) (h : c ≠ 37) :
    literalScan (c :: r) = ((literalScan r).1 + 1, (literalScan r).2) := by
  have : (c != 37) = true := by simp [h]
  rw [literalScan.eq_def]
  simp only [this, ↓reduceIte]

theorem ls_append (u v : List Nat) (hu : ∀ c ∈ u, c ≠ 37) :
    literalScan (u ++ v) = (u.length + (literalScan v).1, (literalScan v).2) := by
  induction u with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append]
    rw [ls_cons_ne c _ (hu c (by simp)), ih (fun x hx => hu x (by simp [hx]))]
    simp only [List.length_cons, Prod.mk.injEq, and_true]; omega

theorem ls_dbl (t : List Nat) :
    literalScan (37 :: 37 :: t) = ((literalScan t).1 + 2, true) := by
  simp [literalScan]

theorem ls_lone (r : List Nat) (h : r.head? ≠ some 37) : literalScan (37 :: r) = (0, false) := by
  cases r with
  | nil => simp [literalScan]
  | cons d r =>
    have hd : d ≠ 37 := by simpa using h
    simp [literalScan, hd]

theorem rdp_noscan : ∀ s : List Nat, (literalScan s).2 = false →
    replaceDblPercent (s.take (literalScan s).1) = s.take (literalScan s).1
  | [], _ => by simp [literalScan, replaceDblPercent]
  | c :: r, h => by
    by_cases hc : c = 37
    · subst hc
      cases r with
      | nil => simp [literalScan, replaceDblPercent]
      | cons d r =>
        by_cases hd : d = 37
        · subst hd; rw [ls_dbl] at h; cases h
        · rw [ls_lone _ (by simpa using hd)]; simp [replaceDblPercent]
    · rw [ls_cons_ne c r hc] at h ⊢
      simp only [List.take_succ_cons]
      rw [rdp_cons_ne c _ hc, rdp_noscan r h]

theorem ls_stop : ∀ s : List Nat, s.drop (literalScan s).1 = [] ∨
    ∃ a, s.drop (literalScan s).1 = 37 :: a ∧ a.head? ≠ some 37
  | [] => by simp [literalScan]
  | c :: r => by
    by_cases hc : c = 37
    · subst hc
      cases r with
      | nil => right; exact ⟨[], by simp [literalScan]⟩
      | cons d r =>
        by_cases hd : d = 37
        · subst hd; rw [ls_dbl]; simpa using ls_stop r
        · right; rw [ls_lone _ (by simpa using hd)]; exact ⟨d :: r, rfl, by simpa using hd⟩
    · rw [ls_cons_ne c r hc]; simpa using ls_stop r

/-- What `parse_literal` gives as the text of its `Constant`, in every case. -/
theorem parseLiteral_text (s : List Nat) :
    parseLiteral s = ((if (literalScan s).1 = 0 then none
      else some (replaceDblPercent (s.take (literalScan s).1))), s.drop (literalScan s).1) := by
  have h2 := rdp_noscan s
  unfold parseLiteral
  rcases hs : literalScan s with ⟨n, hp⟩
  rw [hs] at h2
  simp only at h2 ⊢
  by_cases h0 : n = 0
  · simp [h0]
  · cases hp
    · simp [h0, h2 rfl]
    · simp [h0]

/-- The run-time loop over the literal: the run of `%`-free characters and the `%%` pairs that
`parse_literal` reads, written as `parse_literal`'s text, up to the writer's `MemoryError`. -/
theorem lit_run (L : Nat) : ∀ (k : Nat) (s : List Nat), s.length = k → ∀ (F : Nat)
    (ctx : UnicodeObj.FCtx) (out : List Nat), s.length < F →
    ∃ F', (s.drop (literalScan s).1).length < F' ∧
      Agree (UnicodeObj.formatLoop L F s ctx out)
        (UnicodeObj.formatLoop L F' (s.drop (literalScan s).1) ctx
          (out ++ replaceDblPercent (s.take (literalScan s).1))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro s hk F ctx out hF
  match s, F, hF with
  | [], F, hF => exact ⟨F, by simpa using hF, by simp [literalScan, replaceDblPercent]; exact .refl _⟩
  | c :: t, G + 1, hF =>
    by_cases hc : c = 37
    · subst hc
      cases t with
      | nil =>
        rw [ls_lone [] (by simp)]
        exact ⟨G + 1, by simpa using hF, by simp [replaceDblPercent]; exact .refl _⟩
      | cons d t =>
        by_cases hd : d = 37
        · subst hd
          rw [ls_dbl]
          obtain ⟨F', hF', hA⟩ := ih t.length (by simp at hk; omega) t rfl G ctx (out ++ [37])
            (by simp at hF; omega)
          refine ⟨F', by simpa using hF', ?_⟩
          have e1 : (37 :: 37 :: t).take ((literalScan t).1 + 2) = 37 :: 37 :: t.take (literalScan t).1 := by
            simp
          have e2 : (37 :: 37 :: t).drop ((literalScan t).1 + 2) = t.drop (literalScan t).1 := by
            simp
          rw [e1, e2]
          simp only [replaceDblPercent]
          rw [UnicodeObj.formatLoop]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          unfold UnicodeObj.formatArg UnicodeObj.writeDirect
          simp only [List.headD_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons]
          split
          · exact .mem _
          · simp only [bind, Except.bind, pure, Except.pure]
            simpa [List.append_assoc] using hA
        · rw [ls_lone _ (by simpa using hd)]
          exact ⟨G + 1, by simpa using hF, by simp [replaceDblPercent]; exact .refl _⟩
    · -- a run of characters other than `%`
      have hne : (c != 37) = true := by simp [hc]
      let u := (c :: t).takeWhile (· != 37)
      let v := (c :: t).dropWhile (· != 37)
      have huv : c :: t = u ++ v := List.takeWhile_append_dropWhile.symm
      have hu : ∀ x ∈ u, x ≠ 37 := by
        intro x hx
        have := List.all_eq_true.mp (List.all_takeWhile (p := (· != 37)) (l := c :: t)) x hx
        simpa using this
      have hul : 1 ≤ u.length := by
        simp only [u, List.takeWhile_cons, hne, ↓reduceIte, List.length_cons]; omega
      have hvl : v.length < (c :: t).length := by
        have := congrArg List.length huv; simp only [List.length_append] at this; omega
      obtain ⟨F', hF', hA⟩ := ih v.length (by omega) v rfl G ctx (out ++ u)
        (by simp at hF hvl ⊢; omega)
      have hs := ls_append u v hu
      rw [← huv] at hs
      rw [hs]
      have e1 : (c :: t).take (u.length + (literalScan v).1) = u ++ v.take (literalScan v).1 := by
        rw [huv, List.take_append]; simp [List.take_of_length_le]
      have e2 : (c :: t).drop (u.length + (literalScan v).1) = v.drop (literalScan v).1 := by
        rw [huv, List.drop_append]; simp
      simp only
      rw [e1, e2, rdp_append u _ hu]
      refine ⟨F', hF', ?_⟩
      rw [UnicodeObj.formatLoop]
      simp only [hne, ↓reduceIte]
      split
      · exact .mem _
      · simpa [List.append_assoc] using hA

/-! ### One conversion: `%` against the f-string piece the fold writes -/

/-- The objects whose `str`, `repr` and `ascii` are exact `str`s and whose `format` with a spec is
`str.__format__`: `int`, `bool`, `float`, `str`, `None`. (`FRet.str` holds a `str` or an instance
of a `str` subclass, which the model does not tell apart; a subclass with its own `__format__`
makes the f-string differ, `bugs/pygrammar-check-format-fold-str-subclass.yaml`.) -/
def Builtin : UnicodeObj.FObj → Prop
  | .int _ | .bool _ | .float _ | .str _ | .none => True
  | _ => False

/-- The format spec node `parse_format` writes (`Python/ast_preprocess.c:284-308`). -/
def fsOf (lj : Bool) (w p : Int) : Ast :=
  if (specText lj w p).isEmpty then .null else constAtM1 ((specText lj w p).toList.map Char.toNat)

/-- The spec an f-string piece formats with: none, or the text of its `Constant`. -/
def specOf : Ast → Option (List Nat)
  | .node .Constant [.const (.str s), .null] _ => some s
  | _ => none

/-- An f-string replacement field `{v!c:spec}` evaluated: `CONVERT_VALUE` with `PyObject_Str`,
`PyObject_Repr` or `PyObject_ASCII` (`Python/bytecodes.c:5873-5881`, `Python/ceval.c:369-373`),
then `FORMAT_SIMPLE`, which leaves an exact `str` as it is (`Python/bytecodes.c:5883-5897`), or
`FORMAT_WITH_SPEC`, `format(s, spec)` (`:5899-5904`), which for an exact `str` is `str.__format__`.
`codegen_formatted_value` emits them in this order (`Python/codegen.c:4296-4326`). -/
def fvEval (v : UnicodeObj.FObj) (conv : Int) (spec : Option (List Nat)) : Py (List Nat) := do
  let s ← if conv == 115 then v.strOf else if conv == 114 then v.reprOf else v.asciiOf
  match spec with
  | none => pure s
  | some sp => UnicodeObj.formatStrAdvanced s sp

/-- A `JoinedStr` evaluated, each expression standing for its value under `ev`: the pieces left
to right, concatenated (`codegen_joined_str`, `Python/codegen.c:4236-4261`, and `BUILD_STRING`).
Only the two kinds of piece the fold writes are given meaning. -/
def evalJoined (ev : Ast → UnicodeObj.FObj) : List Ast → Py (List Nat)
  | [] => .ok []
  | .node .Constant [.const (.str s), .null] _ :: r => do
    let t ← evalJoined ev r
    pure (s ++ t)
  | .node .FormattedValue [arg, .int conv, fs] _ :: r => do
    let a ← fvEval (ev arg) conv (specOf fs)
    let t ← evalJoined ev r
    pure (a ++ t)
  | _ :: _ => .error .modelFuel

theorem longFormat_alt10 (n : Int) (alt : Bool) :
    UnicodeObj.longFormat n 10 alt = UnicodeObj.longFormat n 10 false := by
  cases alt <;> simp [UnicodeObj.longFormat]

theorem flatMap_ascii (l : List Nat) (h : ∀ c ∈ l, c < 128) :
    l.flatMap UnicodeObj.asciiEscapeChar = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [UnicodeObj.asciiEscapeChar, h c (by simp)]

theorem asciiOf_int (n : Int) : (UnicodeObj.FObj.int n).asciiOf = UnicodeObj.longFormat n 10 false := by
  unfold UnicodeObj.FObj.asciiOf
  simp only [UnicodeObj.FObj.reprOf, UnicodeObj.longFormat]
  by_cases hl : (UnicodeObj.digitsOf 10 n.natAbs).length > 4300
  · simp [hl, bind, Except.bind]
  · simp only [hl, bind, Except.bind, pure, Except.pure, beq_self_eq_true, decide_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.append_nil]
    rw [flatMap_ascii]
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · split at hc <;> simp at hc; omega
    · exact UnicodeObj.digitsOf_chars ⟨by omega, by omega⟩ _ c hc

theorem repr_ne (w : Int) (h0 : 0 ≤ w) (h1 : w < 100) : w.repr ≠ "" := by
  intro h
  have := repr_nonneg w h0 h1
  rw [h] at this
  exact (decD_facts w.toNat (by omega)).2.2.2 this.symm

theorem specText_empty (lj : Bool) (w p : Int) (hw : w = -1 ∨ (1 ≤ w ∧ w < 100)) (hp : p = -1 ∨ 0 ≤ p) :
    (specText lj w p).isEmpty = true ↔ (w = -1 ∧ p = -1) := by
  unfold specText
  rcases hw with rfl | hw <;> rcases hp with rfl | hp
  · simp
  · simp [hp, String.isEmpty_iff]; omega
  · simp [show w ≥ 0 by omega, String.isEmpty_iff]
    constructor
    · intro h; exact absurd h.2 (repr_ne w (by omega) hw.2)
    · intro h; omega
  · simp [show w ≥ 0 by omega, hp, String.isEmpty_iff]; omega

/-- The conversion's text, as `fvEval` takes it. -/
def convN (v : UnicodeObj.FObj) (spec : Nat) : Py (List Nat) :=
  if spec = 115 then v.strOf else if spec = 114 then v.reprOf else v.asciiOf

/-- `unicode_format_arg_format` on `%s`, `%r`, `%a`: the item (`Objects/unicode_format.c:699-701`),
then the case of `:705-726`: the conversion's text, written at once for an exact `int` with
neither width nor precision (`:708-713`), else handed to the output step. -/
theorem faf (v : UnicodeObj.FObj) (spec : Nat) (hs : spec = 115 ∨ spec = 114 ∨ spec = 97)
    (arg : UnicodeObj.FArg) (hc : arg.ch = spec) (ctx ctx1 : UnicodeObj.FCtx) (idx : Nat)
    (hg : UnicodeObj.getNextArg true ctx = .ok (v, ctx1)) :
    UnicodeObj.formatArgFormat ctx arg idx =
      (convN v spec >>= fun s => .ok (if (match v with | .int _ => true | _ => false) &&
        arg.width == -1 && arg.prec == -1 then .direct s else .viaOutput s false, ctx1)) := by
  unfold UnicodeObj.formatArgFormat
  simp only [hg, bind, Except.bind, hc]
  rcases hs with rfl | rfl | rfl <;> cases v <;>
    simp +decide [convN, UnicodeObj.FObj.strOf, UnicodeObj.FObj.asUnicode, pure, Except.pure] <;>
    (rw [longFormat_alt10]
     try rw [asciiOf_int]
     try simp only [UnicodeObj.FObj.reprOf]
     by_cases h : arg.width = -1 ∧ arg.prec = -1 <;> simp only [h, ↓reduceIte] <;>
       cases UnicodeObj.longFormat _ 10 false <;> rfl)

theorem pctPad_none (lj : Bool) (s : List Nat) : pctPad lj (-1) (-1) s = s := by
  simp [pctPad]

theorem writeDirect_cases (pos : Nat) (s : List Nat) :
    UnicodeObj.writeDirect pos s = .ok s ∨ UnicodeObj.writeDirect pos s = .error UnicodeObj.writerNoMemory := by
  unfold UnicodeObj.writeDirect; split
  · exact .inr rfl
  · exact .inl rfl

theorem outputW_cases (pos : Nat) (arg : UnicodeObj.FArg) (sg : Bool) (s : List Nat) :
    UnicodeObj.formatArgOutputW pos arg sg s = .ok (UnicodeObj.formatArgOutput arg sg s) ∨
      UnicodeObj.formatArgOutputW pos arg sg s = .error UnicodeObj.writerNoMemory := by
  unfold UnicodeObj.formatArgOutputW; split
  · exact .inr rfl
  · exact .inl rfl

theorem fvEval_convN (v : UnicodeObj.FObj) (spec : Nat) (sp : Option (List Nat)) :
    fvEval v spec sp = (convN v spec >>= fun s => match sp with
      | none => (pure s : Py (List Nat))
      | some x => UnicodeObj.formatStrAdvanced s x) := by
  unfold fvEval convN
  have e1 : ((spec : Int) == 115) = decide (spec = 115) := by
    by_cases h : spec = 115 <;> simp [h] <;> (try omega)
  have e2 : ((spec : Int) == 114) = decide (spec = 114) := by
    by_cases h : spec = 114 <;> simp [h] <;> (try omega)
  rw [e1, e2]
  by_cases h1 : spec = 115 <;> by_cases h2 : spec = 114 <;> simp [h1, h2]

/-- The value side of one conversion: what `unicode_format_arg_format` and
`unicode_format_arg_output` make of `v` (`Objects/unicode_format.c:689-816`, `:820-969`), and
the f-string piece the fold writes for it, agree. -/
theorem piece_agree (v : UnicodeObj.FObj) (spec : Nat) (hs : spec = 115 ∨ spec = 114 ∨ spec = 97)
    (fl : UnicodeObj.FFlags) (w p : Int) (hw : w = -1 ∨ (1 ≤ w ∧ w < 100))
    (hp : p = -1 ∨ (0 ≤ p ∧ p < 100)) (start pos : Nat) (arg : UnicodeObj.FArg)
    (harg : arg = { ch := spec, flags := fl, width := w, prec := p, fmtstart := start })
    (ctx ctx1 : UnicodeObj.FCtx) (idx : Nat)
    (hg : UnicodeObj.getNextArg true ctx = .ok (v, ctx1)) (hd : ctx1.dict = none) (r : List Nat) :
    Agree
      (do
        let (r', ctx') ← UnicodeObj.formatArgFormat ctx arg idx
        let out ← match r' with
          | .direct s => UnicodeObj.writeDirect pos s
          | .viaOutput s sign => UnicodeObj.formatArgOutputW pos arg sign s
        UnicodeObj.checkDictArgs ctx'
        return (out, r, ctx'))
      (fvEval v spec (specOf (fsOf fl.ljust w p)) >>= fun t => .ok (t, r, ctx1)) := by
  have hcd : UnicodeObj.checkDictArgs ctx1 = .ok () := by
    simp [UnicodeObj.checkDictArgs, hd]
  have hw' : w = -1 ∨ 1 ≤ w := by omega
  have hp' : p = -1 ∨ 0 ≤ p := by omega
  have hF : ∀ s : List Nat, (match specOf (fsOf fl.ljust w p) with
      | none => (Except.ok s : Py (List Nat))
      | some sp => UnicodeObj.formatStrAdvanced s sp) = .ok (pctPad fl.ljust w p s) := by
    intro s
    unfold fsOf
    by_cases he : (specText fl.ljust w p).isEmpty = true
    · rw [if_pos he]
      obtain ⟨rfl, rfl⟩ := (specText_empty fl.ljust w p hw hp').mp he
      simp [specOf, pctPad]
    · rw [if_neg he]
      simp only [specOf, constAtM1]
      unfold UnicodeObj.formatStrAdvanced UnicodeObj.formatStrAdvancedObj
      have hne : ((specText fl.ljust w p).toList.map Char.toNat).isEmpty = false := by
        cases h : (specText fl.ljust w p).toList with
        | nil =>
          exfalso; apply he
          have : specText fl.ljust w p = "" := String.toList_inj.mp (by simpa using h)
          rw [this]; rfl
        | cons _ _ => simp
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [parse_spec fl.ljust w p hw hp]
      simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte]
      exact internal_pad s fl.ljust w p hw' hp'
  have hOut : ∀ s, UnicodeObj.formatArgOutput arg false s = pctPad fl.ljust w p s := by
    intro s; subst harg; exact output_pad _ s hs (by dsimp only; omega) (by dsimp only; omega)
  rw [faf v spec hs arg (by rw [harg]) ctx ctx1 idx hg, fvEval_convN]
  cases hcv : convN v spec with
  | error e => exact .refl _
  | ok s =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hF s]
    split
    · rename_i s' hfast
      have hw1 : w = -1 ∧ p = -1 ∧ s' = s := by
        subst harg; cases v <;> (try simp at hfast)
        by_cases hc : w = -1 ∧ p = -1
        · rw [if_pos hc] at hfast; cases hfast; exact ⟨hc.1, hc.2, rfl⟩
        · rw [if_neg hc] at hfast; cases hfast
      obtain ⟨rfl, rfl, rfl⟩ := hw1
      rw [pctPad_none]
      rcases writeDirect_cases pos s' with h | h <;> rw [h]
      · simp only [hcd]; exact .refl _
      · exact .mem _
    · rename_i s' sg hfast
      have hw1 : s' = s ∧ sg = false := by
        subst harg; cases v <;> (try simp at hfast) <;> try exact ⟨hfast.1.symm, hfast.2⟩
        by_cases hc : w = -1 ∧ p = -1
        · rw [if_pos hc] at hfast; cases hfast
        · rw [if_neg hc] at hfast; cases hfast; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hw1
      rcases outputW_cases pos arg false s' with h | h <;> rw [h]
      · simp only [hcd, hOut]; exact .refl _
      · exact .mem _

/-! ### The whole format -/

theorem formatLoop_acc : ∀ (f : Nat) (s : List Nat) (es acc : List Ast),
    formatLoop f s es acc = (formatLoop f s es []).map (acc.reverse ++ ·)
  | 0, _, _, _ => rfl
  | f + 1, s, es, acc => by
    unfold formatLoop
    generalize parseLiteral s = pr
    obtain ⟨lit, rest⟩ := pr
    simp only
    have hp : (pushLit lit acc).reverse = acc.reverse ++ (pushLit lit []).reverse := by
      cases lit <;> simp [pushLit]
    cases rest with
    | nil =>
      simp only
      split
      · simp [hp]
      · rfl
    | cons _ after =>
      simp only
      cases es with
      | nil => rfl
      | cons e es =>
        simp only
        split
        · rename_i x r _
          rw [formatLoop_acc f r es (x :: pushLit lit acc), formatLoop_acc f r es (x :: pushLit lit [])]
          cases formatLoop f r es [] with
          | none => rfl
          | some q => simp [hp]
        · rfl

theorem evalJoined_lit (ev : Ast → UnicodeObj.FObj) (T : List Nat) (n : Nat) (X : List Ast)
    (hT : n = 0 → T = []) :
    evalJoined ev ((pushLit (if n = 0 then none else some T) []).reverse ++ X) =
      (evalJoined ev X >>= fun u => .ok (T ++ u)) := by
  by_cases h : n = 0
  · simp only [h, ↓reduceIte, pushLit, List.reverse_nil, List.nil_append, hT h]
    cases evalJoined ev X <;> rfl
  · simp only [h, ↓reduceIte, pushLit, constAtM1, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [evalJoined, bind, Except.bind, pure, Except.pure]

/-- The piece `parse_format` writes. -/
theorem parseFormat_inv (after : List Nat) (e x : Ast) (r : List Nat)
    (h : parseFormat after e = some (x, r)) :
    ∃ spec lj w p, simpleFormatArgParse after = some (spec, lj, w, p, r) ∧
      (spec = 115 ∨ spec = 114 ∨ spec = 97) ∧
      ∃ l, x = .node .FormattedValue [e, .int spec, fsOf lj w p] l := by
  unfold parseFormat at h
  cases hs : simpleFormatArgParse after with
  | none => rw [hs] at h; simp at h
  | some t =>
    obtain ⟨spec, lj, w, p, r'⟩ := t
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hsp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨spec, lj, w, p, rfl, ?_, _, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hsp
      omega
    · cases h

theorem getD_of_drop {items : List UnicodeObj.FObj} {k : Nat} {a : UnicodeObj.FObj}
    {rest : List UnicodeObj.FObj} (h : items.drop k = a :: rest) : items.getD k .none = a := by
  have : items[k]? = some a := by
    rw [← List.head?_drop, h]; rfl
  simp [List.getD_eq_getElem?_getD, this]

/-- `unicode_format_arg` (`Objects/unicode_format.c:975-1027`) after a conversion that is not
`%%` and that parses. -/
theorem formatArg_eq (L pos : Nat) (after : List Nat) (ctx : UnicodeObj.FCtx) (arg : UnicodeObj.FArg)
    (r : List Nat) (hh : after.headD 0 ≠ 37)
    (hp : UnicodeObj.formatArgParse ⟨{ ch := after.headD 0, fmtstart := L - after.length - 1 },
      after, false, ctx⟩ = .ok ⟨arg, r, false, ctx⟩) :
    UnicodeObj.formatArg L pos after ctx =
      (do
        let (r', ctx') ← UnicodeObj.formatArgFormat ctx arg (L - r.length - 1)
        let out ← match r' with
          | .direct s => UnicodeObj.writeDirect pos s
          | .viaOutput s sign => UnicodeObj.formatArgOutputW pos arg sign s
        UnicodeObj.checkDictArgs ctx'
        return (out, r, ctx')) := by
  have n37 : (after.headD 0 == 37) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact hh
  unfold UnicodeObj.formatArg
  simp only [n37, Bool.false_eq_true, ↓reduceIte]
  rw [hp]
  rfl

/-- The simulation: the run-time loop over what is left of the format, and the pieces the fold
writes for it, with the arguments not yet taken. -/
theorem sim (ev : Ast → UnicodeObj.FObj) (L : Nat) : ∀ (f : Nat) (s : List Nat) (es pieces : List Ast),
    formatLoop f s es [] = some pieces →
    ∀ (F : Nat) (items : List UnicodeObj.FObj) (ctx : UnicodeObj.FCtx) (out : List Nat),
      s.length < F → ctx.cur = .tuple items → ctx.dict = none → ctx.arglen = items.length →
      0 ≤ ctx.argidx → ctx.argidx + es.length = items.length →
      es.map ev = items.drop ctx.argidx.toNat →
      Agree (UnicodeObj.formatLoop L F s ctx out)
        (evalJoined ev pieces >>= fun t => .ok (out ++ t, { ctx with argidx := items.length }))
  | 0, _, _, _, h => by simp [formatLoop] at h
  | f + 1, s, es, pieces, h => by
    intro F items ctx out hF hcur hdict hlen hidx0 hidx hmap
    unfold formatLoop at h
    rw [parseLiteral_text] at h
    simp only at h
    obtain ⟨F', hF', hA⟩ := lit_run L s.length s rfl F ctx out hF
    refine Agree.trans hA ?_
    have hT0 : (literalScan s).1 = 0 → replaceDblPercent (s.take (literalScan s).1) = [] := by
      intro h0; rw [h0]; rfl
    rcases ls_stop s with hst | ⟨after, hst, hna⟩
    · -- the end of the format
      rw [hst] at h hF' ⊢
      simp only at h
      split at h
      · rename_i he
        simp only [Option.some.injEq] at h
        subst h
        cases es with
        | cons _ _ => simp at he
        | nil =>
        have hl := evalJoined_lit ev _ _ [] hT0
        simp only [List.append_nil] at hl
        rw [hl]
        cases F' with
        | zero => simp at hF'
        | succ F'' =>
          simp only [UnicodeObj.formatLoop, evalJoined, bind, Except.bind, List.append_nil]
          have : ctx = { ctx with argidx := items.length } := by
            cases ctx; simp at hidx ⊢; omega
          rw [← this]; exact .refl _
      · cases h
    · rw [hst] at h hF' ⊢
      simp only at h
      cases es with
      | nil => simp at h
      | cons e es' =>
      simp only at h
      cases hpf : parseFormat after e with
      | none => rw [hpf] at h; simp at h
      | some xr =>
      obtain ⟨x, r⟩ := xr
      rw [hpf] at h
      simp only at h
      rw [formatLoop_acc] at h
      cases hq : formatLoop f r es' [] with
      | none => rw [hq] at h; simp at h
      | some pieces' =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨spec, lj, w, p, hsfp, hs, l, rfl⟩ := parseFormat_inv after e x r hpf
      obtain ⟨hwr, hpr, hrl⟩ := simple_facts after spec lj w p r hsfp
      have hw : w = -1 ∨ (1 ≤ w ∧ w < 100) := hwr
      have hp : p = -1 ∨ (0 ≤ p ∧ p < 100) := hpr
      -- the pieces: the literal, this conversion, the rest
      have hpieces : (List.reverse (.node .FormattedValue [e, .int spec, fsOf lj w p] l ::
            pushLit (if (literalScan s).1 = 0 then none
              else some (replaceDblPercent (s.take (literalScan s).1))) [])) ++ pieces' =
          (pushLit (if (literalScan s).1 = 0 then none
              else some (replaceDblPercent (s.take (literalScan s).1))) []).reverse ++
            (.node .FormattedValue [e, .int spec, fsOf lj w p] l :: pieces') := by
        simp
      rw [hpieces, evalJoined_lit ev _ _ _ hT0]
      -- the argument
      have hk : items.drop ctx.argidx.toNat = ev e :: es'.map ev := by rw [← hmap]; rfl
      have hlt : ctx.argidx < ctx.arglen := by simp at hidx; omega
      have hg : UnicodeObj.getNextArg true ctx = .ok (ev e, { ctx with argidx := ctx.argidx + 1 }) := by
        unfold UnicodeObj.getNextArg
        rw [if_pos ⟨hlt, .inl rfl⟩]
        have hn : ¬ ctx.arglen < 0 := by omega
        simp only [hn, ↓reduceIte, hcur, getD_of_drop hk]
      -- the run-time step at the `%`
      cases F' with
      | zero => simp at hF'
      | succ G =>
      have hhead : after.headD 0 ≠ 37 := by
        cases after with
        | nil => simp [simpleFormatArgParse, flagsLoop] at hsfp
        | cons a t => simpa using hna
      obtain ⟨fl, hfl, hparse⟩ := parse_agree after spec lj w p r hsfp hs ctx (by omega)
        (L - after.length - 1)
      have hstep : UnicodeObj.formatLoop L (G + 1) (37 :: after) ctx
          (out ++ replaceDblPercent (s.take (literalScan s).1)) =
          (UnicodeObj.formatArg L (out ++ replaceDblPercent (s.take (literalScan s).1)).length after ctx >>=
            fun x => UnicodeObj.formatLoop L G x.2.1 x.2.2
              ((out ++ replaceDblPercent (s.take (literalScan s).1)) ++ x.1)) := by
        rw [UnicodeObj.formatLoop]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      have hfa := piece_agree (ev e) spec hs fl w p hw hp (L - after.length - 1)
        (out ++ replaceDblPercent (s.take (literalScan s).1)).length
        { ch := spec, flags := fl, width := w, prec := p, fmtstart := L - after.length - 1 } rfl
        ctx _ (L - r.length - 1) hg (by simpa using hdict) r
      rw [formatArg_eq L _ after ctx _ r hhead hparse]
      refine Agree.trans (Agree.bind hfa (fun x => .refl _)) ?_
      rw [← hfl]
      cases hfv : fvEval (ev e) spec (specOf (fsOf fl.ljust w p)) with
      | error err =>
        simp only [evalJoined, hfv, bind, Except.bind]; exact .refl _
      | ok t =>
        simp only [bind, Except.bind]
        have ih := sim ev L f r es' pieces' hq G items { ctx with argidx := ctx.argidx + 1 }
          ((out ++ replaceDblPercent (s.take (literalScan s).1)) ++ t)
          (by simp at hF'; omega) hcur hdict hlen (by simp; omega) (by simp at hidx ⊢; omega)
          (by
            have : items.drop (ctx.argidx + 1).toNat = (items.drop ctx.argidx.toNat).drop 1 := by
              rw [List.drop_drop]; congr 1; omega
            rw [this, hk]; rfl)
        refine Agree.trans ih ?_
        simp only [evalJoined, hfv, bind, Except.bind, pure, Except.pure]
        cases evalJoined ev pieces' with
        | error _ => exact .refl _
        | ok u => simp only [List.append_assoc]; exact .refl _

/-! ### The theorem -/

/-- The fold of `'fmt' % (a, b, ...)` agrees with `str.__mod__`: when `fold_binop` replaces the
`BinOp` by a `JoinedStr`, that f-string, evaluated with each item standing for its value under
`ev`, gives the same text or raises the same exception as `PyUnicode_Format` on the format and the
tuple of the values, unless `%` runs out of memory in its writer (`2 ^ 47` characters, the machine
limit stated in `UnicodeObj.FormatPercent`). Scope, stated: each item is evaluated once without
side effects (the fold changes the evaluation order:
`bugs/pygrammar-check-format-fold-eval-order.yaml`), and its value is an `int`, `bool`, `float`,
`str` or `None` (`Builtin`; a `__str__` returning a `str` subclass with `__format__` is
`bugs/pygrammar-check-format-fold-str-subclass.yaml`). Every format, flag, width, precision and
value is covered, errors (the int/str digit limit) included. -/
def FormatFoldAgrees : Prop :=
  ∀ (st : PState) (fmt : List Nat) (cf mf tf : List Ast) (cl ml tl l l' : Option Loc)
    (elts out : List Ast) (ev : Ast → UnicodeObj.FObj),
    (∀ e ∈ elts, Builtin (ev e)) →
    foldBinop st (.node .BinOp [.node .Constant (.const (.str fmt) :: cf) cl, .node .Mod mf ml,
      .node .Tuple (.seq elts :: tf) tl] l) = .node .JoinedStr [.seq out] l' →
    Agree (UnicodeObj.pyUnicodeFormat fmt (.tuple (elts.map ev))) (evalJoined ev out)

theorem formatFoldAgrees_proven : FormatFoldAgrees := by
  intro st fmt cf mf tf cl ml tl l l' elts out ev _ h
  unfold foldBinop at h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i seq hseq
    simp only [Ast.node.injEq, List.cons.injEq, Ast.seq.injEq, and_true] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [UnicodeObj.pyUnicodeFormat, bind, Except.bind]
    have hA := sim ev fmt.length (fmt.length + 2) fmt elts seq hseq (fmt.length + 1) (elts.map ev)
      { cur := (UnicodeObj.FArgs.tuple (elts.map ev)).self, arglen := (elts.map ev).length,
        argidx := 0, dict := (UnicodeObj.FArgs.tuple (elts.map ev)).dictOf, argsType := none } []
      (by omega) rfl rfl rfl (Int.le_refl 0) (by simp) (by simp)
    rcases hA with hA | hA
    · rw [hA]
      cases evalJoined ev seq with
      | error e => exact .refl _
      | ok t =>
        simp only [bind, Except.bind, List.nil_append, List.length_map, Int.lt_irrefl, false_and,
          ↓reduceIte]
        exact .refl _
    · rw [hA]; exact .mem _
  · cases h

theorem hasStarred_none : ∀ (elts : List Ast), (∀ e ∈ elts, ∀ fs lo, e ≠ .node .Starred fs lo) →
    hasStarred elts = false
  | [], _ => rfl
  | e :: es, h => by
    unfold hasStarred
    split
    · rename_i fs lo; exact absurd rfl (h _ (by simp) fs lo)
    · exact hasStarred_none es (fun x hx => h x (by simp [hx]))

/-! ### Which formats fold: the literals, the flags, the width and the precision -/

/-- A literal written so that `parse_literal` reads it back: every `%` doubled. -/
def dbl : List Nat → List Nat
  | [] => []
  | c :: r => if c = 37 then 37 :: 37 :: dbl r else c :: dbl r

/-- A conversion flag of `simple_format_arg_parse` (`Python/ast_preprocess.c:234-238`):
`-`, `+`, space, `#`, `0`. -/
def isFlag (c : Nat) : Bool := c == 45 || c == 43 || c == 32 || c == 35 || c == 48

/-- A width `simple_format_arg_parse` takes: none, or one or two digits, the first not `0` (a
`0` there is the flag). -/
def WdOK : List Nat → Prop
  | [] => True
  | [a] => isD a = true ∧ a ≠ 48
  | [a, b] => isD a = true ∧ a ≠ 48 ∧ isD b = true
  | _ => False

/-- A precision `simple_format_arg_parse` takes: none, or `.` and up to two digits. -/
def PdOK : Option (List Nat) → Prop
  | none => True
  | some [] => True
  | some [a] => isD a = true
  | some [a, b] => isD a = true ∧ isD b = true
  | some _ => False

def pdText : Option (List Nat) → List Nat
  | none => []
  | some d => 46 :: d

/-- The text of a conversion after its `%`: flags, width, precision, conversion character. -/
structure Conv where
  fl : List Nat
  wd : List Nat
  pd : Option (List Nat)
  spec : Nat

def Conv.text (k : Conv) : List Nat := k.fl ++ k.wd ++ pdText k.pd ++ [k.spec]

/-- `simple_format_arg_parse` reads the whole of `k.text`, up to and including its conversion
character: the flags, width and precision are of the accepted shapes, and the character is one
it does not take as a further digit, `.` or flag. -/
def Conv.Parses (k : Conv) : Prop :=
  (∀ c ∈ k.fl, isFlag c = true) ∧ WdOK k.wd ∧ PdOK k.pd ∧ isD k.spec = false ∧
  (k.pd = none → k.spec ≠ 46) ∧ (k.wd = [] → k.pd = none → isFlag k.spec = false)

/-- A conversion the fold takes: it parses and is `%s`, `%r` or `%a`. -/
def Conv.Ok (k : Conv) : Prop := k.Parses ∧ (k.spec = 115 ∨ k.spec = 114 ∨ k.spec = 97)

/-- The format of `pairs` and the tail: each literal, `%` and its conversion. -/
def fmtOf (pairs : List (List Nat × Conv)) (tail : List Nat) : List Nat :=
  pairs.flatMap (fun q => dbl q.1 ++ 37 :: q.2.text) ++ tail

theorem ls_dblapp : ∀ (u v : List Nat),
    (literalScan (dbl u ++ v)).1 = (dbl u).length + (literalScan v).1
  | [], v => by simp [dbl]
  | c :: u, v => by
    by_cases hc : c = 37
    · subst hc
      simp only [dbl, ↓reduceIte, List.cons_append, List.length_cons]
      rw [ls_dbl, ls_dblapp u v]
      omega
    · simp only [dbl, hc, ↓reduceIte, List.cons_append, List.length_cons]
      rw [ls_cons_ne c _ hc, ls_dblapp u v]
      omega

theorem parseLiteral_dbl_pct (u x : List Nat) (hx : x.head? ≠ some 37) :
    (parseLiteral (dbl u ++ 37 :: x)).2 = 37 :: x := by
  rw [parseLiteral_text]
  simp only
  rw [ls_dblapp, ls_lone x hx]
  simp

theorem parseLiteral_dbl_end (u : List Nat) : (parseLiteral (dbl u)).2 = [] := by
  rw [parseLiteral_text]
  simp only
  have h := ls_dblapp u []
  simp only [List.append_nil] at h
  rw [h]
  simp [literalScan]

theorem flags_app : ∀ (fl s : List Nat) (lj : Bool), (∀ c ∈ fl, isFlag c = true) →
    ∃ lj', flagsLoop (fl ++ s) lj = flagsLoop s lj'
  | [], s, lj, _ => ⟨lj, rfl⟩
  | c :: fl, s, lj, h => by
    have hc := h c (by simp)
    have ih := fun lj => flags_app fl s lj (fun x hx => h x (by simp [hx]))
    simp only [isFlag, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [List.cons_append]
    rcases hc with (((rfl | rfl) | rfl) | rfl) | rfl <;> simp only [flagsLoop] <;> simpa using ih _

theorem flags_stop (c : Nat) (r : List Nat) (lj : Bool) (h : isFlag c = false) :
    flagsLoop (c :: r) lj = some (lj, c, r) := by
  simp only [isFlag, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp [flagsLoop, h1, h2, h3, h4, h5]

theorem flag_of_digit (a : Nat) (h : isD a = true) (h0 : a ≠ 48) : isFlag a = false := by
  simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isFlag, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

/-- The precision and the conversion character. -/
theorem prec_ok (pd : Option (List Nat)) (hpd : PdOK pd) (spec : Nat) (r : List Nat)
    (hs : isD spec = false) (h46 : pd = none → spec ≠ 46) :
    ∃ ch rest, pdText pd ++ spec :: r = ch :: rest ∧ isD ch = false ∧
      (ch = 46 ∨ (pd = none ∧ ch = spec)) ∧ ∃ p, precPart ch rest = some (p, spec, r) := by
  match pd, hpd with
  | none, _ =>
    have h : (spec == 46) = false := by simpa using h46 rfl
    exact ⟨spec, r, rfl, hs, .inr ⟨rfl, rfl⟩, -1, by simp [precPart, h]⟩
  | some [], _ => exact ⟨46, spec :: r, rfl, rfl, .inl rfl, 0, by simp [precPart, hs]⟩
  | some [a], (ha : isD a = true) =>
    refine ⟨46, a :: spec :: r, rfl, rfl, .inl rfl, ?_⟩
    simp [precPart, ha, digitsLoop, hs]
  | some [a, b], ⟨ha, hb⟩ =>
    refine ⟨46, a :: b :: spec :: r, rfl, rfl, .inl rfl, ?_⟩
    simp [precPart, ha, hb, digitsLoop, hs]

/-- The width, then the character after it. -/
theorem width_ok (wd : List Nat) (hwd : WdOK wd) (ch0 : Nat) (rest0 : List Nat)
    (hd : isD ch0 = false) :
    ∃ ch rest, wd ++ ch0 :: rest0 = ch :: rest ∧ (wd = [] ∨ isFlag ch = false) ∧
      (wd ≠ [] → isD ch = true) ∧ ∃ w, widthPart ch rest = some (w, ch0, rest0) := by
  match wd, hwd with
  | [], _ => exact ⟨ch0, rest0, rfl, .inl rfl, fun h => absurd rfl h, -1, by simp [widthPart, hd]⟩
  | [a], ⟨ha, h0⟩ =>
    refine ⟨a, ch0 :: rest0, rfl, .inr (flag_of_digit a ha h0), fun _ => ha, ?_⟩
    simp [widthPart, ha, digitsLoop, hd]
  | [a, b], ⟨ha, h0, hb⟩ =>
    refine ⟨a, b :: ch0 :: rest0, rfl, .inr (flag_of_digit a ha h0), fun _ => ha, ?_⟩
    simp [widthPart, ha, hb, digitsLoop, hd]

/-- `simple_format_arg_parse` reads a conversion of the accepted shape exactly, stopping after
its conversion character. -/
theorem simple_text (k : Conv) (hk : k.Parses) (r : List Nat) :
    ∃ lj w p, simpleFormatArgParse (k.text ++ r) = some (k.spec, lj, w, p, r) := by
  obtain ⟨hfl, hwd, hpd, hsd, h46, hsf⟩ := hk
  obtain ⟨ch0, rest0, e0, hd0, hc0, p, hp⟩ := prec_ok k.pd hpd k.spec r hsd h46
  obtain ⟨ch, rest, e1, hf, hdig, w, hw⟩ := width_ok k.wd hwd ch0 rest0 hd0
  have hflag : isFlag ch = false := by
    rcases hf with hf | hf
    · have : ch = ch0 := by rw [hf] at e1; simp only [List.nil_append, List.cons.injEq] at e1; exact e1.1.symm
      subst this
      rcases hc0 with h | ⟨hn, h⟩
      · rw [h]; rfl
      · rw [h]; exact hsf hf hn
    · exact hf
  have hs : k.text ++ r = k.fl ++ ch :: rest := by
    rw [← e1, ← e0]
    simp [Conv.text]
  obtain ⟨lj', hlj⟩ := flags_app k.fl (ch :: rest) false hfl
  refine ⟨lj', w, p, ?_⟩
  unfold simpleFormatArgParse
  rw [hs, hlj, flags_stop ch rest lj' hflag]
  simp only
  rw [hw]
  simp only
  rw [hp]

theorem text_len (k : Conv) : 1 ≤ k.text.length := by
  simp [Conv.text]; omega

/-- An accepted conversion does not start with `%`, so `parse_literal` stops before it. -/
theorem text_head (k : Conv) (hk : k.Ok) : k.text.head? ≠ some 37 := by
  obtain ⟨⟨hfl, hwd, hpd, hsd, h46, hsf⟩, hsp⟩ := hk
  obtain ⟨ch0, rest0, e0, hd0, hc0, p, hp⟩ := prec_ok k.pd hpd k.spec [] hsd h46
  obtain ⟨ch, rest, e1, hf, hdig, w, hw⟩ := width_ok k.wd hwd ch0 rest0 hd0
  have hs : k.text = k.fl ++ ch :: rest := by
    rw [← e1, ← e0]
    simp [Conv.text]
  rw [hs]
  have hch : ch ≠ 37 := by
    by_cases hw0 : k.wd = []
    · have hf := hw0
      rw [hf] at e1
      simp only [List.nil_append, List.cons.injEq] at e1
      rw [← e1.1]
      rcases hc0 with h | ⟨_, h⟩ <;> rw [h] <;> omega
    · have := hdig hw0
      intro h; rw [h] at this; cases this
  cases hfl' : k.fl with
  | cons c t =>
    have := hfl c (by rw [hfl']; simp)
    simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
    intro h
    rw [h] at this
    exact absurd this (by decide)
  | nil => simpa using hch

theorem parseFormat_ok (k : Conv) (hk : k.Ok) (r : List Nat) (e : Ast) :
    ∃ x, parseFormat (k.text ++ r) e = some (x, r) := by
  obtain ⟨lj, w, p, h⟩ := simple_text k hk.1 r
  unfold parseFormat
  rw [h]
  have hb : (k.spec == 115 || k.spec == 114 || k.spec == 97) = true := by
    rcases hk.2 with h | h | h <;> simp [h]
  simp only [Option.bind_eq_bind, Option.bind_some, hb, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem folds_loop (last : List Nat) :
    ∀ (pairs : List (List Nat × Conv)) (elts acc : List Ast) (f : Nat),
    (∀ q ∈ pairs, q.2.Ok) → elts.length = pairs.length → pairs.length < f →
    ∃ r, formatLoop f (fmtOf pairs (dbl last)) elts acc = some r
  | [], elts, acc, f + 1, _, hl, _ => by
    cases elts with
    | cons _ _ => simp at hl
    | nil =>
    simp only [fmtOf, List.flatMap_nil, List.nil_append]
    unfold formatLoop
    rw [show parseLiteral (dbl last) = ((parseLiteral (dbl last)).1, []) from
      Prod.ext rfl (parseLiteral_dbl_end last)]
    simp
  | (lit, k) :: pairs, elts, acc, f + 1, hq, hl, hf => by
    cases elts with
    | nil => simp at hl
    | cons e es =>
    have hk := hq (lit, k) (by simp)
    have hfmt : fmtOf ((lit, k) :: pairs) (dbl last) =
        dbl lit ++ 37 :: (k.text ++ fmtOf pairs (dbl last)) := by
      simp [fmtOf]
    rw [hfmt]
    unfold formatLoop
    have hh : (k.text ++ fmtOf pairs (dbl last)).head? ≠ some 37 := by
      have := text_head k hk
      cases ht : k.text with
      | nil => simp [Conv.text] at ht
      | cons c t => rw [ht] at this; simpa using this
    rw [show parseLiteral (dbl lit ++ 37 :: (k.text ++ fmtOf pairs (dbl last))) =
      ((parseLiteral (dbl lit ++ 37 :: (k.text ++ fmtOf pairs (dbl last)))).1,
        37 :: (k.text ++ fmtOf pairs (dbl last))) from
      Prod.ext rfl (parseLiteral_dbl_pct lit _ hh)]
    simp only
    obtain ⟨x, hx⟩ := parseFormat_ok k hk (fmtOf pairs (dbl last)) e
    simp only [hx]
    exact folds_loop last pairs es _ f (fun q hq' => hq q (by simp [hq']))
      (by simpa using hl) (by simp at hf; omega)

theorem fmtOf_len (pairs : List (List Nat × Conv)) (tail : List Nat) :
    2 * pairs.length ≤ (fmtOf pairs tail).length := by
  induction pairs with
  | nil => simp [fmtOf]
  | cons q pairs ih =>
    have := text_len q.2
    simp only [fmtOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The fold happens for every format made of literals (any text, its `%` written `%%`) and
conversions of the accepted shape (`Conv.Ok`: any of the flags `-+ #0`, a width of one or two
digits, a precision of `.` and up to two digits, and `s`, `r` or `a`), one per item of a tuple
without starred items, outside syntax-check mode (`Python/ast_preprocess.c:171-211`, `:216-273`,
`:371-393`). So `FormatFoldAgrees` is not met by never folding, nor by a fold refusing `%%`, a
flag, a width or a precision. -/
def FormatFoldFolds : Prop :=
  ∀ (st : PState) (pairs : List (List Nat × Conv)) (last : List Nat) (cf mf tf : List Ast)
    (cl ml tl l : Option Loc) (elts : List Ast),
    st.syntaxCheckOnly = false → (∀ q ∈ pairs, q.2.Ok) → elts.length = pairs.length →
    (∀ e ∈ elts, ∀ fs lo, e ≠ .node .Starred fs lo) →
    ∃ out, foldBinop st (.node .BinOp [.node .Constant (.const (.str (fmtOf pairs (dbl last))) :: cf) cl,
      .node .Mod mf ml, .node .Tuple (.seq elts :: tf) tl] l) = .node .JoinedStr [.seq out] l

theorem formatFoldFolds_proven : FormatFoldFolds := by
  intro st pairs last cf mf tf cl ml tl l elts hst hq hl hns
  obtain ⟨r, hr⟩ := folds_loop last pairs elts [] ((fmtOf pairs (dbl last)).length + 2) hq hl
    (by have := fmtOf_len pairs (dbl last); omega)
  refine ⟨r, ?_⟩
  unfold foldBinop
  simp only [hst, Bool.false_eq_true, ↓reduceIte, hasStarred_none elts hns, hr]

/-- A conversion the fold refuses, read from just after its `%`: a third width digit or a third
precision digit (`MAXDIGITS`, `Python/ast_preprocess.c:213`, `:248-250`, `:262-264`), or a
conversion character, after flags, width and precision of the accepted shapes, that is not `s`,
`r` or `a` (`:283`, `:314-315`). -/
def BadConv (b : List Nat) : Prop :=
  (∃ fl a d2 d3 t, (∀ c ∈ fl, isFlag c = true) ∧ isD a = true ∧ a ≠ 48 ∧ isD d2 = true ∧
    isD d3 = true ∧ b = fl ++ a :: d2 :: d3 :: t) ∨
  (∃ fl wd d1 d2 d3 t, (∀ c ∈ fl, isFlag c = true) ∧ WdOK wd ∧ isD d1 = true ∧ isD d2 = true ∧
    isD d3 = true ∧ b = fl ++ wd ++ 46 :: d1 :: d2 :: d3 :: t) ∨
  (∃ k : Conv, ∃ t, k.Parses ∧ k.spec ≠ 115 ∧ k.spec ≠ 114 ∧ k.spec ≠ 97 ∧ b = k.text ++ t)

theorem digits3_none (a d2 d3 : Nat) (t : List Nat) (ha : isD a = true) (h2 : isD d2 = true)
    (h3 : isD d3 = true) : digitsLoop a (d2 :: d3 :: t) 0 0 5 = none := by
  cases t <;> simp [digitsLoop, ha, h2, h3]

theorem bad_none (b : List Nat) (hb : BadConv b) (e : Ast) : parseFormat b e = none := by
  rcases hb with ⟨fl, a, d2, d3, t, hfl, ha, h0, h2, h3, rfl⟩ |
    ⟨fl, wd, d1, d2, d3, t, hfl, hwd, h1, h2, h3, rfl⟩ | ⟨k, t, hk, n1, n2, n3, rfl⟩
  · obtain ⟨lj, hlj⟩ := flags_app fl (a :: d2 :: d3 :: t) false hfl
    unfold parseFormat simpleFormatArgParse
    rw [hlj, flags_stop a _ lj (flag_of_digit a ha h0)]
    simp [widthPart, ha, digits3_none a d2 d3 t ha h2 h3]
  · obtain ⟨ch, rest, e1, hf, hdig, w, hw⟩ := width_ok wd hwd 46 (d1 :: d2 :: d3 :: t) rfl
    have hflag : isFlag ch = false := by
      rcases hf with hf | hf
      · rw [hf] at e1; simp only [List.nil_append, List.cons.injEq] at e1; rw [← e1.1]; rfl
      · exact hf
    obtain ⟨lj, hlj⟩ := flags_app fl (ch :: rest) false hfl
    have hs : fl ++ wd ++ 46 :: d1 :: d2 :: d3 :: t = fl ++ ch :: rest := by
      rw [List.append_assoc, e1]
    unfold parseFormat simpleFormatArgParse
    rw [hs, hlj, flags_stop ch rest lj hflag]
    simp only
    rw [hw]
    simp [precPart, h1, digits3_none d1 d2 d3 t h1 h2 h3]
  · obtain ⟨lj, w, p, h⟩ := simple_text k hk t
    unfold parseFormat
    rw [h]
    simp [n1, n2, n3]

theorem rejects_loop (lit bad : List Nat) (hbad : BadConv bad) (hh : bad.head? ≠ some 37) :
    ∀ (pairs : List (List Nat × Conv)) (elts acc : List Ast) (f : Nat),
    (∀ q ∈ pairs, q.2.Ok) → formatLoop f (fmtOf pairs (dbl lit ++ 37 :: bad)) elts acc = none
  | _, _, _, 0, _ => rfl
  | [], elts, acc, f + 1, _ => by
    simp only [fmtOf, List.flatMap_nil, List.nil_append]
    unfold formatLoop
    rw [show parseLiteral (dbl lit ++ 37 :: bad) = ((parseLiteral (dbl lit ++ 37 :: bad)).1,
      37 :: bad) from Prod.ext rfl (parseLiteral_dbl_pct lit bad hh)]
    simp only
    cases elts with
    | nil => rfl
    | cons e es => simp only [bad_none bad hbad e]
  | (lit', k) :: pairs, elts, acc, f + 1, hq => by
    have hk := hq (lit', k) (by simp)
    have hfmt : fmtOf ((lit', k) :: pairs) (dbl lit ++ 37 :: bad) =
        dbl lit' ++ 37 :: (k.text ++ fmtOf pairs (dbl lit ++ 37 :: bad)) := by
      simp [fmtOf]
    rw [hfmt]
    unfold formatLoop
    have hh' : (k.text ++ fmtOf pairs (dbl lit ++ 37 :: bad)).head? ≠ some 37 := by
      have := text_head k hk
      cases ht : k.text with
      | nil => simp [Conv.text] at ht
      | cons c t => rw [ht] at this; simpa using this
    rw [show parseLiteral (dbl lit' ++ 37 :: (k.text ++ fmtOf pairs (dbl lit ++ 37 :: bad))) =
      ((parseLiteral (dbl lit' ++ 37 :: (k.text ++ fmtOf pairs (dbl lit ++ 37 :: bad)))).1,
        37 :: (k.text ++ fmtOf pairs (dbl lit ++ 37 :: bad))) from
      Prod.ext rfl (parseLiteral_dbl_pct lit' _ hh')]
    simp only
    cases elts with
    | nil => rfl
    | cons e es =>
      obtain ⟨x, hx⟩ := parseFormat_ok k hk (fmtOf pairs (dbl lit ++ 37 :: bad)) e
      simp only [hx]
      exact rejects_loop lit bad hbad hh pairs es _ f (fun q hq' => hq q (by simp [hq']))

/-- The other side of `FormatFoldFolds`: after any run of accepted conversions, a conversion with
a third width or precision digit, or with a conversion character other than `s`, `r`, `a`,
keeps the `BinOp`, whatever follows and whatever the items. With `FormatFoldFolds` this pins the
digit limit (`MAXDIGITS`, `Python/ast_preprocess.c:213`), the flag set and the conversion
characters `fold_binop` accepts. -/
def FormatFoldRejects : Prop :=
  ∀ (st : PState) (pairs : List (List Nat × Conv)) (lit bad : List Nat) (cf mf tf : List Ast)
    (cl ml tl l : Option Loc) (elts : List Ast),
    (∀ q ∈ pairs, q.2.Ok) → BadConv bad → bad.head? ≠ some 37 →
    foldBinop st (.node .BinOp [.node .Constant
        (.const (.str (fmtOf pairs (dbl lit ++ 37 :: bad))) :: cf) cl,
      .node .Mod mf ml, .node .Tuple (.seq elts :: tf) tl] l) =
    .node .BinOp [.node .Constant (.const (.str (fmtOf pairs (dbl lit ++ 37 :: bad))) :: cf) cl,
      .node .Mod mf ml, .node .Tuple (.seq elts :: tf) tl] l

theorem formatFoldRejects_proven : FormatFoldRejects := by
  intro st pairs lit bad cf mf tf cl ml tl l elts hq hb hh
  unfold foldBinop
  split
  · rfl
  simp only
  split
  · rfl
  rw [rejects_loop lit bad hb hh pairs elts [] _ hq]

/-- `fold_binop` changes a node only outside syntax-check mode (`Python/ast_preprocess.c:373-375`)
and only a `BinOp` whose left operand is a `str` constant, whose operator is `Mod` and whose right
operand is a `Tuple` (`:379-381`, `:384-387`). -/
def FormatFoldOnly : Prop :=
  ∀ (st : PState) (node : Ast), foldBinop st node ≠ node →
    st.syntaxCheckOnly = false ∧
    ∃ fmt cf cl mf ml elts tf tl l, node = .node .BinOp [.node .Constant (.const (.str fmt) :: cf) cl,
      .node .Mod mf ml, .node .Tuple (.seq elts :: tf) tl] l

theorem formatFoldOnly_proven : FormatFoldOnly := by
  intro st node h
  unfold foldBinop at h
  split at h
  · exact absurd rfl h
  · rename_i hs
    refine ⟨by simpa using hs, ?_⟩
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact absurd rfl h

theorem hasStarred_some : ∀ (elts : List Ast) (fs : List Ast) (lo : Option Loc),
    .node .Starred fs lo ∈ elts → hasStarred elts = true
  | [], _, _, h => by cases h
  | e :: es, fs, lo, h => by
    unfold hasStarred
    split
    · rfl
    · rcases List.mem_cons.mp h with h | h
      · subst h; rename_i hn; exact absurd rfl (hn fs lo)
      · exact hasStarred_some es fs lo h

/-- A starred item anywhere in the tuple keeps the `BinOp` as it is (`has_starred`,
`Python/ast_preprocess.c:157-168`, tested at `:387`). -/
def FormatFoldStarred : Prop :=
  ∀ (st : PState) (fmt : List Nat) (cf mf tf : List Ast) (cl ml tl l : Option Loc)
    (elts fs : List Ast) (lo : Option Loc), .node .Starred fs lo ∈ elts →
    foldBinop st (.node .BinOp [.node .Constant (.const (.str fmt) :: cf) cl, .node .Mod mf ml,
      .node .Tuple (.seq elts :: tf) tl] l) =
    .node .BinOp [.node .Constant (.const (.str fmt) :: cf) cl, .node .Mod mf ml,
      .node .Tuple (.seq elts :: tf) tl] l

theorem formatFoldStarred_proven : FormatFoldStarred := by
  intro st fmt cf mf tf cl ml tl l elts fs lo h
  unfold foldBinop
  split
  · rfl
  · simp only [hasStarred_some elts fs lo h, ↓reduceIte]

/-- The fold of `%` into an f-string: it agrees with `str.__mod__` whenever it happens
(`FormatFoldAgrees`); it happens for every format of literals and accepted conversions with as
many items (`FormatFoldFolds`), and not when a conversion has a third digit or another
character (`FormatFoldRejects`), nor with a starred item (`FormatFoldStarred`); and only a
`str % tuple` outside syntax-check mode is ever changed (`FormatFoldOnly`). -/
def FormatFoldTwin : Prop :=
  FormatFoldAgrees ∧ FormatFoldFolds ∧ FormatFoldRejects ∧ FormatFoldStarred ∧ FormatFoldOnly

theorem formatFoldTwin_proven : FormatFoldTwin :=
  ⟨formatFoldAgrees_proven, formatFoldFolds_proven, formatFoldRejects_proven,
   formatFoldStarred_proven, formatFoldOnly_proven⟩

end PyLean.PyGrammar.Check
