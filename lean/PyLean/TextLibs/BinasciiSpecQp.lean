import PyLean.TextLibs.BinasciiRest

/-!
What `binascii.a2b_qp` and `binascii.b2a_qp` give for every byte string, CPython 3.15.2.

The decoder is specified by a grammar: every byte string is a row of pieces in one way, and each piece has a value. The
encoder is specified by the lines it writes: which bytes are written as `=XX`, and that a soft line break stands where
the next byte would bring the line to 76 characters.
-/

set_option linter.deprecated false

namespace PyLean.TextLibs.Binascii

open PyLean

/-! ### The decoder: a grammar -/

/-- A piece of quoted-printable text. -/
inductive QpPiece where
  /-- a byte other than `=` -/
  | lit (c : Nat)
  /-- `=XX`, two hexadecimal digits in either case -/
  | hex (a b : Nat)
  /-- `==` -/
  | twice
  /-- a soft line break `=\n` -/
  | soft
  /-- a soft line break `=\r...\n`: all from the `\r` to the next `\n` -/
  | softCr (junk : List Nat)
  /-- `=\r...` with no `\n` up to the end -/
  | cutCr (junk : List Nat)
  /-- `=` as the last byte -/
  | cut
  /-- a `=` before anything else, which stays as it is -/
  | bare
  deriving Repr, DecidableEq

def QpPiece.text : QpPiece → List Nat
  | .lit c => [c]
  | .hex a b => [61, a, b]
  | .twice => [61, 61]
  | .soft => [61, 10]
  | .softCr j => 61 :: 13 :: (j ++ [10])
  | .cutCr j => 61 :: 13 :: j
  | .cut => [61]
  | .bare => [61]

/-- The decoded bytes of a piece; in a header `_` is a space. -/
def QpPiece.value (header : Bool) : QpPiece → List Nat
  | .lit c => [if header ∧ c = 95 then 32 else c]
  | .hex a b => [digitValue a * 16 + digitValue b]
  | .twice => [61]
  | .bare => [61]
  | .soft | .softCr _ | .cutCr _ | .cut => []

/-- `0`-`9`, `A`-`F` or `a`-`f`. -/
def IsHexDigit (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)

/-- When a piece may stand before the text `rest`. -/
def QpPiece.fits (rest : List Nat) : QpPiece → Prop
  | .lit c => c ≠ 61
  | .hex a b => IsHexDigit a ∧ IsHexDigit b
  | .twice | .soft => True
  | .softCr j => 10 ∉ j
  | .cutCr j => 10 ∉ j ∧ rest = []
  | .cut => rest = []
  | .bare => ∃ a t, rest = a :: t ∧ a ≠ 10 ∧ a ≠ 13 ∧ a ≠ 61 ∧ ¬ ∃ b u, t = b :: u ∧ IsHexDigit a ∧ IsHexDigit b

def qpText (ps : List QpPiece) : List Nat := ps.flatMap QpPiece.text

def QpGrammar : List QpPiece → Prop
  | [] => True
  | p :: ps => p.fits (qpText ps) ∧ QpGrammar ps

/-- What `a2b_qp(data, header)` does with any arguments: the text is read by the grammar, which reads every text. -/
def QpDecodeLaw (f : Data → Py Bool → Py (List Nat)) : Prop :=
  (∀ s : List Nat, ∃ ps, QpGrammar ps ∧ qpText ps = s) ∧
  (∀ ps h, QpGrammar ps → f (.bytes (qpText ps)) (.ok h) = .ok (ps.flatMap (QpPiece.value h))) ∧
  (∀ s h, (∀ c ∈ s, c < 128) → f (.str s) h = f (.bytes s) h) ∧
  (∀ s h, (∃ c ∈ s, 128 ≤ c) →
    f (.str s) h = .error (.valueError "string argument should contain only ASCII characters")) ∧
  (∀ t e h, f (.notBuffer t) h =
      .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'") ∧
    f (.raises t e) h = .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'")) ∧
  (∀ s e, f (.bytes s) (.error e) = .error e)

theorem isHexChar_iff (c : Nat) : isHexChar c = true ↔ IsHexDigit c := by
  simp only [isHexChar, IsHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem digitValue_lt (c : Nat) (h : IsHexDigit c) : digitValue c < 16 := by
  unfold IsHexDigit at h
  unfold digitValue
  repeat' split
  all_goals omega

theorem qpSkip_lf : ∀ (j r : List Nat), 10 ∉ j → qpSkipLine (j ++ 10 :: r) = r := by
  intro j r
  induction j with
  | nil => intro _; rfl
  | cons c t ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, qpSkipLine.eq_3 _ _ (by omega)]
    exact ih h.2

theorem qpSkip_none : ∀ j : List Nat, 10 ∉ j → qpSkipLine j = [] := by
  intro j
  induction j with
  | nil => intro _; rfl
  | cons c t ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    rw [qpSkipLine.eq_3 _ _ (by omega)]
    exact ih h.2

theorem qpLoop_nil (h : Bool) (f : Nat) : a2bQpLoop h f [] = [] := by cases f <;> rfl

theorem qpLoop_bare (h : Bool) (f a : Nat) (t : List Nat) (h1 : a ≠ 10) (h2 : a ≠ 13) (h3 : a ≠ 61)
    (h4 : ¬ ∃ b u, t = b :: u ∧ IsHexDigit a ∧ IsHexDigit b) :
    a2bQpLoop h (f + 1) (61 :: a :: t) = 61 :: a2bQpLoop h f (a :: t) := by
  cases t with
  | nil => simp [a2bQpLoop, h1, h2, h3]
  | cons b u =>
    have : (isHexChar a && isHexChar b) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      rw [Bool.and_eq_true, isHexChar_iff, isHexChar_iff] at hc
      exact h4 ⟨b, u, rfl, hc.1, hc.2⟩
    simp [a2bQpLoop, h1, h2, h3, this]

theorem qpLoop_grammar (h : Bool) : ∀ (ps : List QpPiece) (f : Nat), QpGrammar ps → (qpText ps).length < f →
    a2bQpLoop h f (qpText ps) = ps.flatMap (QpPiece.value h) := by
  intro ps
  induction ps with
  | nil => intro f _ _; exact qpLoop_nil h f
  | cons p ps ih =>
    intro f ⟨hp, hg⟩ hf
    have hd : qpText (p :: ps) = p.text ++ qpText ps := by simp [qpText]
    rw [hd] at hf ⊢
    rw [List.length_append] at hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [List.flatMap_cons]
    have hl : 1 ≤ p.text.length := by cases p <;> simp [QpPiece.text]
    have ih' := ih f hg (by omega)
    cases p with
    | lit c =>
      have hc : c ≠ 61 := hp
      simp only [QpPiece.text, QpPiece.value, List.cons_append, List.nil_append, a2bQpLoop, if_neg hc, ih']
      by_cases h95 : c = 95 <;> cases h <;> simp [h95]
    | hex a b =>
      obtain ⟨ha, hb⟩ : IsHexDigit a ∧ IsHexDigit b := hp
      have h1 : a ≠ 10 ∧ a ≠ 13 ∧ a ≠ 61 := by unfold IsHexDigit at ha; omega
      have hlt := digitValue_lt a ha
      have hlt' := digitValue_lt b hb
      have : (isHexChar a && isHexChar b) = true := by
        rw [Bool.and_eq_true, isHexChar_iff, isHexChar_iff]; exact ⟨ha, hb⟩
      have h256 : (digitValue a * 16 + digitValue b) % 256 = digitValue a * 16 + digitValue b := Nat.mod_eq_of_lt (by omega)
      simp [QpPiece.text, QpPiece.value, a2bQpLoop, h1, this, ih', h256]
    | twice => simp [QpPiece.text, QpPiece.value, a2bQpLoop, ih']
    | soft => simp [QpPiece.text, QpPiece.value, a2bQpLoop, ih']
    | softCr j =>
      have hj : 10 ∉ j := hp
      simp [QpPiece.text, QpPiece.value, a2bQpLoop, qpSkip_lf j _ hj, ih']
    | cutCr j =>
      obtain ⟨hj, hr⟩ : 10 ∉ j ∧ qpText ps = [] := hp
      rw [hr] at ih' ⊢
      rw [← ih']
      simp [QpPiece.text, QpPiece.value, a2bQpLoop, qpSkip_none j hj, qpLoop_nil]
    | cut =>
      have hr : qpText ps = [] := hp
      rw [hr] at ih' ⊢
      rw [← ih']
      simp [QpPiece.text, QpPiece.value, a2bQpLoop, qpLoop_nil]
    | bare =>
      obtain ⟨a, t, hr, h1, h2, h3, h4⟩ := hp
      rw [← ih', hr]
      simp only [QpPiece.text, QpPiece.value, List.cons_append, List.nil_append]
      exact qpLoop_bare h f a t h1 h2 h3 h4

theorem splitLf (s : List Nat) : 10 ∉ s ∨ ∃ j r, s = j ++ 10 :: r ∧ 10 ∉ j := by
  induction s with
  | nil => simp
  | cons c t ih =>
    by_cases hc : c = 10
    · right; exact ⟨[], t, by simp [hc], by simp⟩
    · rcases ih with h | ⟨j, r, rfl, h⟩
      · left; simp [h, Ne.symm hc]
      · right; exact ⟨c :: j, r, rfl, by simp [h, Ne.symm hc]⟩

theorem qpGrammar_total : ∀ (n : Nat) (s : List Nat), s.length ≤ n → ∃ ps, QpGrammar ps ∧ qpText ps = s := by
  intro n
  induction n with
  | zero => intro s h; exact ⟨[], trivial, by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl⟩
  | succ n ih =>
    intro s hs
    have add : ∀ (p : QpPiece) (r : List Nat), s = p.text ++ r → p.fits r → ∃ ps, QpGrammar ps ∧ qpText ps = s := by
      intro p r e hf
      have hl : 1 ≤ p.text.length := by cases p <;> simp [QpPiece.text]
      have hlen := congrArg List.length e
      rw [List.length_append] at hlen
      obtain ⟨ps, hg, ht⟩ := ih r (by omega)
      exact ⟨p :: ps, ⟨by rw [ht]; exact hf, hg⟩, by rw [e, ← ht]; simp [qpText]⟩
    match s, hs, add with
    | [], _, _ => exact ⟨[], trivial, rfl⟩
    | c :: r, _, add =>
      by_cases hc : c = 61
      · subst hc
        match r, add with
        | [], add => exact add .cut [] rfl rfl
        | a :: t, add =>
          by_cases h1 : a = 10
          · subst h1; exact add .soft t rfl trivial
          by_cases h2 : a = 13
          · subst h2
            rcases splitLf t with h | ⟨j, r, rfl, h⟩
            · exact add (.cutCr t) [] (by simp [QpPiece.text]) ⟨h, rfl⟩
            · exact add (.softCr j) r (by simp [QpPiece.text]) h
          by_cases h3 : a = 61
          · subst h3; exact add .twice t rfl trivial
          by_cases h4 : ∃ b u, t = b :: u ∧ IsHexDigit a ∧ IsHexDigit b
          · obtain ⟨b, u, rfl, ha, hb⟩ := h4
            exact add (.hex a b) u rfl ⟨ha, hb⟩
          · exact add .bare (a :: t) rfl ⟨a, t, rfl, h1, h2, h3, h4⟩
      · exact add (.lit c) r rfl hc

theorem qpDecode_proven : QpDecodeLaw a2bQpA := by
  refine ⟨fun s => qpGrammar_total _ s (Nat.le_refl _), fun ps h hg => ?_, fun s h hs => ?_, fun s h ⟨c, hc, hs⟩ => ?_,
    fun t e h => ⟨rfl, rfl⟩, fun s e => rfl⟩
  · show Except.ok _ = _
    rw [qpLoop_grammar h ps _ hg (Nat.lt_succ_self _)]
  · have : s.all (· < 128) = true := by simpa using hs
    simp only [a2bQpA, a2bQp, asciiBuffer, this, if_true]
  · have : s.all (· < 128) = false := by
      rw [List.all_eq_false]; exact ⟨c, hc, by simpa using hs⟩
    simp [a2bQpA, asciiBuffer, this, bind, Except.bind]

end PyLean.TextLibs.Binascii
