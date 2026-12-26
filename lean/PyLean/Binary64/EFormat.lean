import PyLean.Binary64.DtoaTerm

/-!
`'%.{p}e' % x` (pystrtod.c:1261-1264, `format_float_short` at :984-1234, and `_Py_dg_dtoa`
in mode 2 at dtoa.c:2197-2814).

`format_float_short` pads the digits `_Py_dg_dtoa` returns with zeros up to `precision`
(:1095-1098, `vdigits_end = precision` for `'e'`, then the zero runs at :1174-1211), so the number
of mantissa digits is `p + 1` exactly when `_Py_dg_dtoa` returns, at most `p + 1`
characters, and every one of them a digit (`eformat_of_dtoa`).
-/

namespace PyLean.Binary64

namespace Ef

/-- A piece with no exponent marker. -/
def eFree : Piece → Prop
  | .chars c => ∀ ch ∈ c, ch ≠ 101 ∧ ch ≠ 69
  | .zeros _ => True

/-- Digits in a run of pieces. -/
def dcount : List Piece → Nat
  | [] => 0
  | .zeros n :: ps => n + dcount ps
  | .chars c :: ps => (c.filter isDigit).length + dcount ps

theorem dcount_append (a b : List Piece) : dcount (a ++ b) = dcount a + dcount b := by
  induction a with
  | nil => simp [dcount]
  | cons p ps ih =>
    cases p <;> simp only [List.cons_append, dcount, ih] <;> omega

theorem dcount_reverse (a : List Piece) : dcount a.reverse = dcount a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, dcount_append, ih]
    cases p <;> simp [dcount] <;> omega

theorem takeWhile_all (q : Nat → Bool) : ∀ c : List Nat, (∀ ch ∈ c, q ch = true) →
    c.takeWhile q = c
  | [], _ => rfl
  | a :: r, h => by
    rw [List.takeWhile_cons, if_pos (h a (by simp)), takeWhile_all q r (fun ch hc => h ch (by simp [hc]))]

theorem md_append (ps qs : List Piece) (h : ∀ p ∈ ps, eFree p) :
    mantissaDigits (ps ++ qs) = dcount ps + mantissaDigits qs := by
  induction ps with
  | nil => simp [dcount]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    cases p with
    | zeros n => simp only [List.cons_append, mantissaDigits, dcount, ht]; omega
    | chars c =>
      have hc : c.takeWhile (fun ch => ch != 101 && ch != 69) = c :=
        takeWhile_all _ c (fun ch hch => by have := hp ch hch; simp [this.1, this.2])
      simp only [List.cons_append, mantissaDigits, dcount, hc, beq_self_eq_true, ↓reduceIte, ht]
      omega

theorem md_e (r : List Nat) (qs : List Piece) : mantissaDigits (.chars (101 :: r) :: qs) = 0 := by
  simp [mantissaDigits, List.takeWhile]

theorem go_facts : ∀ l : List Piece, (∀ p ∈ l, eFree p) →
    (∀ p ∈ format_float_short.dropDot.go l, eFree p) ∧
      dcount (format_float_short.dropDot.go l) = dcount l := by
  intro l
  induction l with
  | nil => intro _; simp [format_float_short.dropDot.go, dcount]
  | cons p ps ih =>
    intro h
    have hp := h p (by simp)
    have hps : ∀ q ∈ ps, eFree q := fun q hq => h q (by simp [hq])
    cases p with
    | zeros n =>
      cases n with
      | zero =>
        simp only [format_float_short.dropDot.go]
        obtain ⟨a, b⟩ := ih hps
        exact ⟨a, by simp [dcount, b]⟩
      | succ n =>
        simp only [format_float_short.dropDot.go]
        exact ⟨h, by trivial⟩
    | chars c =>
      cases c with
      | nil =>
        simp only [format_float_short.dropDot.go]
        obtain ⟨a, b⟩ := ih hps
        exact ⟨a, by simp [dcount, b]⟩
      | cons a cs =>
        simp only [format_float_short.dropDot.go]
        split
        · rename_i hl
          refine ⟨?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with hq | hq
            · subst hq
              intro ch hch
              exact hp ch (List.dropLast_subset _ hch)
            · exact hps q hq
          · have hne : a :: cs ≠ [] := by simp
            have e := List.dropLast_concat_getLast hne
            have hg : (a :: cs).getLast hne = 46 := by
              rw [List.getLast?_eq_getLast hne] at hl; simpa using hl
            rw [hg] at e
            simp only [dcount]
            conv => rhs; rw [← e]
            simp [List.filter_append, isDigit]
        · exact ⟨h, by trivial⟩

theorem dropDot_facts (l : List Piece) (h : ∀ p ∈ l, eFree p) :
    (∀ p ∈ format_float_short.dropDot l, eFree p) ∧
      dcount (format_float_short.dropDot l) = dcount l := by
  unfold format_float_short.dropDot
  obtain ⟨a, b⟩ := go_facts l.reverse (by simpa using h)
  exact ⟨by simpa using a, by rw [dcount_reverse, b, dcount_reverse]⟩

theorem digit_eFree {c : List Nat} (h : ∀ ch ∈ c, isDigit ch = true) : eFree (.chars c) := by
  intro ch hch
  have := h ch hch
  simp [isDigit] at this
  omega

theorem filter_digits {c : List Nat} (h : ∀ ch ∈ c, isDigit ch = true) :
    (c.filter isDigit).length = c.length := by
  rw [List.filter_eq_self.2 h]

theorem sgn_facts (b s : Bool) :
    (∀ q ∈ (if b = true then [Piece.chars [45]] else if s = true then [Piece.chars [43]] else []),
      eFree q) ∧
    dcount (if b = true then [Piece.chars [45]] else if s = true then [Piece.chars [43]] else []) = 0 := by
  cases b <;> cases s <;> simp [eFree, dcount, isDigit]

theorem fin_count (X : List Piece) (n : Nat) (hX : ∀ q ∈ X, eFree q) (hX0 : dcount X = n)
    (alt : Bool) (c : Nat) (hc : c = 69 ∨ c = 101) (e : List Nat) :
    mantissaDigits ((if alt = true then X else format_float_short.dropDot X) ++ [Piece.chars (c :: e)]) = n := by
  have hm : mantissaDigits [Piece.chars (c :: e)] = 0 := by
    rcases hc with h | h <;> subst h <;> simp [mantissaDigits, List.takeWhile]
  cases alt
  · obtain ⟨a, b⟩ := dropDot_facts X hX
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [md_append _ _ a, b, hX0, hm, Nat.add_zero]
  · simp only [↓reduceIte]
    rw [md_append _ _ hX, hX0, hm, Nat.add_zero]

end Ef

open Ef in
/-- `format_float_short` for `'e'` with `precision = p + 1` (pystrtod.c:1095-1098 sets
`use_exp`, `vdigits_end = precision`; :1174-1211 pad): when `_Py_dg_dtoa` in mode 2 returns
at most `p + 1` characters, all of them digits, the mantissa has exactly `p + 1` digits,
whatever the sign and flags. -/
theorem eformat_of_dtoa (x : F64) (p : Nat) (fl : DtsFlags) (upper : Bool) (out : DtoaOut)
    (h : _Py_dg_dtoa x 2 ((p : Int) + 1) = some out) (hd : ∀ c ∈ out.digits, isDigit c = true)
    (hl : out.digits.length ≤ p + 1) :
    (format_float_short x 101 2 ((p : Int) + 1) fl upper).map (fun r => mantissaDigits r.1) =
      some (p + 1) := by
  replace h : _Py_dg_dtoa x ((2 : Nat) : Int) ((p : Int) + 1) = some out := h
  unfold format_float_short
  rw [h]
  simp only
  generalize hD : out.digits = D at hd hl
  have hnot : (decide ((D.length : Int) ≠ 0) && !isDigit (D.headD 0)) = false := by
    cases D with
    | nil => simp
    | cons a r => simp [hd a (by simp)]
  have hnot' : ((D.length : Int) != 0 && !isDigit (D.headD 0)) = false := by
    simpa using hnot
  simp only [hnot', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.map_some]
  have hv : (if 1 < (p : Int) + 1 then (p : Int) + 1 else 1) = (p : Int) + 1 := by split <;> omega
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hv,
    show ¬ ((1 : Int) ≤ 0) by omega, show (0 : Int) < 1 by omega, decide_true, Bool.true_and,
    show Int.toNat 1 = 1 from rfl]
  congr 1
  obtain ⟨sg1, sg2⟩ := sgn_facts
    (if (fl.no_neg_0 && out.sign && ((D.length : Int) == 0 || (D.length : Int) == 1 && D.head? == some 48)) = true
      then false else out.sign) fl.sign
  generalize (if (if (fl.no_neg_0 && out.sign && ((D.length : Int) == 0 || (D.length : Int) == 1 && D.head? == some 48)) = true
      then false else out.sign) = true then [Piece.chars [45]] else if fl.sign = true then [Piece.chars [43]] else []) = S at sg1 sg2 ⊢
  have h46 : isDigit 46 = false := rfl
  cases D with
  | nil =>
    refine fin_count _ _ ?_ ?_ _ _ (by cases upper <;> simp) _
    · simp [eFree]
      intro q hq
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact sg1 q hq
      all_goals (subst hq; simp)
    · simp [dcount_append, dcount, sg2, h46]; omega
  | cons a r =>
    have ha := hd a (by simp)
    have hr : ∀ ch ∈ r, isDigit ch = true := fun ch hc => hd ch (by simp [hc])
    have hrE : ∀ ch ∈ r, ch ≠ 101 ∧ ch ≠ 69 := digit_eFree hr
    have haE : a ≠ 101 ∧ a ≠ 69 := by simp [isDigit] at ha; omega
    simp only [List.length_cons] at hl
    refine fin_count _ _ ?_ ?_ _ _ (by cases upper <;> simp) _
    · simp [show (1 : Int) ≤ (r.length : Int) + 1 by omega, show ¬ ((r.length : Int) + 1 < 1) by omega]
      intro q hq
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact sg1 q hq
      all_goals (subst hq; simp [eFree, haE]; try exact hrE)
    · simp [dcount_append, dcount, sg2, filter_digits hr, h46, ha,
        show (1 : Int) ≤ (r.length : Int) + 1 by omega, show ¬ ((r.length : Int) + 1 < 1) by omega]
      omega

end PyLean.Binary64
