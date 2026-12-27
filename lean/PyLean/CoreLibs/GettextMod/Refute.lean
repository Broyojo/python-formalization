import PyLean.CoreLibs.GettextMod.PluralRows

/-! `c2py` against C where `||` and `&&` give a number. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean

/-- For every plural expression, and every `n` for which no step leaves the unsigned 64-bit numbers, the function that `c2py` makes gives the value
that C gives, or raises ZeroDivisionError where C divides by zero. This is `CValueLaw` without its condition on `||` and `&&`. -/
def C2pyIsC : Prop := ∀ (s : Str) (l : List Tok) (e : Ex) (n : Nat), Lex asciiWord s (l ++ [.eof]) → Gram 0 l e → e.fits n →
  e.val n = match e.c n with | some v => .ok (v : Int) | none => .error zeroDiv
/-- `n||5`: 5 for 0, where C has 1. -/
theorem c2pyIsC_refuted : ¬ C2pyIsC := fun h => by
  have := h (cs "n||5") [.n, .op .or, .num (cs "5")] (.bin .or .n (.num 5)) 0 ((lex_iff asciiWord_word _ _).2 (by decide +kernel))
    ((Gram.bin (o := .or) (((Gram.n).le (l := 1) (by decide) (by decide))) (((Gram.num (cs "5")).le (l := 2) (by decide) (by decide)))).le (by decide) (by decide))
    ⟨(by decide : (0 : Nat) < 2 ^ 64), fun _ => (by decide : (5 : Nat) < 2 ^ 64)⟩
  exact absurd this (by decide +kernel)

end PyLean.CoreLibs.GettextMod
