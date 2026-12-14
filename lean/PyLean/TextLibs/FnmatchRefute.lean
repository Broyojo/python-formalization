import PyLean.TextLibs.FnmatchApi

/-! A bracket that does not start with `!` is never translated to a negated set. Refuted: removing
the empty range `b-a` from `[b-a!x]` leaves `!x`, which `Lib/fnmatch.py:175-176` then reads as a
negation. -/

namespace PyLean.TextLibs.Fnmatch

open PyLean

/-- For every bracket `[` + `st` + `]` that closes at its last character (`]` nowhere in `st`) and
whose `st` does not start with `!` (so it is `[seq]`, not `[!seq]`), `translate` gives neither
`(?s:.)\z` (any character) nor a regex that starts with the negated set `(?s:[^`. -/
def BracketNotNegated : Prop :=
  ∀ st : S, st.head? ≠ some 33 → 93 ∉ st →
    translate (.str (91 :: st ++ [93])) ≠ .ok (reOpen ++ [46] ++ reClose) ∧
    ∀ r, translate (.str (91 :: st ++ [93])) = .ok r → (r.drop 4).take 2 ≠ [91, 94]

/-- `translate('[b-a!]')` is `'(?s:.)\z'`: the bracket that should match only `!` matches every
character. -/
theorem translate_bang_any :
    translate (.str [91, 98, 45, 97, 33, 93]) = .ok (reOpen ++ [46] ++ reClose) := by
  decide +kernel

/-- `translate('[b-a!x]')` is `'(?s:[^x])\z'`: every character but `x`, where `!` and `x` were
meant. -/
theorem translate_bang_neg :
    translate (.str [91, 98, 45, 97, 33, 120, 93]) =
      .ok (reOpen ++ [91, 94, 120, 93] ++ reClose) := by
  decide +kernel

theorem bracketNotNegated_refuted : ¬ BracketNotNegated := by
  intro h
  exact (h [98, 45, 97, 33] (by decide) (by decide)).1 translate_bang_any

end PyLean.TextLibs.Fnmatch
