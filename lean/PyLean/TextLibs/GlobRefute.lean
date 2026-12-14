import PyLean.TextLibs.GlobPure

/-! `glob.translate` inherits the bracket defect of `fnmatch._translate`
(`bugs/textlibs-fnmatch-range-removal-exposes-negation.yaml`): removing the empty range `b-a` from
`[b-a!x]` leaves `!x`, which `Lib/fnmatch.py:175-176` then reads as a negation. Through
`glob.translate` (`Lib/glob.py:327`) the segment `[b-a!]` becomes `.`, which under `(?s:` also
matches the separator. -/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV)
open PyLean.TextLibs.Fnmatch (S reOpen reClose)

/-- For every one-segment bracket pattern `[` + `st` + `]` (no `]` and no `/` in `st`) that does not
start with `!` (so it is `[seq]`, not `[!seq]`), and every `recursive` and `include_hidden`,
`glob.translate` with the default separators gives neither `(?s:.)\z` (any character, the separator
included) nor a regex that starts with the negated set `(?s:[^`. -/
def GlobBracketNotNegated : Prop :=
  ∀ st : S, st.head? ≠ some 33 → 93 ∉ st → 47 ∉ st → ∀ rec incl : Bool,
    translate (.pv ⟨false, 91 :: st ++ [93]⟩) rec incl [] ≠ .ok (reOpen ++ [46] ++ reClose) ∧
    ∀ r, translate (.pv ⟨false, 91 :: st ++ [93]⟩) rec incl [] = .ok r → (r.drop 4).take 2 ≠ [91, 94]

/-- `glob.translate('[b-a!]')` is `'(?s:.)\z'` (run on 3.15.2): the bracket that should match only
`!` matches every character, `/` included. -/
theorem glob_translate_bang_any :
    translate (.pv ⟨false, [91, 98, 45, 97, 33, 93]⟩) false false [] = .ok (reOpen ++ [46] ++ reClose) := by
  decide +kernel

/-- `glob.translate('[b-a!x]')` is `'(?s:[^x])\z'` (run on 3.15.2): every character but `x`, `/`
included, where `!` and `x` were meant. -/
theorem glob_translate_bang_neg :
    translate (.pv ⟨false, [91, 98, 45, 97, 33, 120, 93]⟩) false false [] =
      .ok (reOpen ++ [91, 94, 120, 93] ++ reClose) := by
  decide +kernel

theorem globBracketNotNegated_refuted : ¬ GlobBracketNotNegated := by
  intro h
  exact (h [98, 45, 97, 33] (by decide) (by decide) (by decide) false false).1 glob_translate_bang_any

/-! ### Runs of `translate` on 3.15.2 (each checked against the interpreter) -/

/-- `translate('**', recursive=True)` is `'(?s:(?:[^/.][^/]*/)*(?:[^/.][^/]*)?)\z'`. -/
theorem translate_rec_any :
    translate (.pv ⟨false, [42, 42]⟩) true false [] =
      .ok ([40, 63, 115, 58] ++ "(?:[^/.][^/]*/)*(?:[^/.][^/]*)?".toList.map Char.toNat ++ [41, 92, 122]) := by
  decide +kernel

/-- `translate('a/**/**/b', recursive=True)` is `'(?s:a/(?:[^/.][^/]*/)*b)\z'`: the second `**`
adds nothing. -/
theorem translate_rec_twice :
    translate (.pv ⟨false, "a/**/**/b".toList.map Char.toNat⟩) true false [] =
      .ok ("(?s:a/(?:[^/.][^/]*/)*b)\\z".toList.map Char.toNat) := by
  decide +kernel

/-- `translate('.a/*b')` is `'(?s:\.a/(?!\.)[^/]*b)\z'`. -/
theorem translate_hidden :
    translate (.pv ⟨false, ".a/*b".toList.map Char.toNat⟩) false false [] =
      .ok ("(?s:\\.a/(?!\\.)[^/]*b)\\z".toList.map Char.toNat) := by
  decide +kernel

/-- `translate('x', seps=('', ''))` raises `PatternError('unterminated character set at position
0')`. -/
theorem translate_empty_class :
    translate (.pv ⟨false, [120]⟩) false false [[], []] =
      .error (.named "PatternError" "unterminated character set at position 0") := by
  decide +kernel

/-- `translate('aXYbXYXYc', seps=['XY'])` is `'(?s:aXYbXYXYc)\z'`: a multi-character separator is
split on literally. -/
theorem translate_multichar_sep :
    translate (.pv ⟨false, "aXYbXYXYc".toList.map Char.toNat⟩) false false [[88, 89]] =
      .ok ("(?s:aXYbXYXYc)\\z".toList.map Char.toNat) := by
  decide +kernel

end PyLean.TextLibs.Glob
