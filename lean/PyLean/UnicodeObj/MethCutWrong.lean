import PyLean.UnicodeObj.MethSliceProps
import PyLean.UnicodeObj.MethTailProps
import PyLean.UnicodeObj.MethPadProps
import PyLean.UnicodeObj.JrsReplace
import PyLean.UnicodeObj.JrsSplit

/-!
The `%.Ns` cut of a type name in `PyErr_Format` (`unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2661) in the `str` method entries, and wrong cuts they reject.

CPython 3.15.2 reads at most `n` bytes of `tp_name` and, when it stops at the limit, decodes with
`pconsumed`, which drops a UTF-8 sequence cut short at byte `n` (`tpCutS`). The wrong readings:
no cut (`cutNone`, what these entries said before 2026-12-22), `n` code points (`cutChars`), and
`n` bytes with the cut sequence replaced by U+FFFD (`cutRepl`, decoding without `pconsumed`).

The witness is `nmSt n`, `'A' * (n - 1) + 'é' + 'B' * 10`: its `é` straddles byte `n`. Run on
CPython 3.15.2 (difftest slice `meth`, the `ME_LONG` names): `''[o]`, `'ab'.center(o)` and
`'ab'.zfill(o)` show 199 characters of a 200-straddling name, `'ab'.startswith(o)` 99 of a
100-straddling one and `'ab'.removeprefix(o)` 49 of a 50-straddling one; `'ab'.replace('a', 'b', o)`
and `''.split(None, o)` show 199. No cut shows `n + 10`, `cutChars` and `cutRepl` show `n`.
-/

namespace PyLean.UnicodeObj.CutWrong

open PyLean PyLean.UnicodeObj

/-- Wrong: the type name uncut. -/
def cutNone (_ : Nat) (tp : String) : String := tp

/-- Wrong: the first `n` code points. -/
def cutChars (n : Nat) (tp : String) : String := String.ofList (tp.toList.take n)

def cutReplL : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs =>
    if c.utf8Size ≤ n then c :: cutReplL (n - c.utf8Size) cs
    else if n = 0 then [] else ['\uFFFD']

/-- Wrong: `n` bytes decoded with `"replace"` and no `pconsumed`, so a sequence cut at byte `n`
becomes U+FFFD. -/
def cutRepl (n : Nat) (tp : String) : String := String.ofList (cutReplL n tp.toList)

/-- A type name whose `é` straddles byte `n`. -/
def nmSt (n : Nat) : String :=
  String.ofList (List.replicate (n - 1) 'A' ++ 'é' :: List.replicate 10 'B')

theorem nmSt_lens (n : Nat) (h : n = 200 ∨ n = 100 ∨ n = 50) :
    (tpCutS n (nmSt n)).length = n - 1 ∧ (cutNone n (nmSt n)).length = n + 10 ∧
    (cutChars n (nmSt n)).length = n ∧ (cutRepl n (nmSt n)).length = n := by
  rcases h with rfl | rfl | rfl <;>
    simp only [tpCutS, cutNone, cutChars, cutRepl, nmSt, String.length_ofList,
      String.toList_ofList] <;>
    decide +kernel

theorem ts (s : String) : toString s = s := rfl

theorem validNil : Str.Valid [] := fun _ h => by cases h

/-- A wrong cut, as the witness tells it apart: its length on `nmSt n` is not `n - 1`. -/
def Wrong (W : Nat → String → String) (n : Nat) : Prop := (W n (nmSt n)).length ≠ n - 1

theorem wrong_all (n : Nat) (h : n = 200 ∨ n = 100 ∨ n = 50) :
    Wrong cutNone n ∧ Wrong cutChars n ∧ Wrong cutRepl n := by
  have := nmSt_lens n h
  unfold Wrong
  rcases h with rfl | rfl | rfl <;> omega

/-! ## `unicodeobj-meth-index-doc` -/

theorem indexDoc_rejects_of (W : Nat → String → String) (hW : Wrong W 200) : ¬IndexDocBy W := by
  intro h
  have h1 : unicodeSubscript [] (.obj (.other (nmSt 200))) =
      .error (.typeError s!"string indices must be integers, not '{W 200 (nmSt 200)}'") :=
    (h [] (.other (nmSt 200)) (by decide)).trans rfl
  have h2 : unicodeSubscript [] (.obj (.other (nmSt 200))) =
      .error (.typeError s!"string indices must be integers, not '{tpCutS 200 (nmSt 200)}'") := rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := (nmSt_lens 200 (by decide)).1
  unfold Wrong at hW
  omega

/-- What `unicodeobj-meth-index-doc` said before 2026-12-22 (review 1dc1a13b): the type name
uncut. False on 3.15.2: `''[o]` for a class named `nmSt 200` shows 199 characters. -/
theorem indexDoc_firstReading_false : ¬IndexDocBy cutNone :=
  indexDoc_rejects_of _ (wrong_all 200 (by decide)).1

theorem indexDoc_rejects : ¬IndexDocBy cutNone ∧ ¬IndexDocBy cutChars ∧ ¬IndexDocBy cutRepl :=
  have w := wrong_all 200 (by decide)
  ⟨indexDoc_rejects_of _ w.1, indexDoc_rejects_of _ w.2.1, indexDoc_rejects_of _ w.2.2⟩

/-! ## `unicodeobj-meth-startsends-doc` -/

theorem startsEnds_rejects_of (W : Nat → String → String) (hW : Wrong W 100) :
    ¬StartsEndsDocBy W := by
  intro h
  have hne1 : ∀ t, (Arg.other (nmSt 100)) ≠ .str t := fun _ e => by cases e
  have hne2 : ∀ l, (Arg.other (nmSt 100)) ≠ .tuple l := fun _ e => by cases e
  have h1 := (h [] 0 0 validNil "startswith" (-1) (Or.inl ⟨rfl, rfl⟩)).2.2.2 _ hne1 hne2
  have h2 := (startsEndsDoc_proven [] 0 0 validNil "startswith" (-1) (Or.inl ⟨rfl, rfl⟩)).2.2.2 _
    hne1 hne2
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts, Arg.tpName] at hl
  have := (nmSt_lens 100 (by decide)).1
  unfold Wrong at hW
  omega

/-- What `unicodeobj-meth-startsends-doc` said before 2026-12-22: the type name uncut. False on
3.15.2: `'ab'.startswith(o)` for a class named `nmSt 100` shows 99 characters. -/
theorem startsEndsDoc_firstReading_false : ¬StartsEndsDocBy cutNone :=
  startsEnds_rejects_of _ (wrong_all 100 (by decide)).1

theorem startsEnds_rejects :
    ¬StartsEndsDocBy cutNone ∧ ¬StartsEndsDocBy cutChars ∧ ¬StartsEndsDocBy cutRepl :=
  have w := wrong_all 100 (by decide)
  ⟨startsEnds_rejects_of _ w.1, startsEnds_rejects_of _ w.2.1, startsEnds_rejects_of _ w.2.2⟩

/-! ## `unicodeobj-meth-removeaffix-doc` -/

theorem removeAffix_rejects_of (W : Nat → String → String) (hW : Wrong W 50) :
    ¬RemoveAffixDocBy W := by
  intro h
  have hne : ∀ t, (Arg.other (nmSt 50)) ≠ .str t := fun _ e => by cases e
  have h1 := ((h [] validNil (by decide)).2.2 _ hne).1
  have h2 := ((removeAffixDoc_proven [] validNil (by decide)).2.2 _ hne).1
  have h3 := h1.symm.trans h2
  simp only [badStrBy, Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts, Arg.tpName] at hl
  have := (nmSt_lens 50 (by decide)).1
  unfold Wrong at hW
  omega

/-- What the model of `_PyArg_BadArgument` gave before 2026-12-22: the type name uncut. -/
theorem removeAffixDoc_firstReading_false : ¬RemoveAffixDocBy cutNone :=
  removeAffix_rejects_of _ (wrong_all 50 (by decide)).1

theorem removeAffix_rejects :
    ¬RemoveAffixDocBy cutNone ∧ ¬RemoveAffixDocBy cutChars ∧ ¬RemoveAffixDocBy cutRepl :=
  have w := wrong_all 50 (by decide)
  ⟨removeAffix_rejects_of _ w.1, removeAffix_rejects_of _ w.2.1, removeAffix_rejects_of _ w.2.2⟩

/-! ## `unicodeobj-meth-pad-args` -/

theorem padArgs_rejects_of (W : Nat → String → String) (hW : Wrong W 200) : ¬PadArgsBy W := by
  intro h
  have h1 : unicodeZfill [] (.other (nmSt 200)) =
      .error (.typeError s!"'{W 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    (h [] (.other (nmSt 200)) none).2.2.2.trans rfl
  have h2 : unicodeZfill [] (.other (nmSt 200)) =
      .error (.typeError s!"'{tpCutS 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := (nmSt_lens 200 (by decide)).1
  unfold Wrong at hW
  omega

/-- What `unicodeobj-meth-pad-args` said before 2026-12-22: `_PyNumber_Index` and `convert_uc`
naming the type uncut. False on 3.15.2: `'ab'.zfill(o)` for a class named `nmSt 200` shows 199
characters. -/
theorem padArgs_firstReading_false : ¬PadArgsBy cutNone :=
  padArgs_rejects_of _ (wrong_all 200 (by decide)).1

theorem padArgs_rejects : ¬PadArgsBy cutNone ∧ ¬PadArgsBy cutChars ∧ ¬PadArgsBy cutRepl :=
  have w := wrong_all 200 (by decide)
  ⟨padArgs_rejects_of _ w.1, padArgs_rejects_of _ w.2.1, padArgs_rejects_of _ w.2.2⟩

/-! ## `unicodeobj-jrs-replace-exact`, `-split-exact`, `-rsplit-exact`

Each wrong function is the documented outcome with the `TypeError` of a `count` / `maxsplit`
object without `__index__` naming its type through `W`. -/

open PyLean.UnicodeObj.Jrs PyLean.UnicodeObj.RepTab

def replaceDocW (W : Nat → String → String) (sid : Nat) (stp : String) (s : Str) (old new : MArg)
    (count : Option Arg) (mallocOk : Bool) : Py TRes :=
  match old, new, count with
  | .str .., .str .., some (.other tp) =>
    .error (.typeError s!"'{W 200 tp.name}' object cannot be interpreted as an integer")
  | _, _, _ => unicodeReplaceDoc sid stp s old new count mallocOk

def ReplaceBy (doc : Nat → String → Str → MArg → MArg → Option Arg → Bool → Py TRes) : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (old new : MArg) (count : Option Arg) (mallocOk : Bool),
    (s.length : Int) < ssizeMax → Str.Valid s → old.Valid → new.Valid →
    unicodeReplace sid stp s old new count mallocOk = doc sid stp s old new count mallocOk

theorem replace_rejects_of (W : Nat → String → String) (hW : Wrong W 200) :
    ¬ReplaceBy (replaceDocW W) := by
  intro h
  have h1 : unicodeReplace 0 "str" [] (.str 1 "str" []) (.str 2 "str" []) (some (.other (nmSt 200)))
      true = .error (.typeError s!"'{W 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    (h 0 "str" [] (.str 1 "str" []) (.str 2 "str" []) (some (.other (nmSt 200))) true (by decide)
      validNil validNil validNil).trans rfl
  have h2 : unicodeReplace 0 "str" [] (.str 1 "str" []) (.str 2 "str" []) (some (.other (nmSt 200)))
      true =
      .error (.typeError s!"'{tpCutS 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := (nmSt_lens 200 (by decide)).1
  unfold Wrong at hW
  omega

theorem replace_rejects :
    ¬ReplaceBy (replaceDocW cutNone) ∧ ¬ReplaceBy (replaceDocW cutChars) ∧
      ¬ReplaceBy (replaceDocW cutRepl) :=
  have w := wrong_all 200 (by decide)
  ⟨replace_rejects_of _ w.1, replace_rejects_of _ w.2.1, replace_rejects_of _ w.2.2⟩

def splitDocW (W : Nat → String → String) (rev : Bool) (sid : Nat) (stp : String) (s : Str)
    (sep : MArg) (maxsplit : Option Arg) : Py (List TRes) :=
  match maxsplit with
  | some (.other tp) => .error (.typeError s!"'{W 200 tp.name}' object cannot be interpreted as an integer")
  | _ => unicodeSplitDoc rev sid stp s sep maxsplit

def SplitBy (rev : Bool) (doc : Nat → String → Str → MArg → Option Arg → Py (List TRes)) : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (sep : MArg) (maxsplit : Option Arg),
    unicodeSplitCore rev sid stp s sep maxsplit = doc sid stp s sep maxsplit

theorem split_rejects_of (rev : Bool) (W : Nat → String → String) (hW : Wrong W 200) :
    ¬SplitBy rev (splitDocW W rev) := by
  intro h
  have h1 : unicodeSplitCore rev 0 "str" [] .none (some (.other (nmSt 200))) =
      .error (.typeError s!"'{W 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    (h 0 "str" [] .none (some (.other (nmSt 200)))).trans rfl
  have h2 : unicodeSplitCore rev 0 "str" [] .none (some (.other (nmSt 200))) =
      .error (.typeError s!"'{tpCutS 200 (nmSt 200)}' object cannot be interpreted as an integer") :=
    rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := (nmSt_lens 200 (by decide)).1
  unfold Wrong at hW
  omega

/-- `unicodeSplit` and `unicodeRSplit` are `unicodeSplitCore false` and `true`, so `SplitBy`
rejects for `str.split` (`UnicodeSplitExact`) and `str.rsplit` (`UnicodeRSplitExact`). -/
theorem split_rejects (rev : Bool) :
    ¬SplitBy rev (splitDocW cutNone rev) ∧ ¬SplitBy rev (splitDocW cutChars rev) ∧
      ¬SplitBy rev (splitDocW cutRepl rev) :=
  have w := wrong_all 200 (by decide)
  ⟨split_rejects_of rev _ w.1, split_rejects_of rev _ w.2.1, split_rejects_of rev _ w.2.2⟩

end PyLean.UnicodeObj.CutWrong
