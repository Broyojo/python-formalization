import PyLean.UnicodeObj.FormatPercentWrong

/-!
Whole-body property of `unicode_format_arg_format` (Objects/unicode_format.c:689-816): which
argument each conversion takes, which conversion function it calls, and which results skip
`unicode_format_arg_output`. In particular the `int` fast path of `%s %r %a` (:707-716) writes
`str(n)`, whatever the `#` flag, as the general path would.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- The context before a lone argument is taken. -/
def FCtx.setIdx (c : FCtx) (i : Int) : FCtx := { c with argidx := i }

/-- `str()`, `repr()` or `ascii()`, by conversion. -/
def pctSText (c : Nat) (v : FObj) : Py Str :=
  if c = 115 then v.strOf else if c = 114 then v.reprOf else v.asciiOf

/-- Every conversion takes the next argument (`getnextarg`, a lone argument allowed), and then:
`s r a` give `str()`, `repr()` or `ascii()` of it for `unicode_format_arg_output`, except that an
exact `int` with no width or precision is written at once as `str(n)`; `d i u o x X` are
`mainformatlong`; `e E f F g G` are `formatfloat`, written at once with no width, precision, `+`
or space; `c` is `formatchar`, written at once with no width or precision; any other character is
`unsupported format`, raised after the argument was taken. -/
def PercentArgFormatSpec : Prop :=
  ∀ (ctx : FCtx) (arg : FArg) (index : Nat),
    formatArgFormat ctx arg index =
      match getNextArg true ctx with
      | .error e => .error e
      | .ok (v, ctx') =>
        let c := arg.ch
        if c = 115 ∨ c = 114 ∨ c = 97 then
          if v.isExactInt = true ∧ arg.width = -1 ∧ arg.prec = -1 then
            (fun s => (FOut.direct s, ctx')) <$> v.strOf
          else (fun s => (FOut.viaOutput s false, ctx')) <$> pctSText c v
        else if c = 105 ∨ c = 100 ∨ c = 117 ∨ c = 111 ∨ c = 120 ∨ c = 88 then (fun r => (r, ctx')) <$> mainFormatLong ctx' v arg
        else if c = 101 ∨ c = 69 ∨ c = 102 ∨ c = 70 ∨ c = 103 ∨ c = 71 then
          (fun s => (if arg.width = -1 ∧ arg.prec = -1 ∧ arg.flags.sign = false ∧
              arg.flags.blank = false then FOut.direct s else FOut.viaOutput s true, ctx')) <$>
            formatFloatPct ctx' v arg
        else if c = 99 then
          (fun ch => (if arg.width = -1 ∧ arg.prec = -1 then FOut.direct [ch]
              else FOut.viaOutput [ch] false, ctx')) <$> formatChar ctx' arg v
        else .error (unsupportedFormat c arg.fmtstart index)

theorem longFormat10_alt (n : Int) (alt : Bool) : longFormat n 10 alt = longFormat n 10 false := by
  have h1 := longFormat_fast n alt 100 (by omega)
  have h2 := longFormat_fast n false 100 (by omega)
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [h1, h2]
  simp [docFastLong, docLongMarker]

theorem percentArgFormatSpec_proven : PercentArgFormatSpec := by
  intro ctx arg index
  unfold formatArgFormat
  cases hg : getNextArg true ctx with
  | error e => rfl
  | ok p =>
    obtain ⟨v, ctx'⟩ := p
    simp only [bind, Except.bind]
    by_cases hs : arg.ch = 115 ∨ arg.ch = 114 ∨ arg.ch = 97
    · have hb : (arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = true := by simp; omega
      simp only [hb, ↓reduceIte, hs]
      have hstr : ∀ n : Int, (FObj.int n).strOf = longFormat n 10 arg.flags.alt := by
        intro n; rw [longFormat10_alt]; rfl
      rcases hs with h | h | h <;> rw [h] <;> cases v <;>
        simp only [FObj.isExactInt, pctSText, Nat.reduceBEq, Nat.reduceEqDiff, Bool.true_and,
          Bool.false_and, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, false_and,
          true_and, beq_iff_eq, hstr] <;>
        (try split) <;> (try rename_i hw) <;>
        simp_all [Functor.map, Except.map, FObj.asUnicode, FObj.strOf] <;>
        (try (split <;> rfl)) <;>
        (try (rw [if_neg (fun hh => hw hh.1 hh.2)]; split <;> rfl))
      all_goals rfl
    · have hb : (arg.ch == 115 || arg.ch == 114 || arg.ch == 97) = false := by simp; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hs]
      by_cases hi : arg.ch = 105 ∨ arg.ch = 100 ∨ arg.ch = 117 ∨ arg.ch = 111 ∨ arg.ch = 120 ∨ arg.ch = 88
      · have h1 : (arg.ch == 105 || arg.ch == 100 || arg.ch == 117 || arg.ch == 111 || arg.ch == 120 ||
            arg.ch == 88) = true := by simp; omega
        simp only [h1, ↓reduceIte, hi]
        cases mainFormatLong ctx' v arg <;> rfl
      · have h1 : (arg.ch == 105 || arg.ch == 100 || arg.ch == 117 || arg.ch == 111 || arg.ch == 120 ||
            arg.ch == 88) = false := by simp; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hi]
        by_cases hf : arg.ch = 101 ∨ arg.ch = 69 ∨ arg.ch = 102 ∨ arg.ch = 70 ∨ arg.ch = 103 ∨ arg.ch = 71
        · have h2 : (arg.ch == 101 || arg.ch == 69 || arg.ch == 102 || arg.ch == 70 || arg.ch == 103 ||
              arg.ch == 71) = true := by simp; omega
          simp only [h2, ↓reduceIte, hf]
          cases formatFloatPct ctx' v arg with
          | error e => rfl
          | ok x =>
            simp only [Functor.map, Except.map]
            by_cases hd : arg.width = -1 ∧ arg.prec = -1 ∧ arg.flags.sign = false ∧ arg.flags.blank = false
            · have h3 : (arg.width == -1 && arg.prec == -1 && !arg.flags.sign && !arg.flags.blank) = true := by
                simp [hd]
              rw [if_pos h3, if_pos hd]; rfl
            · have h3 : ¬ (arg.width == -1 && arg.prec == -1 && !arg.flags.sign && !arg.flags.blank) = true := by
                intro h; apply hd; simpa [and_assoc] using h
              rw [if_neg h3, if_neg hd]; rfl
        · have h2 : (arg.ch == 101 || arg.ch == 69 || arg.ch == 102 || arg.ch == 70 || arg.ch == 103 ||
              arg.ch == 71) = false := by simp; omega
          simp only [h2, Bool.false_eq_true, ↓reduceIte, hf]
          by_cases hc : arg.ch = 99
          · simp only [hc, beq_self_eq_true, ↓reduceIte]
            cases formatChar ctx' arg v with
            | error e => rfl
            | ok x =>
              simp only [Functor.map, Except.map]
              by_cases hd : arg.width = -1 ∧ arg.prec = -1
              · rw [if_pos (by simp [hd]), if_pos hd]; rfl
              · rw [if_neg (by intro h; apply hd; simpa using h), if_neg hd]; rfl
          · have h3 : (arg.ch == 99) = false := by simp [hc]
            simp only [h3, Bool.false_eq_true, ↓reduceIte, hc]

/-! ## Wrong functions, refuted on CPython 3.15.2 values

```
'%r' % 'a' -> "'a'"      '%s' % True -> 'True'     '%a' % 'é' -> "'\\xe9'"
'%5q' % 1 -> ValueError: unsupported format %q at position 0      '%#s' % 5 -> '5'
```
-/

/-- `%r` gives `str()`. -/
def wrongArgFormat1 (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) :=
  formatArgFormat ctx (if arg.ch = 114 then { arg with ch := 115 } else arg) index

/-- The `int` fast path also takes a `bool`, as `PyLong_Check` would. -/
def wrongArgFormat2 (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) :=
  match getNextArg true ctx with
  | .ok (.bool b, ctx') =>
    if arg.ch = 115 then (fun s => (FOut.direct s, ctx')) <$> (FObj.int (if b then 1 else 0)).reprOf
    else formatArgFormat ctx arg index
  | _ => formatArgFormat ctx arg index

/-- `%a` gives `repr()`. -/
def wrongArgFormat3 (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) :=
  formatArgFormat ctx (if arg.ch = 97 then { arg with ch := 114 } else arg) index

/-- Reports the position of the conversion character, not of the `%`. -/
def wrongArgFormat4 (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) :=
  formatArgFormat ctx { arg with fmtstart := index } index

/-- The fast path writes `#` as `%#x` does. -/
def wrongArgFormat5 (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) :=
  match getNextArg true ctx with
  | .ok (.int n, ctx') =>
    if arg.ch = 115 ∧ arg.flags.alt then (fun s => (FOut.direct s, ctx')) <$> longFormat n 16 true
    else formatArgFormat ctx arg index
  | _ => formatArgFormat ctx arg index

theorem argFormat_cpython :
    formatArgFormat (tupleCtx [.str (lit "a")] 0 none) { ch := 114 } 1 =
      .ok (.viaOutput (lit "'a'") false, tupleCtx [.str (lit "a")] 1 none) ∧
    formatArgFormat (tupleCtx [.bool true] 0 none) { ch := 115 } 1 =
      .ok (.viaOutput (lit "True") false, tupleCtx [.bool true] 1 none) ∧
    formatArgFormat (tupleCtx [.str [0xe9]] 0 none) { ch := 97 } 1 =
      .ok (.viaOutput (lit "'\\xe9'") false, tupleCtx [.str [0xe9]] 1 none) ∧
    formatArgFormat (oneCtx (.int 1) |>.setIdx (-2)) { ch := 113, width := 5, fmtstart := 0 } 2 =
      .error (.valueError "unsupported format %q at position 0") ∧
    formatArgFormat (tupleCtx [.int 5] 0 none) { ch := 115, flags := { alt := true } } 2 =
      .ok (.direct (lit "5"), tupleCtx [.int 5] 1 none) := by
  decide +kernel

theorem wrongArgFormat_rejected :
    wrongArgFormat1 (tupleCtx [.str (lit "a")] 0 none) { ch := 114 } 1 ≠
      .ok (.viaOutput (lit "'a'") false, tupleCtx [.str (lit "a")] 1 none) ∧
    wrongArgFormat2 (tupleCtx [.bool true] 0 none) { ch := 115 } 1 ≠
      .ok (.viaOutput (lit "True") false, tupleCtx [.bool true] 1 none) ∧
    wrongArgFormat3 (tupleCtx [.str [0xe9]] 0 none) { ch := 97 } 1 ≠
      .ok (.viaOutput (lit "'\\xe9'") false, tupleCtx [.str [0xe9]] 1 none) ∧
    wrongArgFormat4 (oneCtx (.int 1) |>.setIdx (-2)) { ch := 113, width := 5, fmtstart := 0 } 2 ≠
      .error (.valueError "unsupported format %q at position 0") ∧
    wrongArgFormat5 (tupleCtx [.int 5] 0 none) { ch := 115, flags := { alt := true } } 2 ≠
      .ok (.direct (lit "5"), tupleCtx [.int 5] 1 none) := by
  decide +kernel

end PyLean.UnicodeObj
