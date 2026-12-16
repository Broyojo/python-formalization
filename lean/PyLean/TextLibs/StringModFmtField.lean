import PyLean.TextLibs.StringModFmtGen

/-!
`Formatter.format_field`, `Lib/string/__init__.py:281-282`: `return format(value, format_spec)`.
The body is one call of the builtin, so what it does is seen through a `Formatter`: for every
builtins structure `B` (`format` an arbitrary fallible function of the value and the spec), every
argument and every spec without braces, `Formatter().format("{0:" + spec + "}", v)` is
`format(v, spec)` (with `args[0]` read through `B.getitem`), its exception included; and in a
subclass that overrides `format_field`, the override is what runs, with the same two arguments.
-/

namespace PyLean.TextLibs.StringMod

open PyLean
open PyLean.UnicodeObj (markupNext parserItem specScan parseField fieldNameScan isBrace MField)

/-- No `{` and no `}`: the spec is literal text, which `_vformat` expands to itself. -/
def braceFree (s : Str) : Prop := ∀ c ∈ s, c ≠ 123 ∧ c ≠ 125

theorem specScan_free : ∀ (s acc : Str) (e : Bool), braceFree s →
    specScan (s ++ [125]) 1 acc e = .ok (acc ++ s, e, [])
  | [], acc, e, _ => by simp [specScan]
  | c :: cs, acc, e, h => by
    obtain ⟨h1, h2⟩ := h c (by simp)
    have hcs : braceFree cs := fun x hx => h x (by simp [hx])
    simp only [List.cons_append, specScan, beq_iff_eq, h1, h2, if_false]
    rw [specScan_free cs (acc ++ [c]) e hcs]
    simp

theorem takeWhile_free (s : Str) (h : braceFree s) : s.takeWhile (fun c => !isBrace c) = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := h c (by simp)
    have : (!isBrace c) = true := by simp [isBrace, h1, h2]
    simp only [List.takeWhile_cons, this, if_true]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem dropWhile_free (s : Str) (h : braceFree s) : s.dropWhile (fun c => !isBrace c) = [] := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := h c (by simp)
    have : (!isBrace c) = true := by simp [isBrace, h1, h2]
    simp only [List.dropWhile_cons, this, if_true]
    exact ih (fun x hx => h x (by simp [hx]))

theorem parserRun_nil (k : Nat) : parserRun (k + 1) [] = ⟨[], Option.none⟩ := rfl

/-- The one field of `"{0:" + s + "}"`. -/
theorem parse_field (s : Str) (h : braceFree s) :
    fParse (.str ([123, 48, 58] ++ s ++ [125])) =
      .ok ⟨[([], some [48], some s, Option.none)], Option.none⟩ := by
  have hs := specScan_free s [] false h
  simp only [List.nil_append] at hs
  have hm : markupNext ([123, 48, 58] ++ s ++ [125]) =
      .ok (some ([], some ⟨[48], some s, 0, false⟩, [])) := by
    simp [markupNext, isBrace, parseField, fieldNameScan, hs, bind, Except.bind, pure, Except.pure]
  have hl : ([123, 48, 58] ++ s ++ [125]).length = (s.length + 3) + 1 := by simp
  simp only [fParse]
  rw [hl, parserRun, hm]
  simp only [parserRun_nil, parserItem]
  rfl

/-- A literal spec: one literal item, or none for `""`. -/
theorem parse_literal (s : Str) (h : braceFree s) :
    fParse (.str s) = .ok ⟨if s = [] then [] else [(s, Option.none, Option.none, Option.none)], Option.none⟩ := by
  cases s with
  | nil => rfl
  | cons c cs =>
    have ht := takeWhile_free (c :: cs) h
    have hd := dropWhile_free (c :: cs) h
    have hm : markupNext (c :: cs) = .ok (some (c :: cs, Option.none, [])) := by
      unfold markupNext
      rw [hd, ht]
      rfl
    simp only [fParse, List.length_cons]
    rw [parserRun, hm]
    simp only [parserRun_nil, parserItem]
    simp

theorem fnsFirst_zero : fnsFirst [48] = .ok (.int 0) := by decide +kernel

/-- The `Formatter` whose `format_field` is `ff` and every other method `Formatter`'s. -/
def withFormatField {O : Type} (B : FB O) (ff : O → Str → Py Str) : FSelf O :=
  buildSelf B { baseDefault B with formatField := ff }

theorem format_one_field {O : Type} (B : FB O) (ff : O → Str → Py Str) (v : O) (s : Str)
    (h : braceFree s) :
    fFormat B (withFormatField B ff) (.str ([123, 48, 58] ++ s ++ [125])) [v] [] =
      match B.getitem (B.tuple [v]) (.int 0) with
      | .error e => .error e
      | .ok o => ff o s := by
  have hp1 := parse_field s h
  have hp2 := parse_literal s h
  simp only [fFormat, withFormatField, buildSelf, baseDefault, fVformat, defaultVI, fVformatI, hp1,
    bind, Except.bind, vfLoop, fnsFirst_zero, renumber, fGetField, fGetValue, fnsRest, UnicodeObj.isFieldStop,
    pure, Except.pure]
  cases hg : B.getitem (B.tuple [v]) (.int 0) with
  | error e => simp [hg]
  | ok o =>
    by_cases hs : s = []
    · subst hs
      simp [hg, walkRest, UnicodeObj.fieldNameNext, fConvertField, hp2, vfLoop, FS.ofOpt,
        fCheckUnused, defaultVI, fVformatI, bind, Except.bind, pure, Except.pure]
      cases ff o [] <;> simp
    · simp [hg, walkRest, UnicodeObj.fieldNameNext, fConvertField, hp2, hs, vfLoop, FS.ofOpt,
        fCheckUnused, defaultVI, fVformatI, bind, Except.bind, pure, Except.pure]
      cases ff o s <;> simp

/-- `Formatter.format_field` for every builtins structure, argument and literal spec:
`Formatter().format("{0:" + spec + "}", v)` is `format(args[0], spec)`, or the exception of reading
`args[0]` or of `format`; and a subclass's `format_field` override `ff` is what is called, with the
same object and spec, its result or exception being the call's. So `str(value)`, `format(value, '')`
(the spec dropped), `format(str(value), spec)` and swapped arguments each fail for some `B`. -/
def FormatFieldSpec : Prop :=
  ∀ (O : Type) (B : FB O) (v : O) (s : Str), braceFree s →
    fFormat B (defaultSelf B) (.str ([123, 48, 58] ++ s ++ [125])) [v] [] =
      (match B.getitem (B.tuple [v]) (.int 0) with
       | .error e => .error e
       | .ok o => B.format o s) ∧
    ∀ ff : O → Str → Py Str,
      fFormat B (withFormatField B ff) (.str ([123, 48, 58] ++ s ++ [125])) [v] [] =
        match B.getitem (B.tuple [v]) (.int 0) with
        | .error e => .error e
        | .ok o => ff o s

theorem formatFieldSpec_proven : FormatFieldSpec := by
  intro O B v s h
  refine ⟨?_, fun ff => format_one_field B ff v s h⟩
  have e : defaultSelf B = withFormatField B (fFormatField B) := rfl
  rw [e, format_one_field B (fFormatField B) v s h]
  rfl

end PyLean.TextLibs.StringMod
