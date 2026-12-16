import PyLean.UnicodeObj.FormatLocaleDoc

/-!
`format_complex_internal` (unicode_formatter.c:1529-1772) against the docs, for every complex,
every spec with a complex presentation type and every locale.

Doc/library/string.rst, "presentation types" for `complex`: the real and imaginary parts are each
formatted as a float with the same type and precision, the imaginary one with a sign always shown,
then `j`; with no type, "like 'g'" (repr when there is no precision) with "the result surrounded by
parentheses" unless the real part is `+0.0`, in which case it is left out; `0` fill and `=` are
refused. The padding goes round the whole.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- The type and precision each part is formatted with: no type is `repr` with no precision and
`g` with one (and no `.0` added, unlike a float); `n` is `g`; the default precision is 6. -/
def complexConv (f : FormatSpec) : Nat × Int :=
  if f.type = 0 then (if f.precision < 0 then (114, 0) else (103, f.precision))
  else (if f.type = 110 then 103 else f.type, if f.precision < 0 then 6 else f.precision)

/-- `format(z, spec)` for a complex, as the docs describe it, under the locale `env`: the errors in
the order the spec is checked; the two parts formatted with `complexConv` through `docDts` (so a
precision past `INT_MAX - 1024` raises "precision too big" after the spec checks); each laid out as a float
with no width (`docFloatLayout`, or `docFloatLayoutN` with the locale's strings for `n`); the real
part left out when there is no type and it is `+0.0`, parentheses round the rest when there is no
type; the imaginary sign forced to `+` unless the real part was left out; `j`; then `complexPad`,
the fill and alignment of the spec round the whole. -/
def docComplex (env : LocaleEnv) (re im : F64) (f : FormatSpec) : Py Str :=
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  else if f.fillChar = 48 then
    .error (.valueError "Zero padding is not allowed in complex format specifier")
  else if f.align = 61 then
    .error (.valueError "'=' alignment flag is not allowed in complex format specifier")
  else
    let fl : DtsFlags := { alt := f.alternate, no_neg_0 := f.noNeg0 }
    docDts re (complexConv f).1 (complexConv f).2 fl >>= fun reBuf =>
    docDts im (complexConv f).1 (complexConv f).2 fl >>= fun imBuf =>
    (if f.type = 110 then docLocaleStrings env else .ok ([46], [])) >>= fun p =>
    let lay (buf : Str) (g : FormatSpec) : Str :=
      if f.type = 110 then docFloatLayoutN p.1 p.2 env.grouping buf g else docFloatLayout buf g
    let skipRe : Bool := f.type == 0 && F64.eq re d0 && !re.sign
    let parens : Bool := f.type == 0 && !skipRe
    let part : FormatSpec := { f with fillChar := 0, align := 60, width := -1 }
    let body := (if skipRe then [] else lay reBuf part) ++
      lay imBuf (if skipRe then part else { part with sign := 43 }) ++ [106]
    .ok (complexPad (if parens then [40] ++ body ++ [41] else body) f)

/-- The whole of `format_complex_internal`: for every locale, complex and spec with a complex
presentation type (those `_PyComplex_FormatAdvancedWriter` passes on; `SpecInv` holds of every spec
the parser returns), the result is `docComplex`. -/
def ComplexFormatDoc : Prop :=
  ∀ (env : LocaleEnv) (re im : F64) (f : FormatSpec), SpecInv f →
    f.type ∈ [0, 101, 69, 102, 70, 103, 71, 110] →
    formatComplexInternalL env re im f = docComplex env re im f

theorem part_inv {f : FormatSpec} (hf : SpecInv f) (s : Nat) (hs : s = f.sign ∨ s = 43) :
    SpecInv { f with fillChar := 0, align := 60, width := -1, sign := s } where
  align := Or.inl rfl
  sign := by rcases hs with rfl | rfl; exact hf.sign; simp
  width := by simp
  precision := hf.precision
  thousands := hf.thousands
  frac := hf.frac

/-- The two parts laid out in turn: the binds of the model collapse once each part is known. -/
theorem two_parts (A B : Py NumFields) (a b : Str) (k : Str → Str → Str)
    (hA : (A >>= fun n => (.ok (fillNumberFull n 0) : Py Str)) = .ok a)
    (hB : (B >>= fun n => (.ok (fillNumberFull n 0) : Py Str)) = .ok b) :
    (A >>= fun x => B >>= fun y => (.ok (k (fillNumberFull x 0) (fillNumberFull y 0)) : Py Str)) =
      .ok (k a b) := by
  cases A with
  | error e => cases hA
  | ok x =>
    cases B with
    | error e => cases hB
    | ok y =>
      simp only [bind, Except.bind, Except.ok.injEq] at hA hB ⊢
      rw [hA, hB]

theorem conv_eq (f : FormatSpec) (ht : f.type ∈ [0, 101, 69, 102, 70, 103, 71, 110]) :
    complexTypePrec f = complexConv f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  unfold complexTypePrec complexConv
  by_cases hp : f.precision < 0 <;>
    rcases ht with h | h | h | h | h | h | h | h <;> simp [h, hp]

/-- `complexLayoutL` once each part is known as `numberWith` lays it out. -/
theorem layout_gen (loc : LocaleFull) (reBuf imBuf : Str) (f : FormatSpec) (skip par : Bool) (a b : Str)
    (hA : numberWith loc reBuf { f with fillChar := 0, align := 60, width := -1 } = .ok a)
    (hB : numberWith loc imBuf (if skip then { f with fillChar := 0, align := 60, width := -1 }
      else { f with fillChar := 0, align := 60, width := -1, sign := 43 }) = .ok b) :
    complexLayoutL loc reBuf imBuf f skip par =
      .ok (complexPad ((if par then [40] else []) ++ (if skip then [] else a) ++ b ++ [106] ++
        (if par then [41] else [])) f) := by
  unfold numberWith at hA hB
  unfold complexLayoutL
  have hB' : ((calcFrom (splitSign imBuf).1 (splitNumber (splitSign imBuf).2).1
      (splitNumber (splitSign imBuf).2).2.1 (splitNumber (splitSign imBuf).2).2.2.1
      (splitNumber (splitSign imBuf).2).2.2.2 loc
      (if skip then { f with fillChar := 0, align := 60, width := -1 }
        else { f with fillChar := 0, align := 60, width := -1, sign := 43 })) >>=
      fun n => (.ok (fillNumberFull n 0) : Py Str)) = .ok b := by
    rw [← hB]; cases skip <;> rfl
  exact two_parts _ _ a b (fun x y => complexPad ((if par then [40] else []) ++
    (if skip then [] else x) ++ y ++ [106] ++ (if par then [41] else [])) f) hA hB'

/-- The layout once each part's `numberWith` is known as `lay`, for both signs the parts use. -/
theorem layout_fin (loc : LocaleFull) (reBuf imBuf : Str) (f : FormatSpec) (z : Bool)
    (lay : Str → FormatSpec → Str)
    (hN : ∀ s, s = f.sign ∨ s = 43 → ∀ buf,
      numberWith loc buf { f with fillChar := 0, align := 60, width := -1, sign := s } =
        .ok (lay buf { f with fillChar := 0, align := 60, width := -1, sign := s })) :
    complexLayoutL loc reBuf imBuf f (f.type == 0 && z) (f.type == 0 && !z) =
      .ok (complexPad (if (f.type == 0 && !(f.type == 0 && z)) = true then
        [40] ++ ((if (f.type == 0 && z) = true then [] else lay reBuf { f with fillChar := 0, align := 60, width := -1 }) ++
          lay imBuf (if (f.type == 0 && z) = true then { f with fillChar := 0, align := 60, width := -1 }
            else { f with fillChar := 0, align := 60, width := -1, sign := 43 }) ++ [106]) ++ [41]
        else (if (f.type == 0 && z) = true then [] else lay reBuf { f with fillChar := 0, align := 60, width := -1 }) ++
          lay imBuf (if (f.type == 0 && z) = true then { f with fillChar := 0, align := 60, width := -1 }
            else { f with fillChar := 0, align := 60, width := -1, sign := 43 }) ++ [106]) f) := by
  have hpar : (f.type == 0 && !(f.type == 0 && z)) = (f.type == 0 && !z) := by
    cases f.type == 0 <;> rfl
  rw [hpar]
  generalize (f.type == 0 && z) = sk
  generalize (f.type == 0 && !z) = pa
  cases sk
  · rw [layout_gen loc reBuf imBuf f false pa (lay reBuf { f with fillChar := 0, align := 60, width := -1 })
      (lay imBuf { f with fillChar := 0, align := 60, width := -1, sign := 43 })
      (hN f.sign (Or.inl rfl) reBuf) (hN 43 (Or.inr rfl) imBuf)]
    cases pa <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc, List.cons_append, List.singleton_append]
  · rw [layout_gen loc reBuf imBuf f true pa (lay reBuf { f with fillChar := 0, align := 60, width := -1 })
      (lay imBuf { f with fillChar := 0, align := 60, width := -1 })
      (hN f.sign (Or.inl rfl) reBuf) (hN f.sign (Or.inl rfl) imBuf)]
    cases pa <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc, List.cons_append, List.singleton_append]

theorem complexFormatDoc_proven : ComplexFormatDoc := by
  intro env re im f hf ht
  unfold formatComplexInternalL docComplex
  rw [← doubleToString_doc]
  by_cases hp : f.precision > 2 ^ 31 - 1
  · rw [if_pos hp, if_pos hp]
  rw [if_neg hp, if_neg hp]
  by_cases h48 : f.fillChar = 48
  · simp [h48]
  rw [if_neg (by simp [h48]), if_neg h48]
  by_cases h61 : f.align = 61
  · simp [h61]
  rw [if_neg (by simp [h61]), if_neg h61]
  rw [conv_eq f ht]
  dsimp only
  generalize doubleToString re (complexConv f).1 (complexConv f).2
      { alt := f.alternate, no_neg_0 := f.noNeg0 } = R
  generalize doubleToString im (complexConv f).1 (complexConv f).2
      { alt := f.alternate, no_neg_0 := f.noNeg0 } = I
  cases R with
  | error e => rfl
  | ok reBuf =>
  cases I with
  | error e => rfl
  | ok imBuf =>
  simp only [bind, Except.bind]
  have hpart := part_inv hf f.sign (Or.inl rfl)
  have hpart43 := part_inv hf 43 (Or.inr rfl)
  by_cases hn : f.type = 110
  · have h97 : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = LT_CURRENT_LOCALE := by
      simp [hn]
    have hgl : getLocaleInfo env (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands)
        f.fracThousands = getLocaleconvNumeric env >>= fun p =>
          .ok { decimal := p.1, sep := p.2, fracSep := [], grouping := env.grouping } := by
      rw [h97, frac_n hf hn, getLocaleInfo_current]
    rw [hgl, localeStrings_doc, if_pos hn]
    cases docLocaleStrings env with
    | error e => rfl
    | ok p =>
      simp only [if_pos hn]
      simp only [bind, Except.bind, Bool.and_assoc]
      exact layout_fin _ reBuf imBuf f (re.eq d0 && !re.sign) (docFloatLayoutN p.1 p.2 env.grouping)
        (fun s hs buf => numberWith_n buf _ p.1 p.2 env.grouping
          (by rcases hs with rfl | rfl; exact hf.sign; simp) (Or.inl rfl))
  · have hli : (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) = f.thousands := by
      simp [hn]
    rw [hli, getLocaleInfo_fixed env f.thousands f.fracThousands (thousands_fixed hf), if_neg hn]
    simp only [bind, Except.bind, if_neg hn]
    have htf : f.type ∈ [0, 101, 69, 102, 70, 103, 71, 110, 37] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht ⊢; omega
    have hloc : ∀ (s : Nat), localeInfoFull f.thousands f.fracThousands =
        localeInfoFull (if ({ f with fillChar := 0, align := 60, width := -1, sign := s } : FormatSpec).type == 110
          then LT_CURRENT_LOCALE else ({ f with fillChar := 0, align := 60, width := -1, sign := s } : FormatSpec).thousands)
          ({ f with fillChar := 0, align := 60, width := -1, sign := s } : FormatSpec).fracThousands := by
      intro s; simp [hn]
    simp only [Bool.and_assoc]
    exact layout_fin _ reBuf imBuf f (re.eq d0 && !re.sign) docFloatLayout (fun s hs buf => by
      rw [hloc s, ← formatFloatSlow_eq]
      exact floatSlow_doc buf _ (part_inv hf s hs) htf)

end PyLean.UnicodeObj
