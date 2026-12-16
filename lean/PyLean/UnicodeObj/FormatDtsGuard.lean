import PyLean.UnicodeObj.FormatComplexDoc

/-!
The `precision too big` guard 3.15 added to `PyOS_double_to_string` (Python/pystrtod.c:1246-1251,
`DOUBLE_TO_STRING_PRECISION_MAX` = `INT_MAX - 1024` at :411), as every formatting path that hands
a user precision to it shows it: `format_float_internal` (Objects/unicode_formatter.c:1446-1449),
`format_complex_internal` (:1633-1640, after its own checks at :1576-1596), the `n` float path under
any locale (the call comes before `get_locale_info` at :1494), and `%e %f %g` in
`formatfloat` (Objects/unicode_format.c:152-154). Between `INT_MAX - 1024` and `INT_MAX` the
caller's own guard (unicode_formatter.c:1403-1406 and :1576-1580, `> INT_MAX`; the `%` parser's
`INT_MAX` limit) lets the precision through, and the 3.15 guard refuses it.

The wrong functions are 3.14.7's: the same bodies with the unguarded `PyOS_double_to_string`
(`doubleToString314`). For a precision of 2147483000 they never raise `precision too big`.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## The statements -/

/-- For every precision past `INT_MAX - 1024`, every value and every spec, float formatting (with
the C locale and under any locale, so the `n` path too) raises `ValueError("precision too big")`,
and so does complex formatting once its spec checks (`0` fill, `=` alignment) have passed. Above
`INT_MAX` it is the caller's guard, below it `PyOS_double_to_string`'s, with the same message. -/
def DtsPrecisionGuard : Prop :=
  ∀ (env : LocaleEnv) (x re im : F64) (f : FormatSpec), 2147483647 - 1024 < f.precision →
    (formatFloatInternal x f = .error (.valueError "precision too big") ∧
      formatFloatInternalL env x f = .error (.valueError "precision too big")) ∧
    (f.fillChar ≠ 48 → f.align ≠ 61 →
      formatComplexInternal re im f = .error (.valueError "precision too big") ∧
      formatComplexInternalL env re im f = .error (.valueError "precision too big"))

/-- `%e %f %g` of a float with a precision past `INT_MAX - 1024` raise
`ValueError("precision too big")` (unicode_format.c:152-154, pystrtod.c:1246-1251). -/
def PercentDtsPrecisionGuard : Prop :=
  ∀ (ctx : FCtx) (x : F64) (arg : FArg), 2147483647 - 1024 < arg.prec →
    formatFloatPct ctx (.float x) arg = .error (.valueError "precision too big")

/-! ## Proofs -/

theorem floatBuf_big (x : F64) (f : FormatSpec) (h : 2147483647 - 1024 < f.precision) :
    floatBuf x f = .error (.valueError "precision too big") := by
  have hn : ¬ f.precision < 0 := by omega
  have hb : f.precision > precisionMax := by unfold precisionMax; omega
  unfold floatBuf
  simp only [hn, ↓reduceIte, bind, Except.bind]
  rw [doubleToString_big _ _ _ _ hb]

theorem dtsPrecisionGuard_proven : DtsPrecisionGuard := by
  intro env x re im f h
  have hn : ¬ f.precision < 0 := by omega
  have hb : f.precision > precisionMax := by unfold precisionMax; omega
  refine ⟨⟨?_, ?_⟩, fun h48 h61 => ⟨?_, ?_⟩⟩
  · unfold formatFloatInternal
    split
    · rfl
    · simp only [floatBuf_big x f h, bind, Except.bind]
  · unfold formatFloatInternalL
    split
    · rfl
    · simp only [floatBuf_big x f h, bind, Except.bind]
  · unfold formatComplexInternal
    split
    · rfl
    · have a48 : (f.fillChar == 48) = false := beq_eq_false_iff_ne.2 h48
      have a61 : (f.align == 61) = false := beq_eq_false_iff_ne.2 h61
      simp only [a48, a61, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      rw [doubleToString_big _ _ _ _ hb]
  · unfold formatComplexInternalL
    split
    · rfl
    · have a48 : (f.fillChar == 48) = false := beq_eq_false_iff_ne.2 h48
      have a61 : (f.align == 61) = false := beq_eq_false_iff_ne.2 h61
      simp only [a48, a61, Bool.false_eq_true, ↓reduceIte, complexTypePrec, hn, bind, Except.bind]
      rw [doubleToString_big _ _ _ _ hb]

theorem percentDtsPrecisionGuard_proven : PercentDtsPrecisionGuard := by
  intro ctx x arg h
  have hn : ¬ arg.prec < 0 := by omega
  have hb : arg.prec > precisionMax := by unfold precisionMax; omega
  simp only [formatFloatPct, FObj.asDouble, hn, ↓reduceIte, bind, Except.bind]
  exact doubleToString_big _ _ _ _ hb

/-! ## The wrong functions: 3.14.7, without the guard -/

/-- `PyOS_double_to_string` without the guard of pystrtod.c:1246-1251, as 3.14.7 had it. -/
def doubleToString314 (x : F64) (code : Nat) (prec : Int) (fl : DtsFlags) : Py Str :=
  match PyOS_double_to_string x code prec fl with
  | none => .error .modelFuel
  | some r => .ok (render r.1)

/-- `floatBuf` with the unguarded call. -/
def floatBuf314 (val0 : F64) (f : FormatSpec) : Py Str := do
  let flags0 : DtsFlags := { alt := f.alternate, no_neg_0 := f.noNeg0 }
  let (type0, flags, defaultPrecision) : Nat × DtsFlags × Int :=
    if f.type == 0 then (114, { flags0 with add_dot_0 := true }, 0) else (f.type, flags0, 6)
  let type1 := if type0 == 110 then 103 else type0
  let (type2, val, addPct) : Nat × F64 × Bool :=
    if type1 == 37 then (102, F64.mul val0 (F64.ofInt 100), true) else (type1, val0, false)
  let (precision, type3) : Int × Nat :=
    if f.precision < 0 then (defaultPrecision, type2)
    else (f.precision, if type2 == 114 then 103 else type2)
  let buf0 ← doubleToString314 val type3 precision flags
  .ok (if addPct then buf0 ++ [37] else buf0)

/-- `format_float_internal` with the unguarded call. -/
def formatFloatInternal314 (val0 : F64) (f : FormatSpec) : Py Str := do
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  else
    let buf ← floatBuf314 val0 f
    if floatFastPath f then .ok buf else formatFloatSlow buf f

/-- `format_complex_internal` with the unguarded calls. -/
def formatComplexInternal314 (re im : F64) (f : FormatSpec) : Py Str := do
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  else if f.fillChar == 48 then
    .error (.valueError "Zero padding is not allowed in complex format specifier")
  else if f.align == 61 then
    .error (.valueError "'=' alignment flag is not allowed in complex format specifier")
  else
    let flags : DtsFlags := { alt := f.alternate, no_neg_0 := f.noNeg0 }
    let tp := complexTypePrec f
    let skipRe := f.type == 0 && (F64.eq re d0 && !re.sign)
    let addParens := f.type == 0 && !(F64.eq re d0 && !re.sign)
    let reBuf ← doubleToString314 re tp.1 tp.2 flags
    let imBuf ← doubleToString314 im tp.1 tp.2 flags
    complexRest reBuf imBuf f skipRe addParens

/-- `formatfloat` with the unguarded call. -/
def formatFloatPct314 (x : F64) (arg : FArg) : Py Str :=
  doubleToString314 x arg.ch (if arg.prec < 0 then 6 else arg.prec) { alt := arg.flags.alt }

/-- The witness spec: `.2147483000g`, past `INT_MAX - 1024` and under `INT_MAX`. -/
def bigG : FormatSpec := { align := 62, type := 103, precision := 2147483000 }

theorem rest_typed (reB imB : Str) (f : FormatSpec) (h1 : f.thousands = LT_NO_LOCALE)
    (h2 : f.fracThousands = LT_NO_LOCALE) :
    ∃ s, complexRest reB imB f false false = .ok s := by
  have s1 := slow_plain reB { f with fillChar := 0, align := 60, width := -1 } h1 h2
  have s2 := slow_plus imB { f with fillChar := 0, align := 60, width := -1, sign := 43 } h1 h2 rfl rfl
  simp only [complexRest, bind, Except.bind, s1, s2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem dts314_ne (x : F64) (code : Nat) (prec : Int) (fl : DtsFlags) (k : Str → Py Str)
    (hk : ∀ b, k b ≠ .error (.valueError "precision too big")) :
    (doubleToString314 x code prec fl >>= k) ≠ .error (.valueError "precision too big") := by
  unfold doubleToString314
  cases PyOS_double_to_string x code prec fl with
  | none => simp [bind, Except.bind]
  | some r => simpa [bind, Except.bind] using hk (render r.1)

/-- The 3.14.7 bodies fail `DtsPrecisionGuard` and `PercentDtsPrecisionGuard`: for `.2147483000g`
(and `%.2147483000g`) of `0.0`, and `0j`, they give the digits (or the model's fuel), never
`precision too big`, which 3.15.2 raises for all three. -/
theorem noGuard_rejected :
    formatFloatInternal314 d0 bigG ≠ .error (.valueError "precision too big") ∧
    formatComplexInternal314 d0 d0 bigG ≠ .error (.valueError "precision too big") ∧
    formatFloatPct314 d0 { ch := 103, prec := 2147483000 } ≠
      .error (.valueError "precision too big") := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : PyOS_double_to_string d0 103 2147483000 {} <;>
      simp [formatFloatInternal314, floatBuf314, doubleToString314, bigG, h, bind, Except.bind,
        floatFastPath]
  · have hp : bigG.precision = 2147483000 := rfl
    have hf : bigG.fillChar = 32 := rfl
    have ha : bigG.align = 62 := rfl
    have ht : bigG.type = 103 := rfl
    have hal : bigG.alternate = false := rfl
    have hz : bigG.noNeg0 = false := rfl
    cases h1 : PyOS_double_to_string d0 103 2147483000 {} with
    | none =>
      simp [formatComplexInternal314, doubleToString314, complexTypePrec, hp, hf, ha, ht, hal, hz, h1,
        bind, Except.bind]
    | some r =>
      obtain ⟨s, hs⟩ := rest_typed (render r.1) (render r.1) bigG rfl rfl
      simp [formatComplexInternal314, doubleToString314, complexTypePrec, hp, hf, ha, ht, hal, hz, h1,
        bind, Except.bind, hs]
  · simp only [formatFloatPct314, doubleToString314]
    cases PyOS_double_to_string _ _ _ _ <;> simp

end PyLean.UnicodeObj
