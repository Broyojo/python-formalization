import PyLean.UnicodeObj.FormatParseAll
import PyLean.UnicodeObj.FormatEntryDoc
import PyLean.UnicodeObj.FormatLocaleDoc
import PyLean.Binary64.FloatShort
import PyLean.Binary64.ComplexExact

/-!
`float.__format__(self, format_spec)` as a whole: `float___format___impl`, Objects/floatobject.c:1725-1741,
behind its clinic converter `float___format__` (Objects/clinic/floatobject.c.h:340-355), from the
arguments to the string or the exception.

`FormatLocale.lean` has the body it calls, `_PyFloat_FormatAdvancedWriter`
(Objects/unicode_formatter.c:1890-1926), under any `LC_NUMERIC` locale. The entries on it stop at the
buffer of the model's `PyOS_double_to_string` and at the specs of the documented grammar. Here the
spec is any string (`FormatParseAll.lean`) and the text is stated from the digits: those of the
shortest string that reads back, or the value correctly rounded to the digits asked for
(`DtsDigits`, `FloatShort.lean`).

An exception is a `CpExc`: its message is a list of code points, so the spec that
`Invalid format specifier '%U' ...` copies keeps its lone surrogates.

Scope limit: `MemoryError` (a width or precision with more characters than memory holds).
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-! ## The function -/

/-- `self`: an exact `float`, or an instance of a subclass, with `Py_TYPE(self)->tp_name` and what
`PyObject_Str(self)` gives, which can run a `__str__` or `__repr__` and raise. -/
inductive FloatSelf where
  | exact (x : F64)
  | sub (tpName : String) (strObj : PyC Str) (x : F64)

/-- `Py_TYPE(self)->tp_name`. -/
def FloatSelf.tpName : FloatSelf → String
  | .exact _ => "float"
  | .sub tn _ _ => tn

/-- `PyObject_Str(self)`: `float_repr` for an exact float. -/
def FloatSelf.str : FloatSelf → PyC Str
  | .exact x => liftCp (floatStr x)
  | .sub _ s _ => s

/-- `PyFloat_AsDouble(self)`: `ob_fval`, for a subclass too (floatobject.c:258-260). -/
def FloatSelf.val : FloatSelf → F64
  | .exact x => x
  | .sub _ _ x => x

/-- The argument: a `str` (or subclass) with its characters, `None`, or any other object with its
`tp_name`. -/
inductive SpecArg where
  | str (s : Str)
  | none
  | other (tpName : String)

/-- `_PyFloat_FormatAdvancedWriter`, unicode_formatter.c:1890-1926, under the locale `env`, for the
whole of `spec`: an empty spec is `str(obj)` (:1899-1900), then the parser (:1903-1905) and the switch
on the type (:1908-1925). It is `formatFloatAdvancedObjL` with messages as code points
(`advanced_same`). -/
def _PyFloat_FormatAdvancedWriterC (env : LocaleEnv) (self : FloatSelf) (spec : Str) : PyC Str :=
  if spec.isEmpty then self.str
  else do
    let f ← parseFormatSpecC self.tpName spec 0 62
    let t := f.type
    if t == 0 || t == 101 || t == 69 || t == 102 || t == 70 || t == 103 || t == 71 || t == 110 || t == 37 then
      liftCp (formatFloatInternalL env self.val f)
    else .error (cpOf (unknownPresentationType t self.tpName))

/-- `float___format___impl`, floatobject.c:1725-1741: a fresh writer (:1731), the formatter on
`format_spec[0:len]` (:1732-1735), its exception (:1736-1739) or the text of the writer (:1740). -/
def float___format___impl (env : LocaleEnv) (self : FloatSelf) (format_spec : Str) : PyC Str :=
  let writer : Str := []
  match _PyFloat_FormatAdvancedWriterC env self (format_spec.take format_spec.length) with
  | .error e => .error e
  | .ok text => .ok (writer ++ text)

/-- `float___format__`, clinic/floatobject.c.h:340-355: `PyUnicode_Check(arg)` (:346), otherwise
`_PyArg_BadArgument("__format__", "argument", "str", arg)` (:347; Python/getargs.c:663-670, whose
`%.50s` cuts the type name to 50 bytes of UTF-8 and which prints `None` for `None`). -/
def float___format__ (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) : PyC Str :=
  match arg with
  | .str s => float___format___impl env self s
  | .none => .error (cpOf (.typeError "__format__() argument must be str, not None"))
  | .other tn => .error (cpOf (.typeError ("__format__() argument must be str, not " ++ tpCutS 50 tn)))

/-! ## What it must do -/

/-- `b` is the text of the double `x`. `code` is `101` (exponent form), `102` (fixed), `103` (general)
or `114` (repr); `mode` says which digits (0: the shortest string that reads back as `x`; 2: `x`
correctly rounded, ties to even, to `nd` significant digits; 3: to `nd` digits after the point);
`dtsText` writes them out. A NaN has no sign, and an infinity has its own. -/
def FloatChars (x : F64) (code mode : Nat) (nd : Int) (fl : DtsFlags) (upper : Bool) (b : Str) : Prop :=
  (x.isNaN = true → b = if upper then [78, 65, 78] else [110, 97, 110]) ∧
  (x.isInf = true → b = (if x.sign then [45] else []) ++ if upper then [73, 78, 70] else [105, 110, 102]) ∧
  (x.isFinite = true → ∃ o, DtsDigits x mode nd o ∧ b = dtsText code nd fl upper o)

/-- The text of `x` for a parsed spec with a float type, before sign, grouping and padding. `z` is
`no_neg_0`, `#` is `alt`. `e` and `E` have one digit before the point and the precision after it; `f`,
`F` and `%` the precision after it, `%` of the double `100 * x` with a `%` at the end; `g`, `G` and `n`
the precision in significant digits, 0 counting as 1; no type is `repr` without a precision and `g`
with one, with a digit after the point in both. The precision is 6 when omitted. -/
def FloatBufText (x : F64) (f : FormatSpec) (buf : Str) : Prop :=
  let fl : DtsFlags := { alt := f.alternate, no_neg_0 := f.noNeg0, add_dot_0 := decide (f.type = 0) }
  let p := if f.precision < 0 then 6 else f.precision
  if f.type = 0 ∧ f.precision < 0 then FloatChars x 114 0 0 fl false buf
  else if f.type = 101 ∨ f.type = 69 then FloatChars x 101 2 (p + 1) fl (decide (f.type = 69)) buf
  else if f.type = 102 ∨ f.type = 70 then FloatChars x 102 3 p fl (decide (f.type = 70)) buf
  else if f.type = 37 then ∃ b, FloatChars (F64.mul x (F64.ofInt 100)) 102 3 p fl false b ∧ buf = b ++ [37]
  else FloatChars x 103 2 (if p = 0 then 1 else p) fl (decide (f.type = 71)) buf

/-- `float.__format__(self, arg)` gives `r`.

* `arg` that is not a `str`: `TypeError`.
* An empty spec: `str(self)`, the shortest repr for an exact float, whatever `str()` gives (or
  raises) for a subclass.
* Any other string: it is cut into its fields from left to right (`Munch`) and read as documented,
  or refused by the parser (`docParseC`), whose `Invalid format specifier` message has the string
  itself, lone surrogates included; a type that is not a float's is refused with the type name;
  a precision past `INT_MAX - 1024` is `precision too big`; and otherwise the text of the value
  (`FloatBufText`) is laid out with its sign option, grouping, width, fill and alignment, for `n` with
  the locale's decimal point, separator and grouping, or the error of decoding them. -/
def FormatOutcome (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) (r : PyC Str) : Prop :=
  match arg with
  | .none => r = .error (cpOf (.typeError "__format__() argument must be str, not None"))
  | .other tn => r = .error (cpOf (.typeError ("__format__() argument must be str, not " ++ tpCutS 50 tn)))
  | .str spec =>
    (spec = [] → match self with
      | .exact x => ∃ b, FloatChars x 114 0 0 { add_dot_0 := true } false b ∧ r = .ok b
      | .sub _ s _ => r = s) ∧
    (spec ≠ [] → ∃ d : SpecFields, d.Munch ∧ renderSpec d = spec ∧
      match docParseC self.tpName d 0 62 with
      | .error e => r = .error e
      | .ok f =>
        if f.type ∉ [0, 101, 69, 102, 70, 103, 71, 110, 37] then r = .error (cpOf (unknownTypeMessage f.type self.tpName))
        else if f.precision > 2147483647 - 1024 then r = .error (cpOf (.valueError "precision too big"))
        else ∃ buf, FloatBufText self.val f buf ∧
          if f.type = 110 then
            r = liftCp (docLocaleStrings env >>= fun p => .ok (docFloatLayoutN p.1 p.2 env.grouping buf f))
          else r = .ok (docFloatLayout buf f))

/-- `float___format___impl` behind its converter, for every locale, float or subclass instance and
argument: it does what `FormatOutcome` says; `FormatOutcome` allows one result only, so no other
function satisfies it; and the double that `%` formats is the IEEE product with 100, so an infinity
when that overflows. -/
def FloatFormatWhole : Prop :=
  (∀ env self arg, FormatOutcome env self arg (float___format__ env self arg)) ∧
  (∀ env self arg r r', FormatOutcome env self arg r → FormatOutcome env self arg r' → r = r') ∧
  (∀ x : F64, MulSpec x (F64.ofInt 100) (F64.mul x (F64.ofInt 100))) ∧ (F64.ofInt 100).toRat = 100

/-! ## The digits -/

/-- `Py_DTSF_*` of the three flags `format_float_internal` sets, as the C `int`. -/
def flagsInt (a z d : Bool) : Int := (if d then 2 else 0) + (if a then 4 else 0) + if z then 8 else 0

theorem dtsFlags_int (a z d : Bool) : dtsFlags (flagsInt a z d) = { alt := a, no_neg_0 := z, add_dot_0 := d } := by
  cases a <;> cases z <;> cases d <;> rfl

/-- The text `docDts` gives is that of `PyOS_double_to_string_py`, when there is one. -/
theorem docDts_of_py {x : F64} {code : Nat} {p flags : Int} {b : Str} {t : DtsType}
    (hc : code = 101 ∨ code = 69 ∨ code = 102 ∨ code = 70 ∨ code = 103 ∨ code = 71 ∨ (code = 114 ∧ p = 0))
    (h : PyOS_double_to_string_py x code p flags = .ok (b, t)) : docDts x code p (dtsFlags flags) = .ok b := by
  rw [← doubleToString_doc]
  unfold doubleToString
  cases hk : PyOS_double_to_string_checked x code p (dtsFlags flags) with
  | error e =>
    exfalso
    unfold PyOS_double_to_string_checked at hk
    unfold PyOS_double_to_string_py at h
    split at hk
    · rename_i hp; rw [ite_eq_left hp] at h; cases h
    · cases hk
  | ok o =>
    cases o with
    | some r =>
      have := dts_py_checked x code p flags r hk
      rw [this] at h
      cases h; rfl
    | none =>
      exfalso
      unfold PyOS_double_to_string_checked at hk
      unfold PyOS_double_to_string_py at h
      split at hk
      · cases hk
      · rename_i hp
        rw [ite_eq_right hp] at h
        injection hk with hk
        have key : ∀ c m q u, format_float_short x c m q (dtsFlags flags) u = none →
            format_float_short_py x c m q (dtsFlags flags) u = .error .modelFuel := by
          intro c m q u hr; unfold format_float_short_py; rw [hr]
        unfold PyOS_double_to_string at hk
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ <;>
          (simp at hk h; rw [key _ _ _ _ hk] at h; cases h)

theorem classify3 (x : F64) : x.isNaN = true ∨ x.isInf = true ∨ x.isFinite = true := by
  cases h : x.isFinite with
  | true => exact Or.inr (Or.inr rfl)
  | false => rcases Ffs.not_finite h with h | h <;> simp [h]

/-- A call with a text: the text is `FloatChars`. -/
theorem chars_of_outcome {x : F64} {c m : Nat} {nd : Int} {fl : DtsFlags} {u : Bool}
    {r : Py (List Nat × DtsType)} (hs : fl.sign = false) (hp : c = 103 → 0 < nd)
    (h : DtsOutcome x c m nd fl u r) : ∃ b t, r = .ok (b, t) ∧ FloatChars x c m nd fl u b := by
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : x.isFinite = true → ∃ o, DtsDigits x m nd o ∧ r = .ok (dtsText c nd fl u o, .finite) := by
    intro hf
    obtain ⟨o, hd, ho⟩ := h3 hf
    have hn : ¬ DtsPast c nd fl o.decpt := by
      rintro ⟨hc, -, hle, -⟩; have := hp hc; omega
    rw [ite_eq_right hn] at ho
    exact ⟨o, hd, ho.2⟩
  have ex : ∃ b t, r = .ok (b, t) := by
    rcases classify3 x with h | h | h
    · exact ⟨_, _, h1 h⟩
    · exact ⟨_, _, h2 h⟩
    · obtain ⟨o, -, ho⟩ := h3' h; exact ⟨_, _, ho⟩
  obtain ⟨b, t, hr⟩ := ex
  refine ⟨b, t, hr, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h1 h; rw [hr, hs] at this; cases this; rfl
  · have := h2 h; rw [hr, hs] at this; cases this; rfl
  · obtain ⟨o, hd, ho⟩ := h3' h
    rw [hr] at ho; cases ho
    exact ⟨o, hd, rfl⟩

/-- Each call `docFloatBuf` makes, with its text. -/
theorem docDts_chars (x : F64) (code : Nat) (p : Int) (a z d : Bool) (h0 : 0 ≤ p) (h1 : p ≤ 2147483647 - 1024) :
    let fl : DtsFlags := { alt := a, no_neg_0 := z, add_dot_0 := d }
    (code = 114 → p = 0 → ∃ b, docDts x 114 0 fl = .ok b ∧ FloatChars x 114 0 0 fl false b) ∧
    (code = 101 ∨ code = 69 →
      ∃ b, docDts x code p fl = .ok b ∧ FloatChars x 101 2 (p + 1) fl (decide (code = 69)) b) ∧
    (code = 102 ∨ code = 70 →
      ∃ b, docDts x code p fl = .ok b ∧ FloatChars x 102 3 p fl (decide (code = 70)) b) ∧
    (code = 103 ∨ code = 71 →
      ∃ b, docDts x code p fl = .ok b ∧ FloatChars x 103 2 (if p = 0 then 1 else p) fl (decide (code = 71)) b) := by
  intro fl
  have hf : dtsFlags (flagsInt a z d) = fl := dtsFlags_int a z d
  obtain ⟨-, -, t1, t2, t3, t4⟩ := (doubleToStringText_proven x code p (flagsInt a z d)).2 (by omega)
  rw [hf] at t1 t2 t3 t4
  refine ⟨?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rintro rfl rfl
    obtain ⟨b, t, h, k⟩ := chars_of_outcome rfl (by decide) (t1 rfl rfl)
    exact ⟨b, hf ▸ docDts_of_py (by simp) h, k⟩
  · obtain ⟨b, t, h, k⟩ := chars_of_outcome rfl (fun h => absurd h (by decide)) (t2 hc)
    exact ⟨b, hf ▸ docDts_of_py (by omega) h, k⟩
  · obtain ⟨b, t, h, k⟩ := chars_of_outcome rfl (fun h => absurd h (by decide)) (t3 hc)
    exact ⟨b, hf ▸ docDts_of_py (by omega) h, k⟩
  · obtain ⟨b, t, h, k⟩ := chars_of_outcome rfl (by intro _; split <;> omega) (t4 hc)
    exact ⟨b, hf ▸ docDts_of_py (by omega) h, k⟩

theorem docDts_big (x : F64) (code : Nat) (p : Int) (fl : DtsFlags) (h : p > 2147483647 - 1024) :
    docDts x code p fl = .error (.valueError "precision too big") := by
  unfold docDts; rw [ite_eq_left (by omega)]

/-- The buffer of `format_float_internal` past the guard. -/
theorem docFloatBuf_big (x : F64) (f : FormatSpec) (h : f.precision > 2147483647 - 1024) :
    docFloatBuf x f = .error (.valueError "precision too big") := by
  have hn : ¬ f.precision < 0 := by omega
  unfold docFloatBuf
  simp only [ite_eq_right hn, docDts_big _ _ _ _ h]
  split
  · rfl
  · split <;> rfl

/-- The buffer of `format_float_internal` is the text of the value. -/
theorem docFloatBuf_text (x : F64) (f : FormatSpec) (ht : f.type ∈ [0, 101, 69, 102, 70, 103, 71, 110, 37])
    (h : f.precision ≤ 2147483647 - 1024) : ∃ buf, docFloatBuf x f = .ok buf ∧ FloatBufText x f buf := by
  have hp0 : 0 ≤ (if f.precision < 0 then 6 else f.precision) := by split <;> omega
  have hp1 : (if f.precision < 0 then 6 else f.precision) ≤ 2147483647 - 1024 := by split <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  unfold docFloatBuf FloatBufText
  by_cases h0 : f.type = 0
  · by_cases hp : f.precision < 0
    · obtain ⟨b, h1, h2⟩ := (docDts_chars x 114 0 f.alternate f.noNeg0 true (by omega) (by omega)).1 rfl rfl
      exact ⟨b, by simpa [h0, hp] using h1, by simpa [h0, hp] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (docDts_chars x 103 f.precision f.alternate f.noNeg0 true (by omega) h).2.2.2 (Or.inl rfl)
      exact ⟨b, by simpa [h0, hp] using h1, by simpa [h0, hp] using h2⟩
  · generalize (if f.precision < 0 then 6 else f.precision) = p at hp0 hp1
    have D := fun y c => docDts_chars y c p f.alternate f.noNeg0 false hp0 hp1
    rcases ht with h | h | h | h | h | h | h | h | h
    · exact absurd h h0
    · obtain ⟨b, h1, h2⟩ := (D x 101).2.1 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 69).2.1 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 102).2.2.1 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 70).2.2.1 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 103).2.2.2 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 71).2.2.2 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D x 103).2.2.2 (by simp)
      exact ⟨b, by simpa [h] using h1, by simpa [h] using h2⟩
    · obtain ⟨b, h1, h2⟩ := (D (F64.mul x (F64.ofInt 100)) 102).2.2.1 (by simp)
      refine ⟨b ++ [37], ?_, ?_⟩
      · simp only [h]; simp [h1, Functor.map, Except.map]
      · simp only [h]; simpa using h2

/-! ## One result only -/

theorem floatChars_unique {x : F64} {c m : Nat} {nd : Int} {fl : DtsFlags} {u : Bool} {a b : Str}
    (h1 : FloatChars x c m nd fl u a) (h2 : FloatChars x c m nd fl u b) : a = b := by
  rcases classify3 x with h | h | h
  · rw [h1.1 h, h2.1 h]
  · rw [h1.2.1 h, h2.2.1 h]
  · obtain ⟨o, d1, rfl⟩ := h1.2.2 h
    obtain ⟨p, d2, rfl⟩ := h2.2.2 h
    rw [dtsDigits_unique h d1 d2]

theorem floatBufText_unique {x : F64} {f : FormatSpec} {a b : Str} (h1 : FloatBufText x f a)
    (h2 : FloatBufText x f b) : a = b := by
  unfold FloatBufText at h1 h2
  dsimp only at h1 h2
  split at h1
  · rename_i h; rw [ite_eq_left h] at h2; exact floatChars_unique h1 h2
  rename_i h; rw [ite_eq_right h] at h2
  split at h1
  · rename_i h; rw [ite_eq_left h] at h2; exact floatChars_unique h1 h2
  rename_i h; rw [ite_eq_right h] at h2
  split at h1
  · rename_i h; rw [ite_eq_left h] at h2; exact floatChars_unique h1 h2
  rename_i h; rw [ite_eq_right h] at h2
  split at h1
  · rename_i h; rw [ite_eq_left h] at h2
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨v, hv, rfl⟩ := h2
    rw [floatChars_unique hu hv]
  · rename_i h; rw [ite_eq_right h] at h2; exact floatChars_unique h1 h2

theorem formatOutcome_unique (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) (r r' : PyC Str)
    (h1 : FormatOutcome env self arg r) (h2 : FormatOutcome env self arg r') : r = r' := by
  cases arg with
  | none => exact h1.trans h2.symm
  | other tn => exact h1.trans h2.symm
  | str spec =>
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    by_cases hs : spec = []
    · have a := a1 hs
      have b := b1 hs
      cases self with
      | exact x =>
        obtain ⟨u, hu, rfl⟩ := a
        obtain ⟨v, hv, rfl⟩ := b
        rw [floatChars_unique hu hv]
      | sub tn s x => exact Eq.trans a (Eq.symm b)
    · obtain ⟨d, md, rd, a⟩ := a2 hs
      obtain ⟨e, me, re, b⟩ := b2 hs
      -- two cuts of one string are read alike: both are what the parser returns
      rw [← parseAll_proven.2.1 _ d 0 62 md, rd] at a
      rw [← parseAll_proven.2.1 _ e 0 62 me, re] at b
      cases hq : parseFormatSpecC self.tpName spec 0 62 with
      | error e => rw [hq] at a b; exact Eq.trans a (Eq.symm b)
      | ok f =>
        rw [hq] at a b
        dsimp only at a b
        split at a
        · rename_i h; rw [ite_eq_left h] at b; exact a.trans b.symm
        rename_i h; rw [ite_eq_right h] at b
        split at a
        · rename_i h; rw [ite_eq_left h] at b; exact a.trans b.symm
        rename_i h; rw [ite_eq_right h] at b
        obtain ⟨u, hu, a⟩ := a
        obtain ⟨v, hv, b⟩ := b
        cases floatBufText_unique hu hv
        split at a
        · rename_i h; rw [ite_eq_left h] at b; exact a.trans b.symm
        · rename_i h; rw [ite_eq_right h] at b; exact a.trans b.symm

/-! ## The function does it -/

theorem impl_eq (env : LocaleEnv) (self : FloatSelf) (spec : Str) : float___format___impl env self spec =
    _PyFloat_FormatAdvancedWriterC env self spec := by
  unfold float___format___impl
  rw [List.take_length]
  cases _PyFloat_FormatAdvancedWriterC env self spec <;> rfl

theorem parseC_inv {t : String} {spec : Str} {f : FormatSpec} (h : parseFormatSpecC t spec 0 62 = .ok f) :
    SpecInv f := by
  have hs := parseFormatSpec_same t spec 0 62
  rw [h] at hs
  cases hq : parseFormatSpec t spec 0 62 with
  | error e => rw [hq] at hs; exact hs.elim
  | ok g => rw [hq] at hs; cases hs; exact parse_inv (by rfl) hq

/-- The formatter with `String` messages, which the entries on `_PyFloat_FormatAdvancedWriter` use, has
the same outcome up to the text of a lone surrogate. -/
theorem advanced_same (env : LocaleEnv) (tn : String) (so : Py Str) (x : F64) (spec : Str) :
    SameUpToText (formatFloatAdvancedObjL env tn so x spec)
      (_PyFloat_FormatAdvancedWriterC env (.sub tn (liftCp so) x) spec) := by
  unfold formatFloatAdvancedObjL formatFloatDispatch _PyFloat_FormatAdvancedWriterC
  cases spec.isEmpty with
  | true => exact sameUpToText_lift so
  | false =>
    have hs := parseFormatSpec_same tn spec 0 62
    simp only [Bool.false_eq_true, if_false, bind, Except.bind, FloatSelf.tpName, FloatSelf.val]
    cases h1 : parseFormatSpec tn spec 0 62 with
    | error e =>
      cases h2 : parseFormatSpecC tn spec 0 62 with
      | error c => rw [h1, h2] at hs; exact hs
      | ok g => rw [h1, h2] at hs; exact hs.elim
    | ok f =>
      cases h2 : parseFormatSpecC tn spec 0 62 with
      | error c => rw [h1, h2] at hs; exact hs.elim
      | ok g =>
        rw [h1, h2] at hs
        cases hs
        generalize hc : (f.type == 0 || f.type == 101 || f.type == 69 || f.type == 102 || f.type == 70 ||
          f.type == 103 || f.type == 71 || f.type == 110 || f.type == 37) = c
        dsimp only
        rw [hc]
        cases c with
        | true => exact sameUpToText_lift _
        | false => exact sameUpToText_lift (.error _ : Py Str)

theorem floatStr_text (x : F64) : ∃ b, FloatChars x 114 0 0 { add_dot_0 := true } false b ∧ floatStr x = .ok b := by
  obtain ⟨b, h1, h2⟩ := (docDts_chars x 114 0 false false true (by omega) (by omega)).1 rfl rfl
  refine ⟨b, h2, ?_⟩
  unfold docDts at h1
  rw [ite_eq_right (by decide)] at h1
  unfold floatStr float_repr
  cases hk : PyOS_double_to_string x 114 0 { add_dot_0 := true } with
  | none => simp [hk] at h1
  | some r => simp [hk] at h1; simp [h1]

theorem formatOutcome_holds (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) :
    FormatOutcome env self arg (float___format__ env self arg) := by
  cases arg with
  | none => rfl
  | other tn => rfl
  | str spec =>
    show FormatOutcome env self (.str spec) (float___format___impl env self spec)
    rw [impl_eq]
    refine ⟨?_, fun hs => ?_⟩
    · rintro rfl
      cases self with
      | exact x =>
        obtain ⟨b, h1, h2⟩ := floatStr_text x
        exact ⟨b, h1, by show liftCp (floatStr x) = _; rw [h2]; rfl⟩
      | sub tn s x => rfl
    · obtain ⟨d, md, rfl⟩ := munch_total spec
      refine ⟨d, md, rfl, ?_⟩
      have hp := parseAll_proven.2.1 self.tpName d 0 62 md
      have hemp : (renderSpec d).isEmpty = false := renderSpec_isEmpty d hs
      rw [← hp]
      unfold _PyFloat_FormatAdvancedWriterC
      simp only [hemp, Bool.false_eq_true, if_false]
      cases hq : parseFormatSpecC self.tpName (renderSpec d) 0 62 with
      | error e => rfl
      | ok f =>
        have hi : SpecInv f := parseC_inv hq
        simp only [bind, Except.bind]
        by_cases hfl : f.type ∈ [0, 101, 69, 102, 70, 103, 71, 110, 37]
        · rw [ite_eq_right (not_not_intro hfl)]
          have : (f.type == 0 || f.type == 101 || f.type == 69 || f.type == 102 || f.type == 70 ||
              f.type == 103 || f.type == 71 || f.type == 110 || f.type == 37) = true := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hfl
            rcases hfl with h | h | h | h | h | h | h | h | h <;> simp [h]
          rw [ite_eq_left this]
          have L := (getLocaleInfoDoc_proven env).2 0 self.val f true hi
          by_cases hbig : f.precision > 2147483647 - 1024
          · rw [ite_eq_left hbig]
            by_cases hn : f.type = 110
            · rw [(L.1 hn).2, docFloatN, docFloatBuf_big _ _ hbig]; split <;> rfl
            · rw [L.2.2 (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hfl ⊢; omega),
                docFloatBuf_big _ _ hbig]; split <;> rfl
          · rw [ite_eq_right hbig]
            obtain ⟨buf, hb, ht⟩ := docFloatBuf_text self.val f hfl (by omega)
            refine ⟨buf, ht, ?_⟩
            by_cases hn : f.type = 110
            · rw [ite_eq_left hn, (L.1 hn).2, docFloatN, hb, ite_eq_right (by omega)]; rfl
            · rw [ite_eq_right hn, L.2.2 (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hfl ⊢; omega),
                hb, ite_eq_right (by omega)]; rfl
        · rw [ite_eq_left hfl]
          have : (f.type == 0 || f.type == 101 || f.type == 69 || f.type == 102 || f.type == 70 ||
              f.type == 103 || f.type == 71 || f.type == 110 || f.type == 37) = false := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hfl
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          rw [ite_eq_right (by simp [this]), unknownTypeMessage_eq]

theorem floatFormatWhole_proven : FloatFormatWhole :=
  ⟨formatOutcome_holds, formatOutcome_unique, fun x => mul_spec x _, by decide +kernel⟩

/-! ## Wrong functions -/

/-- Any function that does what `FormatOutcome` says is this one. -/
theorem formatOutcome_pins (F : LocaleEnv → FloatSelf → SpecArg → PyC Str)
    (h : ∀ env self arg, FormatOutcome env self arg (F env self arg)) : F = float___format__ := by
  funext env self arg
  exact formatOutcome_unique env self arg _ _ (h env self arg) (formatOutcome_holds env self arg)

/-- `None` taken for the empty spec. -/
def wrongNone (env : LocaleEnv) (self : FloatSelf) : SpecArg → PyC Str
  | .none => float___format___impl env self []
  | a => float___format__ env self a

/-- `%` without the product by 100. -/
def wrongPercent (env : LocaleEnv) (self : FloatSelf) : SpecArg → PyC Str
  | .str s =>
    if s.getLast? = some 37 then
      match float___format___impl env self (s.dropLast ++ [102]) with
      | .ok t => .ok (t ++ [37])
      | .error e => .error e
    else float___format___impl env self s
  | a => float___format__ env self a

/-- `n` with the C locale, whatever `LC_NUMERIC` is. -/
def wrongLocale (_ : LocaleEnv) (self : FloatSelf) (arg : SpecArg) : PyC Str :=
  float___format__ cLocaleEnv self arg

/-- A subclass named `float` in the messages. -/
def wrongName (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) : PyC Str :=
  match self with
  | .exact x => float___format__ env (.exact x) arg
  | .sub _ s x => float___format__ env (.sub "float" s x) arg

/-- A locale with `,` as its decimal point and `.` between groups of three. -/
def envDe : LocaleEnv :=
  { decimalPoint := [44], thousandsSep := [46], grouping := [3, 3], decCtype := .ok, decNumeric := .ok }

/-- Lone surrogates shown as U+FFFD in the message. -/
def wrongSurrogate (env : LocaleEnv) (self : FloatSelf) (arg : SpecArg) : PyC Str :=
  match float___format__ env self arg with
  | .ok s => .ok s
  | .error e => .error ⟨e.cls, lit (toLeanString e.msg)⟩

/-- None of the five does what `FormatOutcome` says. On 3.15.2 `(0.5).__format__(None)` is a
`TypeError`, `format(0.5, '%')` is `'50.000000%'`, `format(1234.5, 'n')` is `'1.234,5'` under
a locale with `envDe`'s fields, `format(S(0.5), 'd')` names `S`, and the message of
`format(0.5, '\ud800ab')` has the character U+D800. -/
theorem wrong_rejected : ∀ F ∈ [wrongNone, wrongPercent, wrongLocale, wrongName, wrongSurrogate],
    ¬ ∀ env self arg, FormatOutcome env self arg (F env self arg) := by
  intro F hF h
  have e := formatOutcome_pins F h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have := congrFun (congrFun (congrFun e cLocaleEnv) (.exact (F64.ofBits 0x3fe0000000000000))) .none
    exact absurd this (by decide +kernel)
  · have := congrFun (congrFun (congrFun e cLocaleEnv) (.exact (F64.ofBits 0x3fe0000000000000))) (.str [37])
    exact absurd this (by decide +kernel)
  · have := congrFun (congrFun (congrFun e envDe) (.exact (F64.ofBits 0x40934a0000000000))) (.str [110])
    exact absurd this (by decide +kernel)
  · have := congrFun (congrFun (congrFun e cLocaleEnv) (.sub "S" (.ok []) (F64.ofBits 0x3fe0000000000000))) (.str [100])
    exact absurd this (by decide +kernel)
  · have := congrFun (congrFun (congrFun e cLocaleEnv) (.exact (F64.ofBits 0x3fe0000000000000))) (.str [0xd800, 97, 98])
    exact absurd this (by decide +kernel)

/-- Results 3.15.2 prints: half to even on the exact value, the product by 100 overflowing, both
groupings, `=` padding between the sign and the digits, a sign dropped by `z`. -/
theorem format_examples :
    float___format__ cLocaleEnv (.exact (F64.ofBits 0x4004000000000000)) (.str (lit ".0f")) = .ok (lit "2") ∧
    float___format__ cLocaleEnv (.exact (F64.ofBits 0x7fefffffffffffff)) (.str (lit "%")) = .ok (lit "inf%") ∧
    float___format__ cLocaleEnv (.exact (F64.ofBits 0x40fe240c9fbe76c9)) (.str (lit "+016,.5_f")) =
      .ok (lit "+0,123,456.789_00") ∧
    float___format__ cLocaleEnv (.exact (F64.ofBits 0xbf50624dd2f1a9fc)) (.str (lit "*=+z8.1f")) =
      .ok (lit "+****0.0") ∧
    float___format__ cLocaleEnv (.exact (F64.ofBits 0x4004000000000000)) (.str (lit "10<")) =
      .error (cpOf (.valueError "Unknown format code '<' for object of type 'float'")) ∧
    float___format__ cLocaleEnv (.exact (F64.ofBits 0x4004000000000000)) (.str [0xd800, 97, 98]) =
      .error ⟨"ValueError", lit "Invalid format specifier '" ++ [0xd800, 97, 98] ++
        lit "' for object of type 'float'"⟩ := by
  decide +kernel

end PyLean.UnicodeObj
