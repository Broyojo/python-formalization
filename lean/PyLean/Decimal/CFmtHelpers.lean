import PyLean.Decimal.Format
import PyLean.Decimal.FormatOut
import PyLean.Decimal.RoundTrip
import PyLean.Decimal.CMethodsProps

/-!
The helpers of `_decimal`'s `Decimal.__format__` (Modules/_decimal/_decimal.c, CPython 3.15.2):
`dec_strdup` (:3631-3642), `dec_replace_fillchar` (:3645-3651), `dict_get_item_string`
(:3680-3702) and the `_pydecimal` fallback `pydec_format` (:3710-3744).

C buffers are lists of bytes (`Nat`); the C string a buffer holds is its bytes before the first NUL
(`cStr`). Strings are lists of code points, so that lone surrogates are representable.
-/

namespace PyLean.Decimal

open PyLean

/-! ## C strings and UTF-8 -/

/-- The C string a buffer holds: the bytes before its first NUL. -/
def cStr (buf : List Nat) : List Nat := buf.takeWhile (· ≠ 0)

/-- The UTF-8 encoding of one code point below `0x110000` (Objects/stringlib/codecs.h,
`STRINGLIB(utf8_encoder)`; a surrogate never reaches it, see `utf8Str`). -/
def utf8Cp (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

/-- `PyUnicode_AsUTF8String` of a str: `UnicodeEncodeError` (`'utf-8' codec can't encode character
... surrogates not allowed`, formatted: `~`) when it holds a lone surrogate, else its UTF-8 bytes. -/
def utf8Str (s : List Nat) : Py (List Nat) :=
  if s.any isSurrogate then .error (.named "UnicodeEncodeError" "~") else .ok (s.flatMap utf8Cp)

/-! ## `dec_strdup` and `dec_replace_fillchar` -/

/-- `dec_strdup(src, size)`, _decimal.c:3631-3642: `PyMem_Malloc(size+1)` (its failure is
`MemoryError`, not modelled), `memcpy` of all `size` bytes, embedded NULs included, and
`dest[size] = '\0'`. -/
def decStrdup (src : List Nat) : List Nat := src ++ [0]

/-- `dec_replace_fillchar(dest)`, _decimal.c:3645-3651: walk the C string up to its NUL, turning
every `0xff` byte into NUL; the terminator and what follows it are untouched. -/
def decReplaceFillchar : List Nat → List Nat
  | [] => []
  | b :: r => if b = 0 then b :: r else (if b = 0xff then 0 else b) :: decReplaceFillchar r

/-! ## `dict_get_item_string` -/

/-- A value of the `override` dict as `PyUnicode_AsUTF8String` sees it: a str (its code points,
a subclass read directly) or any other object. -/
inductive DictVal where
  | str (s : List Nat)
  | other

/-- `PyUnicode_AsUTF8String(value)`: a non-str is `PyErr_BadArgument()`. -/
def asUTF8String : DictVal → Py (List Nat)
  | .str s => utf8Str s
  | .other => .error (.typeError "bad argument type for built-in operation")

/-- `dict_get_item_string(dict, key, &valueobj, &valuestr)`, _decimal.c:3680-3702.
`PyUnicode_FromString(key)` of the ASCII literal key cannot fail but for memory;
`PyDict_GetItemWithError` is `lookup` (fallible: a stored key's `__eq__` may raise; a dict subclass's
`__getitem__` is not called). Absent: 0 with nothing set (`none`, the spec field keeps its value);
present: `PyUnicode_AsUTF8String` and `*valuestr = PyBytes_AS_STRING(value)`, which the caller
reads as a C string. -/
def dictGetItemString (lookup : String → Py (Option DictVal)) (key : String) : Py (Option (List Nat)) :=
  match lookup key with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some v) =>
    match asUTF8String v with
    | .error e => .error e
    | .ok b => .ok (some (cStr b))

/-! ## `pydec_format` -/

/-- `pydec_format(dec, context, fmt, state)`, _decimal.c:3710-3744. `state->PyDecimal` is imported
once (`PyImport_ImportModuleAttrString("_pydecimal", "Decimal")`, whose outcome is `imp`; `cached`
says whether an earlier call stored it, and the new value is returned); `u = dec_str(dec)`
(`toSci` with the current context's `capitals`, as `context` is the current context here);
`_pydecimal.Decimal(u)` (`pyParse`, which applies the int/str limit); its `__format__(fmt,
context)` (`pyFormatOut` with the context's `capitals` and `rounding`, the locale `lc` and
`CHAR_MAX` for the `n` type); a `ValueError` from that call (the ones it raises here: spec errors and
the int/str limit) becomes `ValueError('invalid format string')`. An error from the import or the
constructor propagates as it is. -/
def cPydecFormat (cached : Bool) (imp : Py Unit) (charMax : Int) (lc : Lconv) (cur : CContext)
    (d : Dec) (fmt : List Nat) : Bool × Py (List Nat) :=
  let rest : Py (List Nat) := do
    let caps := cur.capitals != 0
    let pydec ← pyParse (toSci d caps)
    match pyFormatOut charMax pydec fmt caps cur.round lc with
    | .error (.valueError _) => .error (.valueError "invalid format string")
    | r => r
  if cached then (true, rest)
  else
    match imp with
    | .error e => (false, .error e)
    | .ok () => (true, rest)

/-! ## Properties -/

theorem utf8Cp_bytes (c : Nat) (h0 : c ≠ 0) (h1 : c < 0x110000) :
    ∀ b ∈ utf8Cp c, b ≠ 0 ∧ b ≠ 0xff := by
  intro b hb
  unfold utf8Cp at hb
  split at hb
  · simp at hb; omega
  · split at hb
    · simp at hb; omega
    · split at hb
      · simp at hb; omega
      · simp at hb; omega

theorem utf8Cp_ne_nil (c : Nat) : utf8Cp c ≠ [] := by
  unfold utf8Cp; split
  · simp
  · split
    · simp
    · split <;> simp

theorem utf8Cp_zero : utf8Cp 0 = [0] := rfl

theorem replace_append (xs ys : List Nat) (h : ∀ b ∈ xs, b ≠ 0 ∧ b ≠ 0xff) :
    decReplaceFillchar (xs ++ ys) = xs ++ decReplaceFillchar ys := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    have hx := h x (by simp)
    simp only [List.cons_append, decReplaceFillchar, if_neg hx.1, if_neg hx.2]
    rw [ih (fun b hb => h b (by simp [hb]))]

theorem cStr_append (xs ys : List Nat) (h : ∀ b ∈ xs, b ≠ 0) : cStr (xs ++ ys) = xs ++ cStr ys := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    have hx := h x (by simp)
    simp only [cStr, List.cons_append, List.takeWhile_cons, ne_eq, hx, not_false_eq_true,
      decide_true, ↓reduceIte, List.cons.injEq, true_and] at ih ⊢
    exact ih (fun b hb => h b (by simp [hb]))

/-- An output line of `mpd_qformat_spec`: fill positions (`none`) and characters (code points,
none of them NUL: the line is a C string), each character written as its UTF-8. -/
def renderFill (fill : Nat) (segs : List (Option Nat)) : List Nat :=
  segs.flatMap (fun o => match o with
    | none => [fill]
    | some c => utf8Cp c)

/-- `dec_replace_fillchar` undoes the placeholder: for every output whose characters are code points
other than NUL (UTF-8 never contains the byte `0xff`, nor a NUL for them), turning each `0xff`
fill byte into NUL gives the same output written with a NUL fill character, every fill position
included, and leaves the terminator. -/
def DecReplaceFillcharExact : Prop :=
  ∀ segs : List (Option Nat), (∀ c, some c ∈ segs → c ≠ 0 ∧ c < 0x110000) →
    decReplaceFillchar (renderFill 0xff segs ++ [0]) = renderFill 0 segs ++ [0]

theorem decReplaceFillcharExact_proven : DecReplaceFillcharExact := by
  intro segs
  induction segs with
  | nil => intro _; rfl
  | cons o r ih =>
    intro h
    have ih' := ih (fun c hc => h c (by simp [hc]))
    cases o with
    | none =>
      simp only [renderFill, List.flatMap_cons, List.cons_append, List.nil_append] at ih' ⊢
      simp only [decReplaceFillchar, show (0xff : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [ih']
    | some c =>
      have hc := h c (by simp)
      simp only [renderFill, List.flatMap_cons, List.append_assoc] at ih' ⊢
      rw [replace_append _ _ (utf8Cp_bytes c hc.1 hc.2), ih']

/-- `dec_strdup` copies every byte, embedded NULs included, and adds the terminator; in the NUL-fill
branch of `__format__` (_decimal.c:3791-3800), after `fmt[0] = '_'`, the C string that
`mpd_parse_fmt_str` reads is `'_'` followed by the spec up to its next NUL, which is the string
`cFormat` (Format.lean) hands to `mpdParseFmt`. -/
def DecStrdupExact : Prop :=
  ∀ src : List Nat,
    (decStrdup src).length = src.length + 1 ∧
    (decStrdup src).take src.length = src ∧
    (decStrdup src).getLast? = some 0 ∧
    cStr (decStrdup src) = cStr src ∧
    ∀ r, src = 0 :: r →
      cStr ((decStrdup src).set 0 (cp '_')) = cp '_' :: cStr r ∧
      cStr ((decStrdup src).set 0 (cp '_')) =
        (match src with
         | 0 :: r => cp '_' :: r
         | r => r).takeWhile (· ≠ 0)

theorem cStr_append_zero (s : List Nat) : cStr (s ++ [0]) = cStr s := by
  induction s with
  | nil => rfl
  | cons x r ih =>
    by_cases hx : x = 0
    · subst hx; rfl
    · simp only [cStr, List.cons_append, List.takeWhile_cons, ne_eq, hx, not_false_eq_true,
        decide_true, ↓reduceIte] at ih ⊢
      rw [ih]

theorem decStrdupExact_proven : DecStrdupExact := by
  intro src
  refine ⟨by simp [decStrdup], by simp [decStrdup], by simp [decStrdup], cStr_append_zero src, fun r hr => ?_⟩
  subst hr
  have h1 : cStr ((decStrdup (0 :: r)).set 0 (cp '_')) = cp '_' :: cStr r := by
    simp only [decStrdup, List.cons_append, List.set_cons_zero]
    show cStr (cp '_' :: (r ++ [0])) = _
    simp only [cStr, List.takeWhile_cons]
    rw [if_pos (by decide)]
    exact congrArg _ (cStr_append_zero r)
  exact ⟨h1, h1⟩

/-- `dict_get_item_string`, for every lookup and key: an absent key leaves the field (`none`), a
lookup error propagates, a non-str value raises `TypeError('bad argument type for built-in
operation')`, a str holding a lone surrogate raises `UnicodeEncodeError`, and any other str gives
the UTF-8 of its code points before the first NUL: the C string ends there, so `'a\x00b'` is
read as `'a'`. -/
def DictGetItemStringExact : Prop :=
  ∀ (lookup : String → Py (Option DictVal)) (key : String),
    (lookup key = .ok none → dictGetItemString lookup key = .ok none) ∧
    (∀ e, lookup key = .error e → dictGetItemString lookup key = .error e) ∧
    (lookup key = .ok (some .other) →
      dictGetItemString lookup key = .error (.typeError "bad argument type for built-in operation")) ∧
    (∀ s, lookup key = .ok (some (.str s)) → s.any isSurrogate = true →
      dictGetItemString lookup key = .error (.named "UnicodeEncodeError" "~")) ∧
    (∀ s, lookup key = .ok (some (.str s)) → s.any isSurrogate = false → (∀ c ∈ s, c < 0x110000) →
      dictGetItemString lookup key = .ok (some ((s.takeWhile (· ≠ 0)).flatMap utf8Cp)))

theorem cStr_utf8 (s : List Nat) (h : ∀ c ∈ s, c < 0x110000) :
    cStr (s.flatMap utf8Cp) = (s.takeWhile (· ≠ 0)).flatMap utf8Cp := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    by_cases hc : c = 0
    · subst hc; rfl
    · simp only [List.flatMap_cons, List.takeWhile_cons, ne_eq, hc, not_false_eq_true, decide_true,
        ↓reduceIte]
      rw [cStr_append _ _ (fun b hb => (utf8Cp_bytes c hc (h c (by simp)) b hb).1), ih']

theorem dictGetItemStringExact_proven : DictGetItemStringExact := by
  intro lookup key
  refine ⟨fun h => by simp [dictGetItemString, h], fun e h => by simp [dictGetItemString, h],
    fun h => by simp [dictGetItemString, h, asUTF8String], fun s h hs => ?_, fun s h hs hb => ?_⟩
  · simp [dictGetItemString, h, asUTF8String, utf8Str, hs]
  · simp only [dictGetItemString, h, asUTF8String, utf8Str, hs, Bool.false_eq_true, ↓reduceIte]
    rw [cStr_utf8 s hb]

/-- `pydec_format`, for every import outcome, locale, context, value and spec: an import error
propagates and leaves nothing stored (the next call tries again), otherwise the class is stored;
then for every value whose `str()` `_pydecimal` reads back (coefficient within 4294 digits,
adjusted exponent and NaN payload within 4300) the result is `_pydecimal`'s formatting of that same
value with the context's `capitals` and `rounding`, except that each `ValueError` it raises (the
spec errors among them) becomes `ValueError('invalid format string')`; an error from constructing
the `_pydecimal` value propagates unchanged. -/
def CPydecFormatExact : Prop :=
  ∀ (cached : Bool) (imp : Py Unit) (charMax : Int) (lc : Lconv) (cur : CContext) (d : Dec)
    (fmt : List Nat),
    (cached = false → ∀ e, imp = .error e → cPydecFormat cached imp charMax lc cur d fmt = (false, .error e)) ∧
    ((cached = true ∨ imp = .ok ()) →
      (cPydecFormat cached imp charMax lc cur d fmt).1 = true ∧
      ((∀ neg c e, d = .fin neg c e →
          numDigits c + 6 ≤ maxStrDigits ∧ numDigits (e + numDigits c - 1).natAbs ≤ maxStrDigits) →
        (∀ neg s p, d = .nan neg s p → numDigits p ≤ maxStrDigits) →
        (∀ out, pyFormatOut charMax d fmt (cur.capitals != 0) cur.round lc = .ok out →
          (cPydecFormat cached imp charMax lc cur d fmt).2 = .ok out) ∧
        (∀ m, pyFormatOut charMax d fmt (cur.capitals != 0) cur.round lc = .error (.valueError m) →
          (cPydecFormat cached imp charMax lc cur d fmt).2 = .error (.valueError "invalid format string")) ∧
        (∀ e, pyFormatOut charMax d fmt (cur.capitals != 0) cur.round lc = .error e → (∀ m, e ≠ .valueError m) →
          (cPydecFormat cached imp charMax lc cur d fmt).2 = .error e)) ∧
      (∀ e, pyParse (toSci d (cur.capitals != 0)) = .error e →
        (cPydecFormat cached imp charMax lc cur d fmt).2 = .error e))

theorem pyParse_toSci_bounded (d : Dec) (caps : Bool)
    (hb1 : ∀ neg c e, d = .fin neg c e →
      numDigits c + 6 ≤ maxStrDigits ∧ numDigits (e + numDigits c - 1).natAbs ≤ maxStrDigits)
    (hb2 : ∀ neg s p, d = .nan neg s p → numDigits p ≤ maxStrDigits) :
    pyParse (toSci d caps) = .ok d := by
  have h := strRoundTripPyBounded_proven d caps hb1 hb2
  cases hs : pyStr d caps with
  | error e => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    rw [pyStr_toSci d caps s hs]
    exact h

theorem cPydecFormatExact_proven : CPydecFormatExact := by
  intro cached imp charMax lc cur d fmt
  refine ⟨fun hc e he => by simp [cPydecFormat, hc, he], fun hci => ?_⟩
  have hsplit : ∀ (P : Py (List Nat) → Prop),
      P (do
        let pydec ← pyParse (toSci d (cur.capitals != 0))
        match pyFormatOut charMax pydec fmt (cur.capitals != 0) cur.round lc with
        | .error (.valueError _) => .error (.valueError "invalid format string")
        | r => r) →
      (cPydecFormat cached imp charMax lc cur d fmt).1 = true ∧ P (cPydecFormat cached imp charMax lc cur d fmt).2 := by
    intro P hp
    rcases hci with hc | hc
    · simp only [cPydecFormat, hc, ↓reduceIte]; exact ⟨by trivial, hp⟩
    · cases cached
      · simp only [cPydecFormat, hc, Bool.false_eq_true, ↓reduceIte]; exact ⟨by trivial, hp⟩
      · simp only [cPydecFormat, ↓reduceIte]; exact ⟨by trivial, hp⟩
  refine ⟨(hsplit (fun _ => True) trivial).1, fun hb1 hb2 => ⟨fun out ho => ?_, fun m hm => ?_, fun e he hne => ?_⟩,
    fun e he => ?_⟩
  · have hp := pyParse_toSci_bounded d (cur.capitals != 0) hb1 hb2
    refine (hsplit (· = .ok out) ?_).2
    simp only [hp, ho, bind, Except.bind]
  · have hp := pyParse_toSci_bounded d (cur.capitals != 0) hb1 hb2
    refine (hsplit (· = .error (.valueError "invalid format string")) ?_).2
    simp only [hp, hm, bind, Except.bind]
  · have hp := pyParse_toSci_bounded d (cur.capitals != 0) hb1 hb2
    refine (hsplit (· = .error e) ?_).2
    simp only [hp, he, bind, Except.bind]
    cases e with
    | valueError m => exact absurd rfl (hne m)
    | _ => rfl
  · refine (hsplit (· = .error e) ?_).2
    simp only [he, bind, Except.bind]

/-- The comment at _decimal.c:3737-3738 ("Do not confuse users with the `_pydecimal` exception"):
every `ValueError` `pydec_format` raises is `ValueError('invalid format string')`, for every value
`_decimal` can hold. -/
def PydecFormatOnlyInvalidSpec : Prop :=
  ∀ (cached : Bool) (imp : Py Unit) (charMax : Int) (lc : Lconv) (cur : CContext) (d : Dec)
    (fmt : List Nat) (m : String), InCLimits d →
    (cPydecFormat cached imp charMax lc cur d fmt).2 = .error (.valueError m) → m = "invalid format string"

/-- `format(Decimal(10**4300), '_')` (the `_` separator is not in the bundled libmpdec 2.5.1, so
`__format__` falls back to `pydec_format`): `_pydecimal.Decimal(str(d))` raises the int/str-limit
`ValueError` ("Exceeds the limit (4300 digits) for integer string conversion: value has 4301
digits; ..."), and only the error of the `__format__` call is replaced. -/
theorem pydecFormatOnlyInvalidSpec_refuted : ¬PydecFormatOnlyInvalidSpec := by
  intro h
  have hl : InCLimits (.fin false (10 ^ 4300) 0) := by
    set_option maxRecDepth 100000 in decide
  have hv : pyParse (toSci (.fin false (10 ^ 4300) 0) true) = .error (.valueError (limitToIntMsg 4301)) := by
    set_option maxRecDepth 100000 in decide
  have hr : (cPydecFormat true (.ok ()) 127 ⟨[], [], [46]⟩ dfltCtx (.fin false (10 ^ 4300) 0) [95]).2 =
      .error (.valueError (limitToIntMsg 4301)) := by
    simp only [cPydecFormat, ↓reduceIte, show (dfltCtx.capitals != 0) = true by decide, hv, bind,
      Except.bind]
  have := h true (.ok ()) 127 ⟨[], [], [46]⟩ dfltCtx _ [95] _ hl hr
  revert this
  decide

end PyLean.Decimal
