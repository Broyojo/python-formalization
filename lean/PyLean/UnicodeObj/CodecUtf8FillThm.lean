import PyLean.UnicodeObj.CodecUtf8ExThm

/-!
`unicode_fill_utf8` (unicodeobject.c:5785-5833) and `_PyUnicode_AsUTF8String` (:5836-5839) stated
on their own results, not only through `unicode_encode_utf8`.

* `unicode_fill_utf8` is what `PyUnicode_AsUTF8AndSize` returns for a string that is not ASCII: the
  strict encoder's bytes, so Table 3-6 of each character, or `MemoryError` above
  `PY_SSIZE_T_MAX / max_char_size` characters; and for a string with a surrogate the strict
  `UnicodeEncodeError` naming the first surrogate and the end of its run.
* `_PyUnicode_AsUTF8String` (`str.encode('utf-8', errors)`) passes `errors` on: for every handler,
  the result is that handler's resume form at the first surrogate, Table 3-6 without surrogates,
  and `TypeError` for an object that is not a `str`.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `unicode_fill_utf8` on a string with a surrogate fails with the strict encoder's error. -/
theorem fill_sur (pre : Str) (c : Nat) (r : Str) (hpre : ∀ x ∈ pre, isSurrogate x = false)
    (hc : isSurrogate c = true) :
    unicodeFillUtf8 (pre ++ c :: r) =
      if u8TooBig (pre ++ c :: r) then .error wideMemoryError
      else .error (encodeError "utf-8" (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r)
        "surrogates not allowed") := by
  have hS := utf8EncodeStrict_proven.1 pre c r false ((pre ++ c :: r).length + 1) hpre hc
    (by simp; omega)
  have hne := fill_ne_ok pre c r hpre hc
  unfold asUtf8String asUtf8StringErr unicodeEncodeUtf8 at hS
  simp only [cache_none pre c r false hpre hc] at hS
  rw [← hS]
  unfold unicodeFillUtf8 at hne ⊢
  generalize utf8Encoder (pre ++ c :: r) (.std .strict) (fun _ => none)
    ((pre ++ c :: r).length + 1) = q at hne ⊢
  obtain ⟨w, x⟩ := q
  cases x with
  | error e => rfl
  | ok u => exact absurd rfl (hne w.out)

/-- `unicode_fill_utf8`, on every string: Table 3-6 of each character for a string with no
surrogate, `MemoryError` above `PY_SSIZE_T_MAX / max_char_size` characters, and for a string with a
surrogate the strict `UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed')`, `p` the
first surrogate and `e` the end of its run. A fill that always failed, or that wrote anything but
Table 3-6, fails the first clause. -/
def Utf8FillUtf8 : Prop :=
  (∀ s : Str, (∀ c ∈ s, isSurrogate c = false) →
    unicodeFillUtf8 s = if u8TooBig s then .error wideMemoryError else .ok (s.flatMap specUtf8)) ∧
  (∀ (pre : Str) (c : Nat) (r : Str), (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
    unicodeFillUtf8 (pre ++ c :: r) =
      if u8TooBig (pre ++ c :: r) then .error wideMemoryError
      else .error (encodeError "utf-8" (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r)
        "surrogates not allowed"))

theorem utf8FillUtf8_proven : Utf8FillUtf8 :=
  ⟨fill_clean, fill_sur⟩

/-- `_PyUnicode_AsUTF8String(unicode, errors)` for every error handler: at the first surrogate,
the same handler's call and resume as `unicodeobj-codec-utf8-encode-resume` (so `ignore`,
`replace`, a user function, ... each give their own result, and a wrapper that encoded strictly
whatever `errors` says fails); Table 3-6 for a string with no surrogate; `TypeError` for an object
that is not a `str`. -/
def Utf8AsStringErr : Prop :=
  ∀ (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    (∀ (pre : Str) (c : Nat) (r : Str) (filled : Bool),
      (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true → pre.length < fuel →
      asUtf8StringErr (.str (pre ++ c :: r) filled) H nameOf fuel =
        if u8TooBig (pre ++ c :: r) then .error wideMemoryError
        else match u8Inline H (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r) with
          | some x => .error x
          | none => (u8AfterCall H nameOf (pre ++ c :: r) (u8Mcs (pre ++ c :: r)) (fuel - pre.length - 1) []
              pre.length (pre.length + 1 + surRunLen r)).map (pre.flatMap specUtf8 ++ ·)) ∧
    (∀ (s : Str) (filled : Bool), s.length < fuel → (∀ c ∈ s, isSurrogate c = false) →
      asUtf8StringErr (.str s filled) H nameOf fuel =
        if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
        else .ok (s.flatMap specUtf8)) ∧
    asUtf8StringErr .nonStr H nameOf fuel = .error badArgument

theorem utf8AsStringErr_proven : Utf8AsStringErr := fun H nameOf fuel =>
  ⟨fun pre c r filled hpre hc hf => utf8EncodeResume_proven pre c r filled H nameOf fuel hpre hc hf,
   fun s filled hf hs => utf8EncodeExact_proven s filled H nameOf fuel hf hs,
   rfl⟩

end PyLean.UnicodeObj
