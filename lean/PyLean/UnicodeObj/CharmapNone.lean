import PyLean.UnicodeObj.CodecCharmapDec
import PyLean.UnicodeObj.CodecCharmapEnc
import PyLean.UnicodeObj.CodecUcs1Thm

/-!
The `mapping == NULL` branches of `PyUnicode_DecodeCharmap` (Objects/unicodeobject.c:8486-8488)
and `_PyUnicode_EncodeCharmap` (:8982-8984), CPython 3.15.2, reached by
`codecs.charmap_decode(b, errors, None)` and `codecs.charmap_encode(s, errors, None)`: Latin-1.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- With no mapping, `codecs.charmap_decode` is Latin-1, for every handler: the str whose code
points are the bytes (`MemoryError` only when `PyUnicode_New` refuses the size); and
`codecs.charmap_encode(s, errors, None)` is exactly `s.encode('latin-1', errors)` for every str and
every handler (standard, missing, or a callback), although it calls `unicode_encode_ucs1` directly
and skips `_PyUnicode_AsLatin1String`'s fast path: so a str of characters below 256 is its bytes, and
the first character at or above 256 goes to the handler as `UnicodeEncodeError('latin-1', s, start,
end, 'ordinal not in range(256)')` (Ucs1EncodeResume, Ucs1EncodeStrict, Ucs1EncodeStd). -/
def CharmapNoneLatin1 : Prop :=
  (∀ (b : Bytes) (H : DH) (fuel : Nat), Bytes.Valid b →
    charmapDecodeC b .none H fuel =
      if 2 ≤ b.length ∧ ssizeMax < (if maxCharOf b < 128 then asciiStructSize else compactStructSize) + b.length + 1
      then .error memoryError else .ok b) ∧
  (∀ (s : Str) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), Str.Valid s → s.length < fuel →
    charmapEncodeC s none H nameOf fuel = ucs1Api 256 (.str s) H nameOf fuel)

theorem charmapNoneLatin1_proven : CharmapNoneLatin1 := by
  refine ⟨fun b H fuel hv => ?_, fun s H nameOf fuel hv hf => ?_⟩
  · simp only [charmapDecodeC]
    rw [(latin1Decode_proven b H hv).1]
    split <;> split <;> rfl
  · simp only [charmapEncodeC]
    rw [api_eq 256 (Or.inr rfl) s H nameOf fuel hv]
    by_cases h : ∀ c ∈ s, c < 256
    · rw [if_pos h]
      exact ((ucs1EncodeExact_proven 256 (Or.inr rfl)).1 s H nameOf fuel hf hv h).1
    · rw [if_neg h]
      have hne : s ≠ [] := by intro e; subst e; exact h (by simp)
      exact u1_encodeC s 256 H nameOf fuel hv hne

end PyLean.UnicodeObj
