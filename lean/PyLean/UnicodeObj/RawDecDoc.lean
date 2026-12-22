import PyLean.UnicodeObj.EscDoc

/-!
What `_PyUnicode_DecodeRawUnicodeEscapeStateful` (Objects/unicodeobject.c:6924-7057, CPython 3.15.2)
decodes when nothing fails, as the relation `RawDoc` over the bytes, independent of the model's step
function: Doc/library/codecs.rst's `raw_unicode_escape` ("Latin-1 encoding with `\uXXXX` and
`\UXXXXXXXX` for other code points"):

* a byte other than `\` is the character with that code (:6970-6974);
* `\u` and four hex digits, `\U` and eight hex digits up to U+10FFFF, are the code point
  (:6987-7027);
* `\` before any other byte is both bytes, the second one consumed with it, so `\\u0041` is
  `\`, `\`, `u0041` (:6995-6999);
* a `\` that is the last byte is itself when the decode is final (:6971, `s >= end && !consumed`);
  a non-final decode keeps it back (:6978-6983, :7029-7032), which `RawDoc` leaves out.
-/

namespace PyLean.UnicodeObj.RawDecDoc

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.EscDoc

inductive RawDoc (final : Bool) : List Nat → Str → Prop
  | nil : RawDoc final [] []
  | plain {c r s} : c ≠ 92 → RawDoc final r s → RawDoc final (c :: r) (c :: s)
  | lastBs : final = true → RawDoc final [92] [92]
  | hex4 {d : Fin 4 → Nat} {v : Fin 4 → Nat} {r s} : (∀ i, HexDigit (d i) (v i)) → RawDoc final r s →
      RawDoc final (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: r)
        ((v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) :: s)
  | hex8 {d : Fin 8 → Nat} {v : Fin 8 → Nat} {r s} : (∀ i, HexDigit (d i) (v i)) →
      v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 + v 5 * 256 +
        v 6 * 16 + v 7 ≤ 0x10FFFF → RawDoc final r s →
      RawDoc final (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: r)
        ((v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 + v 5 * 256 +
          v 6 * 16 + v 7) :: s)
  | other {e r s} : e ≠ 117 → e ≠ 85 → RawDoc final r s → RawDoc final (92 :: e :: r) (92 :: e :: s)

theorem raw_run (final : Bool) (H : DH) (input : Bytes) (hist : List DecView) :
    ∀ {b : List Nat} {s : Str}, RawDoc final b s →
    ∀ (fuel pos size : Nat) (out : Str), b.length < fuel → size = pos + b.length →
      decodeDriverX (stepRawEscape !final) H "rawunicodeescape" .unknown (some size) fuel
        input hist pos b out = .ok (out ++ s, size) := by
  intro b s hd
  induction hd with
  | nil =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [decodeDriverX, stepRawEscape, stopPos]
  | @plain c r s hc _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape (!final) (c :: r) = .char c 1 := by
      simp [stepRawEscape, hc]
    rw [drv_char hst, List.drop_succ_cons, List.drop_zero,
      ih f (pos + 1) size (out ++ [c]) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | lastBs hfin =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    subst hfin
    have hst : stepRawEscape (!true) [92] = .char 92 1 := rfl
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero, List.length_singleton] at hs ⊢
    simp [decodeDriverX, stepRawEscape, stopPos, hs]
  | @hex4 d v r s hd _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have l0 := hexDigit_lt (hd 0)
    have l1 := hexDigit_lt (hd 1)
    have l2 := hexDigit_lt (hd 2)
    have l3 := hexDigit_lt (hd 3)
    have hst : stepRawEscape (!final) (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: r) =
        .char (v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) 6 := by
      show rawHex _ 4 _ _ = _
      simp only [rawHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), maxUnicode]
      have hlt : ¬ ((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 6) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @hex8 d v r s hd hmax _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape (!final)
        (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: r) =
        .char (v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 +
          v 5 * 256 + v 6 * 16 + v 7) 10 := by
      show rawHex _ 8 _ _ = _
      simp only [rawHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), hexValue_of (hd 4), hexValue_of (hd 5), hexValue_of (hd 6),
        hexValue_of (hd 7), maxUnicode]
      have hlt : ¬ ((((((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3) * 16 + v 4) * 16 + v 5) *
        16 + v 6) * 16 + v 7 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 10) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @other e r s h117 h85 _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape (!final) (92 :: e :: r) = .multi [92, e] 2 := by
      simp [stepRawEscape, h117, h85]
    rw [drv_multi hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 2) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp

/-- `_PyUnicode_DecodeRawUnicodeEscapeStateful` (and `PyUnicode_DecodeRawUnicodeEscape`, its final
form), for every input `RawDoc` describes, every error handler and final or not: the result is the
documented text and the whole input is consumed. `b.length < fuel` is the model's budget. -/
def RawEscapeDecodeDoc : Prop :=
  ∀ (final : Bool) (b : Bytes) (s : Str), RawDoc final b s →
    ∀ (H : DH) (fuel : Nat), b.length < fuel → rawEscapeDecodeX b H final fuel = .ok (s, b.length)

theorem rawEscapeDecodeDoc_proven : RawEscapeDecodeDoc := by
  intro final b s hd H fuel hf
  unfold rawEscapeDecodeX
  split
  · rename_i he
    have hb := List.isEmpty_iff.1 he
    subst hb
    cases hd
    rfl
  · rw [raw_run final H b [] hd fuel 0 b.length [] hf (by omega)]
    simp

end PyLean.UnicodeObj.RawDecDoc
