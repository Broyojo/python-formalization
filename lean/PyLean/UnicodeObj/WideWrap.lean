import PyLean.UnicodeObj.CodecWideDec

/-!
`PyUnicode_DecodeUTF16` (Objects/unicodeobject.c:6167-6173) and `PyUnicode_DecodeUTF32`
(:5851-5857), CPython 3.15.2: `PyUnicode_DecodeUTF16Stateful` / `PyUnicode_DecodeUTF32Stateful`
with `consumed == NULL`, so the decoder is final (an incomplete unit at the end goes to the error
handler), and with the caller's `byteorder` pointer, which the stateful decoder reads (:6197-6198,
:5880-5881) and writes after its BOM check (:6214-6215 only when `bo == 0 && size >= 2`;
:5897-5898 only when `bo == 0 && size >= 4`).

`bp` is the pointer: `none` for NULL (then `bo` is 0 and nothing is written), `some bo` for the
value it points at. The model is a little-endian build, as everywhere in this module.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `*byteorder` after `PyUnicode_DecodeUTF16Stateful`, :6197-6216. -/
def bo16Out (bo : Int) (b : Bytes) : Int := if bo = 0 ∧ 2 ≤ b.length then (bom16 bo b).1 else bo

/-- `*byteorder` after `PyUnicode_DecodeUTF32Stateful`, :5880-5899. -/
def bo32Out (bo : Int) (b : Bytes) : Int := if bo = 0 ∧ 4 ≤ b.length then (bom32 bo b).1 else bo

/-- `PyUnicode_DecodeUTF16(s, size, errors, byteorder)`, :6167-6173: the str (or the exception) and
what `*byteorder` holds afterwards. -/
def pyUnicodeDecodeUTF16 (b : Bytes) (bp : Option Int) (H : DH) (fuel : Nat) : Py Str × Option Int :=
  let bo := bp.getD 0
  ((utf16DecodeX b bo H true fuel).map (·.1), bp.map fun bo => bo16Out bo b)

/-- `PyUnicode_DecodeUTF32(s, size, errors, byteorder)`, :5851-5857. -/
def pyUnicodeDecodeUTF32 (b : Bytes) (bp : Option Int) (H : DH) (fuel : Nat) : Py Str × Option Int :=
  let bo := bp.getD 0
  ((utf32DecodeX b bo H true fuel).map (·.1), bp.map fun bo => bo32Out bo b)

/-- `PyUnicode_DecodeUTF16`, for every input, byte order (or NULL) and handler: `*byteorder`
becomes -1 after an `FF FE` BOM and 1 after `FE FF` when it was 0, and keeps its value otherwise;
the str is the longest prefix after the BOM that is UTF-16 of scalar values when nothing is left,
and otherwise the handler is called once with what `bad16` says with `final` (a lone low surrogate:
'illegal encoding'; a high one not followed by a low one: 'illegal UTF-16 surrogate'; a high one at
the end: 'unexpected end of data'; an odd byte at the end: 'truncated data'); with strict that is
`UnicodeDecodeError('utf-16-le' or 'utf-16-be', b, start, end, reason)`. -/
def DecodeUtf16Wrapper : Prop :=
  ∀ (b : Bytes) (bp : Option Int) (H : DH) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    let bo := bp.getD 0
    let q := (bom16 bo b).2
    let le := decide ((bom16 bo b).1 ≤ 0)
    let enc := if le then "utf-16-le" else "utf-16-be"
    let code : EncCode := if le then .utf16le else .utf16be
    (pyUnicodeDecodeUTF16 b bp H fuel).2 = bp.map (fun bo =>
      if bo = 0 ∧ b.take 2 = [0xFF, 0xFE] then -1 else if bo = 0 ∧ b.take 2 = [0xFE, 0xFF] then 1
      else bo) ∧
    ∃ s rest, Scalar s ∧ b.drop q = s.flatMap (specUtf16 le) ++ rest ∧
      (∀ c r', rest = specUtf16 le c ++ r' → ¬ (c ≤ maxUnicode ∧ isSurrogate c = false)) ∧
      (pyUnicodeDecodeUTF16 b bp H fuel).1 =
        (match bad16 le true rest with
        | none => .ok s
        | some (reason, len) =>
          let p := q + (s.flatMap (specUtf16 le)).length
          match handlerStep H enc code reason b [] p (p + len) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            (decodeDriverX (step16 le false) H enc code none (fuel - s.length - 1) b' hist' newpos
              (b'.drop newpos) (s ++ rep)).map (·.1)) ∧
      (H = .std .strict → (pyUnicodeDecodeUTF16 b bp H fuel).1 =
        match bad16 le true rest with
        | none => .ok s
        | some (reason, len) =>
          let p := q + (s.flatMap (specUtf16 le)).length
          .error (decodeError enc b p (p + len) reason))

/-- `PyUnicode_DecodeUTF32`, the same with a 4-byte BOM (`FF FE 00 00`, `00 00 FE FF`) and
`bad32` with `final` ('code point in surrogate code point range(0xd800, 0xe000)', 'code point not
in range(0x110000)', 'truncated data' for 1 to 3 bytes left). -/
def DecodeUtf32Wrapper : Prop :=
  ∀ (b : Bytes) (bp : Option Int) (H : DH) (fuel : Nat), Bytes.Valid b → b.length < fuel →
    let bo := bp.getD 0
    let q := (bom32 bo b).2
    let le := decide ((bom32 bo b).1 ≤ 0)
    let enc := if le then "utf-32-le" else "utf-32-be"
    let code : EncCode := if le then .utf32le else .utf32be
    (pyUnicodeDecodeUTF32 b bp H fuel).2 = bp.map (fun bo =>
      if bo = 0 ∧ b.take 4 = [0xFF, 0xFE, 0, 0] then -1
      else if bo = 0 ∧ b.take 4 = [0, 0, 0xFE, 0xFF] then 1 else bo) ∧
    ∃ s rest, Scalar s ∧ b.drop q = s.flatMap (specUtf32 le) ++ rest ∧
      (∀ c r', rest = specUtf32 le c ++ r' → ¬ (c ≤ maxUnicode ∧ isSurrogate c = false)) ∧
      (pyUnicodeDecodeUTF32 b bp H fuel).1 =
        (match bad32 le true rest with
        | none => .ok s
        | some (reason, len) =>
          let p := q + 4 * s.length
          match handlerStep H enc code reason b [] p (p + len) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            (decodeDriverX (step32 le false) H enc code none (fuel - s.length - 1) b' hist' newpos
              (b'.drop newpos) (s ++ rep)).map (·.1)) ∧
      (H = .std .strict → (pyUnicodeDecodeUTF32 b bp H fuel).1 =
        match bad32 le true rest with
        | none => .ok s
        | some (reason, len) =>
          let p := q + 4 * s.length
          .error (decodeError enc b p (p + len) reason))

theorem bo16Out_spec (bo : Int) (b : Bytes) (hv : Bytes.Valid b) : bo16Out bo b =
    if bo = 0 ∧ b.take 2 = [0xFF, 0xFE] then -1 else if bo = 0 ∧ b.take 2 = [0xFE, 0xFF] then 1
    else bo := by
  unfold bo16Out
  rw [bom16Spec_proven bo b hv]
  by_cases h : bo = 0 ∧ 2 ≤ b.length
  · rw [if_pos h]; split <;> (try split) <;> rfl
  · rw [if_neg h]
    match b with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp at h; simp [h]

theorem bo32Out_spec (bo : Int) (b : Bytes) (hv : Bytes.Valid b) : bo32Out bo b =
    if bo = 0 ∧ b.take 4 = [0xFF, 0xFE, 0, 0] then -1
    else if bo = 0 ∧ b.take 4 = [0, 0, 0xFE, 0xFF] then 1 else bo := by
  unfold bo32Out
  rw [bom32Spec_proven bo b hv]
  by_cases h : bo = 0 ∧ 4 ≤ b.length
  · rw [if_pos h]; split <;> (try split) <;> rfl
  · rw [if_neg h]
    match b with
    | [] => simp
    | [_] => simp
    | [_, _] => simp
    | [_, _, _] => simp
    | _ :: _ :: _ :: _ :: _ => simp at h; simp [h]

theorem decodeUtf16Wrapper_proven : DecodeUtf16Wrapper := by
  intro b bp H fuel hv hf
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [pyUnicodeDecodeUTF16]
    cases bp with
    | none => rfl
    | some bo => simp only [Option.map_some]; rw [bo16Out_spec bo b hv]
  · obtain ⟨s, rest, hs, hsr, hno, heq⟩ := utf16DecodeExact_proven b (bp.getD 0) H true fuel hv hf
    refine ⟨s, rest, hs, hsr, hno, ?_, ?_⟩
    · simp only [pyUnicodeDecodeUTF16]
      rw [heq]
      cases bad16 _ true rest with
      | none => rfl
      | some p =>
        obtain ⟨reason, len⟩ := p
        dsimp only
        generalize handlerStep H _ _ _ b [] _ _ = r
        cases r <;> rfl
    · intro hH
      subst hH
      simp only [pyUnicodeDecodeUTF16]
      rw [heq]
      cases bad16 _ true rest with
      | none => rfl
      | some p => obtain ⟨reason, len⟩ := p; rfl

theorem decodeUtf32Wrapper_proven : DecodeUtf32Wrapper := by
  intro b bp H fuel hv hf
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [pyUnicodeDecodeUTF32]
    cases bp with
    | none => rfl
    | some bo => simp only [Option.map_some]; rw [bo32Out_spec bo b hv]
  · obtain ⟨s, rest, hs, hsr, hno, heq⟩ := utf32DecodeExact_proven b (bp.getD 0) H true fuel hv hf
    refine ⟨s, rest, hs, hsr, hno, ?_, ?_⟩
    · simp only [pyUnicodeDecodeUTF32]
      rw [heq]
      cases bad32 _ true rest with
      | none => rfl
      | some p =>
        obtain ⟨reason, len⟩ := p
        dsimp only
        generalize handlerStep H _ _ _ b [] _ _ = r
        cases r <;> rfl
    · intro hH
      subst hH
      simp only [pyUnicodeDecodeUTF32]
      rw [heq]
      cases bad32 _ true rest with
      | none => rfl
      | some p => obtain ⟨reason, len⟩ := p; rfl

end PyLean.UnicodeObj
