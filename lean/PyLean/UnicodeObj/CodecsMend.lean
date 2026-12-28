import PyLean.UnicodeObj.CodecsModule
import PyLean.UnicodeObj.EncApiTwin
import PyLean.UnicodeObj.EncApiProps

/-! `codecs.escape_encode`, `codecs.escape_decode` and `_codecs._normalize_encoding`, Modules/_codecsmodule.c,
CPython 3.15.2, with their results written out. -/

namespace PyLean.UnicodeObj.Codecs.Mend

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- The lowercase hexadecimal digit. -/
def digit (n : Nat) : Nat := "0123456789abcdef".toList.map Char.toNat |>.getD n 0

/-- `codecs.escape_encode(data)` (:202-250): a backslash before a quote and a backslash; `\\t`, `\\n`,
`\\r`; `\\x` and two digits for any other byte below 32 or from 127 on; every other byte is itself; with
the length of `data`, not of the result. More than PY_SSIZE_T_MAX / 4 bytes are an OverflowError. -/
def EscapeOf (enc : Bytes → Py (Bytes × Nat)) : Prop :=
  (∀ data : Bytes, data.length ≤ (2 ^ 63 - 1) / 4 → (∀ c ∈ data, c < 256) →
    ∃ parts : List Bytes, enc data = .ok (parts.flatten, data.length) ∧ parts.length = data.length ∧
      ∀ i, i < data.length →
        let c := data.getD i 0
        let p := parts.getD i []
        (c = 39 → p = [92, 39]) ∧ (c = 92 → p = [92, 92]) ∧ (c = 9 → p = [92, 116]) ∧
        (c = 10 → p = [92, 110]) ∧ (c = 13 → p = [92, 114]) ∧
        (c ≠ 9 → c ≠ 10 → c ≠ 13 → c < 32 ∨ 127 ≤ c → p = [92, 120, digit (c / 16), digit (c % 16)]) ∧
        (32 ≤ c → c < 127 → c ≠ 39 → c ≠ 92 → p = [c])) ∧
  (∀ data : Bytes, (2 ^ 63 - 1) / 4 < data.length →
    enc data = .error (.overflowError "string is too large to encode"))

def Escape : Prop := EscapeOf escapeEncode

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem escapeByte_spec : ∀ c, c < 256 →
    (c = 39 → escapeByte c = [92, 39]) ∧ (c = 92 → escapeByte c = [92, 92]) ∧ (c = 9 → escapeByte c = [92, 116]) ∧
    (c = 10 → escapeByte c = [92, 110]) ∧ (c = 13 → escapeByte c = [92, 114]) ∧
    (c ≠ 9 → c ≠ 10 → c ≠ 13 → c < 32 ∨ 127 ≤ c → escapeByte c = [92, 120, digit (c / 16), digit (c % 16)]) ∧
    (32 ≤ c → c < 127 → c ≠ 39 → c ≠ 92 → escapeByte c = [c]) := by decide +kernel

theorem escape_proven : Escape := by
  refine ⟨fun data h1 h2 => ⟨data.map escapeByte, ?_, by simp, fun i hi => ?_⟩, fun data h => ?_⟩
  · have : ¬ data.length > ssizeMaxN / 4 := by unfold ssizeMaxN; omega
    simp [escapeEncode, this, codecTuple, List.flatMap]
  · have e : (data.map escapeByte).getD i [] = escapeByte (data.getD i 0) := by
      simp [List.getD, List.getElem?_eq_getElem hi]
    have hc : data.getD i 0 < 256 := by
      have : data.getD i 0 = data[i] := by simp [List.getD, List.getElem?_eq_getElem hi]
      rw [this]; exact h2 _ (List.getElem_mem hi)
    simp only [e]
    exact escapeByte_spec _ hc
  · have : data.length > ssizeMaxN / 4 := by unfold ssizeMaxN; omega
    simp [escapeEncode, this]

/-- One byte, for the wrong functions. -/
theorem one_byte {enc : Bytes → Py (Bytes × Nat)} (h : EscapeOf enc) (c : Nat) (hc : c < 256) :
    enc [c] = .ok (escapeByte c, 1) := by
  obtain ⟨parts, h1, h2, h3⟩ := h.1 [c] (by simp only [List.length_singleton]; decide) (by simpa using hc)
  match parts, h2 with
  | [p], _ =>
    have h4 := h3 0 (by simp)
    have h5 := escapeByte_spec c hc
    simp only [List.getD_cons_zero] at h4
    have : p = escapeByte c := by
      by_cases a : c = 39
      · rw [h4.1 a, h5.1 a]
      by_cases b : c = 92
      · rw [h4.2.1 b, h5.2.1 b]
      by_cases t : c = 9
      · rw [h4.2.2.1 t, h5.2.2.1 t]
      by_cases n : c = 10
      · rw [h4.2.2.2.1 n, h5.2.2.2.1 n]
      by_cases r : c = 13
      · rw [h4.2.2.2.2.1 r, h5.2.2.2.2.1 r]
      by_cases x : c < 32 ∨ 127 ≤ c
      · rw [h4.2.2.2.2.2.1 t n r x, h5.2.2.2.2.2.1 t n r x]
      · rw [h4.2.2.2.2.2.2 (by omega) (by omega) a b, h5.2.2.2.2.2.2 (by omega) (by omega) a b]
    subst this
    simpa using h1

/-- Every byte as `\\xNN` (the review's), the quote not escaped, 127 as itself, the length of the result. -/
theorem allHex_wrong : ¬ EscapeOf (fun d => .ok (d.flatMap (fun c => [92, 120, digit (c / 16), digit (c % 16)]), d.length)) :=
  fun h => absurd (congrArg Except.toOption (one_byte h 97 (by decide))) (by decide)
theorem quote_wrong : ¬ EscapeOf (fun d => .ok (d.flatMap (fun c => if c = 39 then [39] else escapeByte c), d.length)) :=
  fun h => absurd (congrArg Except.toOption (one_byte h 39 (by decide))) (by decide)
theorem del_wrong : ¬ EscapeOf (fun d => .ok (d.flatMap (fun c => if c = 127 then [127] else escapeByte c), d.length)) :=
  fun h => absurd (congrArg Except.toOption (one_byte h 127 (by decide))) (by decide)
theorem outLen_wrong : ¬ EscapeOf (fun d => .ok (d.flatMap escapeByte, (d.flatMap escapeByte).length)) :=
  fun h => absurd (congrArg Except.toOption (one_byte h 10 (by decide))) (by decide)

/-- `codecs.escape_decode(data, errors)` (:185-192), a body of one expression: what `PyBytes_DecodeEscape`
gives for these bytes and this `errors`, its exception too, with the length of `data`; with three
concrete values of the decoder: a last backslash, and `\\x1` under `strict` and under `replace`. -/
def DecodeOf (dec : Bytes → Option String → Py (Bytes × Nat)) : Prop :=
  (∀ data errors v w, BytesObj.Bytes.bytesDecodeEscape data errors = .ok (v, w) → dec data errors = .ok (v, data.length)) ∧
  (∀ data errors e, BytesObj.Bytes.bytesDecodeEscape data errors = .error e → dec data errors = .error e) ∧
  dec [97, 92] none = .error (.valueError "Trailing \\ in string") ∧
  dec [97, 92, 120, 49] (some "strict") = .error (.valueError "invalid \\x escape at position 1") ∧
  dec [97, 92, 120, 49] (some "replace") = .ok ([97, 63], 4)

def Decode : Prop := DecodeOf escapeDecode

theorem decode_proven : Decode := by
  refine ⟨fun d e v w h => ?_, fun d e x h => ?_, by rfl, by rfl, by rfl⟩ <;>
    simp [escapeDecode, h, codecTuple, Except.map]

/-- `errors` ignored (the review's), the length of the result. -/
theorem noErrors_wrong : ¬ DecodeOf (fun d _ => escapeDecode d none) :=
  fun h => absurd (congrArg Except.toOption h.2.2.2.2) (by decide +kernel)
theorem decLen_wrong : ¬ DecodeOf (fun d e => (escapeDecode d e).map fun p => (p.1, p.1.length)) :=
  fun h => absurd (congrArg Except.toOption h.2.2.2.2) (by decide +kernel)

/-! ## `_normalize_encoding` -/

/-- `_codecs._normalize_encoding(s)` (:1035-1062). For every ASCII name: its words, the longest runs of
letters, digits and dots before the first NUL, joined by one `_`, with their case kept. For a name that
UTF-8 cannot encode: that UnicodeEncodeError. -/
def NormOf (norm : Str → Py Str) : Prop :=
  (∀ s : Str, s.length < 2 ^ 63 → (∀ c ∈ s, c < 128) →
    norm s = .ok ([95].intercalate (nameWords (s.takeWhile (· ≠ 0))))) ∧
  (∀ s e, utf8Encode s .strict = .error e → norm s = .error e)

def Norm : Prop := NormOf normalizeEncodingC

theorem norm_proven : Norm := by
  refine ⟨fun s hs h => ?_, fun s e h => by simp [normalizeEncodingC, h]⟩
  unfold normalizeEncodingC
  rw [(utf8_ascii s h).1]
  simp only
  rw [if_neg (by unfold ssizeMaxN; omega), (utf8_ascii _ (normKeep_ascii false s h false [] (by simp))).2, normKeep_doc]
  simp [docNorm]

/-- `''` for every name (the review's), lower case, the text after a NUL kept, a `_` at the end. -/
theorem normEmpty_wrong : ¬ NormOf (fun _ => .ok []) :=
  fun h => absurd (congrArg Except.toOption (h.1 [97] (by decide) (by decide))) (by decide +kernel)
theorem normLower_wrong : ¬ NormOf (fun s => (normalizeEncodingC s).map (·.map cLower)) :=
  fun h => absurd (congrArg Except.toOption (h.1 [65] (by decide) (by decide))) (by decide +kernel)
theorem normNul_wrong : ¬ NormOf (fun s => normalizeEncodingC (s.map fun c => if c = 0 then 32 else c)) :=
  fun h => absurd (congrArg Except.toOption (h.1 [97, 0, 98] (by decide) (by decide))) (by decide +kernel)
theorem normEnd_wrong : ¬ NormOf (fun s => (normalizeEncodingC s).map (· ++ (if s.getLast? = some 32 then [95] else []))) :=
  fun h => absurd (congrArg Except.toOption (h.1 [97, 32] (by decide) (by decide))) (by decide +kernel)

end PyLean.UnicodeObj.Codecs.Mend
