import PyLean.UnicodeObj.CapiFsDec

/-!
`PyUnicode_FSConverter` and `PyUnicode_FSDecoder` with the UTF-8 filesystem codec and
`surrogateescape` (CapiFs.lean): the cleanup call, the path from `PyOS_FSPath`, the encoding or
decoding in closed form (CapiFsEnc.lean, CapiFsDec.lean), and the NUL check, which for a `str`
encoded by the converter is exactly "the string holds U+0000", and for `bytes` decoded by the
decoder exactly "the bytes hold a 0".
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

theorem zero_mem_spec (c : Nat) : 0 ∈ specUtf8 c ↔ c = 0 := by
  unfold specUtf8
  simp only [Nat.reducePow]
  split
  · simp only [List.mem_singleton]; omega
  · split
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · split
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- With no refused surrogate, the encoding holds a 0 byte exactly when the string holds U+0000. -/
theorem zero_mem_seEnc : ∀ (s : Str), firstBad s = none →
    (0 ∈ s.flatMap (encG escByte) ↔ 0 ∈ s)
  | [], _ => by simp
  | c :: t, h => by
    simp only [firstBad] at h
    split at h
    · cases h
    · rename_i hb
      simp only [Option.map_eq_none_iff] at h
      have ih := zero_mem_seEnc t h
      simp only [List.flatMap_cons, List.mem_append, List.mem_cons, ih]
      have hc : 0 ∈ encG escByte c ↔ c = 0 := by
        unfold encG
        by_cases hs : isSurrogate c = true
        · have he : escapable c = true := by
            simp only [seBad, hs, Bool.true_and, Bool.not_eq_true'] at hb
            simpa using hb
          simp only [hs, if_true, escByte, List.mem_singleton]
          unfold escapable at he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he
          omega
        · simp only [hs, Bool.false_eq_true, if_false]
          exact zero_mem_spec c
      rw [hc]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h

theorem contains_iff (l : List Nat) : l.contains 0 = true ↔ 0 ∈ l := by
  simp [List.contains_iff_mem]

/-- **`PyUnicode_FSConverter`, UTF-8 filesystem codec with `surrogateescape`.** For every argument
(NULL, `str` or `bytes` of any subclass, any other object with any `__fspath__` outcome) and every
variable `*addr`:
* NULL with a strong reference in the variable (the documented precondition; NULL there is
  undefined) returns 1 and clears the variable;
* a `PyOS_FSPath` failure returns 0 with its exception and the variable untouched;
* a `bytes` path (the argument itself or what `__fspath__()` returned, same object) is refused with
  `ValueError('embedded null byte')` if it holds a 0, else stored, returning
  `Py_CLEANUP_SUPPORTED`;
* a `str` path is `MemoryError` above the encoder's limit, else the `UnicodeEncodeError` of
  `seEncode` (its first surrogate outside U+DC80..U+DCFF), else refused with
  `ValueError('embedded null byte')` exactly when the string holds U+0000, else a new exact
  `bytes` of the encoding is stored, returning `Py_CLEANUP_SUPPORTED`.
On every failure the variable is unchanged. -/
def FsConverterExact : Prop :=
  ∀ (arg : Option FsObj) (slot : Option (SB × Src)),
    (arg = none → fsConverter .surrogateescape arg slot =
      match slot with | none => .ub | some _ => .ret 1 none none) ∧
    ∀ a, arg = some a →
      (∀ e, pyosFSPath a = .error e → fsConverter .surrogateescape arg slot = .ret 0 slot (some e)) ∧
      (∀ b ex src, pyosFSPath a = .ok (.bytes b ex, src) →
        fsConverter .surrogateescape arg slot =
          if 0 ∈ b then .ret 0 slot (some (.valueError "embedded null byte"))
          else .ret cleanupSupported (some (.bytes b ex, src)) none) ∧
      (∀ s ex f src, pyosFSPath a = .ok (.str s ex f, src) →
        fsConverter .surrogateescape arg slot =
          if canonicalKind s ≠ .ascii ∧ u8TooBig s then .ret 0 slot (some wideMemoryError)
          else match seEncode s with
            | .error e => .ret 0 slot (some e)
            | .ok b =>
              if 0 ∈ s then .ret 0 slot (some (.valueError "embedded null byte"))
              else .ret cleanupSupported (some (.bytes b true, .new)) none)

theorem fsConverterExact_proven : FsConverterExact := by
  intro arg slot
  refine ⟨fun h => by subst h; rfl, fun a ha => ?_⟩
  subst ha
  refine ⟨fun e he => by simp [fsConverter, he], fun b ex src hp => ?_, fun s ex f src hp => ?_⟩
  · simp only [fsConverter, hp]
    by_cases h0 : 0 ∈ b
    · rw [if_pos ((contains_iff b).2 h0), if_pos h0]
    · rw [if_neg (fun h => h0 ((contains_iff b).1 h)), if_neg h0]
  · simp only [fsConverter, hp]
    rw [fsEncodeExact_proven.2 s f]
    by_cases hm : canonicalKind s ≠ .ascii ∧ u8TooBig s = true
    · simp only [if_pos hm]
    · simp only [if_neg hm]
      cases hb : firstBad s with
      | some p => simp only [seEncode, hb]
      | none =>
        have hz := zero_mem_seEnc s hb
        simp only [seEncode, hb, contains_iff, hz]

/-- **`PyUnicode_FSDecoder`, UTF-8 filesystem codec with `surrogateescape`.** For every argument
and every variable `*addr`:
* NULL with a strong reference in the variable returns 1 and clears it (NULL there is undefined);
* a `PyOS_FSPath` failure returns 0 with its exception and the variable untouched;
* a `str` path (the argument itself or what `__fspath__()` returned, same object, subclass kept)
  is refused with `ValueError('embedded null character')` if it holds U+0000, else stored,
  returning `Py_CLEANUP_SUPPORTED`;
* a `bytes` path of more than `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)` bytes is
  `MemoryError`; any other is decoded as `DecOK` says (never failing) and refused with
  `ValueError('embedded null character')` exactly when the bytes hold a 0, else a new exact `str`
  of the decoding is stored, returning `Py_CLEANUP_SUPPORTED`.
On every failure the variable is unchanged. Hypothesis: a `bytes` object holds bytes (its type
invariant). -/
def FsDecoderExact : Prop :=
  ∀ (arg : Option FsObj) (slot : Option (SB × Src)),
    (arg = none → fsDecoder .surrogateescape arg slot =
      match slot with | none => .ub | some _ => .ret 1 none none) ∧
    ∀ a, arg = some a →
      (∀ e, pyosFSPath a = .error e → fsDecoder .surrogateescape arg slot = .ret 0 slot (some e)) ∧
      (∀ s ex f src, pyosFSPath a = .ok (.str s ex f, src) →
        fsDecoder .surrogateescape arg slot =
          if 0 ∈ s then .ret 0 slot (some (.valueError "embedded null character"))
          else .ret cleanupSupported (some (.str s ex f, src)) none) ∧
      (∀ b ex src, pyosFSPath a = .ok (.bytes b ex, src) → Bytes.Valid b →
        ((b.length : Int) > ssizeMax - compactStructSize →
          fsDecoder .surrogateescape arg slot = .ret 0 slot (some memoryError)) ∧
        ((b.length : Int) ≤ ssizeMax - compactStructSize →
          ∃ s, decodeFSDefaultAndSize .surrogateescape b b.length = .ok (s, canonicalKind s) ∧
            DecOK (fun _ => True) b s ∧
            fsDecoder .surrogateescape arg slot =
              if 0 ∈ b then .ret 0 slot (some (.valueError "embedded null character"))
              else .ret cleanupSupported (some (.str s true false, .new)) none))

theorem fsDecoderExact_proven : FsDecoderExact := by
  intro arg slot
  refine ⟨fun h => by subst h; rfl, fun a ha => ?_⟩
  subst ha
  refine ⟨fun e he => by simp [fsDecoder, he], fun s ex f src hp => ?_, fun b ex src hp hv => ⟨?_, ?_⟩⟩
  · simp only [fsDecoder, hp]
    by_cases h0 : 0 ∈ s
    · rw [if_pos ((contains_iff s).2 h0), if_pos h0]
    · rw [if_neg (fun h => h0 ((contains_iff s).1 h)), if_neg h0]
  · intro hbig
    have := (fsDecodeExact_proven b b.length hv (by omega) (Int.le_refl _)).2.2.1 hbig
    simp only [fsDecoder, hp, this]
  · intro hsmall
    obtain ⟨s, hdec, hok, henc, hbad, _⟩ := fs_dec_any b hv hsmall
    refine ⟨s, hdec, hok, ?_⟩
    simp only [fsDecoder, hp, hdec]
    have hz := zero_mem_seEnc s hbad
    rw [henc] at hz
    by_cases h0 : 0 ∈ b
    · rw [if_pos ((contains_iff s).2 (hz.1 h0)), if_pos h0]
    · rw [if_neg (fun h => h0 (hz.2 ((contains_iff s).1 h))), if_neg h0]

end PyLean.UnicodeObj.CapiFs
