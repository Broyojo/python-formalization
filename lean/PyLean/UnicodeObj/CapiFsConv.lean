import PyLean.UnicodeObj.CapiFsAlloc

/-!
`PyUnicode_FSConverter` and `PyUnicode_FSDecoder` with the UTF-8 filesystem codec and
`surrogateescape` (CapiFs.lean): the cleanup call, the path from `PyOS_FSPath`, the encoding or
decoding with its allocations (CapiFsAlloc.lean), and the NUL check, which for a `str`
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

theorem encAllocSpec_ok {A : FsAlloc} {s : Str} {filled : Bool} {b : Bytes}
    (h : encAllocSpec A s filled = .ok b) : seEncode s = .ok b := by
  unfold encAllocSpec at h
  by_cases h0 : canonicalKind s ≠ .ascii ∧ u8TooBig s = true
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  cases hc : utf8CacheOf s filled with
  | some b' =>
    rw [hc] at h; dsimp only at h
    have hse := (cache_se hc).2
    split at h
    · cases h; exact hse
    split at h; · cases h
    split at h; · cases h
    cases h; exact hse
  | none =>
    rw [hc] at h; dsimp only at h
    cases hp : firstBad s with
    | some p =>
      simp only [hp] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      cases h
    | none =>
      have hse : seEncode s = .ok (s.flatMap (encG escByte)) := by simp [seEncode, hp]
      simp only [hp] at h
      rw [hse]
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h
      · split at h
        · cases h; rfl
        split at h; · cases h
        cases h; rfl
      · split at h
        · cases h; rfl
        split at h; · cases h
        cases h; rfl

/-- What `PyUnicode_FSConverter` does with a `str` path once `PyUnicode_EncodeFSDefault` has given
`r`: its exception, else `ValueError('embedded null byte')` exactly when the string holds U+0000,
else a new exact `bytes` stored, returning `Py_CLEANUP_SUPPORTED`. -/
def cvOf (slot : Option (SB × Src)) (s : Str) (r : Py Bytes) : CvR :=
  match r with
  | .error e => .ret 0 slot (some e)
  | .ok b =>
    if 0 ∈ s then .ret 0 slot (some (.valueError "embedded null byte"))
    else .ret cleanupSupported (some (.bytes b true, .new)) none

/-- What `PyUnicode_FSConverter` does with a `str` path when no allocation is refused: the
exception of `encSpec`, else `ValueError('embedded null byte')` exactly when the string holds
U+0000, else a new exact `bytes` of the encoding, returning `Py_CLEANUP_SUPPORTED`. -/
def cvSpec (slot : Option (SB × Src)) (s : Str) (filled : Bool) : CvR :=
  cvOf slot s (encSpec s filled)

/-- **`PyUnicode_FSConverter`, UTF-8 filesystem codec with `surrogateescape`.** For every allocator,
every argument (NULL, `str` or `bytes` of any subclass, any other object with any `__fspath__`
outcome) and every variable `*addr`:
* NULL with a strong reference in the variable (the documented precondition; NULL there is
  undefined) returns 1 and clears the variable;
* a `PyOS_FSPath` failure returns 0 with its exception and the variable untouched;
* a `bytes` path (the argument itself or what `__fspath__()` returned, same object) is refused with
  `ValueError('embedded null byte')` if it holds a 0, else stored, returning
  `Py_CLEANUP_SUPPORTED`; no allocation is made;
* a `str` path is `cvOf` of `PyUnicode_EncodeFSDefault`'s result `encAllocSpec A`, every refusal
  placed (the writer, its bytes object, the handler lookup, the exception object and the handler's
  bytes of a refused surrogate, the final copy or resize): its exception (`MemoryError`,
  `OverflowError`, `UnicodeEncodeError`) returning 0, else `ValueError('embedded null byte')`
  exactly when the string holds U+0000, else the new exact `bytes` stored; with an allocator that
  never refuses that is `cvSpec`, and with one that refuses every object allocation it is `cvOf` of
  `encObjFailSpec`.
On every failure the variable is unchanged. -/
def FsConverterExact : Prop :=
  ∀ (A : FsAlloc) (arg : Option FsObj) (slot : Option (SB × Src)),
    (arg = none → fsConverter A arg slot =
      match slot with | none => .ub | some _ => .ret 1 none none) ∧
    ∀ a, arg = some a →
      (∀ e, pyosFSPath a = .error e → fsConverter A arg slot = .ret 0 slot (some e)) ∧
      (∀ b ex src, pyosFSPath a = .ok (.bytes b ex, src) →
        fsConverter A arg slot =
          if 0 ∈ b then .ret 0 slot (some (.valueError "embedded null byte"))
          else .ret cleanupSupported (some (.bytes b ex, src)) none) ∧
      (∀ s ex f src, pyosFSPath a = .ok (.str s ex f, src) →
        fsConverter A arg slot = cvOf slot s (encAllocSpec A s f) ∧
        (A = fsNoFail → fsConverter A arg slot = cvSpec slot s f) ∧
        (A = fsObjFail → fsConverter A arg slot = cvOf slot s (encObjFailSpec s f)))

theorem fsConverterExact_proven : FsConverterExact := by
  intro A arg slot
  refine ⟨fun h => by subst h; rfl, fun a ha => ?_⟩
  subst ha
  refine ⟨fun e he => by simp [fsConverter, he], fun b ex src hp => ?_, fun s ex f src hp => ?_⟩
  · simp only [fsConverter, hp]
    by_cases h0 : 0 ∈ b
    · rw [if_pos ((contains_iff b).2 h0), if_pos h0]
    · rw [if_neg (fun h => h0 ((contains_iff b).1 h)), if_neg h0]
  · -- the converter after the encoder, for any result whose successes are `seEncode`'s
    have hcv : ∀ r, (∀ b, r = .ok b → seEncode s = .ok b) → encodeFSDefault A (.str s f) = r →
        fsConverter A (some a) slot = cvOf slot s r := by
      intro r hok hr
      simp only [fsConverter, hp, hr]
      cases r with
      | error e => rfl
      | ok b =>
        have hse := hok b rfl
        unfold seEncode at hse
        split at hse
        · cases hse
        · rename_i hb
          cases hse
          have hz := zero_mem_seEnc s hb
          simp only [cvOf, contains_iff, hz]
    have hmain := hcv _ (fun b h => encAllocSpec_ok h) (enc_alloc A s f)
    refine ⟨hmain, fun hA => ?_, fun hA => ?_⟩
    · subst hA
      rw [hmain, enc_alloc fsNoFail s f |>.symm, fsEncodeExact_proven.2.2.1]
      rfl
    · subst hA
      rw [hmain, enc_alloc fsObjFail s f |>.symm, fsEncodeExact_proven.2.2.2]

/-- What `PyUnicode_FSDecoder` does with a `bytes` path decoded to `s` when no allocation is
refused: `ValueError('embedded null character')` exactly when the bytes hold a 0, else a new exact
`str` stored, returning `Py_CLEANUP_SUPPORTED`. -/
def dvSpec (slot : Option (SB × Src)) (b : Bytes) (s : Str) : CvR :=
  if 0 ∈ b then .ret 0 slot (some (.valueError "embedded null character"))
  else .ret cleanupSupported (some (.str s true false, .new)) none

/-- **`PyUnicode_FSDecoder`, UTF-8 filesystem codec with `surrogateescape`.** For every allocator,
every argument and every variable `*addr`:
* NULL with a strong reference in the variable returns 1 and clears it (NULL there is undefined);
* a `PyOS_FSPath` failure returns 0 with its exception and the variable untouched;
* a `str` path (the argument itself or what `__fspath__()` returned, same object, subclass kept)
  is refused with `ValueError('embedded null character')` if it holds U+0000, else stored,
  returning `Py_CLEANUP_SUPPORTED`; no allocation is made;
* a `bytes` path of more than `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)` bytes is
  `MemoryError`; for any other, with `s` its decoding as `DecOK` says, the result is 0 with
  `MemoryError` and the variable untouched, or `dvSpec` (`ValueError('embedded null character')`
  exactly when the bytes hold a 0, else a new exact `str` of `s` stored); with an allocator that
  never refuses, `MemoryError` exactly when the length is above `PyUnicode_New`'s limit for the
  kind of `s`, else `dvSpec`; with one that refuses every object allocation, `dvSpec` only for no
  byte or one
  ASCII byte.
On every failure the variable is unchanged. Hypothesis: a `bytes` object holds bytes (its type
invariant). -/
def FsDecoderExact : Prop :=
  ∀ (A : FsAlloc) (arg : Option FsObj) (slot : Option (SB × Src)),
    (arg = none → fsDecoder A arg slot =
      match slot with | none => .ub | some _ => .ret 1 none none) ∧
    ∀ a, arg = some a →
      (∀ e, pyosFSPath a = .error e → fsDecoder A arg slot = .ret 0 slot (some e)) ∧
      (∀ s ex f src, pyosFSPath a = .ok (.str s ex f, src) →
        fsDecoder A arg slot =
          if 0 ∈ s then .ret 0 slot (some (.valueError "embedded null character"))
          else .ret cleanupSupported (some (.str s ex f, src)) none) ∧
      (∀ b ex src, pyosFSPath a = .ok (.bytes b ex, src) → Bytes.Valid b →
        ((b.length : Int) > ssizeMax - compactStructSize →
          fsDecoder A arg slot = .ret 0 slot (some memoryError)) ∧
        ((b.length : Int) ≤ ssizeMax - compactStructSize →
          ∃ s, DecOK (fun _ => True) b s ∧
            (fsDecoder A arg slot = .ret 0 slot (some memoryError) ∨
              fsDecoder A arg slot = dvSpec slot b s) ∧
            (A = fsNoFail → fsDecoder A arg slot =
              if (b.length : Int) > newLimit (maxCharOf s) then .ret 0 slot (some memoryError)
              else dvSpec slot b s) ∧
            ((∀ n, A (.obj n) = true) → fsDecoder A arg slot =
              if b.length = 0 ∨ (b.length = 1 ∧ b.getD 0 0 < 128) then dvSpec slot b s
              else .ret 0 slot (some memoryError))))

theorem fsDecoderExact_proven : FsDecoderExact := by
  intro A arg slot
  refine ⟨fun h => by subst h; rfl, fun a ha => ?_⟩
  subst ha
  refine ⟨fun e he => by simp [fsDecoder, he], fun s ex f src hp => ?_, fun b ex src hp hv => ⟨?_, ?_⟩⟩
  · simp only [fsDecoder, hp]
    by_cases h0 : 0 ∈ s
    · rw [if_pos ((contains_iff s).2 h0), if_pos h0]
    · rw [if_neg (fun h => h0 ((contains_iff s).1 h)), if_neg h0]
  · intro hbig
    have := (fsDecodeExact_proven A b b.length hv (by omega) (Int.le_refl _)).2.2.1 hbig
    simp only [fsDecoder, hp, this]
  · intro hsmall
    obtain ⟨s, hok, henc, hbad, hgen, hnf, haf⟩ := dec_main A b b.length hv (Int.le_refl _) (by omega) hsmall
    simp only [Int.toNat_natCast, List.take_length] at hok henc
    have hz : (s.contains 0 = true) ↔ 0 ∈ b := by
      rw [contains_iff, ← henc]
      exact (zero_mem_seEnc s hbad).symm
    have herr : ∀ e, decodeFSDefaultAndSize A b b.length = .error e →
        fsDecoder A (some a) slot = .ret 0 slot (some e) := by
      intro e he; simp only [fsDecoder, hp, he]
    have hres : decodeFSDefaultAndSize A b b.length = .ok (s, canonicalKind s) →
        fsDecoder A (some a) slot = dvSpec slot b s := by
      intro he
      simp only [fsDecoder, hp, he]
      unfold dvSpec
      by_cases h0 : 0 ∈ b
      · rw [if_pos (hz.2 h0), if_pos h0]
      · rw [if_neg (fun h => h0 (hz.1 h)), if_neg h0]
    refine ⟨s, hok, ?_, fun hA => ?_, fun hA => ?_⟩
    · rcases hgen with e | e
      · exact Or.inl (herr _ e)
      · exact Or.inr (hres e)
    · have e := hnf hA
      by_cases hc : (b.length : Int) > newLimit (maxCharOf s)
      · rw [if_pos hc] at e; rw [if_pos hc]; exact herr _ e
      · rw [if_neg hc] at e; rw [if_neg hc]; exact hres e
    · have e := haf hA
      by_cases hc : b.length = 0 ∨ (b.length = 1 ∧ b.getD 0 0 < 128)
      · rw [if_pos (by omega)] at e; rw [if_pos hc]; exact hres e
      · rw [if_neg (by omega)] at e; rw [if_neg hc]; exact herr _ e

end PyLean.UnicodeObj.CapiFs
