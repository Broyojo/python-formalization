import PyLean.ImportSys.ZipReprObj

/-!
Statements about whole functions of `Lib/zipimport.py` (CPython 3.15.2), put together from the
clauses of `ZipProps.lean`, `ZipImpProps.lean` and `ZipCodeProps.lean`, so that the registry has
one closed proposition for each group of functions. Each `XSpec` takes the function as an
argument; `ZipMendWrong.lean` proves that wrong functions do not satisfy them.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-! ### `bytes.decode()`, the callee of `_read_directory` and `get_source` -/

/-- A Unicode scalar value. -/
def Scalar (c : Nat) : Prop := c < 0xD800 ∨ (0xE000 ≤ c ∧ c < 0x110000)

/-- UTF-8 of one code point (RFC 3629, section 3). -/
def utf8Enc (c : Nat) : Bytes :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

/-- Strict UTF-8 decoding is the inverse of encoding: the encoding of every string of scalar
values decodes to that string, and a byte string that decodes at all is the encoding of its
result, which has scalar values only. So `none` is the answer exactly for a byte string that is
the encoding of no string. -/
def Utf8Spec (utf8Decode : Bytes → Option UStr) : Prop :=
  (∀ s : UStr, (∀ c ∈ s, Scalar c) → utf8Decode (s.flatMap utf8Enc) = some s) ∧
  (∀ b s, utf8Decode b = some s → (∀ c ∈ s, Scalar c) ∧ s.flatMap utf8Enc = b)

theorem cont_low (x : Nat) : cont (0x80 + x % 64) = true := by
  simp [cont]; omega

theorem cont_iff (x : Nat) : cont x = true ↔ 0x80 ≤ x ∧ x ≤ 0xBF := by simp [cont]

theorem utf8Decode_enc (c : Nat) (h : Scalar c) (r : Bytes) :
    utf8Decode (utf8Enc c ++ r) = (c :: ·) <$> utf8Decode r := by
  unfold Scalar at h
  unfold utf8Enc
  by_cases h1 : c < 0x80
  · rw [if_pos h1, List.cons_append, List.nil_append, utf8Decode.eq_def]
    simp only [h1, if_true]
  · by_cases h2 : c < 0x800
    · rw [if_neg h1, if_pos h2, List.cons_append, List.cons_append, List.nil_append,
        utf8Decode.eq_def]
      have a1 : ¬ 0xC0 + c / 64 < 0x80 := by omega
      have a2 : 0xC2 ≤ 0xC0 + c / 64 ∧ 0xC0 + c / 64 ≤ 0xDF := by omega
      have e : (0xC0 + c / 64 - 0xC0) * 64 + (0x80 + c % 64 - 0x80) = c := by omega
      simp only [a1, a2, if_false, if_true, and_self, cont_low, e]
    · by_cases h3 : c < 0x10000
      · rw [if_neg h1, if_neg h2, if_pos h3, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append, utf8Decode.eq_def]
        have a1 : ¬ 0xE0 + c / 4096 < 0x80 := by omega
        have a2 : ¬ (0xC2 ≤ 0xE0 + c / 4096 ∧ 0xE0 + c / 4096 ≤ 0xDF) := by omega
        have a3 : 0xE0 ≤ 0xE0 + c / 4096 ∧ 0xE0 + c / 4096 ≤ 0xEF := by omega
        have a4 : (if 0xE0 + c / 4096 = 0xE0 then 0xA0 else 0x80) ≤ 0x80 + c / 64 % 64 := by
          split <;> omega
        have a5 : 0x80 + c / 64 % 64 ≤ (if 0xE0 + c / 4096 = 0xED then 0x9F else 0xBF) := by
          split <;> omega
        have e : (0xE0 + c / 4096 - 0xE0) * 4096 + (0x80 + c / 64 % 64 - 0x80) * 64 +
          (0x80 + c % 64 - 0x80) = c := by omega
        simp only [if_neg a1, if_neg a2, if_pos a3, cont_low, e]
        exact if_pos ⟨a4, a5, trivial⟩
      · rw [if_neg h1, if_neg h2, if_neg h3, List.cons_append, List.cons_append, List.cons_append,
          List.cons_append, List.nil_append, utf8Decode.eq_def]
        have a1 : ¬ 0xF0 + c / 262144 < 0x80 := by omega
        have a2 : ¬ (0xC2 ≤ 0xF0 + c / 262144 ∧ 0xF0 + c / 262144 ≤ 0xDF) := by omega
        have a3 : ¬ (0xE0 ≤ 0xF0 + c / 262144 ∧ 0xF0 + c / 262144 ≤ 0xEF) := by omega
        have a6 : 0xF0 ≤ 0xF0 + c / 262144 ∧ 0xF0 + c / 262144 ≤ 0xF4 := by omega
        have a4 : (if 0xF0 + c / 262144 = 0xF0 then 0x90 else 0x80) ≤ 0x80 + c / 4096 % 64 := by
          split <;> omega
        have a5 : 0x80 + c / 4096 % 64 ≤ (if 0xF0 + c / 262144 = 0xF4 then 0x8F else 0xBF) := by
          split <;> omega
        have e : (0xF0 + c / 262144 - 0xF0) * 262144 + (0x80 + c / 4096 % 64 - 0x80) * 4096 +
          (0x80 + c / 64 % 64 - 0x80) * 64 + (0x80 + c % 64 - 0x80) = c := by omega
        simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a6, cont_low, e]
        exact if_pos ⟨a4, a5, trivial, trivial⟩

theorem utf8Decode_inv : ∀ (n : Nat) (b : Bytes) (s : UStr), b.length ≤ n → utf8Decode b = some s →
    (∀ c ∈ s, Scalar c) ∧ s.flatMap utf8Enc = b := by
  intro n
  induction n with
  | zero =>
    intro b s hn h
    have : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rw [utf8Decode.eq_def] at h; cases h; simp
  | succ n ih =>
    intro b s hn h
    match b with
    | [] => rw [utf8Decode.eq_def] at h; cases h; simp
    | b0 :: rest =>
      -- one decoded code point `c`, encoded by `pre`, before `r`
      have step : ∀ (c : Nat) (pre r : Bytes), rest.length + 1 = pre.length + r.length →
          1 ≤ pre.length → pre ++ r = b0 :: rest →
          (c :: ·) <$> utf8Decode r = some s → Scalar c → utf8Enc c = pre →
          (∀ c ∈ s, Scalar c) ∧ s.flatMap utf8Enc = b0 :: rest := by
        intro c pre r hl h1 he hs hc hp
        cases hr : utf8Decode r with
        | none => simp [hr] at hs
        | some t =>
          simp only [hr, Option.map_eq_map, Option.map_some, Option.some.injEq] at hs
          subst hs
          simp only [List.length_cons] at hn
          obtain ⟨i1, i2⟩ := ih r t (by omega) hr
          refine ⟨by simpa [hc] using i1, ?_⟩
          rw [List.flatMap_cons, hp, i2, he]
      rw [utf8Decode.eq_def] at h
      dsimp only at h
      split at h
      · rename_i h1
        exact step b0 [b0] rest (by simp; omega) (by simp) rfl h (by unfold Scalar; omega)
          (by unfold utf8Enc; rw [if_pos h1])
      · split at h
        · split at h
          · rename_i c r
            split at h
            · rename_i hc; rw [cont_iff] at hc
              refine step _ [b0, c] r (by simp; omega) (by simp) rfl h (by unfold Scalar; omega) ?_
              unfold utf8Enc
              rw [if_neg (by omega), if_pos (by omega)]
              have g0 : 0xC0 + ((b0 - 0xC0) * 64 + (c - 0x80)) / 64 = b0 := by
                omega
              have g1 : 0x80 + ((b0 - 0xC0) * 64 + (c - 0x80)) % 64 = c := by
                omega
              rw [g0, g1]
            · cases h
          · cases h
        · split at h
          · split at h
            · rename_i c1 c2 r
              by_cases hc : (if b0 = 0xE0 then 0xA0 else 0x80) ≤ c1 ∧
                  c1 ≤ (if b0 = 0xED then 0x9F else 0xBF) ∧ cont c2 = true
              · rw [if_pos hc] at h; simp only [cont_iff] at hc
                have e1 : 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ (b0 = 0xE0 → 0xA0 ≤ c1) ∧ (b0 = 0xED → c1 ≤ 0x9F) := by
                  obtain ⟨g1, g2, _⟩ := hc
                  split at g1 <;> split at g2 <;> omega
                refine step _ [b0, c1, c2] r (by simp; omega) (by simp) rfl h
                  (by unfold Scalar; omega) ?_
                unfold utf8Enc
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                have g0 : 0xE0 + ((b0 - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)) / 4096 = b0 := by
                  omega
                have g1 : 0x80 + ((b0 - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)) / 64 % 64 = c1 := by
                  omega
                have g2 : 0x80 + ((b0 - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)) % 64 = c2 := by
                  omega
                rw [g0, g1, g2]
              · rw [if_neg hc] at h; cases h
            · cases h
          · split at h
            · split at h
              · rename_i c1 c2 c3 r
                by_cases hc : (if b0 = 0xF0 then 0x90 else 0x80) ≤ c1 ∧
                    c1 ≤ (if b0 = 0xF4 then 0x8F else 0xBF) ∧ cont c2 = true ∧ cont c3 = true
                · rw [if_pos hc] at h; simp only [cont_iff] at hc
                  have e1 : 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ (b0 = 0xF0 → 0x90 ≤ c1) ∧ (b0 = 0xF4 → c1 ≤ 0x8F) := by
                    obtain ⟨g1, g2, _⟩ := hc
                    split at g1 <;> split at g2 <;> omega
                  refine step _ [b0, c1, c2, c3] r (by simp; omega) (by simp) rfl h
                    (by unfold Scalar; omega) ?_
                  unfold utf8Enc
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  have g0 : 0xF0 + ((b0 - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) / 262144 = b0 := by
                    omega
                  have g1 : 0x80 + ((b0 - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) / 4096 % 64 = c1 := by
                    omega
                  have g2 : 0x80 + ((b0 - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) / 64 % 64 = c2 := by
                    omega
                  have g3 : 0x80 + ((b0 - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) % 64 = c3 := by
                    omega
                  rw [g0, g1, g2, g3]
                · rw [if_neg hc] at h; cases h
              · cases h
            · cases h

theorem utf8Spec_proven : Utf8Spec utf8Decode := by
  refine ⟨fun s hs => ?_, fun b s h => utf8Decode_inv b.length b s (Nat.le_refl _) h⟩
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [List.flatMap_cons, utf8Decode_enc c (hs c (by simp)), ih (fun d hd => hs d (by simp [hd]))]
    rfl

/-! ### The propositions of the registry -/

/-- `_read_directory(archive)`, `:296-523`, each part of the body: the open and the outer read
(`ReadDirOuter`), the `try` body (`ReadBodyRules`), the end records and `bytes.rfind`
(`EndRecordRules`), the loop over the central directory (`CdLoopRules`), one record
(`CdEntryRules`), the zip64 extra field (`Zip64ExtraRules`, `Take64Rules`), the name
(`DecodeNameRules`, `Utf8Spec`) and the implicit directories (`ImplicitDirsRules`). -/
def ReadDirectoryWhole : Prop :=
  ReadDirOuter ∧ ReadBodyRules ∧ EndRecordRules ∧ CdLoopRules ∧ CdEntryRules ∧ Zip64ExtraRules ∧
    Take64Rules ∧ DecodeNameRules ∧ Utf8Spec utf8Decode ∧ ImplicitDirsRules

theorem readDirectoryWhole_proven : ReadDirectoryWhole :=
  ⟨readDirOuter_proven, readBodyRules_proven, endRecordRules_proven, cdLoopRules_proven,
    cdEntryRules_proven, zip64ExtraRules_proven, take64Rules_proven, decodeNameRules_proven,
    utf8Spec_proven, implicitDirsRules_proven⟩

/-- `zipimporter.is_package`, `:197-206` (`IsPackageRules`, with its callee `_get_module_info`:
`ModuleInfoRules`), `zipimporter.get_resource_reader`, `:209-213` (`ResourceReaderRules`) and
`zipimporter.invalidate_caches`, `:229-231` (`InvalidateCachesRules`, with `_get_files`:
`GetFilesRules`). -/
def ZipMethodRules : Prop :=
  IsPackageRules ∧ ModuleInfoRules ∧ ResourceReaderRules ∧ InvalidateCachesRules ∧ GetFilesRules

theorem zipMethodRules_proven : ZipMethodRules :=
  ⟨isPackageRules_proven, moduleInfoRules_proven, resourceReaderRules_proven,
    invalidateCachesRules_proven, getFilesRules_proven⟩

/-- `_get_data(archive, toc_entry)`, `:650-697`: the local header and the raw data
(`ReadLocalRules`), the unpacking and the choice of the decompressor (`GetDataZRules`), the two
loaders (`DecompressorRules`) and `_zstd_decompress` (`ZstdRules`). -/
def GetDataWhole : Prop := ReadLocalRules ∧ GetDataZRules ∧ DecompressorRules ∧ ZstdRules

theorem getDataWhole_proven : GetDataWhole :=
  ⟨readLocalRules_proven, getDataZRules_proven, decompressorRules_proven, zstdRules_proven⟩

/-- The helpers of the `.pyc` check and of compilation: `_get_mtime_and_size_of_source`
(`:782-795`), `_parse_dostime` (`:769-777`), `_get_pyc_source` (`:801-811`),
`_normalize_line_endings` (`:756-759`) and `_compile_source` (`:763-765`). -/
def ZipSourceRules : Prop :=
  MtimeAndSizeRules ∧ ParseDostimeRules ∧ PycSourceRules ∧ LineEndingRules

theorem zipSourceRules_proven : ZipSourceRules :=
  ⟨mtimeAndSizeRules_proven, parseDostimeRules_proven, pycSourceRules_proven,
    lineEndingRules_proven⟩

/-- `_get_module_code` (`:816-849`) runs its loop from the module path over exactly the four
suffixes of `_zip_searchorder` in their order (`GetCodeRules`, `SearchOrderIs`), each step as
`ModuleCodeStepRules` says; `get_code` (`:125-132`) and `get_filename` (`:158-168`) return its
first and its third result (`GetCodeRules`). -/
def ModuleCodeWhole : Prop := GetCodeRules ∧ SearchOrderIs ∧ ModuleCodeStepRules

theorem moduleCodeWhole_proven : ModuleCodeWhole :=
  ⟨getCodeRules_proven, searchOrderIs_proven, moduleCodeStepRules_proven⟩

/-- `zipimporter.__init__(path)`, `:62-95`: the arguments, the cache and the prefix
(`ZinitRules`) and each step of the loop that backs up the path (`BackUpRules`). -/
def ZinitWhole : Prop := ZinitRules ∧ BackUpRules

theorem zinitWhole_proven : ZinitWhole := ⟨zinitRules_proven, backUpRules_proven⟩

end PyLean.ImportSys.Zip
