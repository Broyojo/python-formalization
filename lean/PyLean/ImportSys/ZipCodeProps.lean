import PyLean.ImportSys.ZipImpProps

/-!
Properties of the bytecode and source paths of `zipimport` (`Lib/zipimport.py:700-849`) and of
`zipimporter.__init__`, `get_code`, `get_filename`, `get_source` and `get_data`, for every
behaviour of the callbacks (`marshal.loads`, `compile`, `time.mktime`, `_imp.source_hash`, the
archive reads) and every cache state.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

variable {S R : Type}

/-- What the end of `_unmarshal_code` gives for the outcome of `marshal.loads(data[16:])`
(`:746-749`). -/
def loadsOutcome (pathname : UStr) : PyE Pyc.Loaded → PyE (Option Pyc.Loaded)
  | .ok (.code f) => .ok (some (.code f))
  | .ok (.other _) => .error (.typeError s!"compiled module {reprS pathname} is not a code object")
  | .error e => .error e

theorem classify_len (d : Bytes) (n : String) (det : Option String) (fl : Nat) :
    Pyc.classifyPyc d n det = .ok fl → 16 ≤ d.length := by
  intro h
  unfold Pyc.classifyPyc at h
  by_cases hl : d.length < 16
  · exfalso; revert h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hl]
    split <;> simp
  · omega

theorem u32_of_len (d : Bytes) (i : Nat) (h : i + 4 ≤ d.length) :
    u32 d i = .ok (Pyc.fromLE (slice d i (i + 4))) := by
  have : (slice d i (i + 4)).length = 4 := by rw [len_slice]; omega
  simp [u32, Pyc.unpackUint32, Pyc.unpackUint, this, pure, Except.pure]

/-- `_unmarshal_code(self, pathname, fullpath, fullname, data)`, `:711-749`, every branch:
* `_classify_pyc` raises (`ImportError` for a bad magic or flags, `EOFError` for a short
  header): propagates, nothing else runs (clause 1);
* hash-based (`flags & 1`), with `check_hash_based_pycs != 'never'` and (`check_source` or
  `'always'`): `_get_pyc_source(self, fullpath)` raising propagates (clause 2); `None` skips the
  check (clause 3); bytes: `_imp.source_hash` of exactly those bytes, its exception propagates
  (clause 4), then `_validate_hash_pyc(data, hash, ...)`, whose `ImportError` propagates (clause 5),
  and on a match `marshal.loads` (clause 6);
* hash-based, check off: no source read, `marshal.loads` (clause 7);
* timestamp-based: `_get_mtime_and_size_of_source` raising (an `AssertionError`, or what it does
  not catch) propagates (clause 8); mtime 0 (no source): `marshal.loads` (clause 9); otherwise
  header mtime (`data[8:12]`) more than 1 s off: `None`, no `loads` (clause 10); within 1 s but
  header size (`data[12:16]`) differs: `None` (clause 11); both match: `marshal.loads` (clause 12).
* `marshal.loads(data[16:])`: a code object is returned, any other object is `TypeError(f'compiled
  module {pathname!r} is not a code object')`, an exception propagates (`loadsOutcome`). -/
def UnmarshalRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (pathname fullpath fullname : UStr) (data : Bytes) (s : ZState),
    let um := unmarshalCode E z pathname fullpath fullname data
    let cl := Pyc.classifyPyc data (toS fullname) (some (toS fullname))
    let ld := loadsOutcome pathname (E.loads (data.drop 16))
    let active := fun fl => E.checkHash ≠ "never" ∧ ((fl / 2) % 2 = 1 ∨ E.checkHash = "always")
    (∀ e, cl = .error e → um s = (s, .error e)) ∧
    (∀ fl s' e, cl = .ok fl → fl % 2 = 1 → active fl → getPycSource E z fullpath s = (s', .error e) →
      um s = (s', .error e)) ∧
    (∀ fl s', cl = .ok fl → fl % 2 = 1 → active fl → getPycSource E z fullpath s = (s', .ok none) →
      um s = (s', ld)) ∧
    (∀ fl s' sb e, cl = .ok fl → fl % 2 = 1 → active fl →
      getPycSource E z fullpath s = (s', .ok (some sb)) → E.sourceHash sb = .error e →
      um s = (s', .error e)) ∧
    (∀ fl s' sb h e, cl = .ok fl → fl % 2 = 1 → active fl →
      getPycSource E z fullpath s = (s', .ok (some sb)) → E.sourceHash sb = .ok h →
      Pyc.validateHashPyc data h (toS fullname) (some (toS fullname)) = .error e →
      um s = (s', .error e)) ∧
    (∀ fl s' sb h, cl = .ok fl → fl % 2 = 1 → active fl →
      getPycSource E z fullpath s = (s', .ok (some sb)) → E.sourceHash sb = .ok h →
      Pyc.validateHashPyc data h (toS fullname) (some (toS fullname)) = .ok () →
      um s = (s', ld)) ∧
    (∀ fl, cl = .ok fl → fl % 2 = 1 → ¬ active fl → um s = (s, ld)) ∧
    (∀ fl s' e, cl = .ok fl → fl % 2 = 0 → getMtimeAndSize E z fullpath s = (s', .error e) →
      um s = (s', .error e)) ∧
    (∀ fl s' sz, cl = .ok fl → fl % 2 = 0 → getMtimeAndSize E z fullpath s = (s', .ok (0, sz)) →
      um s = (s', ld)) ∧
    (∀ fl s' mt sz, cl = .ok fl → fl % 2 = 0 → getMtimeAndSize E z fullpath s = (s', .ok (mt, sz)) →
      mt ≠ 0 → ¬ ((Pyc.fromLE (slice data 8 12) : Int) - mt).natAbs ≤ 1 → um s = (s', .ok none)) ∧
    (∀ fl s' mt sz, cl = .ok fl → fl % 2 = 0 → getMtimeAndSize E z fullpath s = (s', .ok (mt, sz)) →
      mt ≠ 0 → ((Pyc.fromLE (slice data 8 12) : Int) - mt).natAbs ≤ 1 →
      Pyc.fromLE (slice data 12 16) ≠ sz → um s = (s', .ok none)) ∧
    (∀ fl s' mt sz, cl = .ok fl → fl % 2 = 0 → getMtimeAndSize E z fullpath s = (s', .ok (mt, sz)) →
      mt ≠ 0 → ((Pyc.fromLE (slice data 8 12) : Int) - mt).natAbs ≤ 1 →
      Pyc.fromLE (slice data 12 16) = sz → um s = (s', ld))

theorem unmarshalRules_proven : UnmarshalRules := by
  intro S R E z pathname fullpath fullname data s
  simp only
  refine ⟨fun e h => ?_, fun fl s' e h h1 ha hp => ?_, fun fl s' h h1 ha hp => ?_,
    fun fl s' sb e h h1 ha hp hh => ?_, fun fl s' sb hv e h h1 ha hp hh hvv => ?_,
    fun fl s' sb hv h h1 ha hp hh hvv => ?_, fun fl h h1 ha => ?_, fun fl s' e h h1 hm => ?_,
    fun fl s' sz h h1 hm => ?_, fun fl s' mt sz h h1 hm hz he => ?_,
    fun fl s' mt sz h h1 hm hz he hs => ?_, fun fl s' mt sz h h1 hm hz he hs => ?_⟩
  · simp [unmarshalCode, h]
  all_goals first
    | (have hlen := classify_len _ _ _ _ h
       have h8 : u32 data 8 = .ok (Pyc.fromLE (slice data 8 12)) := u32_of_len data 8 (by omega)
       have h12 : u32 data 12 = .ok (Pyc.fromLE (slice data 12 16)) := u32_of_len data 12 (by omega))
    | skip
  · simp [unmarshalCode, h, h1, ha, hp]
  · simp [unmarshalCode, h, h1, ha, hp]
    rcases hx : E.loads (List.drop 16 data) with _ | ⟨_ | _⟩ <;> simp [loadsOutcome]
  · simp [unmarshalCode, h, h1, ha, hp, hh]
  · simp [unmarshalCode, h, h1, ha, hp, hh, hvv]
  · simp [unmarshalCode, h, h1, ha, hp, hh, hvv]
    rcases hx : E.loads (List.drop 16 data) with _ | ⟨_ | _⟩ <;> simp [loadsOutcome]
  · simp [unmarshalCode, h, h1, ha]
    rcases hx : E.loads (List.drop 16 data) with _ | ⟨_ | _⟩ <;> simp [loadsOutcome]
  · simp [unmarshalCode, h, h1, hm]
  · simp [unmarshalCode, h, h1, hm]
    rcases hx : E.loads (List.drop 16 data) with _ | ⟨_ | _⟩ <;> simp [loadsOutcome]
  · simp [unmarshalCode, h, h1, hm, hz, h8, eqMtime, he]
  · simp [unmarshalCode, h, h1, hm, hz, h8, h12, eqMtime, he, hs]
  · simp [unmarshalCode, h, h1, hm, hz, h8, h12, eqMtime, he, hs]
    rcases hx : E.loads (List.drop 16 data) with _ | ⟨_ | _⟩ <;> simp [loadsOutcome] <;> exact he

/-- `_get_mtime_and_size_of_source(self, path)`, `:782-795`:
* `path` not ending in `c`/`o`: the `AssertionError`, which the `except` does not catch (clause 1);
* `self._get_files()` raising `KeyError`, `IndexError` or `TypeError`: `(0, 0)` (clause 2); any
  other exception propagates (clause 3);
* `path[:-1]` not a key: `(0, 0)` (clause 4); a `None` entry (an implicit directory):
  `None[5]` is a `TypeError`, so `(0, 0)` (clause 5);
* an entry: `time.mktime` of the DOS date/time fields (`toc_entry[6]`, `toc_entry[5]`), its
  exception caught the same way (clauses 6-7), else `(mtime, file_size)` with `file_size` the
  uncompressed size `toc_entry[3]` (clause 8). -/
def MtimeAndSizeSpec (getMtimeAndSize : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Int × Nat)) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (path : UStr) (s : ZState),
    let caught := fun (e : Exc) => e.cls = "KeyError" ∨ e.cls = "IndexError" ∨ e.cls = "TypeError"
    (endsCO path = false → getMtimeAndSize E z path s = (s, .error assertErr)) ∧
    (endsCO path = true → ∀ s' e, getFiles E z s = (s', .error e) →
      (caught e → getMtimeAndSize E z path s = (s', .ok (0, 0))) ∧
      (¬ caught e → getMtimeAndSize E z path s = (s', .error e))) ∧
    (endsCO path = true → ∀ s' f, getFiles E z s = (s', .ok f) →
      (dget path.dropLast f = none → getMtimeAndSize E z path s = (s', .ok (0, 0))) ∧
      (dget path.dropLast f = some none → getMtimeAndSize E z path s = (s', .ok (0, 0))) ∧
      ∀ t, dget path.dropLast f = some (some t) →
        (∀ e, E.mktime (dostimeTuple t.date t.time) = .error e → caught e →
          getMtimeAndSize E z path s = (s', .ok (0, 0))) ∧
        (∀ e, E.mktime (dostimeTuple t.date t.time) = .error e → ¬ caught e →
          getMtimeAndSize E z path s = (s', .error e)) ∧
        (∀ m, E.mktime (dostimeTuple t.date t.time) = .ok m →
          getMtimeAndSize E z path s = (s', .ok (m, t.fileSize))))

/-- `MtimeAndSizeSpec` of the mirrored body. -/
def MtimeAndSizeRules : Prop := MtimeAndSizeSpec @getMtimeAndSize

theorem mtimeAndSizeRules_proven : MtimeAndSizeRules := by
  intro S R E z path s
  simp only
  refine ⟨fun h => ?_, fun h s' e hg => ⟨fun hc => ?_, fun hc => ?_⟩,
    fun h s' f hg => ⟨fun hd => ?_, fun hd => ?_, fun t hd => ⟨fun e hm hc => ?_,
      fun e hm hc => ?_, fun m hm => ?_⟩⟩⟩
  · simp [getMtimeAndSize, zcatch_apply, h, assertErr]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hc]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hc]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hd, Exc.keyError]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hd, Exc.typeError]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hd, parseDostime, hm, hc]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hd, parseDostime, hm, hc]
  · simp [getMtimeAndSize, zcatch_apply, h, hg, hd, parseDostime, hm]

/-- `_parse_dostime(d, t)`, `:769-777`: `time.mktime` is called with exactly (bits 9-15 of the
date + 1980, bits 5-8, bits 0-4, bits 11-15 of the time, bits 5-10, 2 * bits 0-4), and its
outcome is the result. For instance date `0x5A21`, time `0x6C2F` is 2025-01-01 13:33:30. -/
def ParseDostimeSpec (parseDostime : ∀ {S R : Type}, ZImpEnv S R → Nat → Nat → PyE Int) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (d t : Nat),
    parseDostime E d t = E.mktime ((d / 512 : Nat) + 1980, ((d / 32) % 16 : Nat), (d % 32 : Nat),
      (t / 2048 : Nat), ((t / 32) % 64 : Nat), ((t % 32) * 2 : Nat)) ∧
    dostimeTuple 0x5A21 0x6C2F = (2025, 1, 1, 13, 33, 30)

/-- `ParseDostimeSpec` of the mirrored body. -/
def ParseDostimeRules : Prop := ParseDostimeSpec @parseDostime

theorem parseDostimeRules_proven : ParseDostimeRules := by
  intro S R E d t
  refine ⟨?_, by decide⟩
  simp only [parseDostime, dostimeTuple, Nat.shiftRight_eq_div_pow]
  have h1 : ∀ x, x &&& 0xF = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  have h2 : ∀ x, x &&& 0x1F = x % 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  have h3 : ∀ x, x &&& 0x3F = x % 64 := fun x => Nat.and_two_pow_sub_one_eq_mod x 6
  simp [h1, h2, h3, Nat.div_div_eq_div_mul]

/-- `_get_pyc_source(self, path)`, `:801-811`: not ending in `c`/`o`: `AssertionError` (clause 1);
`_get_files()` raising `KeyError`: `None` (clause 2), another exception propagates (clause 3);
`path[:-1]` not a key: `None` (clause 4); its entry: `_get_data(self.archive, entry)`, outcome
and state as they are (clause 5). -/
def PycSourceSpec (getPycSource : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option Bytes)) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (path : UStr) (s : ZState),
    (endsCO path = false → getPycSource E z path s = (s, .error assertErr)) ∧
    (endsCO path = true → ∀ s' e, getFiles E z s = (s', .error e) →
      (e.cls = "KeyError" → getPycSource E z path s = (s', .ok none)) ∧
      (e.cls ≠ "KeyError" → getPycSource E z path s = (s', .error e))) ∧
    (endsCO path = true → ∀ s' f, getFiles E z s = (s', .ok f) →
      (dget path.dropLast f = none → getPycSource E z path s = (s', .ok none)) ∧
      ∀ t, dget path.dropLast f = some t →
        getPycSource E z path s = (match getDataZ E z.archive t s' with
          | (s2, .ok b) => (s2, .ok (some b))
          | (s2, .error e) => (s2, .error e)))

/-- `PycSourceSpec` of the mirrored body. -/
def PycSourceRules : Prop := PycSourceSpec @getPycSource

theorem pycSourceRules_proven : PycSourceRules := by
  intro S R E z path s
  refine ⟨fun h => ?_, fun h s' e hg => ⟨fun hc => ?_, fun hc => ?_⟩,
    fun h s' f hg => ⟨fun hd => ?_, fun t hd => ?_⟩⟩
  · simp [getPycSource, h, assertErr]
  · simp [getPycSource, lookupKey, zcatch_apply, h, hg, hc]
  · simp [getPycSource, lookupKey, zcatch_apply, h, hg, hc]
  · simp [getPycSource, lookupKey, zcatch_apply, h, hg, hd, Exc.keyError]
  · rcases hx : getDataZ E z.archive t s' with ⟨s2, _ | _⟩ <;>
      simp [getPycSource, lookupKey, zcatch_apply, h, hg, hd, hx]

/-- `bytes.replace(old, new)` does not depend on the fuel once it exceeds the length. -/
theorem bytesReplace_fuel (old new : Bytes) (hne : old ≠ []) : ∀ (f1 f2 : Nat) (b : Bytes),
    b.length < f1 → b.length < f2 → bytesReplace old new f1 b = bytesReplace old new f2 b := by
  intro f1
  induction f1 with
  | zero => intro f2 b h; omega
  | succ n ih =>
    intro f2 b h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, f2 = m + 1 := ⟨f2 - 1, by omega⟩
    cases b with
    | nil => simp [bytesReplace]
    | cons x xs =>
      simp only [bytesReplace]
      have hl : old.length ≥ 1 := by cases old <;> simp_all
      split
      · rw [ih m _ (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)]
      · rw [ih m _ (by simp at h1; omega) (by simp at h2; omega)]

/-- The first pass, `source.replace(b'\r\n', b'\n')`. -/
abbrev rep1 (b : Bytes) : Bytes := bytesReplace [13, 10] [10] (b.length + 1) b
/-- The second pass, `source.replace(b'\r', b'\n')`. -/
abbrev rep2 (b : Bytes) : Bytes := bytesReplace [13] [10] (b.length + 1) b

theorem rep1_crlf (r : Bytes) : rep1 (13 :: 10 :: r) = 10 :: rep1 r := by
  simp only [rep1, bytesReplace, List.isPrefixOf, List.length_cons]
  simp only [beq_self_eq_true, Bool.and_true, ite_true, List.drop, List.singleton_append]
  congr 1
  exact bytesReplace_fuel _ _ (by simp) _ _ _ (by simp; omega) (by simp)

theorem rep1_other (x : Nat) (r : Bytes) (h : ¬ (x = 13 ∧ r.head? = some 10)) :
    rep1 (x :: r) = x :: rep1 r := by
  have hp : List.isPrefixOf [13, 10] (x :: r) = false := by
    cases r with
    | nil => simp [List.isPrefixOf]
    | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at h
      simp only [List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      by_cases hx : x = 13
      · right; left; exact fun hy => h ⟨hx, hy.symm⟩
      · left; exact fun e => hx e.symm
  simp only [rep1, bytesReplace, List.length_cons, hp]
  simp

theorem rep2_cr (r : Bytes) : rep2 (13 :: r) = 10 :: rep2 r := by
  simp only [rep2, bytesReplace, List.isPrefixOf, List.length_cons]
  simp

theorem rep2_other (x : Nat) (r : Bytes) (h : x ≠ 13) : rep2 (x :: r) = x :: rep2 r := by
  have hp : List.isPrefixOf [13] (x :: r) = false := by
    simp [List.isPrefixOf]; exact fun e => h e.symm
  simp only [rep2, bytesReplace, List.length_cons, hp]
  simp

theorem normalize_eq (b : Bytes) : normalizeLineEndings b = rep2 (rep1 b) := rfl

/-- `_normalize_line_endings(source)`, `:756-759`, for every byte string: the four equations
determine the function (by recursion on the input), and say that every `\r\n` becomes one
`\n` (clause 2), every `\r` not followed by `\n` becomes `\n` (clause 3), every other byte is
kept in place (clause 4), and the empty string stays empty (clause 1). `_compile_source(pathname,
source, module)`, `:763-765`, compiles exactly the normalized bytes, with `pathname` and `module`
(clause 5). Wrong functions: replacing `\r` before `\r\n` fails clause 2 (it gives two `\n`);
replacing only the first `\r\n` fails clause 2 on `\r\n\r\n`; keeping a lone `\r` fails
clause 3. -/
def LineEndingSpec (normalizeLineEndings : Bytes → Bytes) (compileSource : ∀ {S R : Type}, ZImpEnv S R → UStr → Bytes → UStr → PyE Nat) :
    Prop :=
  normalizeLineEndings [] = [] ∧
  (∀ r, normalizeLineEndings (13 :: 10 :: r) = 10 :: normalizeLineEndings r) ∧
  (∀ r, r.head? ≠ some 10 → normalizeLineEndings (13 :: r) = 10 :: normalizeLineEndings r) ∧
  (∀ x r, x ≠ 13 → normalizeLineEndings (x :: r) = x :: normalizeLineEndings r) ∧
  (∀ {S R : Type} (E : ZImpEnv S R) p src m, compileSource E p src m = E.compile (normalizeLineEndings src) p m)

/-- `LineEndingSpec` of the mirrored bodies. -/
def LineEndingRules : Prop := LineEndingSpec normalizeLineEndings @compileSource

theorem lineEndingRules_proven : LineEndingRules := by
  refine ⟨by decide, fun r => ?_, fun r h => ?_, fun x r h => ?_, fun _ _ _ _ => rfl⟩
  · rw [normalize_eq, normalize_eq, rep1_crlf, rep2_other _ _ (by decide)]
  · rw [normalize_eq, normalize_eq, rep1_other _ _ (by simp [h]), rep2_cr]
  · rw [normalize_eq, normalize_eq, rep1_other _ _ (by simp [h]), rep2_other _ _ h]

theorem lookupKey_rules (E : ZImpEnv S R) (z : Zimp) (key : UStr) (s : ZState) :
    (∀ s' e, getFiles E z s = (s', .error e) →
      lookupKey E z key s = if e.cls = "KeyError" then (s', .ok none) else (s', .error e)) ∧
    (∀ s' f, getFiles E z s = (s', .ok f) → lookupKey E z key s = (s', .ok (dget key f))) := by
  refine ⟨fun s' e hg => ?_, fun s' f hg => ?_⟩
  · by_cases hc : e.cls = "KeyError" <;> simp [lookupKey, zcatch_apply, hg, hc]
  · cases hd : dget key f <;> simp [lookupKey, zcatch_apply, hg, hd, Exc.keyError]

/-- The search order, `:243-248`: `/__init__.pyc` (bytecode, package), `/__init__.py`,
`.pyc` (bytecode, module), `.py`. -/
def SearchOrderIs : Prop :=
  searchOrder = [(u "/__init__.pyc", true, true), (u "/__init__.py", false, true),
    (u ".pyc", true, false), (u ".py", false, false)]

theorem searchOrderIs_proven : SearchOrderIs := rfl

/-- One step of the `for` loop of `_get_module_code`, `:819-843`, for suffix `sfx` and every
outcome (`L rest ie` is the rest of the loop with the last caught `ImportError` `ie`):
* `self._get_files()[fullpath]` raises `KeyError` (a missing key, or `_get_files` itself): next
  suffix (clause 1); another exception of `_get_files` propagates (clause 2);
* a `None` entry: `toc_entry[0]` is `TypeError` (clause 3);
* a source entry with `compile_source` false: `(None, ispackage, modpath)` without reading
  (clause 4);
* `_get_data` raises: propagates (clause 5);
* bytecode: `_unmarshal_code(self, modpath, fullpath, fullname, data)` with exactly these
  arguments; a code object is returned (clause 6), `None` (stale) goes on with `ie` kept (clause
  7), an `ImportError` (including `ZipImportError`) goes on with it as `ie` (clause 8), any
  other exception propagates (clause 9);
* source: `_compile_source(modpath, data, fullname)`; its code is returned (clause 10), its
  exception propagates (clause 11).
After the last suffix: `ZipImportError(f"module load failed: {ie}", name=fullname)` when an
`ImportError` was caught (clause 12), else `ZipImportError(f"can't find module {fullname!r}",
name=fullname)` (clause 13). -/
def ModuleCodeStepRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (fn path sfx : UStr) (c isbc ispkg : Bool)
    (rest : List (UStr × Bool × Bool)) (ie : Option Exc) (s : ZState),
    let L := moduleCodeLoop E z fn path c
    let step := L ((sfx, isbc, ispkg) :: rest) ie s
    let fp := path ++ sfx
    (∀ s', lookupKey E z fp s = (s', .ok none) → step = L rest ie s') ∧
    (∀ s' e, lookupKey E z fp s = (s', .error e) → step = (s', .error e)) ∧
    (∀ s', lookupKey E z fp s = (s', .ok (some none)) →
      step = (s', .error (.typeError "'NoneType' object is not subscriptable"))) ∧
    (∀ s' t, lookupKey E z fp s = (s', .ok (some (some t))) → isbc = false → c = false →
      step = (s', .ok (none, ispkg, t.path))) ∧
    (∀ s' t, lookupKey E z fp s = (s', .ok (some (some t))) → (isbc = true ∨ c = true) →
      (∀ s2 e, getDataZ E z.archive (some t) s' = (s2, .error e) → step = (s2, .error e)) ∧
      ∀ s2 d, getDataZ E z.archive (some t) s' = (s2, .ok d) →
        (isbc = true →
          (∀ s3 code, unmarshalCode E z t.path fp fn d s2 = (s3, .ok (some code)) →
            step = (s3, .ok (some (.pyc code), ispkg, t.path))) ∧
          (∀ s3, unmarshalCode E z t.path fp fn d s2 = (s3, .ok none) → step = L rest ie s3) ∧
          (∀ s3 e, unmarshalCode E z t.path fp fn d s2 = (s3, .error e) → isImportErr e = true →
            step = L rest (some e) s3) ∧
          (∀ s3 e, unmarshalCode E z t.path fp fn d s2 = (s3, .error e) → isImportErr e = false →
            step = (s3, .error e))) ∧
        (isbc = false →
          (∀ k, E.compile (normalizeLineEndings d) t.path fn = .ok k →
            step = (s2, .ok (some (.src k), ispkg, t.path))) ∧
          (∀ e, E.compile (normalizeLineEndings d) t.path fn = .error e → step = (s2, .error e)))) ∧
    (∀ e, L [] (some e) s = (s, .error (zie s!"module load failed: {e.msg}" (name := some fn)))) ∧
    (L [] none s = (s, .error (zie s!"can't find module {reprS fn}" (name := some fn))))

theorem moduleCodeStepRules_proven : ModuleCodeStepRules := by
  intro S R E z fn path sfx c isbc ispkg rest ie s
  simp only
  have hu : ∀ s' t, lookupKey E z (path ++ sfx) s = (s', .ok (some t)) →
      moduleCodeLoop E z fn path c ((sfx, isbc, ispkg) :: rest) ie s =
        (match t with
          | none => (s', .error (.typeError "'NoneType' object is not subscriptable"))
          | some t => ((do
            if !isbc ∧ !c then return (none, ispkg, t.path)
            let data ← getDataZ E z.archive (some t)
            if isbc then
              let r ← zcatch ((Sum.inl ·) <$> unmarshalCode E z t.path (path ++ sfx) fn data)
                (fun e => if isImportErr e then pure (.inr e) else zthrow e)
              match r with
              | .inl (some cd) => pure (some (.pyc cd), ispkg, t.path)
              | .inl none => moduleCodeLoop E z fn path c rest ie
              | .inr e => moduleCodeLoop E z fn path c rest (some e)
            else
              let k ← zlift (compileSource E t.path data fn)
              pure (some (.src k), ispkg, t.path)) : ZM _) s') := by
    intro s' t h
    rw [moduleCodeLoop, zm_bind, h]
    cases t <;> rfl
  refine ⟨fun s' h => ?_, fun s' e h => ?_, fun s' h => ?_, fun s' t h hb hc => ?_,
    fun s' t h hbc => ⟨fun s2 e hd => ?_, fun s2 d hd => ⟨fun hb => ⟨fun s3 cd hu3 => ?_,
      fun s3 hu3 => ?_, fun s3 e hu3 hi => ?_, fun s3 e hu3 hi => ?_⟩,
      fun hb => ⟨fun k hk => ?_, fun e hk => ?_⟩⟩⟩, fun e => rfl, rfl⟩
  · rw [moduleCodeLoop, zm_bind, h]
  · rw [moduleCodeLoop, zm_bind, h]
  · rw [hu s' none h]
  · rw [hu s' (some t) h]; subst hb; subst hc; rfl
  all_goals rw [hu s' (some t) h]; clear hu
  · rcases hbc with rfl | rfl
    · simp [hd]
    · cases isbc <;> simp [hd]
  · subst hb; simp [hd, zcatch_apply, hu3]
  · subst hb; simp [hd, zcatch_apply, hu3]
  · subst hb; simp [hd, zcatch_apply, hu3, hi]
  · subst hb; simp [hd, zcatch_apply, hu3, hi]
  · subst hb; rcases hbc with h0 | rfl
    · cases h0
    · simp [hd, compileSource, hk]
  · subst hb; rcases hbc with h0 | rfl
    · cases h0
    · simp [hd, compileSource, hk]

/-- `_get_module_code(self, fullname, *, compile_source=True)`, `:816-849`, starts the loop at
`_get_module_path(self, fullname)` with no `ImportError` (clause 1); `get_code(fullname)`,
`:125-132`, is its code with `compile_source` true (clause 2); `get_filename(fullname)`,
`:158-168`, its `modpath` with `compile_source` false, so a `.py` entry is never read or compiled
(clause 3); both propagate its exception (clause 4). -/
def GetCodeSpec (getModuleCode : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → Bool → ZM (Option ZCode × Bool × UStr)) (getCode : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option ZCode)) (getFilename : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM UStr) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (fn : UStr) (s : ZState) (c : Bool),
    getModuleCode E z fn c = moduleCodeLoop E z fn (getModulePath z fn) c searchOrder none ∧
    (∀ s' code ip mp, getModuleCode E z fn true s = (s', .ok (code, ip, mp)) →
      getCode E z fn s = (s', .ok code)) ∧
    (∀ s' code ip mp, getModuleCode E z fn false s = (s', .ok (code, ip, mp)) →
      getFilename E z fn s = (s', .ok mp)) ∧
    (∀ s' e, getModuleCode E z fn true s = (s', .error e) → getCode E z fn s = (s', .error e)) ∧
    (∀ s' e, getModuleCode E z fn false s = (s', .error e) → getFilename E z fn s = (s', .error e))

/-- `GetCodeSpec` of the mirrored bodies. -/
def GetCodeRules : Prop := GetCodeSpec @getModuleCode @getCode @getFilename

theorem getCodeRules_proven : GetCodeRules := by
  intro S R E z fn s c
  refine ⟨rfl, fun s' code ip mp h => ?_, fun s' code ip mp h => ?_, fun s' e h => ?_,
    fun s' e h => ?_⟩ <;> simp [getCode, getFilename, h]

/-- `zipimporter.get_source(fullname)`, `:171-193`:
* `_get_module_info` raising propagates (clause 1); `None`: `ZipImportError(f"can't find module
  {fullname!r}", name=fullname)` (clause 2);
* otherwise the key is `_path_join(path, '__init__.py')` for a package, `path + '.py'` for a
  module; `_get_files()` raising `KeyError`: `None` (clause 3), another exception propagates
  (clause 4); the key missing: `None` (clause 5);
* its entry: `_get_data(self.archive, toc_entry)`, whose exception propagates (clause 6), then
  `.decode()`: the text (clause 7) or `UnicodeDecodeError` (clause 8). -/
def GetSourceRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (fn : UStr) (s : ZState),
    let key := fun (b : Bool) => if b then pathJoin [getModulePath z fn, u "__init__.py"]
      else getModulePath z fn ++ u ".py"
    (∀ s' e, getModuleInfo E z fn s = (s', .error e) → getSource E z fn s = (s', .error e)) ∧
    (∀ s', getModuleInfo E z fn s = (s', .ok none) →
      getSource E z fn s = (s', .error (zie s!"can't find module {reprS fn}" (name := some fn)))) ∧
    (∀ s' b s2 e, getModuleInfo E z fn s = (s', .ok (some b)) → getFiles E z s' = (s2, .error e) →
      (e.cls = "KeyError" → getSource E z fn s = (s2, .ok none)) ∧
      (e.cls ≠ "KeyError" → getSource E z fn s = (s2, .error e))) ∧
    (∀ s' b s2 f, getModuleInfo E z fn s = (s', .ok (some b)) → getFiles E z s' = (s2, .ok f) →
      (dget (key b) f = none → getSource E z fn s = (s2, .ok none)) ∧
      ∀ t, dget (key b) f = some t →
        (∀ s3 e, getDataZ E z.archive t s2 = (s3, .error e) → getSource E z fn s = (s3, .error e)) ∧
        (∀ s3 d txt, getDataZ E z.archive t s2 = (s3, .ok d) → utf8Decode d = some txt →
          getSource E z fn s = (s3, .ok (some txt))) ∧
        (∀ s3 d, getDataZ E z.archive t s2 = (s3, .ok d) → utf8Decode d = none →
          ∃ e, getSource E z fn s = (s3, .error e) ∧ e.cls = "UnicodeDecodeError"))

theorem getSourceRules_proven : GetSourceRules := by
  intro S R E z fn s
  simp only
  refine ⟨fun s' e h => ?_, fun s' h => ?_, fun s' b s2 e h hg => ⟨fun hc => ?_, fun hc => ?_⟩,
    fun s' b s2 f h hg => ⟨fun hd => ?_, fun t hd => ⟨fun s3 e hx => ?_,
      fun s3 d txt hx hu => ?_, fun s3 d hx hu => ?_⟩⟩⟩
  · simp [getSource, lookupKey, h]
  · simp [getSource, lookupKey, h]
  · cases b <;> simp [getSource, lookupKey, h, zcatch_apply, hg, hc]
  · cases b <;> simp [getSource, lookupKey, h, zcatch_apply, hg, hc]
  · cases b <;> simp_all [getSource, lookupKey, zcatch_apply, Exc.keyError]
  · cases b <;> simp_all [getSource, lookupKey, zcatch_apply]
  · cases b <;> simp_all [getSource, lookupKey, zcatch_apply, decodeUtf8]
  · refine ⟨{ cls := "UnicodeDecodeError", msg := "~'utf-8' codec can't decode" }, ?_, rfl⟩
    cases b <;> simp_all [getSource, lookupKey, zcatch_apply, decodeUtf8]

/-- `zipimporter.get_data(pathname)`, `:135-154`: the key is `pathname` with a leading
`archive + '/'` removed (clauses 1-2); `_get_files()` raising `KeyError`, or the key missing:
`OSError(0, '', key)`, whose `str` is `[Errno 0] : 'key'` (clauses 3, 5); another exception of
`_get_files` propagates (clause 4); a `None` entry (an implicit directory): `b''` (clause 6); an
entry: `_get_data(self.archive, entry)`, outcome and state as they are (clause 7). -/
def GetDataRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (p : UStr) (s : ZState),
    let key := if (z.archive ++ [SEP]).isPrefixOf p then p.drop (z.archive ++ [SEP]).length else p
    let oserr := ({ cls := "OSError", msg := "[Errno 0] : " ++ reprS key } : Exc)
    ((z.archive ++ [SEP]).isPrefixOf p = false → key = p) ∧
    (∀ s' e, getFiles E z s = (s', .error e) →
      (e.cls = "KeyError" → getDataM E z p s = (s', .error oserr)) ∧
      (e.cls ≠ "KeyError" → getDataM E z p s = (s', .error e))) ∧
    (∀ s' f, getFiles E z s = (s', .ok f) →
      (dget key f = none → getDataM E z p s = (s', .error oserr)) ∧
      (dget key f = some none → getDataM E z p s = (s', .ok [])) ∧
      (∀ t, dget key f = some (some t) → getDataM E z p s = getDataZ E z.archive (some t) s'))

theorem getDataRules_proven : GetDataRules := by
  intro S R E z p s
  simp only
  refine ⟨fun h => by simp [h], fun s' e hg => ⟨fun hc => ?_, fun hc => ?_⟩,
    fun s' f hg => ⟨fun hd => ?_, fun hd => ?_, fun t hd => ?_⟩⟩
  all_goals simp only [getDataM]
  all_goals generalize (if (z.archive ++ [SEP]).isPrefixOf p = true then
    p.drop (z.archive ++ [SEP]).length else p) = key at *
  · simp [lookupKey, zcatch_apply, hg, hc]
  · simp [lookupKey, zcatch_apply, hg, hc]
  · simp [lookupKey, zcatch_apply, hg, hd, Exc.keyError]
  · simp [lookupKey, zcatch_apply, hg, hd]
  · simp [lookupKey, zcatch_apply, hg, hd]

/-- The `while True:` of `zipimporter.__init__`, `:71-87`, one step at path `p`:
* `_path_stat(p)` raises `OSError` or `ValueError`: `_path_split(p)` gives `(dirname,
  basename)`; when `dirname == p`, `ZipImportError('not a Zip file', path=p)` (clause 1); else
  `basename` is appended to the prefix list and the loop goes on at `dirname` (clause 2);
* another exception propagates (clause 3);
* not a regular file (`st_mode & 0o170000 != 0o100000`): `ZipImportError('not a Zip file',
  path=p)` (clause 4); a regular file: done (clause 5). -/
def BackUpSpec (backUp : ∀ {S R : Type}, ZImpEnv S R → Nat → UStr → List UStr → PyE (UStr × List UStr)) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (fuel : Nat) (p : UStr) (pre : List UStr),
    (∀ e, E.stat p = .error e → (Ext.isOSError e ∨ e.cls = "ValueError") → (pathSplit p).1 = p →
      backUp E (fuel + 1) p pre = .error (zie "not a Zip file" (some p))) ∧
    (∀ e, E.stat p = .error e → (Ext.isOSError e ∨ e.cls = "ValueError") → (pathSplit p).1 ≠ p →
      backUp E (fuel + 1) p pre = backUp E fuel (pathSplit p).1 (pre ++ [(pathSplit p).2])) ∧
    (∀ e, E.stat p = .error e → ¬ (Ext.isOSError e ∨ e.cls = "ValueError") →
      backUp E (fuel + 1) p pre = .error e) ∧
    (∀ st, E.stat p = .ok st → st.mode &&& 0o170000 ≠ 0o100000 →
      backUp E (fuel + 1) p pre = .error (zie "not a Zip file" (some p))) ∧
    (∀ st, E.stat p = .ok st → st.mode &&& 0o170000 = 0o100000 →
      backUp E (fuel + 1) p pre = .ok (p, pre))

/-- `BackUpSpec` of the mirrored body. -/
def BackUpRules : Prop := BackUpSpec @backUp

theorem backUpRules_proven : BackUpRules := by
  intro S R E fuel p pre
  refine ⟨fun e h hc hd => ?_, fun e h hc hd => ?_, fun e h hc => ?_, fun st h hm => ?_,
    fun st h hm => ?_⟩
  · rw [backUp, h]; simp only [hc, ite_true]
    rcases hps : pathSplit p with ⟨d, b⟩; rw [hps] at hd; simp at hd; simp [hd]
  · rw [backUp, h]; simp only [hc, ite_true]
    rcases hps : pathSplit p with ⟨d, b⟩; rw [hps] at hd; simp at hd; simp [hd]
  · rw [backUp, h]; simp [hc]
  · rw [backUp, h]; simp [hm]
  · rw [backUp, h]; simp [hm]

/-- `zipimporter.__init__(path)`, `:62-95`:
* not a `str`: `TypeError(f"expected str, not {type(path)!r}")` (clause 1); empty:
  `ZipImportError('archive path is empty', path=path)` (clause 2);
* the backing-up loop failing propagates, nothing cached (clause 3);
* the archive already in `_zip_directory_cache`: not read again (clause 4); otherwise
  `_read_directory(path)` raising propagates with the cache unchanged (clause 5), its dict is
  stored (clause 6);
* `archive` is the file found and `prefix` the stripped elements joined in path order, plus `/`
  when not empty (clauses 4, 6). -/
def ZinitRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (s : ZState),
    (∀ tp, zinit E (.other tp) s = (s, .error (.typeError s!"expected str, not {tp}"))) ∧
    zinit E (.str []) s = (s, .error (zie "archive path is empty" (some []))) ∧
    ∀ p, p ≠ [] →
    let pf := fun pre => if pathJoin (List.reverse pre) ≠ [] then pathJoin pre.reverse ++ [SEP]
      else pathJoin pre.reverse
    (∀ e, backUp E (p.length + 1) p [] = .error e → zinit E (.str p) s = (s, .error e)) ∧
    (∀ a pre f, backUp E (p.length + 1) p [] = .ok (a, pre) → s.cache.lookup a = some f →
      zinit E (.str p) s = (s, .ok { archive := a, pfx := pf pre })) ∧
    (∀ a pre e, backUp E (p.length + 1) p [] = .ok (a, pre) → s.cache.lookup a = none →
      readDirectory E.toZEnv a = .error e → zinit E (.str p) s = (s, .error e)) ∧
    (∀ a pre f, backUp E (p.length + 1) p [] = .ok (a, pre) → s.cache.lookup a = none →
      readDirectory E.toZEnv a = .ok f → zinit E (.str p) s =
        ({ s with cache := cacheSet a f s.cache }, .ok { archive := a, pfx := pf pre }))

theorem zinitRules_proven : ZinitRules := by
  intro S R E s
  refine ⟨fun tp => rfl, rfl, fun p hp => ?_⟩
  simp only
  refine ⟨fun e h => ?_, fun a pre f h hc => ?_, fun a pre e h hc hr => ?_,
    fun a pre f h hc hr => ?_⟩
  · simp [zinit, hp, h]
  · simp [zinit, hp, h, hc]
  · simp [zinit, hp, h, hc, hr]
  · simp [zinit, hp, h, hc, hr]

/-- `zipimporter.__repr__()`, `Lib/zipimport.py:234-235`:
`f'<zipimporter object "{self.archive}{path_sep}{self.prefix}">'`. The body has no branch; scope:
`archive` and `prefix` are exact `str`s (as `__init__` makes them; an f-string field of a `str`
is the string itself) and `path_sep` is POSIX `'/'` (code point 47). Clauses:
1. for every archive `a` and prefix `p`, the repr is `<zipimporter object "` (`"` is 34), then
   `a`, then one `/`, then `p`, then `">` (no escaping, no quoting of either field);
2. with the archive fixed, different prefixes give different reprs; with the prefix fixed,
   different archives give different reprs;
3. composed with `__init__`: for every `zipimporter(p)` that succeeds, the repr is that of the
   archive `a` and the stripped elements `pre` `backUp` found, `/` and the prefix (`pre` joined in
   path order with `/` plus a trailing `/`, or empty), so `zipimporter('x.zip')` shows `x.zip/`
   and `zipimporter('x.zip/a/b')` shows `x.zip/a/b/`;
4. the example `archive='/t/a.zip'`, `prefix='pkg/'` (checked on 3.15.2). -/
def ZReprRules : Prop :=
  (∀ a p : UStr, zrepr { archive := a, pfx := p } =
    [60] ++ u "zipimporter object " ++ [34] ++ a ++ [47] ++ p ++ [34, 62]) ∧
  (∀ a p q : UStr, zrepr { archive := a, pfx := p } = zrepr { archive := a, pfx := q } → p = q) ∧
  (∀ a b p : UStr, a ≠ b →
    zrepr { archive := a, pfx := p } ≠ zrepr { archive := b, pfx := p }) ∧
  (∀ {S R : Type} (E : ZImpEnv S R) (s s' : ZState) (p : UStr) (z : Zimp),
    zinit E (.str p) s = (s', .ok z) →
    ∃ a pre, backUp E (p.length + 1) p [] = .ok (a, pre) ∧
      zrepr z = u "<zipimporter object \"" ++ a ++ [SEP] ++
        (if pathJoin pre.reverse ≠ [] then pathJoin pre.reverse ++ [SEP] else []) ++ u "\">") ∧
  zrepr { archive := u "/t/a.zip", pfx := u "pkg/" } = u "<zipimporter object \"/t/a.zip/pkg/\">"

theorem zReprRules_proven : ZReprRules := by
  have h1 : u "<zipimporter object \"" = [60] ++ u "zipimporter object " ++ [34] := by decide
  have h2 : u "\">" = [34, 62] := by decide
  refine ⟨fun a p => ?_, fun a p q h => ?_, fun a b p hne h => ?_, fun E s s' p z h => ?_, ?_⟩
  · simp only [zrepr, h1, h2, SEP, List.append_assoc]
  · simpa [zrepr] using h
  · exact hne (by simpa [zrepr] using h)
  · obtain ⟨-, h0, hrest⟩ := zinitRules_proven E s
    by_cases hp : p = []
    · subst hp; rw [h0] at h; cases (Prod.mk.inj h).2
    · have hr' := hrest p hp
      simp only at hr'
      obtain ⟨he, hc1, hc2, hc3⟩ := hr'
      rcases hb : backUp E (p.length + 1) p [] with e | ⟨a, pre⟩
      · rw [he e hb] at h; cases (Prod.mk.inj h).2
      · refine ⟨a, pre, rfl, ?_⟩
        have fin : zrepr (Zimp.mk a (if pathJoin pre.reverse ≠ [] then
              pathJoin pre.reverse ++ [SEP] else pathJoin pre.reverse)) =
            u "<zipimporter object \"" ++ a ++ [SEP] ++
              (if pathJoin pre.reverse ≠ [] then pathJoin pre.reverse ++ [SEP] else []) ++
              u "\">" := by
          by_cases hj : pathJoin pre.reverse = [] <;> simp [zrepr, hj]
        rcases hl : s.cache.lookup a with _ | f
        · rcases hr : readDirectory E.toZEnv a with e | f
          · rw [hc2 a pre e hb hl hr] at h; cases (Prod.mk.inj h).2
          · rw [hc3 a pre f hb hl hr] at h; cases (Prod.mk.inj h).2; exact fin
        · rw [hc1 a pre f hb hl] at h; cases (Prod.mk.inj h).2; exact fin
  · simp only [zrepr]; decide

/-! ### Refuted: a rejected `.pyc` header does not always fall through -/

/-- The `_get_module_code` loop skips a `.pyc` whose header the pyc checks reject (the comment at
`:838-840`: "bad magic number or non-matching mtime in byte code, try next"), recording the
rejection, so that the `.py` next in the search order is used. `SourceLoader.get_code`
(`Lib/importlib/_bootstrap_external.py`) treats the same rejections this way: it catches
`(ImportError, EOFError)` around `_classify_pyc`. -/
def PycRejectSkipped : Prop :=
  ∀ (E : ZImpEnv Unit Unit) (z : Zimp) (fn path sfx : UStr) (c ispkg : Bool)
    (rest : List (UStr × Bool × Bool)) (ie : Option Exc) (s : ZState) (f : Files) (t : Toc)
    (data : Bytes) (e : Exc),
    s.cache.lookup z.archive = some f → dget (path ++ sfx) f = some (some t) →
    getDataZ E z.archive (some t) s = (s, .ok data) →
    Pyc.classifyPyc data (toS fn) (some (toS fn)) = .error e →
    (moduleCodeLoop E z fn path c ((sfx, true, ispkg) :: rest) ie s).2 =
      (moduleCodeLoop E z fn path c rest (some e) s).2

/-- The stored member `m.pyc` of `bugs/importsys-zip-truncated-pyc-eoferror.yaml`: the 3.15
magic and two more bytes, behind a local header with an empty name. -/
def shortPycArchive : Bytes := [80, 75, 3, 4] ++ List.replicate 26 0 ++ Pyc.MAGIC ++ [0, 0]

def shortPycEnv : ZImpEnv Unit Unit where
  openCode := fun _ => .ok (ZFile.ofBytes shortPycArchive)
  stat := fun _ => .error Exc.fuel
  fuel := 0
  importZlib := fun s => (s, .ok ())
  inflate := fun b => .ok b
  importZstd := fun s => (s, .ok ())
  frameSize := fun _ => .ok 0
  zstdFrame := fun _ => .ok ([], true)
  checkHash := "default"
  sourceHash := fun _ => .ok []
  loads := fun _ => .ok (.code "m.py")
  compile := fun _ _ _ => .ok 0
  mktime := fun _ => .ok 0
  specFromLoader := fun _ _ _ s => (s, .ok ())
  importReaders := .ok ()
  zipReader := fun _ _ => .ok ()

def shortPycToc : Toc :=
  { path := u "a.zip/m.pyc", compress := 0, dataSize := 6, fileSize := 6, fileOffset := 0,
    time := 0, date := 0, crc := 0 }

/-- `m.pyc` holding 6 bytes (a valid magic, then a truncated header) next to `m.py`:
`_classify_pyc` raises `EOFError`, which the loop's `except ImportError` does not catch, so
`get_code('m')` raises `EOFError` instead of compiling `m.py`. -/
theorem pycRejectSkipped_refuted : ¬ PycRejectSkipped := by
  intro h
  have := h shortPycEnv ⟨u "a.zip", []⟩ (u "m") (u "m") (u ".pyc") true false [] none
    { cache := [(u "a.zip", [(u "m.pyc", some shortPycToc), (u "m.py", some shortPycToc)])] }
    [(u "m.pyc", some shortPycToc), (u "m.py", some shortPycToc)]
    shortPycToc (Pyc.MAGIC ++ [0, 0])
    { cls := "EOFError", msg := s!"reached EOF while reading pyc header of {reprStr "m"}" }
    (by decide) (by decide) (by rfl) (by rfl)
  have hc := congrArg (fun r : PyE (Option ZCode × Bool × UStr) =>
    match r with | .error e => e.cls | .ok _ => "") this
  revert hc
  decide

end PyLean.ImportSys.Zip
