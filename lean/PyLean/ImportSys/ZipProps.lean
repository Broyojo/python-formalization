import PyLean.ImportSys.Zip

/-!
Properties of `_read_directory` (`ImportSys/Zip.lean`), for every archive file behaviour.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `wrapOS`, the `except OSError:` of `:309-314`, `:319-324`, `:380-383`, `:411-414`,
`:420-427`: success passes through; an `OSError` becomes `ZipImportError("can't read Zip file:
...", path=archive)`; any other exception propagates. -/
theorem wrapOS_ok (a : UStr) (x : α) : wrapOS a (.ok x) = .ok x := rfl
theorem wrapOS_err (a : UStr) (e : Exc) :
    (wrapOS a (.error e) : PyE α) = .error (if Ext.isOSError e then canRead a else e) := by
  cases h : Ext.isOSError e <;> simp [wrapOS, h]

/-- `_read_directory(archive)`, `:296-506`, the outer layer. Branches, in order:
* `_io.open_code(archive)` raises an `OSError`: `ZipImportError(f"can't open Zip file:
  {archive!r}", path=archive)` (clause 1); another exception propagates (clause 2);
* `fp.tell()` (`:306`, outside the `try`) raises: propagates (clause 3);
* the `finally: fp.seek(start_offset)` (`:504-505`) raises: its exception is the outcome, whatever
  the body did (clause 4);
* otherwise the body's outcome, and on success the implicit directories are added (clause 5).
The `with fp:` exit closes the file (scope: does not raise). -/
def ReadDirOuter : Prop :=
  ∀ (E : ZEnv) (a : UStr),
    (∀ e, E.openCode a = .error e → Ext.isOSError e = true →
      readDirectory E a = .error (zie s!"can't open Zip file: {reprS a}" (some a))) ∧
    (∀ e, E.openCode a = .error e → Ext.isOSError e = false → readDirectory E a = .error e) ∧
    (∀ fp e, E.openCode a = .ok fp → fp.tell0 = .error e → readDirectory E a = .error e) ∧
    (∀ fp st e, E.openCode a = .ok fp → fp.tell0 = .ok st → fp.seek st = .error e →
      readDirectory E a = .error e) ∧
    (∀ fp st, E.openCode a = .ok fp → fp.tell0 = .ok st → fp.seek st = .ok () →
      readDirectory E a = (readBody fp a E.fuel).map implicitDirs)

theorem readDirOuter_proven : ReadDirOuter := by
  intro E a
  refine ⟨fun e h ho => ?_, fun e h ho => ?_, fun fp e h ht => ?_, fun fp st e h ht hs => ?_,
    fun fp st h ht hs => ?_⟩
  · simp [readDirectory, h, ho]
  · simp [readDirectory, h, ho]
  · simp [readDirectory, h, ht, bind, Except.bind]
  · simp [readDirectory, h, ht, hs, bind, Except.bind]
  · simp only [readDirectory, h, ht, hs, bind, Except.bind]
    cases readBody fp a E.fuel <;> rfl

/-- The `try` body of `_read_directory`, `:307-383`. With `M = MAX_COMMENT_LEN +
END_CENTRAL_DIR_SIZE + END_CENTRAL_DIR_SIZE_64 + END_CENTRAL_DIR_LOCATOR_SIZE_64` (65633):
* `fp.seek(0, 2); fp.tell()` raises: wrapped by `except OSError` (clause 1);
* `fp.seek(max(file_size - M, 0))` raises (clause 2) or `fp.read(M)` raises (clause 3): wrapped;
* the end-record search fails: its exception (clause 4);
* `header_position < central_directory_size` (clause 5), else `header_position <
  central_directory_position` (clause 6), else the `arc_offset < 0` check (clause 7), each its
  `ZipImportError`;
* `fp.seek(header_position - central_directory_size)` raises: wrapped (clause 8);
* otherwise the central-directory loop from there, with `count = 0` and `arc_offset =
  header_position - size - position` (clause 9). -/
def ReadBodySpec (readBody : ZFile → UStr → Nat → PyE Files) :
    Prop :=
  ∀ (fp : ZFile) (a : UStr) (fuel : Nat),
    (∀ e, fp.seekEnd = .error e →
      readBody fp a fuel = .error (if Ext.isOSError e then canRead a else e)) ∧
    (∀ n e, fp.seekEnd = .ok n → fp.seek (n - 65633) = .error e →
      readBody fp a fuel = .error (if Ext.isOSError e then canRead a else e)) ∧
    (∀ n e, fp.seekEnd = .ok n → fp.seek (n - 65633) = .ok () → fp.read (n - 65633) 65633 = .error e →
      readBody fp a fuel = .error (if Ext.isOSError e then canRead a else e)) ∧
    (∀ n data e, fp.seekEnd = .ok n → fp.seek (n - 65633) = .ok () →
      fp.read (n - 65633) 65633 = .ok data → endRecord a n data = .error e →
      readBody fp a fuel = .error e) ∧
    (∀ n data hp cds cdp num, fp.seekEnd = .ok n → fp.seek (n - 65633) = .ok () →
      fp.read (n - 65633) 65633 = .ok data → endRecord a n data = .ok (hp, cds, cdp, num) →
      (hp < cds → readBody fp a fuel =
        .error (zie s!"bad central directory size: {reprS a}" (some a))) ∧
      (cds ≤ hp → hp < cdp → readBody fp a fuel =
        .error (zie s!"bad central directory offset: {reprS a}" (some a))) ∧
      (cds ≤ hp → cdp ≤ hp → hp - cds - cdp < 0 → readBody fp a fuel =
        .error (zie s!"bad central directory size or offset: {reprS a}" (some a))) ∧
      (∀ e, cds ≤ hp → cdp ≤ hp → 0 ≤ hp - cds - cdp → fp.seek (hp - cds).toNat = .error e →
        readBody fp a fuel = .error (if Ext.isOSError e then canRead a else e)) ∧
      (cds ≤ hp → cdp ≤ hp → 0 ≤ hp - cds - cdp → fp.seek (hp - cds).toNat = .ok () →
        readBody fp a fuel = (cdLoop fp ⟨a, num, cdp, (hp - cds - cdp).toNat⟩ fuel
          (hp - cds).toNat 0 []).map (·.2)))

/-- `ReadBodySpec` of the mirrored body. -/
def ReadBodyRules : Prop := ReadBodySpec readBody

theorem readBodyRules_proven : ReadBodyRules := by
  intro fp a fuel
  have hM : MAX_COMMENT_LEN + END_CENTRAL_DIR_SIZE + END_CENTRAL_DIR_SIZE_64 +
      END_CENTRAL_DIR_LOCATOR_SIZE_64 = 65633 := rfl
  refine ⟨fun e h => ?_, fun n e h hs => ?_, fun n e h hs hr => ?_, fun n data e h hs hr he => ?_,
    fun n data hp cds cdp num h hs hr he => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_,
      fun e h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_⟩⟩
  · simp only [readBody, h, wrapOS_err, bind, Except.bind]
  · simp only [readBody, hM, h, hs, wrapOS_ok, wrapOS_err, bind, Except.bind]
  · simp only [readBody, hM, h, hs, hr, wrapOS_ok, wrapOS_err, bind, Except.bind]
  · simp [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind]
  · simp [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind, h1, throw, throwThe,
      MonadExceptOf.throw]
  · have : ¬ hp < cds := by omega
    simp [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind, this, h2, throw, throwThe,
      MonadExceptOf.throw]
  · have : ¬ hp < cds := by omega
    have : ¬ hp < cdp := by omega
    simp [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind, *, throw, throwThe,
      MonadExceptOf.throw]
  · have : ¬ hp < cds := by omega
    have : ¬ hp < cdp := by omega
    have : ¬ hp - cds - cdp < 0 := by omega
    simp only [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind, *, ite_false, h4,
      wrapOS_err, pure, Except.pure]
  · have : ¬ hp < cds := by omega
    have : ¬ hp < cdp := by omega
    have : ¬ hp - cds - cdp < 0 := by omega
    simp only [readBody, hM, h, hs, hr, he, wrapOS_ok, bind, Except.bind, *, ite_false, h4,
      pure, Except.pure]
    cases cdLoop fp ⟨a, num, cdp, (hp - cds - cdp).toNat⟩ fuel (hp - cds).toNat 0 [] <;> rfl

/-- The end records, `:325-359`, on the `data` read from `max_comment_start` (`n` is
`file_size`), with `pos = data.rfind(b'PK\x05\x06')` and `pos64 = data.rfind(b'PK\x06\x06')`:
* no end-of-central-directory signature: `ZipImportError(f'not a Zip file: {archive!r}')`
  (clause 1), whatever `pos64` is;
* both found with `pos64 + 56 + 20 == pos` (the zip64 record right before its locator and the
  standard record): fewer than 56 bytes from `pos64` is `corrupt Zip64 file` (clause 2), else
  `header_position = file_size - len(data) + pos64`, the size from bytes 40-48, the position from
  48-56 and the entry count from 24-32 of the zip64 record, little-endian (clause 3);
* otherwise (no zip64 signature, or not at that offset) the standard record at `pos`: fewer than
  22 bytes is `corrupt Zip file` (clause 4), else `header_position = file_size - len(data) +
  pos`, size from bytes 12-16, position from 16-20, count from 8-10 (clause 5).
`rfindSub` is `bytes.rfind`: the last occurrence (clause 6 pins it: an occurrence at `i` and none
after it; clause 7: `none` only when there is no occurrence at all). -/
def EndRecordSpec (endRecord : UStr → Nat → Bytes → PyE (Int × Nat × Nat × Nat)) (rfindSub : Bytes → Bytes → Option Nat) :
    Prop :=
  ∀ (a : UStr) (n : Nat) (data : Bytes),
    (rfindSub STRING_END_ARCHIVE data = none →
      endRecord a n data = .error (zie s!"not a Zip file: {reprS a}" (some a))) ∧
    (∀ p64 p, rfindSub STRING_END_ZIP_64 data = some p64 → rfindSub STRING_END_ARCHIVE data = some p →
      p64 + 76 = p →
      ((slice data p64 (p64 + 56)).length ≠ 56 → endRecord a n data = .error (zie
        s!"corrupt Zip64 file: Expected {END_CENTRAL_DIR_SIZE_64} byte zip64 central directory, but read {(slice data p64 (p64 + 56)).length} bytes." (some a))) ∧
      ((slice data p64 (p64 + 56)).length = 56 → endRecord a n data =
        .ok ((n : Int) - data.length + p64, Pyc.fromLE (slice data (p64 + 40) (p64 + 48)),
          Pyc.fromLE (slice data (p64 + 48) (p64 + 56)),
          Pyc.fromLE (slice data (p64 + 24) (p64 + 32))))) ∧
    (∀ p, rfindSub STRING_END_ARCHIVE data = some p →
      (∀ p64, rfindSub STRING_END_ZIP_64 data = some p64 → p64 + 76 ≠ p) →
      ((slice data p (p + 22)).length ≠ 22 →
        endRecord a n data = .error (zie s!"corrupt Zip file: {reprS a}" (some a))) ∧
      ((slice data p (p + 22)).length = 22 → endRecord a n data =
        .ok ((n : Int) - data.length + p, Pyc.fromLE (slice data (p + 12) (p + 16)),
          Pyc.fromLE (slice data (p + 16) (p + 20)), Pyc.fromLE (slice data (p + 8) (p + 10))))) ∧
    (∀ pat i, pat ≠ [] → rfindSub pat data = some i →
      pat.isPrefixOf (data.drop i) ∧ ∀ j, i < j → j < data.length → ¬ pat.isPrefixOf (data.drop j)) ∧
    (∀ pat, pat ≠ [] → rfindSub pat data = none → ∀ j, j < data.length → ¬ pat.isPrefixOf (data.drop j))

/-- `EndRecordSpec` of the mirrored bodies. -/
def EndRecordRules : Prop := EndRecordSpec endRecord rfindSub

/-- `slice (slice d p q) i j` for `j ≤ q - p`. -/
theorem slice_slice (d : Bytes) (p q i j : Nat) (h : i ≤ j) (hj : j ≤ q - p) :
    slice (slice d p q) i j = slice d (p + i) (p + j) := by
  unfold slice
  rw [List.drop_take, List.drop_drop, List.take_take]
  congr 1
  · omega

theorem len_slice (d : Bytes) (i j : Nat) : (slice d i j).length = min (j - i) (d.length - i) := by
  simp [slice, List.length_take, List.length_drop]

/-- An occurrence at `k` means `rfindSub` finds one. -/
theorem rfindSub_isSome (pat : Bytes) : ∀ (ys : Bytes) (k : Nat), k < ys.length →
    pat.isPrefixOf (ys.drop k) = true → (rfindSub pat ys).isSome := by
  intro ys
  induction ys with
  | nil => intro k hk; simp at hk
  | cons y ys ih =>
    intro k hk hk2
    simp only [rfindSub]
    cases hr : rfindSub pat ys with
    | some _ => simp
    | none =>
      cases k with
      | zero => simp_all
      | succ k =>
        have := ih k (by simpa using hk) (by simpa using hk2)
        simp [hr] at this

theorem rfindSub_spec (pat : Bytes) : ∀ (data : Bytes) (i : Nat),
    rfindSub pat data = some i →
    pat.isPrefixOf (data.drop i) ∧ ∀ j, i < j → j < data.length → ¬ pat.isPrefixOf (data.drop j) := by
  intro data
  induction data with
  | nil => intro i h; simp [rfindSub] at h
  | cons x xs ih =>
    intro i h
    simp only [rfindSub] at h
    cases hr : rfindSub pat xs with
    | some k =>
      rw [hr] at h
      cases h
      obtain ⟨h1, h2⟩ := ih k hr
      refine ⟨by simpa using h1, fun j hj hjl => ?_⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa using h2 j' (by omega) (by simpa using hjl)
    | none =>
      rw [hr] at h
      by_cases hpre : pat.isPrefixOf (x :: xs) = true
      · simp only [hpre, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨by simpa using hpre, fun j hj hjl => ?_⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        intro hp2
        have := rfindSub_isSome pat xs j' (by simp at hjl; omega) (by simpa using hp2)
        simp [hr] at this
      · simp [hpre] at h

theorem endRecordRules_proven : EndRecordRules := by
  intro a n data
  refine ⟨fun h => ?_, fun p64 p h64 h he => ⟨fun hl => ?_, fun hl => ?_⟩,
    fun p h hn => ⟨fun hl => ?_, fun hl => ?_⟩, fun pat i _ h => rfindSub_spec pat data i h,
    fun pat _ h j hj hp => by simpa [h] using rfindSub_isSome pat data j hj hp⟩
  · unfold endRecord; cases rfindSub STRING_END_ZIP_64 data <;> simp [h]
  · unfold endRecord; rw [h64, h]
    simp only [he, ite_true, endRecord.zip64Record, END_CENTRAL_DIR_SIZE_64,
      END_CENTRAL_DIR_LOCATOR_SIZE_64]
    simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · unfold endRecord; rw [h64, h]
    simp only [he, ite_true, endRecord.zip64Record, END_CENTRAL_DIR_SIZE_64,
      END_CENTRAL_DIR_LOCATOR_SIZE_64]
    have e40 := slice_slice data p64 (p64 + 56) 40 48 (by omega) (by omega)
    have e48 := slice_slice data p64 (p64 + 56) 48 56 (by omega) (by omega)
    have e24 := slice_slice data p64 (p64 + 56) 24 32 (by omega) (by omega)
    have l56 := len_slice data p64 (p64 + 56)
    rw [hl] at l56
    have lk : ∀ i j, i ≤ j → j ≤ 56 → (slice data (p64 + i) (p64 + j)).length = j - i := by
      intro i j h1 h2; rw [len_slice]; omega
    simp [hl, u64, e40, e48, e24, Pyc.unpackUint64, Pyc.unpackUint, lk, bind, Except.bind, pure,
      Except.pure]
  · unfold endRecord
    cases h64 : rfindSub STRING_END_ZIP_64 data with
    | none =>
      rw [h]; simp only [endRecord.eocdRecord, END_CENTRAL_DIR_SIZE]
      simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some p64 =>
      rw [h]
      have := hn p64 h64
      simp only [END_CENTRAL_DIR_SIZE_64, END_CENTRAL_DIR_LOCATOR_SIZE_64, this, ite_false,
        endRecord.eocdRecord, END_CENTRAL_DIR_SIZE]
      simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have e12 := slice_slice data p (p + 22) 12 16 (by omega) (by omega)
    have e16 := slice_slice data p (p + 22) 16 20 (by omega) (by omega)
    have e8 := slice_slice data p (p + 22) 8 10 (by omega) (by omega)
    have l22 := len_slice data p (p + 22)
    rw [hl] at l22
    have lk : ∀ i j, i ≤ j → j ≤ 22 → (slice data (p + i) (p + j)).length = j - i := by
      intro i j h1 h2; rw [len_slice]; omega
    unfold endRecord
    cases h64 : rfindSub STRING_END_ZIP_64 data with
    | none =>
      rw [h]; simp only [endRecord.eocdRecord, END_CENTRAL_DIR_SIZE]
      simp [hl, u32, u16, e12, e16, e8, Pyc.unpackUint32, Pyc.unpackUint16, Pyc.unpackUint, lk,
        bind, Except.bind, pure, Except.pure]
    | some p64 =>
      rw [h]
      have := hn p64 h64
      simp only [END_CENTRAL_DIR_SIZE_64, END_CENTRAL_DIR_LOCATOR_SIZE_64, this, ite_false,
        endRecord.eocdRecord, END_CENTRAL_DIR_SIZE]
      simp [hl, u32, u16, e12, e16, e8, Pyc.unpackUint32, Pyc.unpackUint16, Pyc.unpackUint, lk,
        bind, Except.bind, pure, Except.pure]

/-! ### The central-directory loop -/

/-- The `while True:` of `:384-503`, one step (`fuel + 1`), reading at file position `pos`:
* `fp.read(46)` raises (not wrapped: `:385` is outside every `try`): propagates (clause 1);
* fewer than 4 bytes: `EOFError('EOF read where not expected')` (clause 2);
* the first 4 bytes are not `b'PK\x01\x02'`: `ZipImportError(f"mismatched num_entries: {count}
  should be {num_entries} in {archive!r}")` when `count != num_entries` (clause 3), else the loop
  ends with the entries so far (clause 4);
* a header signature but not 46 bytes: `EOFError` (clause 5);
* the record (`cdEntry`) fails: its exception (clause 6); else the entry is stored under its name
  (`files[name] = t`, a repeated name keeps its first place) and the loop goes on after the name,
  extra and comment with `count + 1` (clause 7). -/
def CdLoopSpec (cdLoop : ZFile → CD → Nat → Nat → Nat → Files → PyE (Nat × Files)) :
    Prop :=
  ∀ (fp : ZFile) (c : CD) (fuel pos count : Nat) (files : Files),
    (∀ e, fp.read pos 46 = .error e → cdLoop fp c (fuel + 1) pos count files = .error e) ∧
    (∀ b, fp.read pos 46 = .ok b → b.length < 4 →
      cdLoop fp c (fuel + 1) pos count files = .error eofErr) ∧
    (∀ b, fp.read pos 46 = .ok b → 4 ≤ b.length → b.take 4 ≠ CENTRAL_SIG → count ≠ c.num →
      cdLoop fp c (fuel + 1) pos count files = .error (zie
        s!"mismatched num_entries: {count} should be {c.num} in {reprS c.archive}" (some c.archive))) ∧
    (∀ b, fp.read pos 46 = .ok b → 4 ≤ b.length → b.take 4 ≠ CENTRAL_SIG → count = c.num →
      cdLoop fp c (fuel + 1) pos count files = .ok (count, files)) ∧
    (∀ b, fp.read pos 46 = .ok b → b.take 4 = CENTRAL_SIG → b.length ≠ 46 →
      cdLoop fp c (fuel + 1) pos count files = .error eofErr) ∧
    (∀ b e, fp.read pos 46 = .ok b → b.take 4 = CENTRAL_SIG → b.length = 46 →
      cdEntry fp c b (pos + 46) = .error e → cdLoop fp c (fuel + 1) pos count files = .error e) ∧
    (∀ b pos' nm t, fp.read pos 46 = .ok b → b.take 4 = CENTRAL_SIG → b.length = 46 →
      cdEntry fp c b (pos + 46) = .ok (pos', nm, t) →
      cdLoop fp c (fuel + 1) pos count files = cdLoop fp c fuel pos' (count + 1) (dset nm (some t) files))

/-- `CdLoopSpec` of the mirrored body. -/
def CdLoopRules : Prop := CdLoopSpec cdLoop

theorem cdLoopRules_proven : CdLoopRules := by
  intro fp c fuel pos count files
  have sig4 : ∀ b : Bytes, b.take 4 = CENTRAL_SIG → 4 ≤ b.length := by
    intro b h; have := congrArg List.length h; simp [CENTRAL_SIG] at this; omega
  refine ⟨fun e h => ?_, fun b h hl => ?_, fun b h hl hs hc => ?_, fun b h hl hs hc => ?_,
    fun b h hs hl => ?_, fun b e h hs hl he => ?_, fun b pos' nm t h hs hl he => ?_⟩
  · simp [cdLoop, h, bind, Except.bind]
  · simp [cdLoop, h, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have : ¬ b.length < 4 := by omega
    simp [cdLoop, h, this, hs, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have : ¬ b.length < 4 := by omega
    simp [cdLoop, h, this, hs, hc, bind, Except.bind, pure, Except.pure]
  · have : ¬ b.length < 4 := by have := sig4 b hs; omega
    simp [cdLoop, h, this, hs, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [cdLoop, h, hs, hl, he, bind, Except.bind]
  · simp [cdLoop, h, hs, hl, he, bind, Except.bind]

/-- The little-endian field of `k` bytes at offset `i` of a record. -/
def fld (b : Bytes) (i k : Nat) : Nat := Pyc.fromLE (slice b i (i + k))

theorem u16_46 (b : Bytes) (hb : b.length = 46) (i : Nat) (hi : i + 2 ≤ 46) :
    u16 b i = .ok (fld b i 2) := by
  have : (slice b i (i + 2)).length = 2 := by rw [len_slice]; omega
  simp [u16, fld, Pyc.unpackUint16, Pyc.unpackUint, this, pure, Except.pure]

theorem u32_46 (b : Bytes) (hb : b.length = 46) (i : Nat) (hi : i + 4 ≤ 46) :
    u32 b i = .ok (fld b i 4) := by
  have : (slice b i (i + 4)).length = 4 := by rw [len_slice]; omega
  simp [u32, fld, Pyc.unpackUint32, Pyc.unpackUint, this, pure, Except.pure]

/-- One central-directory record, `:398-503`, from its 46 header bytes `b` (the record is read
from file position `pos`). With the little-endian fields at the APPNOTE 4.3.12 offsets — flags
8-10, method 10-12, time 12-14, date 14-16, crc 16-20, compressed size 20-24, size 24-28, name
length 28-30, extra length 30-32, comment length 32-34, local header offset 42-46 —
* `fp.read(name_size)` raises: wrapped (clause 1); a short name: `can't read Zip file`
  (clause 2);
* `fp.read(extra_size + comment_size)` (the extra field and the comment together, `:421-422`)
  raises: wrapped (clause 3); short: `can't read Zip file` (clause 4);
* the name decoding fails (clause 5);
* no field is `0xffffffff`: the offset check `file_offset > central_directory_position` raises
  `bad local header offset` (clause 6), else the entry `(_path_join(archive, name), method,
  compressed size, size, file_offset + arc_offset, time, date, crc)` and the position after the
  comment (clause 7);
* some field is `0xffffffff`: the zip64 lookup over the extra data fails (clause 8) or gives the
  three fields, which then go through the same offset check and entry (clause 9). -/
def CdEntrySpec (cdEntry : ZFile → CD → Bytes → Nat → PyE (Nat × UStr × Toc)) :
    Prop :=
  ∀ (fp : ZFile) (c : CD) (b : Bytes) (pos : Nat), b.length = 46 →
    let ns := fld b 28 2
    let xl := fld b 30 2 + fld b 32 2
    let fs := fld b 24 4
    let ds := fld b 20 4
    let fo := fld b 42 4
    let entry := fun (nm : UStr) (fs ds fo : Nat) =>
      (Toc.mk (pathJoin [c.archive, nm]) (fld b 10 2) ds fs (fo + c.arc) (fld b 12 2) (fld b 14 2)
        (fld b 16 4))
    (∀ e, fp.read pos ns = .error e →
      cdEntry fp c b pos = .error (if Ext.isOSError e then canRead c.archive else e)) ∧
    (∀ nm, fp.read pos ns = .ok nm → nm.length ≠ ns → cdEntry fp c b pos = .error (canRead c.archive)) ∧
    (∀ nm e, fp.read pos ns = .ok nm → nm.length = ns → fp.read (pos + ns) xl = .error e →
      cdEntry fp c b pos = .error (if Ext.isOSError e then canRead c.archive else e)) ∧
    (∀ nm ex, fp.read pos ns = .ok nm → nm.length = ns → fp.read (pos + ns) xl = .ok ex →
      ex.length ≠ xl → cdEntry fp c b pos = .error (canRead c.archive)) ∧
    (∀ nm ex e, fp.read pos ns = .ok nm → nm.length = ns → fp.read (pos + ns) xl = .ok ex →
      ex.length = xl → decodeName c.archive (fld b 8 2) nm = .error e → cdEntry fp c b pos = .error e) ∧
    (∀ nm ex s, fp.read pos ns = .ok nm → nm.length = ns → fp.read (pos + ns) xl = .ok ex →
      ex.length = xl → decodeName c.archive (fld b 8 2) nm = .ok s →
      fs ≠ MAX_UINT32 → ds ≠ MAX_UINT32 → fo ≠ MAX_UINT32 →
      (fo > c.cdp → cdEntry fp c b pos =
        .error (zie s!"bad local header offset: {reprS c.archive}" (some c.archive))) ∧
      (fo ≤ c.cdp → cdEntry fp c b pos = .ok (pos + ns + xl, s, entry s fs ds fo))) ∧
    (∀ nm ex s, fp.read pos ns = .ok nm → nm.length = ns → fp.read (pos + ns) xl = .ok ex →
      ex.length = xl → decodeName c.archive (fld b 8 2) nm = .ok s →
      (fs = MAX_UINT32 ∨ ds = MAX_UINT32 ∨ fo = MAX_UINT32) →
      (∀ e, zip64Extra c.archive fs ds fo (ex.length + 1) ex = .error e →
        cdEntry fp c b pos = .error e) ∧
      (∀ fs' ds' fo', zip64Extra c.archive fs ds fo (ex.length + 1) ex = .ok (fs', ds', fo') →
        (fo' > c.cdp → cdEntry fp c b pos =
          .error (zie s!"bad local header offset: {reprS c.archive}" (some c.archive))) ∧
        (fo' ≤ c.cdp → cdEntry fp c b pos = .ok (pos + ns + xl, s, entry s fs' ds' fo'))))

/-- `CdEntrySpec` of the mirrored body. -/
def CdEntryRules : Prop := CdEntrySpec cdEntry

theorem cdEntryRules_proven : CdEntryRules := by
  intro fp c b pos hb
  simp only
  have h8 := u16_46 b hb 8 (by omega)
  have h10 := u16_46 b hb 10 (by omega)
  have h12 := u16_46 b hb 12 (by omega)
  have h14 := u16_46 b hb 14 (by omega)
  have h16 := u32_46 b hb 16 (by omega)
  have h20 := u32_46 b hb 20 (by omega)
  have h24 := u32_46 b hb 24 (by omega)
  have h28 := u16_46 b hb 28 (by omega)
  have h30 := u16_46 b hb 30 (by omega)
  have h32 := u16_46 b hb 32 (by omega)
  have h42 := u32_46 b hb 42 (by omega)
  have hx : fld b 28 2 + fld b 30 2 + fld b 32 2 - fld b 28 2 = fld b 30 2 + fld b 32 2 := by omega
  refine ⟨fun e h => ?_, fun nm h hl => ?_, fun nm e h hl he => ?_, fun nm ex h hl he hel => ?_,
    fun nm ex e h hl he hel hd => ?_, fun nm ex s h hl he hel hd h1 h2 h3 => ⟨fun ho => ?_, fun ho => ?_⟩,
    fun nm ex s h hl he hel hd hm => ⟨fun e hz => ?_, fun fs' ds' fo' hz => ⟨fun ho => ?_, fun ho => ?_⟩⟩⟩
  all_goals try (rw [hel] at hz)
  · simp only [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_err]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, throw, throwThe, MonadExceptOf.throw]
  · simp only [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, wrapOS_err, ne_eq, not_true_eq_false, ite_false]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, throw, throwThe, MonadExceptOf.throw]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd, h1, h2, h3, ho, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure]
  · have : ¬ fld b 42 4 > c.cdp := by omega
    simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd, h1, h2, h3, this, pure, Except.pure]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd, hm, hz]
  · simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd, hm, hz, ho, throw, throwThe, MonadExceptOf.throw]
  · have : ¬ fo' > c.cdp := by omega
    simp [cdEntry, h8, h10, h12, h14, h16, h20, h24, h28, h30, h32, h42, hx, bind,
      Except.bind, h, wrapOS_ok, hl, he, hel, hd, hm, hz, this, pure, Except.pure]

/-! ### The zip64 extra field -/

/-- The zip64 lookup, `:455-491`, one step on non-empty `extra_data` (`tag` from bytes 0-2,
`size` from 2-4):
* fewer than 4 bytes (clause 1), or fewer than `4 + size` (clause 2): `can't read header extra`;
* `tag == 1`: when `len(extra_data) - 4` (all the data left, not `size`) is not a multiple of 8
  (clause 3) or holds more than 3 values (clause 4): `can't read header extra`; else the values
  are unpacked from offset 4 and assigned (clause 5);
* another tag: skip `4 + size` bytes (clause 6). -/
def Zip64ExtraSpec (zip64Extra : UStr → Nat → Nat → Nat → Nat → Bytes → PyE (Nat × Nat × Nat)) :
    Prop :=
  ∀ (a : UStr) (fs ds fo fuel : Nat) (ex : Bytes), ex ≠ [] →
    let tag := Pyc.fromLE (ex.take 2)
    let size := Pyc.fromLE (slice ex 2 4)
    (ex.length < 4 → zip64Extra a fs ds fo (fuel + 1) ex = .error (hdrErr a)) ∧
    (4 ≤ ex.length → ex.length < 4 + size → zip64Extra a fs ds fo (fuel + 1) ex = .error (hdrErr a)) ∧
    (4 + size ≤ ex.length → tag = 1 → (ex.length - 4) % 8 ≠ 0 →
      zip64Extra a fs ds fo (fuel + 1) ex = .error (hdrErr a)) ∧
    (4 + size ≤ ex.length → tag = 1 → (ex.length - 4) % 8 = 0 → (ex.length - 4) / 8 > 3 →
      zip64Extra a fs ds fo (fuel + 1) ex = .error (hdrErr a)) ∧
    (4 + size ≤ ex.length → tag = 1 → (ex.length - 4) % 8 = 0 → (ex.length - 4) / 8 ≤ 3 →
      zip64Extra a fs ds fo (fuel + 1) ex = take64 fs ds fo (unpackQ ((ex.length - 4) / 8) (ex.drop 4))) ∧
    (4 + size ≤ ex.length → tag ≠ 1 →
      zip64Extra a fs ds fo (fuel + 1) ex = zip64Extra a fs ds fo fuel (ex.drop (4 + size)))

/-- `Zip64ExtraSpec` of the mirrored body. -/
def Zip64ExtraRules : Prop := Zip64ExtraSpec zip64Extra

/-- The end of the zip64 lookup: the data runs out without the tag, the fields are unchanged
(clause 1, the `while ... else`). The assignment (`take64`, `:475-480`): each field equal to
`0xffffffff`, in the order file size, compressed size, offset, takes the next value (clause 2);
with fewer values than such fields `values.pop(0)` raises `IndexError('pop from empty list')`
(clause 3). -/
def Take64Spec (zip64Extra : UStr → Nat → Nat → Nat → Nat → Bytes → PyE (Nat × Nat × Nat)) (take64 : Nat → Nat → Nat → List Nat → PyE (Nat × Nat × Nat)) :
    Prop :=
  ∀ (a : UStr) (fs ds fo fuel : Nat) (vs : List Nat),
    zip64Extra a fs ds fo fuel [] = .ok (fs, ds, fo) ∧
    let k := (if fs = MAX_UINT32 then 1 else 0) + (if ds = MAX_UINT32 then 1 else 0) +
      (if fo = MAX_UINT32 then 1 else 0)
    let i1 := if fs = MAX_UINT32 then 1 else 0
    let i2 := i1 + (if ds = MAX_UINT32 then 1 else 0)
    (k ≤ vs.length → take64 fs ds fo vs = .ok (if fs = MAX_UINT32 then vs.getD 0 0 else fs,
      if ds = MAX_UINT32 then vs.getD i1 0 else ds, if fo = MAX_UINT32 then vs.getD i2 0 else fo)) ∧
    (vs.length < k → take64 fs ds fo vs = .error IndexErr)

/-- `Take64Spec` of the mirrored bodies. -/
def Take64Rules : Prop := Take64Spec zip64Extra take64

theorem zip64ExtraRules_proven : Zip64ExtraRules := by
  intro a fs ds fo fuel ex hne
  simp only
  have l2 : 4 ≤ ex.length → (ex.take 2).length = 2 := by
    intro h; simp [List.length_take]; omega
  have l24 : 4 ≤ ex.length → (slice ex 2 4).length = 2 := by
    intro h; rw [len_slice]; omega
  have u2 : 4 ≤ ex.length → Pyc.unpackUint16 (ex.take 2) = .ok (Pyc.fromLE (ex.take 2)) := by
    intro h; simp [Pyc.unpackUint16, Pyc.unpackUint, l2 h, pure, Except.pure]
  have u24 : 4 ≤ ex.length →
      Pyc.unpackUint16 (slice ex 2 4) = .ok (Pyc.fromLE (slice ex 2 4)) := by
    intro h; simp [Pyc.unpackUint16, Pyc.unpackUint, l24 h, pure, Except.pure]
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_,
    fun h1 h2 h3 h4 => ?_, fun h1 h2 => ?_⟩
  · simp [zip64Extra, hne, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have : ¬ ex.length < 4 := by omega
    simp [zip64Extra, hne, this, u2 h1, u24 h1, h2, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  all_goals
    have h4' : 4 ≤ ex.length := by omega
    have : ¬ ex.length < 4 := by omega
    have hs : ¬ ex.length < 4 + Pyc.fromLE (slice ex 2 4) := by omega
  · simp [zip64Extra, hne, this, u2 h4', u24 h4', hs, h2, h3, ZIP64_EXTRA_TAG, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  · simp [zip64Extra, hne, this, u2 h4', u24 h4', hs, h2, h3, h4, ZIP64_EXTRA_TAG, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]
  · have h5 : min ((ex.length - 4) / 8) 3 = (ex.length - 4) / 8 := by omega
    have h6 : ¬ (ex.length - 4) / 8 > 3 := by omega
    simp only [zip64Extra, hne, this, u2 h4', u24 h4', hs, h2, h3, h5, h6, ZIP64_EXTRA_TAG,
      bind, Except.bind, ite_false, ite_true, pure, Except.pure, ne_eq, not_true_eq_false]
  · simp [zip64Extra, hne, this, u2 h4', u24 h4', hs, h2, ZIP64_EXTRA_TAG, bind, Except.bind,
      pure, Except.pure]

theorem take64Rules_proven : Take64Rules := by
  intro a fs ds fo fuel vs
  refine ⟨by cases fuel <;> simp [zip64Extra], ?_⟩
  simp only
  constructor
  · intro hk
    by_cases h1 : fs = MAX_UINT32 <;> by_cases h2 : ds = MAX_UINT32 <;> by_cases h3 : fo = MAX_UINT32 <;>
      simp only [h1, h2, h3, ite_true, ite_false] at hk ⊢ <;>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;> simp at hk <;> (try omega) <;>
      simp [take64, pop0, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  · intro hk
    by_cases h1 : fs = MAX_UINT32 <;> by_cases h2 : ds = MAX_UINT32 <;> by_cases h3 : fo = MAX_UINT32 <;>
      simp only [h1, h2, h3, ite_true, ite_false] at hk ⊢ <;>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;> simp at hk <;> (try omega) <;>
      simp [take64, pop0, h1, h2, h3, bind, Except.bind, pure, Except.pure]

/-- The name decoding, `:429-442`: with flag bit 11 the strict UTF-8 decoding, its failure a
`ZipImportError` (clauses 1-2); without it, an ASCII name as is (clause 3), any other name
byte by byte through `cp437_table` (clause 4). The decoder agrees with UTF-8 on ASCII
(clause 5), rejects a lone continuation byte, an overlong two-byte form and a surrogate, and
decodes `é` (clause 6). -/
def DecodeNameSpec (decodeName : UStr → Nat → Bytes → PyE UStr) :
    Prop :=
  ∀ (a : UStr) (flags : Nat) (nm : Bytes),
    (∀ s, (flags / 0x800) % 2 = 1 → utf8Decode nm = some s → decodeName a flags nm = .ok s) ∧
    ((flags / 0x800) % 2 = 1 → utf8Decode nm = none →
      decodeName a flags nm = .error (zie s!"can't decode file name in Zip file: {reprS a}" (some a))) ∧
    ((flags / 0x800) % 2 = 0 → (∀ b ∈ nm, b < 128) → decodeName a flags nm = .ok nm) ∧
    ((flags / 0x800) % 2 = 0 → (∃ b ∈ nm, 128 ≤ b) → decodeName a flags nm = .ok (nm.map cp437)) ∧
    ((∀ b ∈ nm, b < 128) → utf8Decode nm = some nm) ∧
    (utf8Decode [0x80] = none ∧ utf8Decode [0xC0, 0x80] = none ∧ utf8Decode [0xED, 0xA0, 0x80] = none
      ∧ utf8Decode [0xC3, 0xA9] = some [0xE9])

/-- `DecodeNameSpec` of the mirrored body. -/
def DecodeNameRules : Prop := DecodeNameSpec decodeName

theorem decodeNameRules_proven : DecodeNameRules := by
  intro a flags nm
  refine ⟨fun s h hs => by simp [decodeName, h, hs], fun h hs => by simp [decodeName, h, hs],
    fun h hall => ?_, fun h hex => ?_, fun hall => ?_, by decide⟩
  · have h1 : (flags / 0x800) % 2 ≠ 1 := by omega
    have h2 : nm.all (· < 128) = true := by
      rw [List.all_eq_true]; intro b hb; simpa using hall b hb
    simp [decodeName, h1, h2]
  · have h1 : (flags / 0x800) % 2 ≠ 1 := by omega
    have h2 : nm.all (· < 128) = false := by
      obtain ⟨b, hb, hb2⟩ := hex
      rw [Bool.eq_false_iff]; intro hh; rw [List.all_eq_true] at hh
      have := hh b hb; simp at this; omega
    simp [decodeName, h1, h2]
  · induction nm with
    | nil => rfl
    | cons b bs ih =>
      have hb : b < 128 := hall b (by simp)
      have := ih (fun c hc => hall c (by simp [hc]))
      unfold utf8Decode
      simp [hb, this]

/-! ### Implicit directories -/

theorem lookup_cons' (x k : UStr) (v : Option Toc) (r : Files) :
    List.lookup x ((k, v) :: r) = if x = k then some v else List.lookup x r := by
  by_cases h : x = k
  · subst h; simp [List.lookup]
  · have : (x == k) = false := by simpa using h
    simp [List.lookup, this, h]

/-- `files[name] = v` leaves every other key's value alone. -/
theorem dget_dset_ne (k k' : UStr) (v : Option Toc) (f : Files) (h : k' ≠ k) :
    dget k' (dset k v f) = dget k' f := by
  induction f with
  | nil => simp [dget, dset, lookup_cons', h]
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    by_cases hk : k1 = k
    · subst hk; simp [dget, dset, lookup_cons', h]
    · simp only [dget] at ih ⊢
      simp only [dset, hk, ite_false, lookup_cons', ih]

theorem dget_dset_none (k : UStr) (f : Files) : dget k (dset k none f) = some none := by
  induction f with
  | nil => simp [dget, dset, lookup_cons']
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    by_cases hk : k1 = k
    · subst hk; simp [dget, dset, lookup_cons']
    · simp only [dget] at ih ⊢
      simp only [dset, hk, ite_false, lookup_cons', Ne.symm hk, ih]

theorem addParents_keeps (fuel : Nat) : ∀ (name : UStr) (f : Files) (k : UStr) (v : Option Toc),
    dget k f = some v → dget k (addParents fuel name f) = some v := by
  induction fuel with
  | zero => intro name f k v h; simpa [addParents]
  | succ n ih =>
    intro name f k v h
    simp only [addParents]
    split
    · exact h
    · rename_i i _
      split
      · exact h
      · rename_i hn
        apply ih
        have : k ≠ name.take (i + 1) := by
          intro hk; subst hk; simp_all
        rw [dget_dset_ne _ _ _ _ this]; exact h

theorem addParents_new (fuel : Nat) : ∀ (name : UStr) (f : Files) (k : UStr) (t : Toc),
    dget k (addParents fuel name f) = some (some t) → dget k f = some (some t) := by
  induction fuel with
  | zero => intro name f k t h; simpa [addParents] using h
  | succ n ih =>
    intro name f k t h
    simp only [addParents] at h
    split at h
    · exact h
    · rename_i i _
      split at h
      · exact h
      · have := ih _ _ k t h
        by_cases hk : k = name.take (i + 1)
        · subst hk; rw [dget_dset_none] at this; cases this
        · rwa [dget_dset_ne _ _ _ _ hk] at this

/-- `k` is a key of `files`. -/
abbrev mem (k : UStr) (f : Files) : Bool := (dget k f).isSome

/-- The parent directory one step of the `while` loop of `:511-517` computes from `name`:
`name[:i + 1]` with `i = name.rstrip('/').rfind('/')`, none when `i < 0`. -/
def parentDir (name : UStr) : Option UStr := (parentCut name).map (fun i => name.take (i + 1))

/-- `a` is reached from `n` by one or more steps of `parentDir`: the directories the loop
would add for `n` if none were present. -/
inductive IsAnc : UStr → UStr → Prop
  | parent {n p : UStr} : parentDir n = some p → IsAnc p n
  | up {a n q : UStr} : IsAnc a n → parentDir a = some q → IsAnc q n

theorem rfind_lt (c : Nat) : ∀ (s : UStr) (i : Nat), rfind c s = some i → i < s.length ∧ s[i]? = some c
  | [], i, h => by simp [rfind] at h
  | x :: xs, i, h => by
    simp only [rfind] at h
    cases hr : rfind c xs with
    | some j =>
      rw [hr] at h; simp at h; subst h
      have := rfind_lt c xs j hr
      simp only [List.length_cons, List.getElem?_cons_succ]
      exact ⟨by omega, this.2⟩
    | none =>
      rw [hr] at h; simp at h; obtain ⟨hx, rfl⟩ := h
      simp [hx]

theorem head_dropWhile (p : Nat → Bool) : ∀ (l : List Nat) (y : Nat),
    (l.dropWhile p).head? = some y → p y = false
  | [], y, h => by simp at h
  | x :: xs, y, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact head_dropWhile p xs y h
    · simp at h; subst h; simp_all

theorem length_dropWhile_le (p : Nat → Bool) : ∀ (l : List Nat), (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    simp only [List.dropWhile_cons]
    split
    · have := length_dropWhile_le p xs; simp; omega
    · simp

/-- Each step of the loop shortens the name, so `len(name) + 1` steps suffice. -/
theorem parentDir_shorter (c p : UStr) (h : parentDir c = some p) : p.length < c.length := by
  simp only [parentDir, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp only [parentCut] at hi
  have ⟨hlt, hget⟩ := rfind_lt _ _ _ hi
  have hle : (rstripSep c).length ≤ c.length := by
    have := length_dropWhile_le (· == SEP) c.reverse
    simpa [rstripSep] using this
  have hne : i + 1 ≠ (rstripSep c).length := by
    intro he
    have hl : (rstripSep c).getLast? = some SEP := by
      rw [List.getLast?_eq_getElem?, ← he]; simpa using hget
    have hh : ((c.reverse).dropWhile (· == SEP)).head? = some SEP := by
      rw [← hl]; simp [rstripSep, List.getLast?_reverse]
    have := head_dropWhile _ _ _ hh
    simp at this
  simp only [List.length_take]
  omega

theorem mem_dset_none (k p : UStr) (f : Files) : mem k (dset p none f) = (k == p || mem k f) := by
  by_cases hk : k = p
  · subst hk; simp [mem, dget_dset_none]
  · simp [mem, dget_dset_ne _ _ _ _ hk, hk]

theorem mem_of_key (f : Files) : ∀ k, k ∈ f.map (·.1) → mem k f = true := by
  induction f with
  | nil => simp
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    intro k hk
    simp only [mem, dget, lookup_cons']
    by_cases h : k = k1
    · simp [h]
    · simp only [h, ite_false]
      simp only [List.map_cons, List.mem_cons, h, false_or] at hk
      exact ih k hk

theorem key_of_mem (f : Files) : ∀ k, mem k f = true → k ∈ f.map (·.1) := by
  induction f with
  | nil => simp [mem, dget]
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    intro k hk
    simp only [mem, dget, lookup_cons'] at hk
    by_cases h : k = k1
    · simp [h]
    · simp only [h, ite_false] at hk
      simp [ih k hk]

theorem addParents_mono (fuel : Nat) (name : UStr) (f : Files) (k : UStr) (h : mem k f = true) :
    mem k (addParents fuel name f) = true := by
  simp only [mem, Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨v, addParents_keeps _ _ _ _ _ hv⟩

/-- One name `n` of the `for` loop: started at `c` (the name itself or a directory just added
above it), with enough fuel, the loop keeps every added key an ancestor of a listed name and
leaves every key it is responsible for with its parent present. -/
theorem addParents_closes (f0 : Files) (D : List UStr) (n : UStr) (hn : mem n f0 = true) :
    ∀ (fuel : Nat) (c : UStr) (f : Files), c.length < fuel → mem c f = true →
    (c = n ∨ IsAnc c n) →
    (∀ k, mem k f = true → mem k f0 = true ∨ ∃ m, mem m f0 = true ∧ IsAnc k m) →
    (∀ k, mem k f = true → (k ∈ D ∨ mem k f0 = false ∨ k = n) → k ≠ c →
      ∀ p, parentDir k = some p → mem p f = true) →
    (∀ k, mem k (addParents fuel c f) = true → mem k f0 = true ∨ ∃ m, mem m f0 = true ∧ IsAnc k m) ∧
    (∀ k, mem k (addParents fuel c f) = true → (k ∈ D ∨ mem k f0 = false ∨ k = n) →
      ∀ p, parentDir k = some p → mem p (addParents fuel c f) = true) := by
  intro fuel
  induction fuel with
  | zero => intro c f h; omega
  | succ m ih =>
    intro c f hlen hc hanc hsound hcl
    simp only [addParents]
    cases hpc : parentCut c with
    | none =>
      refine ⟨hsound, fun k hk hD p hp => ?_⟩
      by_cases hkc : k = c
      · subst hkc; simp [parentDir, hpc] at hp
      · exact hcl k hk hD hkc p hp
    | some i =>
      have hpar : parentDir c = some (c.take (i + 1)) := by simp [parentDir, hpc]
      simp only
      split
      · rename_i hin
        refine ⟨hsound, fun k hk hD p hp => ?_⟩
        by_cases hkc : k = c
        · subst hkc; rw [hpar] at hp; cases hp; simpa [mem] using hin
        · exact hcl k hk hD hkc p hp
      · rename_i hnot
        have hshort := parentDir_shorter _ _ hpar
        have hpanc : IsAnc (c.take (i + 1)) n := by
          rcases hanc with h | h
          · subst h; exact .parent hpar
          · exact .up h hpar
        apply ih
        · omega
        · simp [mem_dset_none]
        · exact Or.inr hpanc
        · intro k hk
          rw [mem_dset_none] at hk
          by_cases hkp : k = c.take (i + 1)
          · exact Or.inr ⟨n, hn, hkp ▸ hpanc⟩
          · simp [hkp] at hk; exact hsound k hk
        · intro k hk hD hkp p hp
          rw [mem_dset_none] at hk
          simp [hkp] at hk
          rw [mem_dset_none]
          by_cases hkc : k = c
          · subst hkc; rw [hpar] at hp; cases hp; simp
          · simp [hcl k hk hD hkc p hp]

theorem implicitDirs_fold (f0 : Files) : ∀ (ks : List UStr) (D : List UStr) (f : Files),
    (∀ k, k ∈ ks → mem k f0 = true) →
    (∀ k, mem k f0 = true → mem k f = true) →
    (∀ k, mem k f = true → mem k f0 = true ∨ ∃ m, mem m f0 = true ∧ IsAnc k m) →
    (∀ k, mem k f = true → (k ∈ D ∨ mem k f0 = false) → ∀ p, parentDir k = some p → mem p f = true) →
    (∀ k, mem k f0 = true → mem k (ks.foldl (fun f name => addParents (name.length + 1) name f) f) = true) ∧
    (∀ k, mem k (ks.foldl (fun f name => addParents (name.length + 1) name f) f) = true →
      mem k f0 = true ∨ ∃ m, mem m f0 = true ∧ IsAnc k m) ∧
    (∀ k, mem k (ks.foldl (fun f name => addParents (name.length + 1) name f) f) = true →
      (k ∈ D ∨ k ∈ ks ∨ mem k f0 = false) → ∀ p, parentDir k = some p →
      mem p (ks.foldl (fun f name => addParents (name.length + 1) name f) f) = true)
  | [], D, f, _, hk, hs, hc => by
    refine ⟨hk, hs, fun k h hD => hc k h (by simpa using hD)⟩
  | n :: ks, D, f, hks, hk, hs, hc => by
    have hn := hks n (by simp)
    have hf := hk n hn
    have step := addParents_closes f0 D n hn (n.length + 1) n f (by omega) hf (Or.inl rfl) hs
      (fun k h hD hkn p hp => hc k h (by
        rcases hD with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hkn) p hp)
    have := implicitDirs_fold f0 ks (n :: D) (addParents (n.length + 1) n f)
      (fun k h => hks k (by simp [h])) (fun k h => addParents_mono _ _ _ _ (hk k h)) step.1
      (fun k h hD p hp => step.2 k h (by
        rcases hD with h | h
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        · exact Or.inr (Or.inl h)) p hp)
    simp only [List.foldl_cons]
    refine ⟨this.1, this.2.1, fun k h hD p hp => this.2.2 k h ?_ p hp⟩
    simp only [List.mem_cons] at hD ⊢
    rcases hD with h | (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The implicit directories, `:508-519`, for every `files` dict: an entry the archive listed
keeps its value (clause 1); every entry the loop adds is `None` (clause 2); and the keys after
the loop are exactly the listed names and every directory reached from a listed name by
repeating `name[:name.rstrip('/').rfind('/') + 1]` (clause 3), so every parent directory of
every entry is added, and nothing else, whatever the order of the names and wherever the inner
loop stops early at a key already present. The loop body for one name: no parent cut (4), a
parent already present (5), or the parent added as `None` and the loop going on from it (6).
Wrong functions: adding no parent directories, or only the immediate parent, fails clause 3
for `a/b/c`; adding `a/b` without the slash fails clause 3; adding a `Toc` fails clause 2. -/
def ImplicitDirsSpec (implicitDirs : Files → Files) (addParents : Nat → UStr → Files → Files) :
    Prop :=
  (∀ (f : Files) (k : UStr) (v : Option Toc), dget k f = some v → dget k (implicitDirs f) = some v) ∧
  (∀ (f : Files) (k : UStr) (t : Toc), dget k (implicitDirs f) = some (some t) → dget k f = some (some t)) ∧
  (∀ (f : Files) (k : UStr), mem k (implicitDirs f) = true ↔
    (mem k f = true ∨ ∃ n, mem n f = true ∧ IsAnc k n)) ∧
  (∀ fuel name f, parentCut name = none → addParents (fuel + 1) name f = f) ∧
  (∀ fuel name f i, parentCut name = some i → (dget (name.take (i + 1)) f).isSome →
    addParents (fuel + 1) name f = f) ∧
  (∀ fuel name f i, parentCut name = some i → dget (name.take (i + 1)) f = none →
    addParents (fuel + 1) name f = addParents fuel (name.take (i + 1)) (dset (name.take (i + 1)) none f))

/-- `ImplicitDirsSpec` of the mirrored bodies. -/
def ImplicitDirsRules : Prop := ImplicitDirsSpec implicitDirs addParents

theorem implicitDirs_keys (f : Files) (k : UStr) : mem k (implicitDirs f) = true ↔
    (mem k f = true ∨ ∃ n, mem n f = true ∧ IsAnc k n) := by
  have H := implicitDirs_fold f (f.map (·.1)) [] f (mem_of_key f) (fun _ h => h)
    (fun k h => Or.inl h) (fun k h hD => by simp_all)
  have hcl : ∀ k, mem k (implicitDirs f) = true → ∀ p, parentDir k = some p →
      mem p (implicitDirs f) = true := by
    intro k hk p hp
    apply H.2.2 k hk _ p hp
    cases hm : mem k f
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (key_of_mem f k hm))
  constructor
  · exact H.2.1 k
  · rintro (h | ⟨n, hn, ha⟩)
    · exact H.1 k h
    · induction ha with
      | parent hp => exact hcl _ (H.1 _ hn) _ hp
      | up _ hq ih => exact hcl _ (ih hn) _ hq

theorem implicitDirsRules_proven : ImplicitDirsRules := by
  refine ⟨fun f k v h => ?_, fun f k t h => ?_, implicitDirs_keys, fun fuel name f h => by simp [addParents, h],
    fun fuel name f i h hs => by simp [addParents, h, hs],
    fun fuel name f i h hs => by simp [addParents, h, hs]⟩
  · unfold implicitDirs
    generalize f.map (·.1) = ks
    induction ks generalizing f with
    | nil => exact h
    | cons k1 ks ih => exact ih _ (addParents_keeps _ _ _ _ _ h)
  · unfold implicitDirs at h
    revert h
    generalize f.map (·.1) = ks
    induction ks generalizing f with
    | nil => exact id
    | cons k1 ks ih => intro h; exact addParents_new _ _ _ _ _ (ih _ h)

end PyLean.ImportSys.Zip
