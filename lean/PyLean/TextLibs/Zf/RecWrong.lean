import PyLean.TextLibs.Zf.OneLaw
import PyLean.TextLibs.Zf.InfoWrong

/-! Functions that the statements about the end record, the old encryption and the objects for compressing refute. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

theorem fst_ne {α β : Type} {r : α × β} {a : α} {b : β} (h : r = (a, b)) (hn : r.1 ≠ a) : False := hn (by rw [h])
instance (p : Plain) : Decidable p.ok := inferInstanceAs (Decidable (_ ∧ _))
instance (p : Big) : Decidable p.ok := inferInstanceAs (Decidable (_ ∧ _))
/-- An end record for an empty archive, with a comment -/
def er (total size offset : Nat) (c : B) : B := (Plain.bytes ⟨0, 0, total, total, size, offset⟩ c.length) ++ c
def bg (size offset : Nat) (disk : Nat := 0) : B := Big.bytes ⟨45, 45, disk, disk, 1, 1, size, offset⟩
def e0 : End := ⟨[], 0, 0, 0, 0, 0, 0, 0, [], 0⟩
abbrev fm := mem false
/-- A file with 64-bit records behind one byte in front and two bytes of a directory -/
def f64 (x : B) : B := x ++ [1, 2] ++ bg 2 0 ++ locator 2
/-- The locator is not looked for; the place is that of the old record; an exception gives the old record; the length of the comment is lost; the record is only looked for where the locator says. -/
theorem end64_wrong : ¬Only (End64Steps fm) (fun a => pure a.2) ∧ ¬Only (End64Steps fm) (fun a => do let e ← endRec64 fm a.1 a.2; return { e with loc := a.1 }) ∧
    ¬Only (End64Steps fm) (fun a => tryX (endRec64 fm a.1 a.2) fun _ => some (pure a.2)) ∧ ¬Only (End64Steps fm) (fun a => do let e ← endRec64 fm a.1 a.2; return { e with clen := 0 }) ∧
    ¬Only (End64Steps fm) (fun a => endRec64 { fm with read := fun n s => if s.pos = 3 then (.ok [], s) else fm.read n s } a.1 a.2) :=
  ⟨bad end64_only fm, (78, e0), ⟨f64 [], 0⟩, bad end64_only fm, (79, e0), ⟨f64 [9], 0⟩, bad end64_only fm, (20, e0), ⟨oddFile, 0⟩, bad end64_only fm, (78, { e0 with clen := 5 }), ⟨f64 [], 0⟩, bad end64_only fm, (79, e0), ⟨f64 [9], 0⟩⟩
/-- Only a record without a comment; the length is that of the comment that is there; a byte is added to the comment; the place is always 0; bytes behind the comment are refused. -/
theorem rec_wrong : ¬Only (RecSteps fm) (fun _ => do let r ← endRecData fm; return r.filter fun e => decide (e.comment = [])) ∧
    ¬Only (RecSteps fm) (fun _ => do let r ← endRecData fm; return r.map fun e => { e with clen := e.comment.length }) ∧
    ¬Only (RecSteps fm) (fun _ => do let r ← endRecData fm; return r.map fun e => { e with comment := e.comment ++ [0] }) ∧ ¬Only (RecSteps fm) (fun _ => do let r ← endRecData fm; return r.map fun e => { e with loc := 0 }) ∧
    ¬Only (RecSteps fm) (fun _ => do let s ← endRecData fm; let n ← fm.tell; return s.filter fun e => decide (e.loc + 22 + e.clen = n)) :=
  ⟨bad rec_only fm, (), ⟨er 0 0 0 [7], 0⟩, bad rec_only fm, (), ⟨Plain.bytes ⟨0, 0, 0, 0, 0, 0⟩ 3 ++ [1], 0⟩, bad rec_only fm, (), ⟨er 0 0 0 [7], 0⟩, bad rec_only fm, (), ⟨[1] ++ er 0 0 0 [], 0⟩, bad rec_only fm, (), ⟨er 0 0 0 [7] ++ [1], 0⟩⟩
/-- The law refutes a search that knows only records without a comment, and one that says the record is at the start. -/
theorem found_wrong : ¬FoundLaw (fun W => do let r ← endRecData W; return r.filter fun e => decide (e.comment = [])) ∧ ¬FoundLaw (fun W => do let r ← endRecData W; return r.map fun e => { e with loc := 0 }) := by
  constructor
  · intro h
    obtain ⟨q, h⟩ := h false [] [7] ⟨0, 0, 0, 0, 0, 0⟩ 0 (by decide) (by decide) (by
      intro j hj
      by_cases h : j < 23
      · exact (by decide : ∀ j < 23, 0 < j → ((Plain.bytes ⟨0, 0, 0, 0, 0, 0⟩ 1 ++ [7] : B).drop j).take 4 ≠ sigEnd) j h hj
      · rw [List.drop_eq_nil_of_le (by rw [List.length_append, plain_length]; simp; omega)]; decide) (.inl (by decide))
    exact fst_ne h (by decide +kernel)
  · intro h
    obtain ⟨q, h⟩ := h false [1] [] ⟨0, 0, 0, 0, 0, 0⟩ 0 (by decide) (by decide) (by
      intro j hj
      by_cases h : j < 22
      · exact (by decide : ∀ j < 22, 0 < j → ((Plain.bytes ⟨0, 0, 0, 0, 0, 0⟩ 0 ++ [] : B).drop j).take 4 ≠ sigEnd) j h hj
      · rw [List.drop_eq_nil_of_le (by rw [List.length_append, plain_length]; simp; omega)]; decide) (.inl (by decide))
    exact fst_ne h (by decide +kernel)
/-- The second law refutes a number of members that is cut to 16 bits. -/
theorem found64_wrong : ¬Found64Law (fun W => do let r ← endRecData W; return r.map fun e => { e with total := min e.total 65535 }) := by
  intro h
  obtain ⟨q, h⟩ := h false [] [] [] ⟨45, 45, 0, 0, 65536, 65536, 0, 0⟩ ⟨0, 0, 0, 65535, 0, 0⟩ 0 (by decide) (by decide) rfl (by decide) (by decide) (by
    intro j hj
    by_cases h : j < 22
    · exact (by decide : ∀ j < 22, 0 < j → ((Plain.bytes ⟨0, 0, 0, 65535, 0, 0⟩ 0 ++ [] : B).drop j).take 4 ≠ sigEnd) j h hj
    · rw [List.drop_eq_nil_of_le (by rw [List.length_append, plain_length]; simp; omega)]; decide) (.inl rfl)
  exact fst_ne h (by decide +kernel)
def pr (t : T) (l : List Int) : M Lg Unit := fun s => (.ok (), s ++ [("print", t ++ l.map Int.toNat)])
/-- The place itself for the difference; always printed; printed from 2 on; the parts are swapped. -/
theorem prep_wrong : ¬Only (PrepSteps pr) (fun a => do let r ← handlePrepended pr a.1 a.2; return (r.1, a.1.loc)) ∧ ¬Only (PrepSteps pr) (fun a => handlePrepended pr a.1 3) ∧ ¬Only (PrepSteps pr) (fun a => handlePrepended pr a.1 (a.2 + 1)) ∧
    ¬Only (PrepSteps pr) (fun a => do let r ← handlePrepended pr a.1 a.2; return (r.2, r.1)) :=
  ⟨bad prep_only pr, ({ e0 with loc := 9, size := 2 }, 0), [], bad prep_only pr, (e0, 0), [], bad prep_only pr, (e0, 2), [], bad prep_only pr, ({ e0 with loc := 9 }, 0), []⟩
def np (_ : T) (_ : List Int) : M Mem Unit := pure ()
def dir (n : Nat) : B := sigCentral ++ List.replicate n 0
/-- True for any end record; an empty archive is not one; the directory is not looked at; a ValueError is caught too. -/
theorem check_wrong : ¬Only (CheckSteps fm) (fun _ => do let r ← endRecData fm; return r.isSome) ∧ ¬Only (CheckSteps fm) (fun _ => do let r ← endRecData fm; let b ← checkZip np fm; return b && decide (r.map (·.total) ≠ some 0)) ∧
    ¬Only (CheckSteps fm) (fun _ => do match ← endRecData fm with | none => return false | some e => return decide (e.disk = e.start)) ∧ ¬Only (CheckSteps fm) (fun _ => tryX (checkZip np fm) fun _ => some (pure false)) :=
  ⟨bad check_only np fm, (), ⟨er 1 46 0 [], 0⟩, bad check_only np fm, (), ⟨er 0 0 0 [], 0⟩, bad check_only np fm, (), ⟨List.replicate 46 0 ++ er 1 46 0 [], 0⟩, bad check_only np fm, (), ⟨er 1 46 0 [], 0⟩⟩
def fileArg : ZipArg Mem := { memArg true with hasRead := fun s => (.ok false, s), close := fun s => (.ok (), ⟨[], 0⟩) }
/-- The place is not put back; it is always the start; every exception is caught; a file that was opened is not closed. -/
theorem is_wrong : ¬Only (IsSteps np (memArg false)) (fun _ => checkZip np fm) ∧ ¬Only (IsSteps np (memArg false)) (fun _ => do let r ← isZipfile np (memArg false); fm.seek 0 none; return r) ∧
    ¬Only (IsSteps np (memArg false)) (fun _ => tryX (isZipfile np (memArg false)) fun _ => some (pure false)) ∧ ¬Only (IsSteps np fileArg) (fun _ => isZipfile np { fileArg with close := pure () }) :=
  ⟨bad is_only np (memArg false), (), ⟨er 0 0 0 [], 3⟩, bad is_only np (memArg false), (), ⟨er 0 0 0 [], 3⟩, bad is_only np (memArg false), (), ⟨er 1 46 0 [], 0⟩, bad is_only np fileArg, (), ⟨er 0 0 0 [], 3⟩⟩

/-! ### Encryption -/

/-- Seven divisions; eight bits lost without the polynomial; the lowest bit turned. -/
theorem genCrc_wrong : ¬GenCrcSpec (crcBits 7) ∧ ¬GenCrcSpec (fun c => c / 256) ∧ ¬GenCrcSpec (fun c => genCrc c ^^^ 1) := ⟨fun h => no h 1, fun h => no h 1, fun h => no h 1⟩
/-- The byte is not used; the crc is not moved; the table of the wrong place. -/
theorem table_wrong : ¬TableLaw (fun t _ c => crcByte t 0 c) ∧ ¬TableLaw (fun t ch c => t.getD ((c ^^^ ch) % 256) 0) ∧ ¬TableLaw (fun t ch c => (c / 256) ^^^ t.getD ch 0) :=
  ⟨fun h => no h 1 0 (by decide), fun h => no h 0 256 (by decide), fun h => no h 0 1 (by decide)⟩
/-- The password is not used; the global stays None; the keys go on with the encrypted byte; the keys stay from call to call; the last byte of the password is not used. -/
theorem decrypter_wrong : ¬DecrypterSpec (fun g _ => newDecrypter g []) decrypt ∧ ¬DecrypterSpec (fun g p => ((newDecrypter g p).1, g)) decrypt ∧ ¬DecrypterSpec newDecrypter (fun t k d => ((decrypt t k d).1, d.foldl nextKeys k)) ∧
    ¬DecrypterSpec newDecrypter (fun t k d => ((decrypt t k d).1, k)) ∧ ¬DecrypterSpec (fun g p => newDecrypter g p.dropLast) decrypt :=
  ⟨fun h => no h.1 [97] (by decide) none (.inl rfl), fun h => no h.1 [97] (by decide) none (.inl rfl), fun h => no (h.2 startKeys).2 1 [] (by decide), fun h => no (h.2 startKeys).2 1 [] (by decide), fun h => no h.1 [97] (by decide) none (.inl rfl)⟩
/-- The law refutes a decrypter that forgets its keys between two calls. -/
theorem crypt_wrong : ¬CryptLaw newDecrypter (fun t k d => ((decrypt t k d).1, k)) := fun h =>
  no h [97] [1, 2] [(encrypt ([97].foldl nextKeys startKeys) [1, 2]).take 1, (encrypt ([97].foldl nextKeys startKeys) [1, 2]).drop 1] (by decide) (by decide) (by decide +kernel)

/-! ### Methods -/

def made (fail : Bool) (a : Make) : M (List Make) Nat := fun s => (if fail = true then .error (.valueError "bad level") else .ok s.length, s ++ [a])
/-- Anything is supported; only the module of zlib is looked at; the exception for a method that nobody knows is a RuntimeError; bzip2 needs zlib. -/
theorem checkComp_wrong : ¬CheckCompSpec (fun _ _ => .ok ()) ∧ ¬CheckCompSpec (fun m => checkCompression { zlib := m.zlib }) ∧ ¬CheckCompSpec (fun m c => if c ∈ [0, 8, 12, 14, 93] then checkCompression m c else .error (.named "RuntimeError" "That compression method is not supported")) ∧
    ¬CheckCompSpec (fun m c => if c = 12 ∧ m.zlib = false then .error (missing "zlib") else checkCompression m c) :=
  ⟨fun h => no (h {}).2.2.2.2.2 1 (by decide), fun h => no (h { lzma := false }).2.2.2.1, fun h => no (h {}).2.2.2.2.2 1 (by decide), fun h => no (h { zlib := false }).2.2.1⟩
/-- The level is not passed on; the header of zlib is written; a method that nobody knows raises; the level 0 counts as none. -/
theorem compressor_wrong : ¬CompressorSpec (U := List Make) (O := Nat) (fun m k c _ => getCompressor m k c none) ∧ ¬CompressorSpec (U := List Make) (O := Nat) (fun m k c l => getCompressor m (fun a => k (match a with | .compressobj l _ => .compressobj l 15 | a => a)) c l) ∧
    ¬CompressorSpec (U := List Make) (O := Nat) (fun m k c l => do Wv.lift (checkCompression m c); getCompressor m k c l) ∧ ¬CompressorSpec (U := List Make) (O := Nat) (fun m k c l => getCompressor m k c (l.filter (· ≠ 0))) :=
  ⟨fun h => no (h {} (made false) (some 5)).1 rfl [], fun h => no (h {} (made false) (some 5)).1 rfl [], fun h => no (h {} (made false) none).2.2.2.2.2.2.2 1 (by decide) [], fun h => no (h {} (made false) (some 0)).1 rfl []⟩
/-- The check is left out; bzip2 for LZMA; a stored member gets an object; the window has no sign. -/
theorem decompressor_wrong : ¬DecompressorSpec (U := List Make) (O := Nat) (fun n _ k c => getDecompressor n {} k c) ∧ ¬DecompressorSpec (U := List Make) (O := Nat) (fun n m k c => getDecompressor n m k (if c = 14 then 12 else c)) ∧
    ¬DecompressorSpec (U := List Make) (O := Nat) (fun n m k c => getDecompressor n m k (if c = 0 then 8 else c)) ∧ ¬DecompressorSpec (U := List Make) (O := Nat) (fun n m k c => getDecompressor n m (fun a => k (match a with | .decompressobj _ => .decompressobj 15 | a => a)) c) :=
  ⟨fun h => no (h [] { bz2 := false } (made false) 12).1 _ rfl [], fun h => no (h [] {} (made false) 14).2 rfl [], fun h => no (h [] {} (made false) 0).2 rfl [], fun h => no (h [] {} (made false) 8).2 rfl []⟩
theorem lzInit_wrong : ¬LzInitSpec (U := Unit) (O := Unit) (pure ()) := fun h => no h (some ()) ()
abbrev tp := tape [1, 2]
abbrev Tp := List B × B
/-- The compressor is not kept; the length has one byte; the version is 9.5; the length of the whole header. -/
theorem start_wrong : ¬Only (StartSteps tp) (fun _ => do let r ← lzStart tp; set_ fun _ => none; return r) ∧ ¬Only (StartSteps tp) (fun _ => do let r ← lzStart tp; return (r.1.take 3 ++ r.1.drop 4, r.2)) ∧
    ¬Only (StartSteps tp) (fun _ => do let r ← lzStart tp; return ([9, 5] ++ r.1.drop 2, r.2)) ∧ ¬Only (StartSteps tp) (fun _ => do let r ← lzStart tp; return ([9, 4, 6, 0] ++ r.1.drop 4, r.2)) :=
  ⟨bad start_only tp, (), (none, [], []), bad start_only tp, (), (none, [], []), bad start_only tp, (), (none, [], []), bad start_only tp, (), (none, [], [])⟩
/-- No header; the header each time; the data after the first call is dropped; the other method is called. -/
theorem compress_wrong : ¬Only (OutSteps tp fun o => tp.compress o [7]) (fun _ => do let _ ← lzStart tp; low (tp.compress () [7])) ∧ ¬Only (OutSteps tp fun o => tp.compress o [7]) (fun _ => do set_ fun _ => none; lzCompress tp [7]) ∧
    ¬Only (OutSteps tp fun o => tp.compress o [7]) (fun _ => do let a ← lzCompress tp [7]; return a.take 6) ∧ ¬Only (OutSteps tp fun o => tp.compress o [7]) (fun _ => lzFlush tp) :=
  ⟨bad compress_only tp [7], (), (none, [], []), bad compress_only tp [7], (), (some (), [], []), bad compress_only tp [7], (), (none, [], []), bad compress_only tp [7], (), (some (), [], [])⟩
/-- An empty text without a compressor; the header each time; the compressor is dropped after it. -/
theorem flush_wrong : ¬Only (OutSteps tp tp.flush) (fun _ => do match ← self_ with | none => return [] | some o => low (tp.flush o)) ∧ ¬Only (OutSteps tp tp.flush) (fun _ => do set_ fun _ => none; lzFlush tp) ∧
    ¬Only (OutSteps tp tp.flush) (fun _ => do let r ← lzFlush tp; set_ fun _ => none; return r) :=
  ⟨bad flush_only tp, (), (none, [], []), bad flush_only tp, (), (some (), [], []), bad flush_only tp, (), (none, [], [])⟩
theorem decInit_wrong : ¬DecInitSpec (U := Unit) (O := Unit) (set_ fun d => { d with obj := none, rest := some [] }) := fun h => no congrArg (fun r => r.2.1.eof) (h ⟨none, none, true⟩ ())
/-- Always; never without a decompressor; the answer is turned round. -/
theorem needs_wrong : ¬NeedsSpec { tp with needsInput := fun _ u => (.ok false, u) } (pure true : M (Dec Unit × Tp) Bool) ∧ ¬NeedsSpec tp (do match (← self_).obj with | none => return false | some o => low (tp.needsInput o)) ∧ ¬NeedsSpec tp (do return !(← decNeeds tp)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact no congrArg Prod.fst (h.2 ⟨some (), none, false⟩ () ([], []) rfl)
  · exact no congrArg Prod.fst (h.1 ⟨none, none, false⟩ ([], []) rfl)
  · exact no congrArg Prod.fst (h.1 ⟨none, none, false⟩ ([], []) rfl)
def lzFile : B := [9, 4, 2, 0, 1, 2, 7]
instance : DecidableEq (Dec Unit) := fun ⟨a, b, c⟩ ⟨x, y, z⟩ => if h : a = x ∧ b = y ∧ c = z then .isTrue (by rw [h.1, h.2.1, h.2.2]) else .isFalse fun e => by injection e with e1 e2 e3; exact h ⟨e1, e2, e3⟩
/-- A decoder with a limit, at its end after each call -/
def lim : Lzma Tp Unit B := { tp with decompress := fun _ d m u => (.ok (d.take m.toNat), (u.1, u.2 ++ d)), eof := fun _ u => (.ok true, u) }
/-- The bytes that came before are lost; `eof` is not kept; the limit is not passed on; a header without a byte after it is enough. -/
theorem dec_wrong : ¬Only (DecSteps lim) (fun a => do set_ fun d => { d with rest := d.rest.map fun _ => [] }; decDecompress lim a.1 a.2) ∧ ¬Only (DecSteps lim) (fun a => do let r ← decDecompress lim a.1 a.2; set_ fun d => { d with eof := false }; return r) ∧
    ¬Only (DecSteps lim) (fun a => decDecompress lim a.1 1000) ∧ ¬Only (DecSteps lim) (fun a => do let d ← self_; if d.obj = none ∧ d.rest = some [] ∧ a.1.length = 6 then do let _ ← low (lim.decomp [1, 2]); set_ fun d => { d with obj := some (), rest := none }; return [] else decDecompress lim a.1 a.2) :=
  ⟨bad dec_only lim, (lzFile.drop 3, 5), (⟨none, some (lzFile.take 3), false⟩, [], []), bad dec_only lim, (lzFile, 5), (⟨none, some [], false⟩, [], []), bad dec_only lim, (lzFile ++ [8, 9], 1), (⟨none, some [], false⟩, [], []),
    bad dec_only lim, (lzFile.take 6, 5), (⟨none, some [], false⟩, [], [])⟩

/-! ### Laws -/

/-- The law of dates refutes seconds that are not halved, and years from 1970. -/
theorem date_wrong : ¬DateLaw (fun d => dosStamp (d.map fun x => if x = 58 then 116 else x)) ∧ ¬DateLaw (fun d => (dosStamp d).map fun p => (p.1 + 512, p.2)) := by
  constructor
  · intro h
    obtain ⟨D, T', e, _, _, u⟩ := h 1980 1 1 0 0 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e' : (Except.ok (33, 58) : Py (Int × Int)) = .ok ((D : Int), (T' : Int)) := (by decide +kernel : (Except.ok (33, 58) : Py (Int × Int)) = _).trans e
    injection e' with e'; injection e' with e1 e2
    obtain rfl : D = 33 := by omega
    obtain rfl : T' = 58 := by omega
    exact absurd u (by decide)
  · intro h
    obtain ⟨D, T', e, _, _, u⟩ := h 1980 1 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e' : (Except.ok (545, 0) : Py (Int × Int)) = .ok ((D : Int), (T' : Int)) := (by decide +kernel : (Except.ok (545, 0) : Py (Int × Int)) = _).trans e
    injection e' with e'; injection e' with e1 e2
    obtain rfl : D = 545 := by omega
    obtain rfl : T' = 0 := by omega
    exact absurd u (by decide)
/-- The law of LZMA refutes a decompressor that loses the bytes of a header that comes in two pieces. -/
theorem lzma_wrong : ¬LzmaLaw lzCompress lzFlush (fun W x => do set_ fun d => { d with rest := d.rest.map fun _ => [] }; decDecompress W x (-1)) := by
  intro h
  obtain ⟨z, s, e, h⟩ := h [] [[7]] [[9, 4], [0, 0, 7]] (by decide) (by decide)
  have e' : (Except.ok [9, 4, 0, 0, 7] : Py B) = .ok z := (by decide +kernel : (Except.ok [9, 4, 0, 0, 7] : Py B) = _).trans (congrArg Prod.fst e)
  injection e' with e'; subst e'
  obtain ⟨d, h⟩ := h (by decide)
  exact fst_ne h (by decide +kernel)
end PyLean.TextLibs.Zf
