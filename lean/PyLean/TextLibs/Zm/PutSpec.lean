import PyLean.TextLibs.Zm.ReadSpec

/-! What `_writecheck`, `_open_to_write`, `open`, `writestr`, `mkdir` and `write` do (Lib/zipfile/__init__.py:1718-1734, 1829-1869, 1977-2108), step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-- What an archive without 64-bit records refuses, in this order: a 65536th entry, a size, and a place above 2^31-1. -/
def RoomSteps (i : Info) (s : Zip × U) (R : ZR U Unit) : Prop :=
  if s.1.allow64 = true then Ret R () s
  else if s.1.files.length ≥ 65535 then Err R (.named "LargeZipFile" "Files count would require ZIP64 extensions") s
  else if i.fsize > 2147483647 then Err R (.named "LargeZipFile" "Filesize would require ZIP64 extensions") s
  else match i.headerOffset with
    | none => Err R (.named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'header_offset'") s
    | some h => if h > 2147483647 then Err R (.named "LargeZipFile" "Zipfile size would require ZIP64 extensions") s else Ret R () s
/-- A name that is there already is a warning, before anything is refused. Then the mode, the file, the method, and the 64-bit limits are checked. Nothing is changed. -/
def CheckSteps : Nat → Zip × U → ZR U Unit → Prop := fun r s R =>
  let i := s.1.objs.getD r {}
  let go := fun (s : Zip × U) => if s.1.mode ∉ [cs "w", cs "x", cs "a"] then Err R (.valueError "write() requires mode 'w', 'x', or 'a'") s
    else if s.1.fp = none then Err R (.valueError "Attempt to write ZIP archive that was already closed") s
    else Val (checkCompression W.mods i.ctype) s R fun _ => RoomSteps i s R
  if s.1.names.any (·.1 == i.name) = true then Wv.Sub (W.warn (cs "Duplicate name: " ++ unicodeRepr i.name)) s.1 s.2 R fun _ u => go (s.1, u) else go s
theorem room_iff (i : Info) (s : Zip × U) (R : ZR U Unit) : Then (room i s) R (fun a s => R = (.ok a, s)) ↔ RoomSteps i s R := by
  unfold room RoomSteps needs64
  ways [Wv.lift_iff]
  cases h : s.1.allow64 <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq, show ZIP64_LIMIT = 2147483647 from rfl]
  by_cases h1 : s.1.files.length ≥ 65535 <;> simp only [h1, if_true, if_false]
  · simp [then_raise, large]
  by_cases h2 : i.fsize > 2147483647 <;> simp only [h2, if_true, if_false]
  · simp [then_raise, large]
  rcases i.headerOffset with _ | h <;> dsimp only
  · simp [noSlot] <;> exact Iff.rfl
  by_cases h3 : h > 2147483647 <;> simp [h3, then_raise, then_pure, large]
theorem check_only : Only (CheckSteps W) (writecheck W) := by
  intro r s R
  rw [then_run]
  simp only [writecheck, CheckSteps, Val]
  ways [Wv.lift_iff, room_iff]
  simp only [Zip.obj]
  goz

/-! ### `_open_to_write` -/

/-- The entry when its header is written: the sizes and the crc are 0 until the member is closed, `file_size` stays as it is. The flags are new: bit 11, bit 1 for LZMA, bit 3 for a file that cannot seek. No permissions become 0o600. -/
def readied (seekable : Bool) (i : Info) : Info := { i with csize := 0, crc := some 0, flags := (if i.ctype = 14 then (if seekable = true then 2050 else 2058) else if seekable = true then 2048 else 2056), eattr := if i.eattr = 0 then 25165824 else i.eattr }
/-- The file is moved to the begin of the directory, if it can be moved -/
def ToStart (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := if s.1.seekable = true then FpSeek W s.1.startDir none s R k else k s
/-- A new member: 64 bits need the permission of the archive; a second writer is refused; then the entry is made ready, 64 bits are used if asked for or if the size that the entry says could get near 2^31, which an archive without them refuses. The header is written where the directory was, and the archive counts as being
written from then on, also if the writer cannot be made. -/
def OpenWriteSteps : Nat × Bool → Zip × U → ZR U (Wr O) → Prop := fun a s R =>
  let r := a.1
  if a.2 = true ∧ s.1.allow64 = false then Err R (.valueError "force_zip64 is True, but allowZip64 was False when opening the ZIP file.") s
  else if s.1.writing = true then Err R (.valueError "Can't write to the ZIP file while there is another write handle open on it. Close the first handle before opening another.") s
  else let s := ({ s.1 with objs := s.1.objs.modify r (readied s.1.seekable) }, s.2)
    Val (if a.2 = true then .ok true else nearLimit (s.1.objs.getD r {}).fsize) s R fun zip64 =>
    if s.1.allow64 = false ∧ zip64 = true then Err R (.named "LargeZipFile" "Filesize would require ZIP64 extensions") s
    else ToStart W s R fun s => FpTell W s R fun p s =>
      Then (writecheck W r ({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p } }, s.2)) R fun _ s =>
      Then (onObj r (fileHeader (some zip64)) ({ s.1 with didModify := true }, s.2)) R fun h s => FpWrite W h s R fun s =>
        let z := { s.1 with writing := true }
        Then (within ({ info := {} } : Wr O) (wrInit (wrOf W) (0, z.arch) (r, z.objs.getD r {}) zip64) (z, s.2)) R fun w s => Ret R w.2 s
theorem fsize_kept (o : List Info) (r : Nat) (b : Bool) : ((o.modify r (readied b)).getD r {}).fsize = (o.getD r {}).fsize := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, if_pos rfl]
  cases o[r]? <;> rfl
theorem modify_same (o : List Info) (r : Nat) (f g : Info → Info) (h : ∀ i, o[r]? = some i → f i = g i) : o.modify r f = o.modify r g := by
  apply List.ext_getElem?
  intro q
  simp only [List.getElem?_modify]
  by_cases hq : r = q
  · subst hq; rcases ho : o[r]? with _ | i
    · simp
    · simp [h i ho]
  · simp [hq]
theorem getD_same (o : List Info) (r : Nat) (f g : Info → Info) : (o.modify r f).modify r g = o.modify r fun i => g (f i) := by
  apply List.ext_getElem?
  intro q
  simp only [List.getElem?_modify]
  by_cases hq : r = q
  · subst hq; cases o[r]? <;> simp
  · simp [hq]
theorem ready_iff (r : Nat) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (ready r s) R k ↔ k () ({ s.1 with objs := s.1.objs.modify r (readied s.1.seekable) }, s.2) := by
  have e : ready r s = (.ok (), { s.1 with objs := s.1.objs.modify r (readied s.1.seekable) }, s.2) := by
    have h := fun f => modify_same s.1.objs r (readied s.1.seekable) f
    obtain ⟨z, u⟩ := s
    simp only [Zip.obj] at *
    by_cases h1 : (z.objs.getD r {}).ctype = 14 <;> cases h2 : z.seekable <;> by_cases h3 : (z.objs.getD r {}).eattr = 0 <;>
      simp only [h2] at h <;> simp only [ready, setObj, bind_run, self_, set_, Zip.obj, h1, h2, h3, if_true, if_false, pure_run, getD_same, reduceCtorEq] <;>
      (rw [h _ fun i hi => ?_]; simp only [List.getD_eq_getElem?_getD, hi, Option.getD_some] at h1 h2 h3 ⊢; simp [readied, h1, h2, h3, orI])
  rw [e, then_ok]
theorem openWrite_only : Only (OpenWriteSteps W) fun a => openWrite W a.1 a.2 := by
  intro a s R
  rw [then_run]
  simp only [openWrite, startEntry, OpenWriteSteps, Val, setObj, ToStart]
  ways [ready_iff, Wv.lift_iff, fpSeek_iff, fpTell_iff, fpWrite_iff]
  simp only [Zip.obj, fsize_kept]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  cases a.2 <;> simp
  try exact Iff.rfl
end
end PyLean.TextLibs.Zm
