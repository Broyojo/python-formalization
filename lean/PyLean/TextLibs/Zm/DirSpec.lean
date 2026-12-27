import PyLean.TextLibs.Zm.AddSpec

/-! What `mkdir`, `write` and `close` with `_write_end_record` do (Lib/zipfile/__init__.py:2000-2031, 2066-2230), step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-- With the lock, and where the directory was: the entry gets its place, bit 1 for LZMA, and is checked; then it is a member (a name that is there already now means the new one, and keeps its place in the dict), its header is written without 64 bits, and the directory begins behind it. If writing the header fails, the entry stays a member. -/
def MkdirAtSteps (r : Nat) (s : Zip × U) (R : ZR U Unit) : Prop :=
  Writable "." s R (Locked W (fun s R => ToStart W s R fun s => FpTell W s R fun p s =>
    Then (writecheck W r ({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p, flags := if i.ctype = 14 then orI i.flags 2 else i.flags } }, s.2)) R fun _ s =>
    let z := { s.1 with didModify := true, files := s.1.files ++ [r], names := putName s.1.names (s.1.objs.getD r {}).name r }
    Then (onObj r (fileHeader (some false)) (z, s.2)) R fun h s => FpWrite W h s R fun s => FpTell W s R fun p s => Ret R () ({ s.1 with startDir := p }, s.2)) s R)
theorem mkdirAt_iff (r : Nat) (s : Zip × U) (R : ZR U Unit) : MkdirAtSteps W r s R ↔ R = mkdirAt W r s := by
  rw [then_run]
  unfold mkdirAt MkdirAtSteps
  rw [then_bind, canWrite_iff]
  unfold Writable
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  refine (locked_iff W _ _ (fun s R => ?_) s R).trans then_run
  rw [then_run]
  simp only [ToStart, setObj]
  ways [fpSeek_iff, fpTell_iff, fpWrite_iff]
  have key : ∀ (p : Int) (s : Zip × U), (Then (writecheck W r ({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p, flags := if i.ctype = 14 then orI i.flags 2 else i.flags } }, s.2)) R fun _ s =>
      Then (onObj r (fileHeader (some false)) ({ s.1 with didModify := true, files := s.1.files ++ [r], names := putName s.1.names (s.1.objs.getD r {}).name r }, s.2)) R fun h s => FpWrite W h s R fun s => FpTell W s R fun p s => R = (.ok (), { s.1 with startDir := p }, s.2)) ↔
      if (({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p } } : Zip).obj r).ctype = 14 then
        (Then (writecheck W r ({ s.1 with objs := (s.1.objs.modify r fun i => { i with headerOffset := some p }).modify r fun i => { i with flags := orI i.flags 2 } }, s.2)) R fun _ s =>
      Then (onObj r (fileHeader (some false)) ({ s.1 with didModify := true, files := s.1.files ++ [r], names := putName s.1.names (s.1.objs.getD r {}).name r }, s.2)) R fun h s => FpWrite W h s R fun s => FpTell W s R fun p s => R = (.ok (), { s.1 with startDir := p }, s.2))
      else (Then (writecheck W r ({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p } }, s.2)) R fun _ s =>
      Then (onObj r (fileHeader (some false)) ({ s.1 with didModify := true, files := s.1.files ++ [r], names := putName s.1.names (s.1.objs.getD r {}).name r }, s.2)) R fun h s => FpWrite W h s R fun s => FpTell W s R fun p s => R = (.ok (), { s.1 with startDir := p }, s.2)) := by
    intro p s
    have hc : (({ s.1 with objs := s.1.objs.modify r fun i => { i with headerOffset := some p } } : Zip).obj r).ctype = (s.1.objs.getD r {}).ctype := by
      simp only [Zip.obj, List.getD_eq_getElem?_getD, List.getElem?_modify, if_pos rfl]
      cases s.1.objs[r]? <;> rfl
    rw [hc]
    by_cases h : (s.1.objs.getD r {}).ctype = 14
    · rw [if_pos h, getD_same, modify_same _ _ _ (fun i => { i with headerOffset := some p, flags := orI i.flags 2 })]
      intro i hi; rw [List.getD_eq_getElem?_getD, hi] at h; simp only [Option.getD_some] at h; simp [h]
    · rw [if_neg h, modify_same _ _ _ (fun i => { i with headerOffset := some p })]
      intro i hi; rw [List.getD_eq_getElem?_getD, hi] at h; simp only [Option.getD_some] at h; simp [h]
  exact ite_iff (fpSeek_congr W fun s => fpTell_congr W fun p s => key p s) (fpTell_congr W fun p s => key p s)
/-- An entry must name a directory, a ValueError, and is then taken as it is. A name gets a slash at its end if it has none, and becomes an entry of no bytes with the mode, as a directory for Unix and for MS-DOS; its method is 0, whatever the archive has. Anything else is a TypeError. -/
def MkdirSteps : Target × Int → Zip × U → ZR U Unit → Prop := fun a s R => match a.1 with
  | .info r => if isDir W.os (s.1.objs.getD r {}) = false then Err R (.valueError "The given ZipInfo does not describe a directory") s else MkdirAtSteps W r s R
  | .name n => Wv.Sub (newInfo W.os (if endsWith n 47 = true then n else n ++ [47])) s.1 s.2 R fun i u =>
      MkdirAtSteps W s.1.objs.length (Added { i with csize := 0, crc := some 0, eattr := orI (andI (orI 0o40000 a.2) 0xFFFF * 65536) 16, fsize := 0 } s u) R
  | .other => Err R (.typeError "Expected type str or ZipInfo") s
theorem mkdir_only : Only (MkdirSteps W) fun a => zMkdir W a.1 a.2 := by
  intro a s R
  obtain ⟨t, m⟩ := a
  rw [then_run]
  unfold zMkdir MkdirSteps
  rcases t with n | r | _ <;> dsimp only <;> ways [newObj]
  · refine Wv.sub_congr fun i u => ?_
    rw [mkdirAt_iff, then_run]; exact Iff.rfl
  · refine ite_iff Iff.rfl ?_
    rw [mkdirAt_iff, then_run]
/-- The archive must be open and not be written. The entry is made of the file by `from_file`, to which the name and `strict_timestamps` go on. A directory is added as by `mkdir`, without a method. A file gets the method and the level that are given, or those of the archive; it is opened, copied in pieces of 8192 bytes,
and closed whatever happens. -/
def WriteSteps (fuel : Nat) : P × Option T × Option Int × Option Int → Zip × U → ZR U Unit → Prop := fun a s R =>
  Writable "" s R <| Wv.Sub (fromFile W.os W.from_ a.1 a.2.1 s.1.strict) s.1 s.2 R fun i u =>
    if isDir W.os i = true then R = zMkdir W (.info s.1.objs.length) 511 (Added { i with csize := 0, crc := some 0 } s u)
    else let r := s.1.objs.length
      let s := Added { i with ctype := a.2.2.1.getD s.1.compression, level := a.2.2.2.or s.1.level } s u
      Wv.Sub (W.openP a.1) s.1 s.2 R fun src u =>
        R = finallyX (withWriter W r (copyX (low (low (W.read src 8192))) (fun d => do let _ ← onArch (wrWrite (wrOf W) (.ok d))) fuel)) (low (W.close src)) (s.1, u)
theorem write_only (fuel : Nat) : Only (WriteSteps W fuel) fun a => zWrite W fuel a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R
  obtain ⟨f, n, c, l⟩ := a
  rw [then_run]
  simp only [zWrite, WriteSteps]
  rw [then_bind, canWrite_iff]
  unfold Writable
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  ways [newObj]
  refine Wv.sub_congr fun i u => ite_iff then_run ?_
  cases l <;> exact Wv.sub_congr fun src u => then_run
end
end PyLean.TextLibs.Zm
