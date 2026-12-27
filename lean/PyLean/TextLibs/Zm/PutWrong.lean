import PyLean.TextLibs.Zm.Toy

/-! Wrong functions for writing, closing and extracting; each is refuted by one call. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def file1 : Info := { name := [97], orig := [97], date := [2020, 1, 2, 3, 4, 6], headerOffset := some 0, crc := some 2, csize := 2, fsize := 2, eattr := 25165824 }
/-- A new archive with an entry that is no member yet -/
def w1 (i : Info := file1) : Zip × Fl := let s := wo; ({ s.1 with objs := [i] }, s.2)
/-- Something of the object is changed for the time of a call. -/
def during (f g : Zip → Zip) (m : Z Fl α) : Z Fl α := do set_ f; finallyX m (set_ g)
/-- `_writecheck`: no warning; any mode; no limits; no check of the method; a closed archive passes. -/
theorem check_wrong : ¬Only (CheckSteps zw) (fun r => do let z ← self_; during (fun y => { y with names := [] }) (fun y => { y with names := z.names }) (writecheck zw r)) ∧
    ¬Only (CheckSteps zw) (fun r => do let z ← self_; during (fun y => { y with mode := cs "w" }) (fun y => { y with mode := z.mode }) (writecheck zw r)) ∧
    ¬Only (CheckSteps zw) (fun r => do let z ← self_; during (fun y => { y with allow64 := true }) (fun y => { y with allow64 := z.allow64 }) (writecheck zw r)) ∧
    ¬Only (CheckSteps zw) (fun r => tryX (writecheck zw r) fun e => if e.className = "RuntimeError" then some (pure ()) else none) ∧ ¬Only (CheckSteps zw) (fun r => tryX (writecheck zw r) fun e => if e.className = "ValueError" then some (pure ()) else none) :=
  ⟨bad check_only zw, 0, ({ (w1).1 with names := [([97], 0)] }, fl []), bad check_only zw, 0, ro, bad check_only zw, 0, ({ (w1 { file1 with fsize := 2147483648 }).1 with allow64 := false }, fl []),
    bad check_only zw, 0, w1 { file1 with ctype := 12 }, bad check_only zw, 0, ({ (w1).1 with fp := none }, fl [])⟩
/-- `_open_to_write`: a second writer; the header is where the file is; the archive is not marked as being written; the permissions stay 0; `force_zip64` is not used; the sizes are kept. -/
theorem openWrite_wrong : ¬Only (OpenWriteSteps zw) (fun a => do set_ fun z => { z with writing := false }; openWrite zw a.1 a.2) ∧
    ¬Only (OpenWriteSteps zw) (fun a => do let z ← self_; during (fun y => { y with seekable := false }) (fun y => { y with seekable := z.seekable }) (openWrite zw a.1 a.2)) ∧
    ¬Only (OpenWriteSteps zw) (fun a => do let r ← openWrite zw a.1 a.2; set_ fun z => { z with writing := false }; return r) ∧
    ¬Only (OpenWriteSteps zw) (fun a => do let z ← self_; let r ← openWrite zw a.1 a.2; setObj a.1 fun i => { i with eattr := (z.obj a.1).eattr }; return r) ∧ ¬Only (OpenWriteSteps zw) (fun a => openWrite zw a.1 false) ∧
    ¬Only (OpenWriteSteps zw) (fun a => do let z ← self_; let r ← openWrite zw a.1 a.2; setObj a.1 fun i => { i with csize := (z.obj a.1).csize }; return r) :=
  ⟨bad openWrite_only zw, (0, false), ({ (w1).1 with writing := true }, fl []), bad openWrite_only zw, (0, false), w1, bad openWrite_only zw, (0, false), w1, bad openWrite_only zw, (0, false), w1 { file1 with eattr := 0 },
    bad openWrite_only zw, (0, true), w1, bad openWrite_only zw, (0, false), w1⟩
def nd : (T ⊕ Nat) × (T ⊕ B) × Option Int × Option Int := (.inl [97], .inr [1, 2], none, none)
/-- `writestr`: nothing is written; the method that is given is not used; the level is not; an entry is copied first; an open writer is not looked at; the lock is not taken. -/
theorem writestr_wrong : ¬Only (WritestrSteps zw) (fun a => writestr zw a.1 (.inr []) a.2.2.1 a.2.2.2) ∧ ¬Only (WritestrSteps zw) (fun a => writestr zw a.1 a.2.1 none a.2.2.2) ∧ ¬Only (WritestrSteps zw) (fun a => writestr zw a.1 a.2.1 a.2.2.1 none) ∧
    ¬Only (WritestrSteps zw) (fun a => match a.1 with | .inr r => do let r ← newObj ((← self_).obj r); writestr zw (.inr r) a.2.1 a.2.2.1 a.2.2.2 | t => writestr zw t a.2.1 a.2.2.1 a.2.2.2) ∧
    ¬Only (WritestrSteps zw) (fun a => do set_ fun z => { z with writing := false }; writestr zw a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ ¬Only (WritestrSteps zw) (fun a => writestr { zw with enter := yes () |> (lf "none" · []) } a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  ⟨bad writestr_only zw, nd, wo, bad writestr_only zw, (.inl [97], .inr [1], some 8, none), wo, bad writestr_only zw, (.inl [97], .inr [1], none, some 3), wo, bad writestr_only zw, (.inr 0, .inr [1], none, none), w1,
    bad writestr_only zw, nd, ({ (wo).1 with writing := true }, fl []), bad writestr_only zw, nd, wo⟩
/-- `mkdir`: no slash is added; the mode is not used; an entry that is no directory is taken; the directory still begins where it did; the name is no member; a bytes name is let through. -/
theorem mkdir_wrong : ¬Only (MkdirSteps zw) (fun a => match a.1 with | .name n => do let r ← newObj (dirInfo (← low (newInfo posix n)) a.2); mkdirAt zw r | t => zMkdir zw t a.2) ∧ ¬Only (MkdirSteps zw) (fun a => zMkdir zw a.1 511) ∧
    ¬Only (MkdirSteps zw) (fun a => match a.1 with | .info r => mkdirAt zw r | t => zMkdir zw t a.2) ∧ ¬Only (MkdirSteps zw) (fun a => do let z ← self_; zMkdir zw a.1 a.2; set_ fun y => { y with startDir := z.startDir }) ∧
    ¬Only (MkdirSteps zw) (fun a => do let z ← self_; zMkdir zw a.1 a.2; set_ fun y => { y with files := z.files }) ∧ ¬Only (MkdirSteps zw) (fun a => match a.1 with | .other => pure () | t => zMkdir zw t a.2) :=
  ⟨bad mkdir_only zw, (.name [97], 511), wo, bad mkdir_only zw, (.name [97], 448), wo, bad mkdir_only zw, (.info 0, 511), w1, bad mkdir_only zw, (.name [97], 511), wo, bad mkdir_only zw, (.name [97], 511), wo, bad mkdir_only zw, (.other, 511), wo⟩
def kd : Disk := { mode := 0o40755 }
/-- `write`: the name of the file is used; the method is that of the archive; the file is not closed; a directory is a member with no slash, or none at all; an old date is raised to 1980 always. -/
theorem write_wrong : ¬Only (WriteSteps zw 9) (fun a => zWrite zw 9 a.1 none a.2.2.1 a.2.2.2) ∧ ¬Only (WriteSteps zw 9) (fun a => zWrite zw 9 a.1 a.2.1 none a.2.2.2) ∧ ¬Only (WriteSteps zw 9) (fun a => zWrite { zw with close := fun _ => lf "none" (yes ()) [] } 9 a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
    ¬Only (WriteSteps (zw kd) 9) (fun a => do let _ ← low (fromFile posix (zw kd).from_ a.1 a.2.1 true); return ()) ∧ ¬Only (WriteSteps zw 9) (fun a => zWrite zw 9 a.1 a.2.1 a.2.2.1 none) :=
  let s : Zip × Fl := ((wo).1, fl [1, 2])
  ⟨bad write_only zw 9, ([102], some [97], none, none), s, bad write_only zw 9, ([102], none, some 8, none), s, bad write_only zw 9, ([102], none, none, none), s, bad write_only (zw kd) 9, ([102], none, none, none), s, bad write_only zw 9, ([102], none, none, some 3), s⟩

/-! ### The directory -/

/-- The sizes are exchanged; the place is not looked at for the 64-bit field; an old 64-bit field stays; the comment is left out. -/
theorem entry_wrong : ¬EntrySpec (fun i => dirEntry { i with csize := i.fsize, fsize := i.csize }) ∧ ¬EntrySpec (fun i => dirEntry { i with headerOffset := i.headerOffset.map (min 2147483647) }) ∧
    ¬EntrySpec (fun i => do let (a, b, c, d) ← dirEntry i; return (a, b, c ++ i.extra, d)) ∧ ¬EntrySpec (fun i => dirEntry { i with comment := [] }) := by
  have key : ∀ (g : Info → Py (B × B × B × B)) (i : Info), i.date = [2020, 1, 2, 3, 4, 6] → i.headerOffset.isSome = true → (∀ n ∈ wide i (i.headerOffset.getD 0), F.q.fits n) → i.crc.isSome = true → encodeName i = .ok ([97], 0) → g i ≠ dirEntry i → ¬EntrySpec g := by
    intro g i hd ho hf hc hn hne h
    obtain ⟨off, ho'⟩ := Option.isSome_iff_exists.1 ho
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc
    rw [ho'] at hf
    exact hne ((((((h i).2 _ _ _ _ _ _ _ hd).2 off ho').2 hf).2 _ _ hn).2 c hc' |>.trans (((((entry_proven i).2 _ _ _ _ _ _ _ hd).2 off ho').2 hf).2 _ _ hn |>.2 c hc').symm)
  refine ⟨key _ { file1 with csize := 1 } rfl rfl ?_ rfl ?_ ?_, key _ { file1 with headerOffset := some 2147483648 } rfl rfl ?_ rfl ?_ ?_, key _ { file1 with extra := [1, 0, 0, 0] } rfl rfl ?_ rfl ?_ ?_, key _ { file1 with comment := [1] } rfl rfl ?_ rfl ?_ ?_⟩ <;> decide +kernel
/-- A new archive with one member -/
def w2 : Zip × Fl := ({ (w1).1 with files := [0], names := [([97], 0)], startDir := 33, didModify := true }, (⟨loc, 33⟩, []))
/-- `_write_end_record`: no records of members; no comment; an archive opened to append is not cut; the file is not flushed; the 64-bit records without permission. -/
theorem writeEnd_wrong : ¬Only (fun (_ : Unit) => WriteEndSteps zw) (fun _ => do let p ← fpTell zw; writeTail zw p) ∧ ¬Only (fun (_ : Unit) => WriteEndSteps zw) (fun _ => do let z ← self_; during (fun y => { y with comment := [] }) (fun y => { y with comment := z.comment }) (writeEnd zw)) ∧
    ¬Only (fun (_ : Unit) => WriteEndSteps zw) (fun _ => writeEnd { zw with truncate := fun _ => lf "none" (yes ()) [] }) ∧ ¬Only (fun (_ : Unit) => WriteEndSteps zw) (fun _ => writeEnd { zw with flush := fun _ => lf "none" (yes ()) [] }) ∧
    ¬Only (fun (_ : Unit) => WriteEndSteps zw) (fun _ => do let z ← self_; during (fun y => { y with allow64 := true }) (fun y => { y with allow64 := z.allow64 }) (writeEnd zw)) :=
  ⟨bad writeEnd_only zw, (), w2, bad writeEnd_only zw, (), ({ (w2).1 with comment := [1] }, (w2).2), bad writeEnd_only zw, (), ({ (w2).1 with mode := cs "a" }, (w2).2), bad writeEnd_only zw, (), w2,
    bad writeEnd_only zw, (), ({ (w2).1 with startDir := 2147483648, allow64 := false }, (w2).2)⟩
/-- `close`, `__exit__` and `__del__`: the directory is always written; it is never written; the archive keeps its file; an open writer is not looked at; a closed archive is an error. -/
theorem close_wrong : ∀ g ∈ [(do set_ fun z => { z with didModify := true }; zClose zw : Z Fl Unit), (do set_ fun z => { z with didModify := false }; zClose zw), (do let z ← self_; zClose zw; set_ fun y => { y with fp := z.fp }), (do set_ fun z => { z with writing := false }; zClose zw),
      (do if (← self_).fp = none then raise closedArchive; zClose zw)], ¬Only (fun (_ : Unit) => CloseSteps zw) (fun _ => g) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact bad close_only zw, (), ao
  · exact bad close_only zw, (), w2
  · exact bad close_only zw, (), ro
  · exact bad close_only zw, (), ({ (w2).1 with writing := true }, (w2).2)
  · exact bad close_only zw, (), (({}, fl []) : Zip × Fl)

/-! ### Extracting -/

/-- `_sanitize_windows_name`: the characters stay; the dots at the end stay; empty parts stay; the table is not kept. -/
theorem win_wrong : ¬WinSpec (U := Fl) (fun n sep => do let r ← winName n sep; if n = [97, 58] then return n else return r) ∧ ¬WinSpec (U := Fl) (fun n sep => do let _ ← winName n sep; let t := (← self_).winTable; return n.map fun c => (t.lookup c).getD c) ∧
    ¬WinSpec (U := Fl) (fun n sep => do let _ ← winName n sep; let t := (← self_).winTable; return joinWith sep ((splitAt sep (n.map fun c => (t.lookup c).getD c)).map rstrip)) ∧ ¬WinSpec (U := Fl) (fun n sep => do let z ← self_; let r ← winName n sep; set_ fun _ => z; return r) :=
  let s : Zip × Fl := ({}, fl [])
  ⟨fun h => no (h [97, 58] 92 s), fun h => no (h [97, 46] 92 s), fun h => no (h [97, 92, 92, 98] 92 s), fun h => no (h [97] 92 s)⟩
/-- The name inside the target: `..` stays; the root stays; an empty name is one; the option to leave names out is not used. -/
theorem inner_wrong : ¬InnerSpec zw (fun i => do let _ ← innerName zw i; return some (joinWith 47 ((splitAt 47 ((zw).paths.splitroot i.name).2.2).filter (· ∉ [[], cs "."])))) ∧ ¬InnerSpec zw (fun i => return some i.name) ∧
    ¬InnerSpec zw (fun i => tryX (innerName zw i) fun _ => some (pure (some []))) ∧ ¬InnerSpec zw (fun i => do let z ← self_; during (fun y => { y with skipBad := false }) (fun y => { y with skipBad := z.skipBad }) (innerName zw i)) :=
  let s : Zip × Fl := ({}, fl [])
  ⟨fun h => no (h { name := cs "../a" } s), fun h => no (h { name := cs "/a" } s), fun h => no (h { name := cs ".." } s), fun h => no (h { name := cs "/a" } ({ skipBad := true }, fl []))⟩
/-- `_extract_member`: the directory above is not made; the path is not given back; the new file is not closed; a directory is a file. -/
theorem memberOut_wrong : ¬Only (MemberOutSteps zw 9) (fun a => extractMember { zw with paths := { paths {} with makedirs := fun _ => lf "none" (yes ()) [] } } 9 a.1 a.2.1 a.2.2) ∧ ¬Only (MemberOutSteps zw 9) (fun a => do let _ ← extractMember zw 9 a.1 a.2.1 a.2.2; return some a.2.1) ∧
    ¬Only (MemberOutSteps zw 9) (fun a => extractMember { zw with close := fun _ => lf "none" (yes ()) [] } 9 a.1 a.2.1 a.2.2) ∧ ¬Only (MemberOutSteps zw 9) (fun a => extractMember { zw with paths := { paths {} with mkdir := fun _ => lf "none" (yes ()) [] } } 9 a.1 a.2.1 a.2.2) :=
  let d : Zip × Fl := ({ objs := [{ name := [97, 47], headerOffset := some 0 }], fp := some (.raw 5), refCnt := 1 }, fl [])
  ⟨bad memberOut_only zw 9, (.name [97], cs "t", .none_), ro, bad memberOut_only zw 9, (.name [97], cs "t", .none_), ro, bad memberOut_only zw 9, (.name [97], cs "t", .none_), ({ (ro).1 with passed := true }, (ro).2), bad memberOut_only zw 9, (.info 0, cs "t", .none_), d⟩
/-- `extract`: always into the current directory; None is given back; the password is not passed on. -/
theorem extract_wrong : ¬Only (ExtractSteps zw 9) (fun a => extract zw 9 a.1 none a.2.2) ∧ ¬Only (ExtractSteps zw 9) (fun a => do let _ ← extract zw 9 a.1 a.2.1 a.2.2; return none) ∧ ¬Only (ExtractSteps zw 9) (fun a => extract zw 9 a.1 a.2.1 .none_) :=
  ⟨bad extract_only zw 9, (.name [97], some (cs "t"), .none_), ro, bad extract_only zw 9, (.name [97], none, .none_), ro, bad extract_only zw 9, (.info 0, none, .bytes [1]), ({ (ro).1 with objs := (ro).1.objs.map fun i => { i with flags := 1 } }, (ro).2)⟩
/-- `extractall`: the members that are given are not looked at; only the first; an exception is passed over; into the current directory. -/
theorem extractall_wrong : ¬Only (ExtractallSteps zw 9) (fun a => extractall zw 9 a.1 none a.2.2) ∧ ¬Only (ExtractallSteps zw 9) (fun a => extractall zw 9 a.1 (some ((a.2.1.getD [.name [97]]).take 1)) a.2.2) ∧
    ¬Only (ExtractallSteps zw 9) (fun a => tryX (extractall zw 9 a.1 a.2.1 a.2.2) fun _ => some (pure ())) ∧ ¬Only (ExtractallSteps zw 9) (fun a => extractall zw 9 none a.2.1 a.2.2) :=
  ⟨bad extractall_only zw 9, (none, some [], .none_), ro, bad extractall_only zw 9, (none, some [.name [97], .name [97]], .none_), ro, bad extractall_only zw 9, (none, some [.name [98]], .none_), ro, bad extractall_only zw 9, (some (cs "t"), none, .none_), ro⟩
end PyLean.TextLibs.Zm
