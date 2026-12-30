import PyLean.TextLibs.Sm.WrongList

/-! The statements of the entries for Lib/multiprocessing/shared_memory.py, and wrong functions for _make_filename and SharedMemory -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
open PyLean.Binary64 (F64)

def ShmOpens : Prop := Law MakeNameAt makeName ∧ Law ShmInitAt shmInit
theorem shmOpens : ShmOpens := ⟨fun _ _ _ _ => makeName_iff, fun _ _ _ _ => shmInit_iff⟩
def ShmEnds : Prop := Law ShmCloseAt shmClose ∧ Law ShmUnlinkAt shmUnlink ∧ Law ShmDelAt shmDel
theorem shmEnds : ShmEnds := ⟨fun _ _ _ _ => shmClose_iff, fun _ _ _ _ => shmUnlink_iff, fun _ _ _ _ => shmDel_iff⟩
def ShmShows : Prop := Law ShmReduceAt shmReduce ∧ Law ShmReprAt shmRepr ∧ Law ShmBufAt shmBuf ∧ Law ShmNameAt shmName ∧ Law ShmSizeAt shmSize
theorem shmShows : ShmShows := ⟨fun _ _ _ _ => shmReduce_iff, fun _ _ _ _ => shmRepr_iff, fun _ _ _ _ => shmBuf_iff, fun _ _ _ _ => shmName_iff, fun _ _ _ _ => shmSize_iff⟩
/-- A list on a new block gives back what it was made from. -/
def GivesBack : Prop := ∀ mk l nm k B, (∀ x ∈ l, Can x) → (need l : Int) ≤ 9223372036854775807 → mk (nm.getD .none) (some (need l)) = .ok k → k.buf = some B → need l ≤ B.length →
  ∃ s, slInit mk (.many l false none) nm = (.ok s, some (nm.getD .none, some (need l))) ∧ lenL s.shm.buf = .ok l.length ∧ ∀ (i : Nat) x v, l[i]? = some x → Back x v → getItem s (.num i) = .ok v ∧ getItem s (.num ((i : Int) - l.length)) = .ok v
theorem givesBack : GivesBack := by
  intro mk l nm k B h1 h2 h3 h4 h5
  obtain ⟨s, c, e, _, h, n, m⟩ := slInit_inits.made mk l nm k B h1 h2 h3 h4 h5
  refine ⟨s, e, by rw [lenL_holds h, n], fun i x v hx b => ?_⟩
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 hx
  have hc : i < c.length := by omega
  have z : (x, c[i]) ∈ l.zip c := by
    have : (l.zip c)[i]'(by simp; omega) = (x, c[i]) := by simp [hx]
    rw [← this]; exact List.getElem_mem _
  have g := (getItem_holds h).1 i hc
  rw [back_made b (m _ z), n] at g; exact g
def ListInit : Prop := Inits @slInit ∧ GivesBack ∧ Coded codeOf
theorem listInit : ListInit := ⟨slInit_inits, givesBack, codeOf_coded⟩
def ListGets : Prop := Gets getItem ∧ GetsFmt getFmt ∧ GetsBack backFn
theorem listGets : ListGets := ⟨getItem_gets, getFmt_gets, getBack_gets⟩
def ListSets : Prop := SetsAll setItem ∧ SetsFmt setFmt
theorem listSets : ListSets := ⟨setItem_all, setFmt_sets⟩
/-- Which values and items are equal: numbers by their value over the kinds int, float and bool, a nan is not equal to itself, a text to the same text and bytes to the same bytes, None to None, and a text never to bytes. -/
def Equals : Prop := (∀ i j, same (.int i) (.int j) = decide (i = j)) ∧ (∀ s t, same (.str s) (.str t) = decide (s = t)) ∧ (∀ i t, same (.int i) (.str t) = false ∧ same (.str t) (.int i) = false) ∧ same .none .none = true ∧ (∀ i, same .none (.int i) = false ∧ same (.int i) .none = false) ∧
  (∀ b i, same (.bool b) (.int i) = decide ((if b = true then 1 else 0) = i) ∧ same (.int i) (.bool b) = decide (i = if b = true then 1 else 0)) ∧ (∀ x y, same (fltV x) (fltV y) = F64.eq x y) ∧
  (∀ i x, same (.int i) (fltV x) = decide (x.isFinite = true ∧ (i : Rat) = x.toRat)) ∧ (∀ s t, same (bytesV s) (bytesV t) = decide (s = t)) ∧ (∀ s t, same (bytesV s) (.str t) = false ∧ same (.str t) (bytesV s) = false) ∧ ∀ a b i t, same (.cons a b) (.int i) = false ∧ same (.cons a b) (.str t) = false ∧ same (.cons a b) .none = false
theorem equals : Equals := by
  refine ⟨fun i j => ?_, fun s t => ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, fun b i => ⟨?_, ?_⟩, fun x y => ?_, fun i x => ?_, fun s t => ?_, fun s t => ⟨?_, ?_⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · exact decide_eq_decide.2 Rat.intCast_inj
  · simp [same, fltOf, numQ, numOf, rawIn, isObj]
  · cases b <;> exact decide_eq_decide.2 Rat.intCast_inj
  · cases b <;> exact decide_eq_decide.2 Rat.intCast_inj
  · unfold same; rw [flt_in, flt_in]
  · unfold same numQ; rw [flt_in, show fltOf (.int i) = none from rfl]; dsimp only
    by_cases f : x.isFinite = true
    · rw [if_pos f]; simp [f, numOf]
    · rw [if_neg f]; simp [f, numOf]
  · have e : ∀ u : T, fltOf (bytesV u) = none := fun _ => rfl
    have r : ∀ u : T, rawIn (bytesV u) = some u := fun _ => rfl
    have n : ∀ u : T, numOf (bytesV u) = none := fun _ => rfl
    simp [same, e, numQ, n, r]
  · rfl
  · rfl
def ListAll : Prop := Lens lenL ∧ Counts countL ∧ Finds indexL ∧ Equals ∧ Shows reprL ∧ Formats formatL ∧ Reduces reduceL
theorem listAll : ListAll := ⟨lenL_lens, countL_counts, indexL_finds, equals, reprL_shows, formatL_formats, reduceL_reduces⟩
def ListLayout : Prop := Layouts sizeInfo fmtInfo codeInfo dataStart fmtsAt codesAt
theorem listLayout : ListLayout := layouts

/-! ### Two statements that do not hold -/
/-- A position below -len(l) is an IndexError, and nothing is written. -/
def NegativeOut : Prop := ∀ l c (i : Int), Holds l c → i < -c.length → getItem l (.num i) = .error (indexX "index out of range") ∧ ∀ v, setItem l (.num i) v = (.error (indexX "assignment index out of range"), l)
theorem negativeOut_refuted : ¬NegativeOut := fun h => absurd (h lE [] (-1) hE (by decide)).1 (by decide +kernel)
/-- `l[-5] = 99` with 4 items writes 99 over the formats, and so l[0] is no longer read with its own. -/
theorem negative_writes : (setItem lA (.num (-5)) ⟨.int 99, none⟩).1 = .ok () ∧ (setItem lA (.num (-5)) ⟨.int 99, none⟩).2.shm.buf ≠ lA.shm.buf := by decide +kernel
/-- An assignment that raises leaves the list as it was. -/
def FailsClean : Prop := ∀ l c (i : Int) v e l', Holds l c → setItem l (.num i) v = (.error e, l') → l' = l
theorem failsClean_refuted : ¬FailsClean := fun h => by
  have g := puts_read ((setItem_all.item lA cA 0 _ ⟨.int (2 ^ 70), none⟩ hA rfl (by decide)).1.wide (2 ^ 70) rfl (by decide)) (by decide)
  generalize hs : setItem lA (.num ((0 : Nat) : Int)) ⟨.int (2 ^ 70), none⟩ = s at g
  obtain ⟨o, l'⟩ := s
  obtain ⟨g1, g2, _⟩ := g; dsimp only at g1 g2; subst g1
  rw [h lA cA _ _ _ l' hA hs] at g2
  exact absurd g2 (by decide +kernel)

/-! ### _make_filename -/
def mnW (t : A := txt "0a1b2c3d") : World := slW [] [("secrets.token_hex", [t])]
/-- 5 bytes: the number of characters that are left, over 2, rounded up -/
theorem makeName_wrong1 : ¬Law MakeNameAt (fun a => argF "secrets.token_hex" (fun _ => [.int 5]) (makeName a)) := refutedBy makeName_iff () mnW
theorem makeName_wrong2 : ¬Law MakeNameAt (fun _ => do let h ← fn "secrets.token_hex" [.int 4]; let t ← lift (textL h); return .str (cs "psm_" ++ t)) := refutedBy makeName_iff () mnW
/-- The second assert is left out. -/
theorem makeName_wrong3 : ¬Law MakeNameAt (fun a => passL "AssertionError" (makeName a)) := refutedBy makeName_iff () (mnW (txt "0123456789ab"))

/-! ### SharedMemory() -/
abbrev IA := V × Option V × Option V × Option V × Option V
def siN : IA := (me1, none, some (.bool true), some (.int 8), none)
def siG : IA := (me1, some (.str (cs "a")), none, none, none)
def siW (o1 : A := int 3) (m : A := o 6) (fl : Int := 194) : World := slW [("_flags", int fl), ("_mode", int 384), ("_prepend_leading_slash", .ok (.bool true)), ("_fd", int 3), ("_name", txt "/a"), ("_track", .ok (.bool true)), ("_mmap", o 6), ("st_size", int 4096), ("unlink", .ok (mth "ul"))]
  [("secrets.token_hex", [txt "0a1b2c3d", txt "ffffffff"]), ("_posixshmem.shm_open", [o1, int 3]), ("os.fstat", [o 5]), ("mmap.mmap", [m]), ("memoryview", [o 7])]
theorem shmInit_wrong1 : ¬Law ShmInitAt (fun a => sk "os.ftruncate" (shmInit a)) := refutedBy shmInit_iff siN siW
/-- create is True when it is left out. -/
theorem shmInit_wrong2 : ¬Law ShmInitAt (fun a => shmInit (a.1, a.2.1, some (dflt a.2.2.1 (.bool true)), a.2.2.2)) := refutedBy shmInit_iff siG (siW (fl := 2))
/-- A block without create and size: size is 1 by default. -/
theorem shmInit_wrong3 : ¬Law ShmInitAt (fun a => shmInit (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2.1 (.int 1)), a.2.2.2.2)) := refutedBy shmInit_iff (me1, none, some (.bool true), none, none) siW
/-- track is False by default. -/
theorem shmInit_wrong4 : ¬Law ShmInitAt (fun a => shmInit (a.1, a.2.1, a.2.2.1, a.2.2.2.1, some (dflt a.2.2.2.2 (.bool false)))) := refutedBy shmInit_iff siG (siW (fl := 2))
/-- The name goes on without its slash. -/
theorem shmInit_wrong5 : ¬Law ShmInitAt (fun a => seeA "_prepend_leading_slash" (.ok (.bool false)) (shmInit a)) := refutedBy shmInit_iff siG (siW (fl := 2))
/-- A name that is taken ends it: no second turn. -/
theorem shmInit_wrong6 : ¬Law ShmInitAt (fun a => do match ← tryL (shmInit (a.1, some (dflt a.2.1 (.str (cs "psm_0a1b2c3d"))), a.2.2)) ["FileExistsError"] with | .inl e => fail e | .inr v => return v) := refutedBy shmInit_iff siN (siW (err "FileExistsError"))
/-- A failed mmap() leaves the block there. -/
theorem shmInit_wrong7 : ¬Law ShmInitAt (fun a => sk "ul" (shmInit a)) := refutedBy shmInit_iff siN (siW (m := ose))
theorem shmInit_wrong8 : ¬Law ShmInitAt (fun a => sk "resource_tracker.register" (shmInit a)) := refutedBy shmInit_iff siN siW
/-- The mode of the file is left out. -/
theorem shmInit_wrong9 : ¬Law ShmInitAt (fun a => nk "_posixshmem.shm_open" (shmInit a)) := refutedBy shmInit_iff siN siW
/-- The size that was asked for, and not the one of the block -/
theorem shmInit_wrong10 : ¬Law ShmInitAt (fun a => setTo "_size" (.int 8) (shmInit a)) := refutedBy shmInit_iff siN siW

/-! ### close, unlink, __del__ -/
def scW (f : Int := 3) (b : A := o 7) (r : A := .ok .none) : World := slW [("_buf", b), ("_mmap", o 6), ("_fd", int f), ("release", .ok (mth "re")), ("close", .ok (mth "cl")), ("_name", txt "/a"), ("_track", .ok (.bool true))] [("re", [r]), ("cl", [r])]
theorem shmClose_wrong1 : ¬Law ShmCloseAt (fun a => sk "re" (shmClose a)) := refutedBy shmClose_iff me1 scW
theorem shmClose_wrong2 : ¬Law ShmCloseAt (fun a => sk "os.close" (shmClose a)) := refutedBy shmClose_iff me1 scW
/-- `> 0` in the place of `>= 0` -/
theorem shmClose_wrong3 : ¬Law ShmCloseAt (fun a => seeA "_fd" (int (-1)) (shmClose a)) := refutedBy shmClose_iff me1 (scW 0)
theorem shmClose_wrong4 : ¬Law ShmCloseAt (fun a => setTo "_fd" (.int 0) (shmClose a)) := refutedBy shmClose_iff me1 scW
theorem shmClose_wrong5 : ¬Law ShmCloseAt (fun a => passL "BufferError" (shmClose a)) := refutedBy shmClose_iff me1 (scW (r := err "BufferError"))
def suW (r : A := .ok .none) (t : Bool := true) : World := slW [("_name", txt "/a"), ("_track", .ok (.bool t))] [("_posixshmem.shm_unlink", [r])]
theorem shmUnlink_wrong1 : ¬Law ShmUnlinkAt (fun a => sk "resource_tracker.unregister" (shmUnlink a)) := refutedBy shmUnlink_iff me1 suW
theorem shmUnlink_wrong2 : ¬Law ShmUnlinkAt (fun a => seeA "_track" (.ok (.bool true)) (shmUnlink a)) := refutedBy shmUnlink_iff me1 (suW (t := false))
/-- A block that is gone already is no error. -/
theorem shmUnlink_wrong3 : ¬Law ShmUnlinkAt (fun a => passL "OSError" (shmUnlink a)) := refutedBy shmUnlink_iff me1 (suW ose)
theorem shmUnlink_wrong4 : ¬Law ShmUnlinkAt (fun a => argF "_posixshmem.shm_unlink" (fun _ => [.str (cs "a")]) (shmUnlink a)) := refutedBy shmUnlink_iff me1 suW
def sdW (r : A) : World := slW [("close", .ok (mth "cl"))] [("cl", [r])]
theorem shmDel_wrong1 : ¬Law ShmDelAt (fun a => me a "close" []) := refutedBy shmDel_iff me1 (sdW ose)
/-- Every exception is taken. -/
theorem shmDel_wrong2 : ¬Law ShmDelAt (fun a => passL "BufferError" (shmDel a)) := refutedBy shmDel_iff me1 (sdW (err "BufferError"))
theorem shmDel_wrong3 : ¬Law ShmDelAt (fun a => sk "cl" (shmDel a)) := refutedBy shmDel_iff me1 (sdW (.ok .none))
/-- The block is destroyed too. -/
theorem shmDel_wrong4 : ¬Law ShmDelAt (fun a => do let v ← shmDel a; let _ ← tryL (me a "unlink" []) ["OSError", "AttributeError"]; return v) := refutedBy shmDel_iff me1 (sdW (.ok .none))

/-! ### What it shows of itself -/
def srW (n : A := txt "/a") (z : A := int 8) (p : Bool := true) : World := slW [("__class__", o 4), ("__name__", txt "SharedMemory"), ("name", txt "a"), ("size", z), ("_buf", o 7), ("_size", z), ("_name", n), ("_prepend_leading_slash", .ok (.bool p))] []
theorem shmReduce_wrong1 : ¬Law ShmReduceAt (fun a => do let c ← rd a "__class__"; let n ← rd a "name"; let z ← rd a "size"; return V.list [c, V.list [n, .bool true, z]]) := refutedBy shmReduce_iff me1 srW
theorem shmReduce_wrong2 : ¬Law ShmReduceAt (fun a => do let c ← rd a "__class__"; let n ← rd a "_name"; let z ← rd a "size"; return V.list [c, V.list [n, .bool false, z]]) := refutedBy shmReduce_iff me1 srW
theorem shmReduce_wrong3 : ¬Law ShmReduceAt (fun a => do let c ← rd a "__class__"; let n ← rd a "name"; let _ ← rd a "size"; return V.list [c, V.list [n, .bool false]]) := refutedBy shmReduce_iff me1 srW
theorem shmRepr_wrong1 : ¬Law ShmReprAt (fun a => do let c ← rd a "__class__"; let c ← rd c "__name__"; let c ← lift (fmtA c); let n ← rd a "name"; let n ← lift (fmtA n); let z ← rd a "size"; let z ← lift (fmtA z); return .str (c ++ (cs "(" ++ (n ++ (cs ", size=" ++ (z ++ cs ")")))))) := refutedBy shmRepr_iff me1 srW
theorem shmRepr_wrong2 : ¬Law ShmReprAt (fun a => andV (.str (cs "SharedMemory('a', 8)")) (shmRepr a)) := refutedBy shmRepr_iff me1 srW
theorem shmRepr_wrong3 : ¬Law ShmReprAt (fun a => seeA "__name__" (txt "Shm") (shmRepr a)) := refutedBy shmRepr_iff me1 srW
theorem shmBuf_wrong1 : ¬Law ShmBufAt (fun a => rd a "_mmap") := refutedBy shmBuf_iff me1 srW
/-- A new view for each read -/
theorem shmBuf_wrong2 : ¬Law ShmBufAt (fun a => do let b ← rd a "_buf"; fn "memoryview" [b]) := refutedBy shmBuf_iff me1 srW
/-- None for a closed block is an exception. -/
theorem shmBuf_wrong3 : ¬Law ShmBufAt (fun a => do let b ← rd a "_buf"; if b = .none then fail (Dt.valueX (cs "closed")) else return b) := refutedBy shmBuf_iff me1 (slW [("_buf", .ok .none)] [])
theorem shmName_wrong1 : ¬Law ShmNameAt (fun a => rd a "_name") := refutedBy shmName_iff me1 srW
/-- All slashes at the start go. -/
theorem shmName_wrong2 : ¬Law ShmNameAt (fun a => andV (.str (cs "a")) (shmName a)) := refutedBy shmName_iff me1 (srW (txt "//a"))
/-- The first character goes, also when it is no slash. -/
theorem shmName_wrong3 : ¬Law ShmNameAt (fun a => andV (.str (cs "sm")) (shmName a)) := refutedBy shmName_iff me1 (srW (txt "psm"))
theorem shmName_wrong4 : ¬Law ShmNameAt (fun a => seeA "_prepend_leading_slash" (.ok (.bool true)) (shmName a)) := refutedBy shmName_iff me1 (srW (p := false))
theorem shmSize_wrong1 : ¬Law ShmSizeAt (fun a => do let b ← rd a "_buf"; fn "len" [b]) := refutedBy shmSize_iff me1 srW
theorem shmSize_wrong2 : ¬Law ShmSizeAt (fun a => andV (.int 0) (shmSize a)) := refutedBy shmSize_iff me1 srW
theorem shmSize_wrong3 : ¬Law ShmSizeAt (fun a => do let z ← rd a "_size"; if z = .none then return .int 0 else return z) := refutedBy shmSize_iff me1 (srW (z := .ok .none))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
