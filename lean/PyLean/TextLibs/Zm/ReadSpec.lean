import PyLean.TextLibs.Zm.InitSpec

/-! What `open(name, 'r')`, `read` and `testzip` do (Lib/zipfile/__init__.py:1660-1674, 1712-1827), step by step. The two objects that `open` makes have their own statements in Zf. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

abbrev SR (U α : Type) := Res (Shared × (Zip × U)) α
def bombErr (o : T) : PyExc := badZip (str (cs "Overlapped entries: " ++ unicodeRepr o ++ cs " (possible zip bomb)"))
/-- The bits 5 and 6 of the directory are refused; the name in the header, whose bit 11 is that of the header, must be the name in the directory; and the member must end before the next one begins. If the entry has the place of its own header as its end (two entries of one header), there is only a warning. -/
def FitSteps (i : Info) (utf : Bool) (f : B) (s : Shared × (Zip × U)) (R : SR U β) (k : Shared × (Zip × U) → Prop) : Prop :=
  if bit i.flags 5 = true then Err R (.named "NotImplementedError" "compressed patched data (flag bit 5)") s
  else if bit i.flags 6 = true then Err R (.named "NotImplementedError" "strong encryption (flag bit 6)") s
  else Wv.Sub (decodeName W utf f) s.1 s.2 R fun name z => if name ≠ i.orig then Err R (differ i.orig f) (s.1, z)
    else match i.endOffset with
      | none => k (s.1, z)
      | some e => if s.1.pos + i.csize > e then if some e = i.headerOffset then Wv.Sub (low (W.warn (cs "Overlapped entries: " ++ unicodeRepr i.orig ++ cs " (possible zip bomb)"))) s.1 z R fun _ z => k (s.1, z) else Err R (bombErr i.orig) (s.1, z) else k (s.1, z)
/-- 30 bytes with the signature, the name with the length that the header says, and the extra field is passed over. -/
def HeadSteps (n : Nat) (i : Info) (s : Shared × (Zip × U)) (R : SR U β) (k : Shared × (Zip × U) → Prop) : Prop :=
  Then (shRead (shOf W n) 30 s) R fun h s => if h.length ≠ 30 then Err R (badZip "Truncated file header") s
    else if h.take 4 ≠ [80, 75, 3, 4] then Err R (badZip "Bad magic number for file header") s
    else Then (shRead (shOf W n) (num h 26 2 : Nat) s) R fun f s =>
      if num h 28 2 ≠ 0 then Then (shSeek (shOf W n) (num h 28 2 : Nat) 1 s) R fun _ s => FitSteps W i (bit (num h 6 2 : Nat) 11) f s R k else FitSteps W i (bit (num h 6 2 : Nat) 11) f s R k
theorem local_fields (d : B) : unpack fmtLocal (d.drop 4) = [num d 4 1, num d 5 1, num d 6 2, num d 8 2, num d 10 2, num d 12 2, num d 14 4, num d 18 4, num d 22 4, num d 26 2, num d 28 2] := by
  simp [fmtLocal, unpack, F.size, num, List.drop_drop]
/-- The password. Without bit 0 none, whatever is given. Else the one that is given, or if that is false the one of the archive; an object that is true and no bytes is a TypeError, and without any there is a RuntimeError with the name as it was given. -/
def PwdSpec (f : Info → T → Option B → Pwd → Py (Option B)) : Prop := ∀ i nm own p, (bit i.flags 0 = false → f i nm own p = .ok none) ∧ (bit i.flags 0 = true →
  (∀ b, b ≠ [] → f i nm own (.bytes b) = .ok (some b)) ∧ (∀ c, f i nm own (.other true c) = .error (.typeError ("pwd: expected bytes, got " ++ str c))) ∧
  (p.truth = false → (∀ b, own = some b → b ≠ [] → f i nm own p = .ok (some b)) ∧ ((own.getD []) = [] → f i nm own p = .error (.named "RuntimeError" (str (cs "File " ++ nm ++ cs " is encrypted, password required for extraction"))))))
theorem pwd_proven : PwdSpec pickPwd := by
  intro i nm own p
  refine ⟨fun h => by simp [pickPwd, h], fun h => ⟨fun b hb => ?_, fun c => by simp [pickPwd, h, Pwd.truth, expected], fun hp => ⟨fun b ho hb => ?_, fun ho => ?_⟩⟩⟩
  · cases b with | nil => exact absurd rfl hb | cons => simp [pickPwd, h, Pwd.truth]
  · subst ho; cases b with | nil => exact absurd rfl hb | cons => simp [pickPwd, h, hp]
  · rcases own with _ | _ | _ <;> simp_all [pickPwd]
theorem sub_self (c : Shared) (s : Zip × U) (R : SR U β) (k : Zip → Zip × U → Prop) : Wv.Sub self_ c s R k ↔ k s.1 s := by unfold Wv.Sub self_; simp
/-- What is in the `try` of `open` -/
def MemberSteps (n : Nat) (i : Info) (nm : T) (p : Pwd) : Shared × (Zip × U) → SR U (Ext O) → Prop := fun s R =>
  HeadSteps W n i s R fun s => Val (pickPwd i nm s.2.1.pwd p) s R fun q => Then (within ({} : Ext O) (extInit (extOf W n) n (cs "rb") i q true) s) R fun x s => Ret R x.2 s
theorem member_iff (n : Nat) (i : Info) (nm : T) (p : Pwd) (s : Shared × (Zip × U)) (R : SR U (Ext O)) : MemberSteps W n i nm p s R ↔ R = openTry W n i nm p s := by
  rw [then_run]
  simp only [openTry, pastHeader, checkMember, MemberSteps, HeadSteps, FitSteps, Val, local_fields, List.getD_cons_zero, List.getD_cons_succ, sigFile, notImpl]
  ways [Wv.lift_iff, shTell]
  refine then_congr fun h s => ite_iff Iff.rfl (ite_iff Iff.rfl (then_congr fun f s => ite_iff (then_congr fun _ s => ?_) ?_))
  all_goals
    refine ite_iff Iff.rfl (ite_iff Iff.rfl (Wv.sub_congr fun name z => ite_iff Iff.rfl ?_))
    rcases i.endOffset with _ | e <;> dsimp only <;> ways [Wv.lift_iff, sub_self] <;> exact Iff.rfl
/-- The archive has one user more; a new `_SharedFile` begins at the header of the entry. A file without `seekable`, as a `_Tellable` is, or an entry without a place are AttributeErrors, after which the user is still counted. If anything after that raises, the `_SharedFile` is closed, so the count is as before, and the
exception goes on, unless closing raises another one. -/
def OpenReadSteps (nm : T) (p : Pwd) : Nat → Zip × U → ZR U (Reader O) → Prop := fun r s R =>
  let z := { s.1 with refCnt := s.1.refCnt + 1 }
  let i := s.1.objs.getD r {}
  match s.1.fp with
  | none => Err R (noAttr "seekable") (z, s.2)
  | some f => match i.headerOffset with
    | none => Err R (.named "AttributeError" "'zipfile.ZipInfo' object has no attribute 'header_offset'") (z, s.2)
    | some off => match f with
      | .tl _ => Err R (.named "AttributeError" "'_Tellable' object has no attribute 'seekable'") (z, s.2)
      | .raw n => Wv.Sub (W.look n) z s.2 R fun m u => ∃ R1, MemberSteps W n i nm p (⟨some n, off, 1, 2, 3, some m⟩, (z, u)) R1 ∧ match R1 with
        | (.ok e, sh, s) => Ret R ⟨n, e, sh⟩ s
        | (.error e, sh, s) => match shClose (shOf W n) (sh, s) with
          | (.ok _, _, s) => Err R e s
          | (.error e', _, s) => Err R e' s
theorem shared_iff (n : Nat) (off : Int) (s : Zip × U) (R : ZR U β) (k : Unit × Shared → Zip × U → Prop) :
    Then (within (⟨none, 0, 0, 0, 0, none⟩ : Shared) (shInit (fun n => low (W.look n)) n off 1 2 3) s) R k ↔ Wv.Sub (W.look n) s.1 s.2 R fun m u => k ((), ⟨some n, off, 1, 2, 3, some m⟩) (s.1, u) := by
  unfold within shInit Wv.Sub
  simp only [bind_run, set_, low]
  rcases W.look n s.2 with ⟨e | m, u⟩ <;> simp [then_ok, then_error]
theorem openRead_only (nm : T) (p : Pwd) : Only (OpenReadSteps W nm p) fun r => openRead W r nm p := by
  intro r s R
  rw [then_run]
  simp only [openRead, OpenReadSteps, Zip.obj]
  simp only [then_bind, Wv.self_iff, Wv.set_iff]
  rcases s.1.fp with _ | f <;> dsimp only
  · exact (then_raise _ _ _ _).symm
  rcases (s.1.objs.getD r {}).headerOffset with _ | off
  · cases f <;> exact (then_raise _ _ _ _).symm
  cases f with
  | tl t => exact (then_raise _ _ _ _).symm
  | raw n =>
    dsimp only
    rw [then_bind, shared_iff]
    refine Wv.sub_congr fun m u => ?_
    simp only [member_iff, exists_eq_left]
    rw [then_bind]
    unfold within tryX
    rcases openTry W n _ nm p (_, _) with ⟨e | x, sh, s'⟩
    · dsimp only
      rw [bind_run]
      rcases shClose (shOf W n) (sh, s') with ⟨e' | _, sh', s''⟩ <;> simp [raise_run, Err, then_error]
    · dsimp only; simp [Ret, then_ok, then_pure]
/-- A closed archive is a ValueError; then the name is looked up; then an archive that is being written is a ValueError. -/
def OpenSteps : Nm × Pwd → Zip × U → ZR U (Reader O) → Prop := fun a s R =>
  if s.1.fp = none then Err R (.valueError "Attempt to use ZIP archive that was already closed") s
  else let go := fun (r : Nat) (s : Zip × U) => if s.1.writing = true then Err R (.valueError "Can't read from the ZIP file while there is an open writing handle on it. Close the writing handle before trying to read.") s
      else R = openRead W r (a.1.repr W s.1) a.2 s
    match a.1 with
    | .info r => go r s
    | .name t => Then (getinfo t s) R go
theorem openR_only : Only (OpenSteps W) fun a => openR W a.1 a.2 := by
  intro a s R
  rw [then_run]
  simp only [openR, OpenSteps, busyRead, closedArchive]
  ways []
  refine ite_iff Iff.rfl ?_
  rcases a.1 with t | r <;> dsimp only <;> ways []
  · exact then_congr fun r s => ite_iff Iff.rfl then_run
  · exact ite_iff Iff.rfl then_run
/-- `with f: body`: the reader is closed after the body, whatever its outcome is, and an exception of that takes its place. -/
def Using (f : Reader O) (body : X (Shared × (Zip × U)) O α) (s : Zip × U) : ZR U α :=
  let r := body (f.ext, f.sh, s)
  let c := extClose (extOf W f.n) r.2
  (match c.1 with | .ok _ => r.1 | .error e => .error e, c.2.2.2)
theorem using_eq (f : Reader O) (body : X (Shared × (Zip × U)) O α) (s : Zip × U) : withReader W f body s = Using W f body s := by
  unfold withReader Using
  rw [bind_run]
  unfold onReader finallyX
  rcases body (f.ext, f.sh, s) with ⟨r, e, sh, s1⟩
  dsimp only
  rcases extClose (extOf W f.n) (e, sh, s1) with ⟨e' | _, e2, sh2, s2⟩ <;> dsimp only
  rcases r with e | a <;> dsimp only [pure_run]
/-- The member is opened, read to its end in one call, and closed. -/
def ReadSteps (fuel : Nat) : Nm × Pwd → Zip × U → ZR U B → Prop := fun a s R => Then (openR W a.1 a.2 s) R fun f s => R = Using W f (extRead (extOf W f.n) fuel none) s
theorem zRead_only (fuel : Nat) : Only (ReadSteps W fuel) fun a => zRead W fuel a.1 a.2 := by
  intro a s R
  rw [then_run]
  simp only [zRead, ReadSteps]
  ways [using_eq]
  exact then_congr fun f s => then_run
/-- Pieces of 2^20 bytes are read until one is empty. -/
def Away (n fuel : Nat) : Nat → Ext O × (Shared × (Zip × U)) → Res (Ext O × (Shared × (Zip × U))) Unit → Prop
  | 0, s, R => Err R .modelFuel s
  | k + 1, s, R => Then (extRead (extOf W n) fuel (some 1048576) s) R fun d s => if d = [] then Ret R () s else Away n fuel k s R
theorem away_iff (n fuel : Nat) : ∀ k s R, Away W n fuel k s R ↔ R = readAway W n fuel k s
  | 0, s, R => by rw [then_run]; simp only [Away, readAway, then_raise, Err]
  | k + 1, s, R => by
    rw [then_run]; simp only [Away, readAway]
    ways []
    exact then_congr fun d s => ite_iff Iff.rfl ((away_iff n fuel k s R).trans then_run)
/-- Each member of the list is opened by its name, so for a name that is there twice the last one is read twice, and read to its end. The first one for which that is a BadZipFile gives its name; any other exception goes on; None if there is none. -/
def TestSteps (fuel : Nat) : List Nat → Zip × U → ZR U (Option T) → Prop
  | [], s, R => Ret R none s
  | r :: l, s, R =>
    let bad := fun e (s : Zip × U) => if W.isBad e = true then Ret R (some (s.1.objs.getD r {}).name) s else Err R e s
    Tries (openR W (.name (s.1.objs.getD r {}).name) .none_ s) (fun f s => Tries (Using W f (readAway W f.n fuel fuel) s) (fun _ s => TestSteps fuel l s R) bad) bad
theorem test_only (fuel : Nat) : Only (fun (_ : Unit) s R => TestSteps W fuel s.1.files s R) fun _ => testzip W fuel := by
  intro a s R
  rw [then_run]
  simp only [testzip]
  ways []
  have key : ∀ l s, TestSteps W fuel l s R ↔ Then (testzip.go W fuel l s) R fun a s => R = (.ok a, s) := by
    intro l
    induction l with
    | nil => intro s; simp only [TestSteps, testzip.go, then_pure, Ret]
    | cons r l ih =>
      intro s
      simp only [TestSteps, testzip.go]
      ways [then_try, tries_bind, tries_pure, tries_self, using_eq, Zip.obj]
      refine tries_congr (fun f s => tries_congr (fun _ s => ?_) ?_) ?_
      · simp only [if_true]; exact ih s
      all_goals
        intro e s
        by_cases h : W.isBad e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true]
        ways []
        simp
  exact key _ _
end
end PyLean.TextLibs.Zm
