import PyLean.TextLibs.Zm.GetSpec

/-! What `ZipFile.__init__` and the small methods do (Lib/zipfile/__init__.py:1448-1562, 1642-1710), step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

theorem tries_self (s : Zip × U) (k : Zip → Zip × U → Prop) (h : PyExc → Zip × U → Prop) : Tries (self_ s) k h ↔ k s.1 s := tries_ok _ _ _ _
theorem tries_set (f : Zip → Zip) (s : Zip × U) (k : Unit → Zip × U → Prop) (h : PyExc → Zip × U → Prop) : Tries (set_ f s) k h ↔ k () (f s.1, s.2) := tries_ok _ _ _ _

/-! ### Opening a file by its name -/

/-- The ways in which a file is opened for a mode of the archive, in the order in which they are tried -/
def modesOf (mode : T) : List T := if mode = cs "r" then [cs "rb"] else if mode = cs "w" then [cs "w+b", cs "wb"] else if mode = cs "x" then [cs "x+b", cs "xb"] else [cs "r+b", cs "w+b", cs "wb"]
/-- After an OSError the next way is tried; the outcome of the last one is that of all. -/
def Opens (t : T) : List T → U → Res U Nat → Prop
  | [], _, _ => False
  | m :: l, u, R => Tries (W.openF t m u) (fun n u => Ret R n u) fun e u => if W.isOS e = true ∧ l ≠ [] then Opens t l u R else Err R e u
def OpenSpec (f : T → T → M U Nat) : Prop := ∀ mode ∈ [cs "r", cs "w", cs "x", cs "a"], ∀ t u R, Opens W t (modesOf mode) u R ↔ R = f mode t u
theorem open_proven : OpenSpec W fun mode t => openLoop W t 4 ((modeDict.lookup mode).getD []) := by
  intro mode hm t u R
  have key : ∀ (l : List T) (k : Nat) (m : T), l = m :: l.tail → l.length ≤ k → (∀ i, i < l.length → modeDict.lookup (l.getD i []) = l[i + 1]?) → ∀ u, Opens W t l u R ↔ R = openLoop W t k m u := by
    intro l
    induction l with
    | nil => intro k m h; simp at h
    | cons a l ih =>
      intro k m h hk hl u
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
      simp only [List.tail_cons, List.cons.injEq, and_true] at h; subst h
      have h0 := hl 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      rw [then_run]
      simp only [Opens, openLoop]
      ways [then_try]
      refine tries_congr (fun n u => Iff.rfl) fun e u => ?_
      by_cases he : W.isOS e = true
      · simp only [he, if_true, true_and, h0]
        cases l with
        | nil => simp
        | cons b l =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, reduceCtorEq, not_false_eq_true, if_true]
          rw [ih k b rfl (by simp at hk ⊢; omega) (fun i hi => by have := hl (i + 1) (by simp at hi ⊢; omega); simpa using this) u]
          exact then_run
      · simp [he]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> refine key _ 4 _ rfl (by decide) (by decide) u

/-! ### `__init__` -/

/-- A new archive: the directory begins where the file is. A file that cannot tell its place gets a `_Tellable` around it, and the place 0; one that cannot tell or cannot seek is taken as not seekable. Only an AttributeError and an OSError count so. -/
def NewSteps : Unit → Zip × U → ZR U Unit → Prop := fun _ s R =>
  Tries (fpTell W ({ s.1 with didModify := true }, s.2)) (fun p s =>
      Tries (fpSeek W p none ({ s.1 with startDir := p }, s.2)) (fun _ s => Ret R () s) fun e s => if W.isAttr e = true ∨ W.isOS e = true then Ret R () ({ s.1 with seekable := false }, s.2) else Err R e s)
    fun e s => if W.isAttr e = true ∨ W.isOS e = true then Ret R () ({ s.1 with fp := s.1.fp.map fun f => .tl ⟨f.id, 0⟩, startDir := 0, seekable := false }, s.2) else Err R e s
theorem new_only : Only (NewSteps W) fun _ => initNew W := by
  intro a s R
  rw [then_run]
  simp only [initNew, NewSteps]
  ways [then_try, tries_bind, tries_pure, tries_self, tries_set]
  refine tries_congr (fun p s => ?_) fun e s => ?_
  · refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    by_cases h : attrOs W e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> simp only [attrOs, Bool.or_eq_true] at h <;> simp only [h, if_true, if_false]
    ways []
  · by_cases h : attrOs W e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> simp only [attrOs, Bool.or_eq_true] at h <;> simp only [h, if_true, if_false]
    ways []
    simp
/-- Appending: the directory is read, and the file goes to where it begins, to write over it. If the file is no archive (a BadZipFile, whatever was read until then stays), the file goes to its end, and the directory will begin there. -/
def AppendSteps : Unit → Zip × U → ZR U Unit → Prop := fun _ s R =>
  let bad := fun e (s : Zip × U) => if W.isBad e = true then FpSeek W 0 (some 2) s R fun s => FpTell W ({ s.1 with didModify := true }, s.2) R fun p s => Ret R () ({ s.1 with startDir := p }, s.2) else Err R e s
  Tries (realGet W s) (fun _ s => Tries (fpSeek W s.1.startDir none s) (fun _ s => Ret R () s) bad) bad
theorem append_only : Only (AppendSteps W) fun _ => initAppend W := by
  intro a s R
  rw [then_run]
  simp only [initAppend, AppendSteps]
  ways [then_try, tries_bind, tries_pure, tries_self]
  refine tries_congr (fun _ s => tries_congr (fun _ _ => Iff.rfl) ?_) ?_ <;> intro e s <;> by_cases h : W.isBad e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> ways [fpSeek_iff, fpTell_iff]
/-- What is done when `__init__` fails after the file is there: the archive has no file, the file loses its user, and the exception goes on. -/
def GiveUpSteps : PyExc → Zip × U → ZR U Unit → Prop := fun e s R => match s.1.fp with
  | some f => Then (fpclose W f ({ s.1 with fp := none }, s.2)) R fun _ s => Err R e s
  | none => Err R e s
theorem giveUp_only : Only (GiveUpSteps W) (giveUp W) := by
  intro e s R
  rw [then_run]
  simp only [giveUp, GiveUpSteps]
  ways []
  rcases h : s.1.fp with _ | f <;> dsimp only <;> ways []
  obtain ⟨z, u⟩ := s; cases z; simp only at h; subst h; exact Iff.rfl
/-- The attributes after the first part, :1457-1469 -/
def started (a : InitArgs P) (z : Zip) : Zip := { z with allow64 := a.allow64, didModify := false, debug := 0, names := [], files := [], compression := a.compression, level := a.level, mode := a.mode, pwd := none, comment := [], strict := a.strict, menc := a.menc }
/-- A name: the file is opened, and belongs to the archive. -/
def Named (mode t : T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := let z := { s.1 with passed := false, filename := some t }
  Wv.Sub (openLoop W t 4 ((modeDict.lookup mode).getD [])) z s.2 R fun n u => k ({ z with fp := some (.raw n) }, u)
def Given (a : InitArgs P) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := match a.file with
  | .like p => Wv.Sub (W.fspath p) s.1 s.2 R fun t u => Named W a.mode t (s.1, u) R k
  | .name t => Named W a.mode t s R k
  | .obj n => let z := { s.1 with passed := true, fp := some (.raw n) }; Wv.Sub (W.nameOf n) z s.2 R fun t u => k ({ z with filename := t }, u)
/-- The mode, then the method are checked, before anything is set; then all attributes get the values of the arguments or their first ones; then an encoding of names with another mode than 'r' is refused, and nothing has been opened. A path or a str is opened, any other object is the file. Then the
directory is read ('r'), a new one begun ('w', 'x'), or the end looked for ('a'); if that raises anything, the file is given up. -/
def InitSteps : InitArgs P → Zip × U → ZR U Unit → Prop := fun a s R =>
  if a.mode ∉ [cs "r", cs "w", cs "x", cs "a"] then Err R (.valueError "ZipFile requires mode 'r', 'w', 'x', or 'a'") s
  else Val (checkCompression W.mods a.compression) s R fun _ =>
    if (a.menc.getD []) ≠ [] ∧ a.mode ≠ cs "r" then Err R (.valueError "metadata_encoding is only supported for reading files") (started a s.1, s.2)
    else Given W a (started a s.1, s.2) R fun s =>
      Tries ((if a.mode = cs "r" then realGet W else if a.mode = cs "w" ∨ a.mode = cs "x" then initNew W else initAppend W) ({ s.1 with refCnt := 1, seekable := true, writing := false }, s.2)) (fun _ s => Ret R () s) fun e s => R = giveUp W e s
theorem init_only : Only (InitSteps W) (zInit W) := by
  intro a s R
  rw [then_run]
  simp only [zInit, InitSteps, Val, Given, Named, started]
  ways [Wv.lift_iff, then_try]
  refine ite_iff Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => ite_iff Iff.rfl ?_))
  have h0 : ∀ (s : Zip × U), (Tries ((if a.mode = cs "r" then realGet W else if a.mode = cs "w" ∨ a.mode = cs "x" then initNew W else initAppend W) s) (fun _ s => R = (.ok (), s)) fun e s => R = giveUp W e s) ↔
      Tries ((if a.mode = cs "r" then realGet W else if a.mode = cs "w" ∨ a.mode = cs "x" then initNew W else initAppend W) s) (fun a s => R = (.ok a, s)) fun e s => Then (giveUp W e s) R fun a s => R = (.ok a, s) :=
    fun s => tries_congr (fun _ _ => Iff.rfl) fun e s => then_run
  rcases a.file with p | t | n <;> dsimp only <;> ways [then_try] <;> goz <;> exact h0 _

/-! ### Small methods -/

/-- `<class [closed]>`; else what is known of the file: the repr of one that was given, or the name of one that was opened, and the mode -/
def ReprSteps : T → Zip × U → ZR U T → Prop := fun cls s R => match s.1.fp with
  | none => Ret R (cs "<" ++ cls ++ cs " [closed]>") s
  | some f => if s.1.passed = true then Wv.Sub (W.reprF f) s.1 s.2 R fun r u => Ret R (cs "<" ++ cls ++ cs " file=" ++ r ++ cs " mode=" ++ unicodeRepr s.1.mode ++ cs ">") (s.1, u)
    else match s.1.filename with
      | some t => Ret R (cs "<" ++ cls ++ cs " filename=" ++ unicodeRepr t ++ cs " mode=" ++ unicodeRepr s.1.mode ++ cs ">") s
      | none => Ret R (cs "<" ++ cls ++ cs " mode=" ++ unicodeRepr s.1.mode ++ cs ">") s
theorem repr_only : Only (ReprSteps W) (zRepr W) := by
  intro cls s R
  rw [then_run]
  simp only [zRepr, ReprSteps]
  ways []
  rcases s.1.fp with _ | f <;> dsimp only
  · ways []; rw [show cs " [closed]>" = cs " [closed]" ++ cs ">" from rfl]; simp only [List.append_assoc]
  · ways []
    refine ite_iff ?_ ?_
    · simp only [List.append_assoc]
    · rcases s.1.filename with _ | t <;> dsimp only <;> ways [] <;> simp only [List.append_assoc]
/-- `namelist`: the names of the entries, in the order of the list, a name as often as it is there; `infolist`: the entries themselves; `comment`: the bytes; `__enter__`: the archive itself, so nothing here. None of them changes anything or asks whether the archive is open. -/
def AsksSpec (names : Z U (List T)) (infos : Z U (List Nat)) (comment : Z U B) (enter : Z U Unit) : Prop :=
  ∀ s, names s = (.ok (s.1.files.map fun r => (s.1.objs.getD r {}).name), s) ∧ infos s = (.ok s.1.files, s) ∧ comment s = (.ok s.1.comment, s) ∧ enter s = (.ok (), s)
theorem asks_proven : AsksSpec (U := U) namelist infolist getComment zEnter := fun _ => ⟨rfl, rfl, rfl, rfl⟩
/-- The entry that the name has now; no other place is looked at. Else a KeyError with the repr of the name. -/
def GetinfoSpec (f : T → Z U Nat) : Prop := ∀ n s, (∀ r, s.1.names.lookup n = some r → f n s = (.ok r, s)) ∧ (s.1.names.lookup n = none → f n s = (.error (.keyError (str (cs "There is no item named " ++ unicodeRepr n ++ cs " in the archive"))), s))
theorem getinfo_proven : GetinfoSpec (U := U) getinfo := by
  refine fun n s => ⟨fun r h => ?_, fun h => ?_⟩ <;> simp only [getinfo, bind_run, self_, h] <;> rfl
/-- Bytes are kept; None, `b''` and any other object that is false take the password away; a true object that is no bytes is a TypeError and changes nothing. -/
def SetpwdSpec (f : Pwd → Z U Unit) : Prop := ∀ s, (∀ b, b ≠ [] → f (.bytes b) s = (.ok (), { s.1 with pwd := some b }, s.2)) ∧ (∀ p, p.truth = false → f p s = (.ok (), { s.1 with pwd := none }, s.2)) ∧
  ∀ c, f (.other true c) s = (.error (.typeError ("pwd: expected bytes, got " ++ str c)), s)
theorem setpwd_proven : SetpwdSpec (U := U) setpassword := by
  refine fun s => ⟨fun b h => ?_, fun p h => ?_, fun c => rfl⟩
  · cases b with | nil => exact absurd rfl h | cons => rfl
  · rcases p with (_ | _) | _ | ⟨_ | _, _⟩ <;> first | rfl | simp [Pwd.truth] at h
/-- An argument that is no bytes is a TypeError and changes nothing. More than 65535 bytes are cut, after a warning; then the comment is kept, and the directory will be written. -/
def SetCommentSteps : T ⊕ B → Zip × U → ZR U Unit → Prop := fun c s R => match c with
  | .inl t => Err R (.typeError ("comment: expected bytes, got " ++ str t)) s
  | .inr b => if b.length ≤ 65535 then Ret R () ({ s.1 with comment := b, didModify := true }, s.2)
    else Wv.Sub (W.warn (cs "Archive comment is too long; truncating to 65535 bytes")) s.1 s.2 R fun _ u => Ret R () ({ s.1 with comment := b.take 65535, didModify := true }, u)
theorem setComment_only : Only (SetCommentSteps W) (setComment W) := by
  intro c s R
  rw [then_run]
  rcases c with t | b <;> simp only [setComment, SetCommentSteps]
  · ways []; exact Iff.rfl
  · ways []
    by_cases h : b.length ≤ 65535
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
/-- The head, then for each entry the name in 46 places, the date, and the size in 12. A date of less than six numbers is a TypeError. -/
def Lines (out : T → M U Unit) : List Nat → Zip × U → ZR U Unit → Prop
  | [], s, R => Ret R () s
  | r :: l, s, R => let i := s.1.objs.getD r {}
    Val (dateText i.date) s R fun d => Wv.Sub (out (padR 46 i.name ++ [32] ++ d ++ [32] ++ padL 12 (Zf.dec i.fsize))) s.1 s.2 R fun _ u => Lines out l (s.1, u) R
def DirSteps (out : T → M U Unit) : Unit → Zip × U → ZR U Unit → Prop := fun _ s R =>
  Wv.Sub (out (cs "File Name                                             Modified             Size")) s.1 s.2 R fun _ u => Lines out s.1.files (s.1, u) R
theorem dir_only (out : T → M U Unit) : Only (DirSteps out) fun _ => printdir out := by
  intro a s R
  rw [then_run]
  simp only [printdir, DirSteps]
  ways []
  rw [show padR 46 (cs "File Name") ++ [32] ++ padL 19 (cs "Modified    ") ++ [32] ++ padL 12 (cs "Size") = cs "File Name                                             Modified             Size" from by decide]
  refine Wv.sub_congr fun _ u => ?_
  have h : ∀ l s, Lines out l s R ↔ Then (printdir.go out l s) R fun a s => R = (.ok a, s) := by
    intro l
    induction l with
    | nil => intro s; simp only [Lines, printdir.go, then_pure, Ret]
    | cons r l ih =>
      intro s
      simp only [Lines, printdir.go, Val]
      ways [Wv.lift_iff]
      exact and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun _ => Wv.sub_congr fun _ u => ih _)
  exact h _ _
end
end PyLean.TextLibs.Zm
