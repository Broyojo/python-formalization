import PyLean.TextLibs.Tar.Write
import PyLean.TextLibs.Tar.OpenSpec

/-!
The statements about what goes into an archive, and its listing: each step with what comes after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Zm (sortT)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

theorem copyfile_iff {U : Type} {W : CopyW U} {exc : String → PyExc} {a b : Option Int} {s : U} {k : Unit → U → Prop} {h : PyExc → U → Prop} : Tries (copyfileobj W exc a b s) k h ↔ CopyIs W exc (a, b) s k h := by
  have e : orSize b = if b = none ∨ b = some 0 then 16384 else b.getD 0 := by cases b <;> simp [orSize]
  unfold CopyIs copyfileobj; simp only [e]
  cases a with
  | none => rfl
  | some n =>
    dsimp only; rw [tries_ite]; refine ite_iff ?_ ?_
    · rw [tries_pure]
    · rw [tries_bind, ← times_is (fun s k => one_is.symm)]
      refine times_congr fun _ s => ?_
      rw [tries_ite]; by_cases c : n.fmod (if b = none ∨ b = some 0 then 16384 else b.getD 0) = 0
      · rw [ite_eq_left c, ite_eq_right (by simpa using c), tries_pure]
      · rw [ite_eq_right c, ite_eq_left c, one_is]
theorem say_iff {U E : Type} {W : OutW U E} {t : T} {s : U} {k : Unit → U → Prop} {h : PyExc → U → Prop} : Tries (safePrint W t s) k h ↔ PrintIs W t s k h := by
  unfold PrintIs safePrint; simp only [tries_bind]; refine tries_congr (fun e s => ?_) fun _ _ => Iff.rfl
  cases e with
  | none => simp only [tries_bind, tries_pure]
  | some e => simp only [tries_bind]

/-! ### Loops over a list and over the archive -/

/-- One item after the other, each with what the one before left -/
def Fold {S α β : Type} (step : α → β → S → (β → S → Prop) → Prop) : List α → β → S → (β → S → Prop) → Prop
  | [], b, s, k => k b s
  | x :: l, b, s, k => step x b s fun b s => Fold step l b s k
section
variable {U F E : Type}
theorem fold_iff {α β : Type} {body : α → β → AM U F β} {step : α → β → TF F × U → (β → TF F × U → Prop) → Prop} {h : PyExc → TF F × U → Prop} (H : ∀ x b s k, Tries (body x b s) k h ↔ step x b s k) : ∀ l b s k, Tries (eachIn body l b s) k h ↔ Fold step l b s k
  | [], b, s, k => by unfold eachIn Fold; exact tries_pure
  | x :: l, b, s, k => by
    unfold eachIn Fold; rw [tries_bind, H]
    have : (fun a s => Tries (eachIn body l a s) k h) = fun b s => Fold step l b s k := by funext b s; exact propext (fold_iff H l b s k)
    rw [this]
/-- The items of a list that is given; else those of the archive: each step of a generator of it, and then what is done with the member, until it ends. -/
def OverIs {α β : Type} (W : WalkW U F) (n : Nat) (inj : Mem → α) (src : Option (List α)) (h : PyExc → TF F × U → Prop) (step : α → β → TF F × U → (β → TF F × U → Prop) → Prop) (b : β) (s : TF F × U) (k : β → TF F × U → Prop) : Prop := match src with
  | some l => Fold step l b s k
  | none => Loop h (fun (v : It × β) s k => IterIs W n v.1 h s fun r s => match r with
      | (none, _) => k (.inr v.2) s
      | (some none, _) => h .modelFuel s
      | (some (some m), it) => step (inj m) v.2 s fun b s => k (.inl (it, b)) s) n (It.start, b) s k
theorem over_iff {α β : Type} {W : WalkW U F} {n : Nat} {inj : Mem → α} {src : Option (List α)} {body : α → β → AM U F β} {step : α → β → TF F × U → (β → TF F × U → Prop) → Prop} {h : PyExc → TF F × U → Prop} (H : ∀ x b s k, Tries (body x b s) k h ↔ step x b s k)
    {b : β} {s : TF F × U} {k : β → TF F × U → Prop} : Tries (eachOf W n inj src body b s) k h ↔ OverIs W n inj src h step b s k := by
  unfold eachOf OverIs; cases src with
  | some l => exact fold_iff H l b s k
  | none =>
    refine (loop_iff (fun v s k => ?_) n (It.start, b) s k).symm
    rw [tries_bind, ← iter_iff]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
    rcases r with ⟨_ | _ | m, it⟩
    · dsimp only; exact tries_pure.symm
    · dsimp only; exact tries_raise.symm
    · dsimp only; rw [tries_bind, H]
      have : (fun a s => Tries ((pure (Sum.inl (it, a)) : AM U F ((It × β) ⊕ β)) s) k h) = fun b s => k (.inl (it, b)) s := by funext b s; exact propext tries_pure
      rw [this]

/-! ### `gettarinfo` -/

variable {W : AddW U F E} {h : PyExc → TF F × U → Prop} {s : TF F × U}
/-- For a regular file: a hard link to a name in `inodes` for its inode, if links are not to be followed, it has more than one link, and that name is another; else a regular file, and unless the inode is 0 the name goes into `inodes`. The others by their type; readlink is asked for the target of a symbolic link, whose separators become '/'. Every other type is None. -/
def KindIs (W : AddW U F E) (name : T) (st : Stat) (arc : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option (B × T) → TF F × U → Prop) : Prop :=
  let file := k (some ([48], [])) (if st.ino = 0 then s else ({ s.1 with inodes := put s.1.inodes (st.ino, st.dev) arc }, s.2))
  if fileType st.mode = 8 then
    if s.1.dereference = false ∧ 1 < st.nlink then match get s.1.inodes (st.ino, st.dev) with
      | some n => if n = arc then file else k (some ([49], n)) s
      | none => file
    else file
  else if fileType st.mode = 4 then k (some ([53], [])) s
  else if fileType st.mode = 1 then k (some ([54], [])) s
  else if fileType st.mode = 10 then Out h (W.readlink name) s fun t s => k (some ([50], slashed W.paths.sep t)) s
  else if fileType st.mode = 2 then k (some ([51], [])) s
  else if fileType st.mode = 6 then k (some ([52], [])) s
  else k none s
theorem kind_iff {name : T} {st : Stat} {arc : T} {k : Option (B × T) → TF F × U → Prop} : Tries (kindOf W name st arc s) k h ↔ KindIs W name st arc h s k := by
  have keep : ∀ s k, Tries (regular.keep (F := F) (U := U) st arc s) k h ↔ k ([48], []) (if st.ino = 0 then s else ({ s.1 with inodes := put s.1.inodes (st.ino, st.dev) arc }, s.2)) := by
    intro s k; unfold regular.keep; by_cases c : st.ino = 0 <;> simp [c, tries_bind, tries_pure, tries_set]
  unfold kindOf KindIs; dsimp only; rw [tries_ite]; refine ite_iff ?_ ?_
  · unfold regular; pushO []
    by_cases c : s.1.dereference = false ∧ 1 < st.nlink
    · rw [ite_eq_left c, ite_eq_left c]; cases get s.1.inodes (st.ino, st.dev) with
      | none => exact keep _ _
      | some n =>
        dsimp only; by_cases d : arc = n
        · rw [ite_eq_left d.symm, tries_ite, ite_eq_right (by simpa using d)]; exact keep _ _
        · rw [ite_eq_right (Ne.symm d), tries_ite, ite_eq_left d, tries_pure]
    · rw [ite_eq_right c, ite_eq_right c]; exact keep _ _
  · pushO []
/-- A name from the dictionary; else it is asked for, a KeyError is '', and it goes into the dictionary. -/
def CachedIs (isA : String → PyExc → Bool) (ask : Int → M U T) (dict : TF F → List (Int × T)) (upd : TF F → List (Int × T) → TF F) (n : Int) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : T → TF F × U → Prop) : Prop := match get (dict s.1) n with
  | some t => k t s
  | none =>
    let new := fun t u => k t (upd s.1 (put (dict s.1) n t), u)
    Tries (ask n s.2) new fun e u => if isA "KeyError" e = true then new [] u else h e (s.1, u)
theorem cached_iff {ask : Int → M U T} {dict : TF F → List (Int × T)} {upd : TF F → List (Int × T) → TF F} {n : Int} {k : T → TF F × U → Prop} : Tries (cached W ask dict upd n s) k h ↔ CachedIs W.isA ask dict upd n h s k := by
  unfold cached CachedIs; pushC []; cases get (dict s.1) n with
  | some t => exact tries_pure
  | none => dsimp only; pushC []
/-- '' without the module -/
def NameForIs (isA : String → PyExc → Bool) (has : Bool) (ask : Int → M U T) (dict : TF F → List (Int × T)) (upd : TF F → List (Int × T) → TF F) (n : Int) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : T → TF F × U → Prop) : Prop :=
  if has = true then CachedIs isA ask dict upd n h s k else k [] s
theorem nameFor_iff {has : Bool} {ask : Int → M U T} {dict : TF F → List (Int × T)} {upd : TF F → List (Int × T) → TF F} {n : Int} {k : T → TF F × U → Prop} : Tries (nameFor W has ask dict upd n s) k h ↔ NameForIs W.isA has ask dict upd n h s k := by
  unfold nameFor NameForIs; rw [tries_ite, cached_iff, tries_pure]
/-- The rest of a member: size only for a regular file; names of the owners if `pwd` and `grp` are there, else ''; device numbers only for a device, if `os` has them; `_tarfile` is the archive. -/
def FilledIs (W : AddW U F E) (st : Stat) (arc : T) (id : Nat) (type : B) (link : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Mem → TF F × U → Prop) : Prop :=
  NameForIs W.isA W.hasPwd W.pwuid (·.unames) (fun s d => { s with unames := d }) st.uid h s fun uname s => NameForIs W.isA W.hasGrp W.grgid (·.gnames) (fun s d => { s with gnames := d }) st.gid h s fun gname s =>
    let fin := fun (a b : Int) s => k ⟨id, { (tiInit arc : TI Nat) with mode := some st.mode, uid := some st.uid, gid := some st.gid, size := if type = [48] then st.size else 0, mtime := st.mtime, type := type, linkname := link, uname := some uname, gname := some gname, devmajor := a, devminor := b, tarfile := some (some 0) }⟩ s
    if (type = [51] ∨ type = [52]) ∧ W.hasDev = true then Out h (W.major st.rdev) s fun a s => Out h (W.minor st.rdev) s fun b s => fin a b s else fin 0 0 s
theorem filled_iff {st : Stat} {arc : T} {id : Nat} {type : B} {link : T} {k : Mem → TF F × U → Prop} : Tries (filled W st arc id type link s) k h ↔ FilledIs W st arc id type link h s k := by
  unfold filled FilledIs; rw [tries_bind, ← nameFor_iff]; refine tries_congr (fun uname s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, ← nameFor_iff]; refine tries_congr (fun gname s => ?_) fun _ _ => Iff.rfl
  unfold devsOf; pushO []
/-- The name in the archive is `arcname`, or the name; without its drive, with '/' for the separators, without a '/' at its start. A new member; then the file is looked at: fstat for a file, stat to follow links, else lstat. Then the type; for a type that is not known the answer is None. -/
def NamedIs (W : AddW U F E) (name : T) (arcname : Option T) (fileobj : Option F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  Out h (W.drive (arcname.getD name)) s fun arc s =>
    let arc := (slashed W.paths.sep arc).dropWhile (· = 47)
    let s1 : TF F × U := ({ s.1 with made := s.1.made + 1 }, s.2)
    let kind := fun st s1 => KindIs W name st arc h s1 fun x s1 => match x with
      | none => k none s1
      | some (type, link) => FilledIs W st arc s.1.made type link h s1 fun m s => k (some m) s
    match fileobj with
    | some f => Out h (W.fileno f) s1 fun n s => Out h (W.fstat n) s kind
    | none => if s.1.dereference = true then Out h (W.stat name) s1 kind else Out h (W.lstat name) s1 kind
theorem named_iff {name : T} {arcname : Option T} {fileobj : Option F} {k : Option Mem → TF F × U → Prop} : Tries (named W name arcname fileobj s) k h ↔ NamedIs W name arcname fileobj h s k := by
  unfold named NamedIs; dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun arc u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_self, tries_bind, tries_set, tries_bind]; dsimp only
  have kind : ∀ (st : Stat) (s1 : TF F × U), Tries ((do match ← kindOf W name st ((slashed W.paths.sep arc).dropWhile (· = 47)) with
      | none => return none
      | some (type, link) => do return some (← filled W st ((slashed W.paths.sep arc).dropWhile (· = 47)) s.1.made type link) : AM U F (Option Mem)) s1) k h ↔ KindIs W name st ((slashed W.paths.sep arc).dropWhile (· = 47)) h s1 fun x s1 => match x with
      | none => k none s1
      | some (type, link) => FilledIs W st ((slashed W.paths.sep arc).dropWhile (· = 47)) s.1.made type link h s1 fun m s => k (some m) s := by
    intro st s1; rw [tries_bind, ← kind_iff]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    rcases x with _ | ⟨type, link⟩
    · dsimp only; exact tries_pure
    · dsimp only; rw [tries_bind, ← filled_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
  unfold look; cases fileobj with
  | some f => dsimp only; rw [tries_bind, tries_low]; exact tries_congr (fun n u => tries_low.trans (tries_congr (fun st u => kind st _) fun _ _ => Iff.rfl)) fun _ _ => Iff.rfl
  | none =>
    dsimp only; rw [tries_bind, tries_self, tries_ite]; refine ite_swap' (by simp) ?_ ?_
    · exact tries_low.trans (tries_congr (fun st u => kind st _) fun _ _ => Iff.rfl)
    · exact tries_low.trans (tries_congr (fun st u => kind st _) fun _ _ => Iff.rfl)
/-- The archive must be of mode a, w or x. With a file its name takes the place of the name. -/
def GettarIs (W : AddW U F E) (name : T) (arcname : Option T) (fileobj : Option F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  CheckIs (some (cs "awx")) h s fun _ s => match fileobj with
    | some f => Out h (W.nameOf f) s fun name s => NamedIs W name arcname fileobj h s k
    | none => NamedIs W name arcname fileobj h s k
theorem gettar_iff {name : T} {arcname : Option T} {fileobj : Option F} {k : Option Mem → TF F × U → Prop} : Tries (gettarinfo W name arcname fileobj s) k h ↔ GettarIs W name arcname fileobj h s k := by
  unfold gettarinfo GettarIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => ?_
  cases fileobj with
  | some f => dsimp only; rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => named_iff) fun _ _ => Iff.rfl
  | none => exact named_iff
/-! ### `list` -/

/-- The text for a member without its name: mode, owners, size or device numbers, time -/
def FrontIs (W : AddW U F E) (t : TI Nat) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let rest := fun (_ : Unit) u => PrintIs W.out (owner t.uname t.uid ++ [47] ++ owner t.gname t.gid) u (fun _ u =>
    PrintIs W.out (padL 10 (if t.type = [51] ∨ t.type = [52] then Zf.dec t.devmajor ++ [44] ++ Zf.dec t.devminor else Zf.dec t.size)) u (fun _ u =>
      if t.mtime = .none then PrintIs W.out (cs "????-??-?? ??:??:??") u k h else Go h (W.localtime t.mtime) u fun c u => PrintIs W.out (clockT c) u k h) h) h
  match t.mode with
  | none => PrintIs W.out (cs "??????????") u rest h
  | some m => Go h (W.filemode (Zf.orI (modeType t.type) m)) u fun x u => PrintIs W.out x u rest h
theorem front_iff {t : TI Nat} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop} : Tries (frontOne W t u) k h ↔ FrontIs W t h u k := by
  unfold frontOne FrontIs ischr isblk; cases t.mode <;> simp only [tries_bind, tries_ite, say_iff, decide_eq_true_eq] <;> rfl
/-- One line: with `verbose` the front; then the name, with a '/' for a directory; with `verbose` the linkname of a symbolic or a hard link; then the end of the line -/
def LineIs (W : AddW U F E) (verbose : Bool) (t : TI Nat) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let fin := fun (_ : Unit) u => Go h W.newline u k
  let name := fun (_ : Unit) u => PrintIs W.out (t.name ++ if t.type = [53] then [47] else []) u (fun _ u =>
    if verbose = true ∧ t.type = [50] then PrintIs W.out (cs "-> " ++ t.linkname) u fin h
    else if verbose = true ∧ t.type = [49] then PrintIs W.out (cs "link to " ++ t.linkname) u fin h
    else fin () u) h
  if verbose = true then FrontIs W t h u name else name () u
theorem line_iff {verbose : Bool} {t : TI Nat} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop} : Tries (listOne W verbose t u) k h ↔ LineIs W verbose t h u k := by
  have x : ¬(([50] : B) = [49]) := by decide
  unfold listOne LineIs isdir issym islnk
  by_cases a : t.type = [50]
  · cases verbose <;> simp only [a, x, tries_bind, tries_ite, tries_pure, front_iff, say_iff, decide_eq_true_eq, true_and, false_and, Bool.false_eq_true, and_true, and_false, if_true, if_false] <;> rfl
  · cases verbose <;> simp only [a, tries_bind, tries_ite, tries_pure, front_iff, say_iff, decide_eq_true_eq, true_and, false_and, Bool.false_eq_true, and_true, and_false, if_true, if_false] <;> rfl
/-- For an archive that is not closed: a line for each of the members, or of those of the archive -/
def ListIs (W : AddW U F E) (n : Nat) (verbose : Bool) (members : Option (List Mem)) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  CheckIs none h s fun _ s => OverIs W.toWalkW n id members h (fun m _ s k => LineIs W verbose m.ti (fun e u => h e (s.1, u)) s.2 fun a u => k a (s.1, u)) () s k
theorem list_iff {n : Nat} {verbose : Bool} {members : Option (List Mem)} {k : Unit → TF F × U → Prop} : Tries (listAll W n verbose members s) k h ↔ ListIs W n verbose members h s k := by
  unfold listAll ListIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => over_iff (fun m _ s k => ?_)
  rw [tries_low]; exact line_iff

/-! ### `addfile`, `add` -/

/-- `size` bytes are copied from the file, and bytes 0 up to a multiple of 512; the offset grows by that multiple. -/
def DataIs (W : FileW U F) (size : Int) (src : F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  CopyIs (pair W src s.1.fileobj) (.named "OSError") (some size, s.1.copybufsize) s.2 (fun _ u =>
    if size % 512 = 0 then k () ({ s.1 with offset := s.1.offset + size }, u)
    else Out h (W.write s.1.fileobj (List.replicate (512 - size % 512).toNat 0)) (s.1, u) fun _ s => k () ({ s.1 with offset := s.1.offset + (size / 512 + 1) * 512 }, s.2)) fun e u => h e (s.1, u)
theorem data_iff {W : FileW U F} {size : Int} {src : F} {k : Unit → TF F × U → Prop} : Tries (dataOf W size src s) k h ↔ DataIs W size src h s k := by
  have m : size.fmod 512 = size % 512 := Int.fmod_eq_emod_of_nonneg _ (by decide)
  have d : size.fdiv 512 = size / 512 := Int.fdiv_eq_ediv_of_nonneg _ (by decide)
  have g : 0 ≤ size % 512 := Int.emod_nonneg _ (by decide)
  unfold dataOf DataIs; dsimp only; rw [m, d, tries_bind, tries_self, tries_bind, tries_low, ← copyfile_iff]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  by_cases z : size % 512 = 0
  · have e : size / 512 * 512 = size := by omega
    rw [ite_eq_right (by omega), ite_eq_left z]; dsimp only; rw [tries_bind, tries_pure, tries_set, e]
  · rw [ite_eq_left (by omega), ite_eq_right z]; dsimp only; rw [tries_bind, tries_bind, tries_low]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_pure, tries_set]
/-- The archive must be of mode a, w or x, and a regular file with a size other than 0 needs a file. The member that goes in is a copy. Its header is written, and the offset grows by its length. With a file, also for a member that is no regular file, the data follow. At the end the copy is put into `members`. -/
def AddfileIs (W : FileW U F) (t : TI Nat) (fileobj : Option F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  CheckIs (some (cs "awx")) h s fun _ s =>
    if fileobj = none ∧ isreg t = true ∧ t.size ≠ 0 then h (.valueError "fileobj not provided for non zero-size regular file") s else
    let fin := fun (s1 : TF F × U) => k () ({ s1.1 with members := s1.1.members ++ [⟨s.1.made, t⟩] }, s1.2)
    Val h (tobuf W.txt t s.1.fmt s.1.encoding s.1.errors) ({ s.1 with made := s.1.made + 1 }, s.2) fun buf s => Out h (W.write s.1.fileobj buf) s fun _ s =>
      let s : TF F × U := ({ s.1 with offset := s.1.offset + buf.length }, s.2)
      match fileobj with
      | none => fin s
      | some src => DataIs W t.size src h s fun _ s => fin s
theorem addfile_iff {W : FileW U F} {t : TI Nat} {fileobj : Option F} {k : Unit → TF F × U → Prop} : Tries (addfile W t fileobj s) k h ↔ AddfileIs W t fileobj h s k := by
  unfold addfile AddfileIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => ?_
  rw [tries_ite]; refine ite_iff' (by simp) tries_raise ?_
  unfold copyOf; pushO []
  cases tobuf W.txt t s.1.fmt s.1.encoding s.1.errors with
  | error e => exact Iff.rfl
  | ok buf =>
    refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
    cases fileobj with
    | none => simp only [Option.toList, eachIn, tries_pure]
    | some f => simp only [Option.toList, eachIn, tries_bind, tries_pure, data_iff]
/-- A regular file is opened, added and closed, also after an exception, whose place an exception of close takes; for a directory with `recursive` the names in it are added after it, in the order of their code points; everything else is added without a file. -/
def PutIs (W : AddW U F E) (recursive : Bool) (again : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (name arc : T) (t : TI Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if isreg t = true then Out h (W.openF name (cs "rb")) s fun f s => AddfileIs W.toFileW t (some f) (fun e s => Out h (W.close f) s fun _ s => h e s) s fun _ s => Out h (W.close f) s k
  else AddfileIs W.toFileW t none h s fun _ s =>
    if isdir t = true ∧ recursive = true then Out h (W.listdir name) s fun l s =>
      Fold (fun x _ s k => Out h (W.paths.join name [x]) s fun p s => Out h (W.paths.join arc [x]) s fun a s => again p a h s k) (sortT l) () s k
    else k () s
theorem putIn_iff {recursive : Bool} {again : T → T → AM U F Unit} {step : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ p a h s k, Tries (again p a s) k h ↔ step p a h s k) {name arc : T} {t : TI Nat} {k : Unit → TF F × U → Prop} :
    Tries (putIn W recursive again name arc t s) k h ↔ PutIs W recursive step name arc t h s k := by
  unfold putIn PutIs; rw [tries_ite]; refine ite_iff ?_ ?_
  · pushO [addfile_iff]
  · by_cases d : isdir t = true
    · rw [ite_eq_left d, tries_bind, addfile_iff]
      have e : (fun (_ : Unit) (s : TF F × U) => Tries ((if recursive = true then do
          let l ← low (W.listdir name)
          eachIn (fun x _ => do let p ← low (W.paths.join name [x]); again p (← low (W.paths.join arc [x]))) (sortT l) ()
          else pure () : AM U F Unit) s) k h) = fun _ s => if isdir t = true ∧ recursive = true then Out h (W.listdir name) s fun l s =>
          Fold (fun x _ s k => Out h (W.paths.join name [x]) s fun p s => Out h (W.paths.join arc [x]) s fun a s => step p a h s k) (sortT l) () s k else k () s := by
        funext _ s; apply propext; rw [tries_ite]; refine ite_iff' (by simp [d]) ?_ tries_pure
        rw [tries_bind, tries_low]; refine tries_congr (fun l u => ?_) fun _ _ => Iff.rfl
        exact fold_iff (fun x _ s k => by pushO [H]) _ _ _ _
      rw [e]
    · rw [ite_eq_right d, addfile_iff]; simp only [d, false_and, ite_false, Bool.false_eq_true]
/-- A line of level 1 with the name; gettarinfo makes the member, and for None there is a line of level 1; the filter, if there is one, gives another, and for None there is a line of level 2. Then the member goes in. -/
def AddNewIs (W : AddW U F E) (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) (again : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (name arc : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  DbgIs W.toFileW 1 name h s fun _ s => GettarIs W name (some arc) none h s fun t s => match t with
    | none => DbgIs W.toFileW 1 (cs "tarfile: Unsupported type " ++ UnicodeObj.unicodeRepr name) h s k
    | some t => match filter with
      | none => PutIs W recursive again name arc t.ti h s k
      | some f => Tries (f t s) (fun t s => match t with | none => DbgIs W.toFileW 2 (cs "tarfile: Excluded " ++ UnicodeObj.unicodeRepr name) h s k | some t => PutIs W recursive again name arc t.ti h s k) h
theorem addNew_iff {filter : Option (Mem → AM U F (Option Mem))} {recursive : Bool} {again : T → T → AM U F Unit} {step : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ p a h s k, Tries (again p a s) k h ↔ step p a h s k)
    {name arc : T} {k : Unit → TF F × U → Prop} : Tries (addNew W filter recursive again name arc s) k h ↔ AddNewIs W filter recursive step name arc h s k := by
  unfold addNew AddNewIs; rw [tries_bind, ← dbg_iff]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, ← gettar_iff]; refine tries_congr (fun t s => ?_) fun _ _ => Iff.rfl
  cases t with
  | none => exact dbg_iff
  | some t => cases filter with
    | none => exact putIn_iff H
    | some f =>
      dsimp only; rw [tries_bind]; refine tries_congr (fun t s => ?_) fun _ _ => Iff.rfl
      cases t with
      | none => exact dbg_iff
      | some t => exact putIn_iff H
/-- One call, with `again` for the calls inside it. The archive must be of mode a, w or x. The archive itself is left out, with a line of level 2: its name is the absolute path of the name. An archive without a name is not compared. The name in the archive is `arcname`, or the name. -/
def AddOnceIs (W : AddW U F E) (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) (again : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (name : T) (arcname : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let new := fun s => AddNewIs W filter recursive again name (arcname.getD name) h s k
  CheckIs (some (cs "awx")) h s fun _ s => match s.1.name with
    | none => new s
    | some n => Out h (W.abspath name) s fun a s => if a = n then DbgIs W.toFileW 2 (cs "tarfile: Skipped " ++ UnicodeObj.unicodeRepr name) h s k else new s
/-- The calls inside a call are the same, with one level less. -/
def AddIs (W : AddW U F E) (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) : Nat → T → Option T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop
  | 0 => fun _ _ h s _ => h .modelFuel s
  | n + 1 => AddOnceIs W filter recursive fun p a => AddIs W filter recursive n p (some a)
theorem addOnce_iff {filter : Option (Mem → AM U F (Option Mem))} {recursive : Bool} {again : T → T → AM U F Unit} {step : T → T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ p a h s k, Tries (again p a s) k h ↔ step p a h s k)
    {name : T} {arcname : Option T} {k : Unit → TF F × U → Prop} : Tries (addOnce W filter recursive again name arcname s) k h ↔ AddOnceIs W filter recursive step name arcname h s k := by
  unfold addOnce AddOnceIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => ?_
  rw [tries_bind, tries_self]; cases s.1.name with
  | none => exact addNew_iff H
  | some n =>
    dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun a u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_ite]; exact ite_iff dbg_iff (addNew_iff H)
theorem add_iff {filter : Option (Mem → AM U F (Option Mem))} {recursive : Bool} : ∀ (n : Nat) (name : T) (arcname : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop), Tries (add W filter recursive n name arcname s) k h ↔ AddIs W filter recursive n name arcname h s k
  | 0, _, _, _, _, _ => tries_raise
  | n + 1, _, _, _, _, _ => addOnce_iff fun p a h s k => add_iff n p (some a) h s k

/-! ### As statements about a run -/

def GettarSpec (g : ∀ {U F E : Type}, AddW U F E → T → Option T → Option F → AM U F (Option Mem)) : Prop := ∀ (U F E : Type) (W : AddW U F E), Only (fun (a : T × Option T × Option F) s R => GettarIs W a.1 a.2.1 a.2.2 (Err R) s (Ret R)) fun a => g W a.1 a.2.1 a.2.2
theorem gettar_spec : GettarSpec gettarinfo := fun _ _ _ _ _ _ _ => by rw [run_iff]; exact gettar_iff.symm
def ListSpec (g : ∀ {U F E : Type}, AddW U F E → Nat → Bool → Option (List Mem) → AM U F Unit) : Prop := ∀ (U F E : Type) (W : AddW U F E) (n : Nat), Only (fun (a : Bool × Option (List Mem)) s R => ListIs W n a.1 a.2 (Err R) s (Ret R)) fun a => g W n a.1 a.2
theorem list_spec : ListSpec listAll := fun _ _ _ _ _ _ _ _ => by rw [run_iff]; exact list_iff.symm
def AddfileSpec (g : ∀ {U F : Type}, FileW U F → TI Nat → Option F → AM U F Unit) : Prop := ∀ (U F : Type) (W : FileW U F), Only (fun (a : TI Nat × Option F) s R => AddfileIs W a.1 a.2 (Err R) s (Ret R)) fun a => g W a.1 a.2
theorem addfile_spec : AddfileSpec addfile := fun _ _ _ _ _ _ => by rw [run_iff]; exact addfile_iff.symm
def AddSpec (g : ∀ {U F E : Type}, AddW U F E → Option (Mem → AM U F (Option Mem)) → Bool → Nat → T → Option T → AM U F Unit) : Prop := ∀ (U F E : Type) (W : AddW U F E) (filter : Option (Mem → AM U F (Option Mem))) (recursive : Bool) (n : Nat), Only (fun (a : T × Option T) s R => AddIs W filter recursive n a.1 a.2 (Err R) s (Ret R)) fun a => g W filter recursive n a.1 a.2
theorem add_spec : AddSpec add := fun _ _ _ _ _ _ _ _ _ _ => by rw [run_iff]; exact (add_iff _ _ _ _ _ _).symm
end
end PyLean.TextLibs.Taf
