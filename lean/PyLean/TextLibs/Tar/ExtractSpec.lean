import PyLean.TextLibs.Tar.Extract
import PyLean.TextLibs.Tar.WriteSpec

/-!
The statements about what is taken out of an archive: each step with what comes after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Zm (sortT leT)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F E G : Type} {W : ExW U F E G} {h : PyExc → TF F × U → Prop} {s : TF F × U}

/-! ### The filter -/

/-- None: `extraction_filter`, where None is data_filter, a str is a TypeError, and every other object is taken as it is. An object that can be called is taken as it is. Every other object is looked up among the three names; it must be there. -/
def GetFilterIs (xf : XArg G) (a : FArg G) (R : Py (Flt G)) : Prop := match a with
  | .none_ => match xf with
    | .none_ => R = .ok .data
    | .text _ => R = .error (.typeError "String names are not supported for TarFile.extraction_filter. Use a function such as tarfile.data_filter directly.")
    | .obj g => R = .ok (.given g)
  | .call g => R = .ok (.given g)
  | .text n => (n = cs "fully_trusted" ∧ R = .ok .trusted) ∨ (n = cs "tar" ∧ R = .ok .tar) ∨ (n = cs "data" ∧ R = .ok .data) ∨
      (n ∉ [cs "fully_trusted", cs "tar", cs "data"] ∧ R = .error (.valueError (Zf.str (cs "filter " ++ UnicodeObj.unicodeRepr n ++ cs " not found"))))
  | .other r none => R = .error (.valueError (Zf.str (cs "filter " ++ r ++ cs " not found")))
  | .other r (some e) => R = .error (if e.className = "KeyError" then .valueError (Zf.str (cs "filter " ++ r ++ cs " not found")) else e)
theorem getFilter_iff {xf : XArg G} {a : FArg G} {R : Py (Flt G)} : GetFilterIs xf a R ↔ R = getFilter xf a := by
  unfold GetFilterIs getFilter getFilter.notFound; cases a with
  | none_ => cases xf <;> exact Iff.rfl
  | call g => exact Iff.rfl
  | other r e => cases e <;> exact Iff.rfl
  | text n =>
    have x : cs "fully_trusted" ≠ cs "tar" := by decide
    have y : cs "fully_trusted" ≠ cs "data" := by decide
    have z : cs "tar" ≠ cs "data" := by decide
    dsimp only
    by_cases a : n = cs "fully_trusted"
    · subst a; simp [x, y]
    · by_cases b : n = cs "tar"
      · subst b; simp [x.symm, z]
      · by_cases c : n = cs "data"
        · subst c; simp [y.symm, z.symm]
        · simp [a, b, c]
/-- fully_trusted_filter gives the member itself; the other two the member itself if nothing is to change, else a new member with the new attributes; a filter that was given does what it does, also to the archive. -/
def RunIs (W : ExW U F E G) (f : Flt G) (m : Mem) (path : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  let ours := fun data => AttrsIs W.paths m.ti path data s.2 (fun r u => if r = {} then k (some m) (s.1, u) else
      Go (fun e u => h e (s.1, u)) (W.paths.copy false m.ti) u fun t u => k (some ⟨s.1.made, Given t r⟩) ({ s.1 with made := s.1.made + 1 }, u)) fun e u => h e (s.1, u)
  match f with
  | .trusted => k (some m) s
  | .given g => Tries (W.call g m path s) k h
  | .tar => ours false
  | .data => ours true
theorem replace_iff {U I : Type} {copy : Bool → TI I → M U (TI I)} {t : TI I} {a : Repl} {u : U} {k : TI I → U → Prop} {h : PyExc → U → Prop} : Tries (tiReplace copy t a false u) k h ↔ Go h (copy false t) u fun t u => k (Given t a) u := by
  have e := fun R => replace_only (U := U) copy (t, a, false) u R
  unfold ReplaceIs at e; dsimp only [Go] at e ⊢
  rcases c : copy false t u with ⟨x | x, u1⟩
  · have : tiReplace copy t a false u = (.error x, u1) := ((e (.error x, u1)).1 (by rw [c, tries_error]; rfl)).symm
    rw [this, tries_error, tries_error]
  · have : tiReplace copy t a false u = (.ok (Given x a), u1) := ((e (.ok (Given x a), u1)).1 (by rw [c, tries_ok]; rfl)).symm
    rw [this, tries_ok, tries_ok]
theorem run_filter_iff {f : Flt G} {m : Mem} {path : T} {k : Option Mem → TF F × U → Prop} : Tries (runFilter W f m path s) k h ↔ RunIs W f m path h s k := by
  have ours : ∀ data, Tries (runFilter.named m (filterWith W.paths data m.ti path) s) k h ↔ AttrsIs W.paths m.ti path data s.2 (fun r u => if r = {} then k (some m) (s.1, u) else
      Go (fun e u => h e (s.1, u)) (W.paths.copy false m.ti) u fun t u => k (some ⟨s.1.made, Given t r⟩) ({ s.1 with made := s.1.made + 1 }, u)) fun e u => h e (s.1, u) := by
    intro data
    unfold runFilter.named filterWith copyOf; rw [attrs_iff]; pushO []; refine tries_congr (fun r u => ?_) fun _ _ => Iff.rfl
    refine ite_swap' (by simp) ?_ ?_
    · rw [replace_iff]; exact tries_congr (fun t u => by simp) fun _ _ => Iff.rfl
    · simp
  cases f with
  | trusted => exact tries_pure
  | given g => exact Iff.rfl
  | tar => exact ours false
  | data => exact ours true

/-! ### Errors -/

/-- The same exception if errorlevel is above 1; else a line of level 1 with its text -/
def NonfatalIs (W : FileW U F) (e : PyExc) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if 1 < s.1.errorlevel then h e s else DbgIs W 1 (cs "tarfile: " ++ cs e.message) h s k
theorem nonfatal_iff {e : PyExc} {k : Unit → TF F × U → Prop} : Tries (nonfatal W e s) k h ↔ NonfatalIs W.toFileW e h s k := by
  unfold nonfatal NonfatalIs; pushO [dbg_iff]
/-- The same exception if errorlevel is above 0; else a line of level 1: for an OSError with its strerror, and the repr of its filename unless that is None; for the others with class and text -/
def FatalIs (W : ExW U F E G) (e : PyExc) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if 0 < s.1.errorlevel then h e s else DbgIs W.toFileW 1 (cs "tarfile: " ++ if W.isA "OSError" e = true then (W.osInfo e).1 ++ (match (W.osInfo e).2 with | none => [] | some n => [32] ++ n) else cs e.className ++ [32] ++ cs e.message) h s k
theorem fatal_iff {e : PyExc} {k : Unit → TF F × U → Prop} : Tries (fatal W e s) k h ↔ FatalIs W e h s k := by
  unfold fatal FatalIs; pushO [dbg_iff]; refine ite_iff Iff.rfl ?_
  by_cases c : W.isA "OSError" e = true
  · rw [ite_eq_left c, ite_eq_left c]; cases (W.osInfo e).2 <;> simp [dbg_iff, List.append_assoc]
  · rw [ite_eq_right c, ite_eq_right c]; simp [dbg_iff, List.append_assoc]
def NoFixupIs (W : FileW U F) (name reason : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  DbgIs W 2 (cs "tarfile: Not fixing up directory " ++ UnicodeObj.unicodeRepr name ++ cs " (" ++ reason ++ cs ")") h s k
theorem noFixup_iff {name reason : T} {k : Unit → TF F × U → Prop} : Tries (noFixup W name reason s) k h ↔ NoFixupIs W.toFileW name reason h s k := dbg_iff

/-! ### The methods that make files -/

/-- Without a mode mkdir gets no mode, else 0o700. A FileExistsError counts only if the target is no directory. -/
def MakedirIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Tries (W.mkdir target (t.mode.map fun _ => 0o700) s.2) (fun _ u => k () (s.1, u)) fun e u =>
    if W.isA "FileExistsError" e = true then Out h (W.isdirP target) (s.1, u) fun d s => if d = true then k () s else h e s else h e (s.1, u)
theorem makedir_iff {t : TI Nat} {target : T} {k : Unit → TF F × U → Prop} : Tries (makedir W t target s) k h ↔ MakedirIs W t target h s k := by
  have e : (if t.mode = none then none else some 0o700) = t.mode.map fun _ => (0o700 : Int) := by cases t.mode <;> simp
  unfold makedir MakedirIs; rw [e]; pushC []; refine tries_congr (fun _ _ => Iff.rfl) fun e u => ite_iff (tries_congr (fun d u => ?_) fun _ _ => Iff.rfl) Iff.rfl
  exact ite_swap' (by simp) Iff.rfl Iff.rfl
/-- So many bytes from the archive to the file. If there are fewer it is a ReadError "unexpected end of data". -/
def PieceIs (W : ExW U F E G) (n : Int) (f : F) (h : PyExc → TF F × U → Prop) (s0 : TF F) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  CopyIs (pair W.toFileW s0.fileobj f) readErr (some n, s0.copybufsize) s.2 (fun a u => k a (s.1, u)) fun e u => h e (s.1, u)
/-- What is written into the target: for a sparse member each piece at its place, and the file is cut off at `size`; else `size` bytes -/
def InsideIs' (W : ExW U F E G) (t : TI Nat) (f : F) (h : PyExc → TF F × U → Prop) (s0 : TF F) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop := match t.sparse with
  | some l => Fold (fun (p : Int × Int) _ s k => Out h (W.seek f p.1) s fun _ s => PieceIs W p.2 f h s0 s k) l () s fun _ s => Out h (W.seek f t.size) s fun _ s => Out h (W.truncate f) s k
  | none => PieceIs W t.size f h s0 s k
/-- The archive's file goes to the data; the target is opened for "wb", written, and closed, also after an exception, whose place one of close takes. -/
def MakefileIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Out h (W.seek s.1.fileobj t.offsetData) s fun _ s1 => Out h (W.openF target (cs "wb")) s1 fun f s1 =>
    InsideIs' W t f (fun e s => Out h (W.close f) s fun _ s => h e s) s.1 s1 fun _ s => Out h (W.close f) s k
theorem piece_iff {n : Int} {f : F} {s0 : TF F} {k : Unit → TF F × U → Prop} : Tries (low (copyfileobj (pair W.toFileW s0.fileobj f) readErr (some n) s0.copybufsize) s) k h ↔ PieceIs W n f h s0 s k := by
  rw [tries_low]; exact copyfile_iff
theorem makefile_iff {t : TI Nat} {target : T} {k : Unit → TF F × U → Prop} : Tries (makefile W t target s) k h ↔ MakefileIs W t target h s k := by
  unfold makefile MakefileIs withNew; rw [tries_bind, tries_self, tries_bind, tries_low]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun f u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_finally]; unfold InsideIs'; simp only [tries_low]
  cases t.sparse with
  | none => dsimp only; exact piece_iff
  | some l =>
    dsimp only; rw [tries_bind]
    refine (fold_iff (step := fun p _ s1 k => Out (fun e s => Out h (W.close f) s fun _ s => h e s) (W.seek f p.1) s1 fun _ s1 => PieceIs W p.2 f (fun e s => Out h (W.close f) s fun _ s => h e s) s.1 s1 k) (fun p _ s1 k => ?_) l () _ _).trans ?_
    · rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => piece_iff) fun _ _ => Iff.rfl
    · have e : (fun (a : Unit) s => Tries ((do low (W.seek f t.size); low (W.truncate f) : AM U F Unit) s) (fun _ s => Out h (W.close f) s k) fun e s => Out h (W.close f) s fun _ s => h e s) = fun _ s => Out (fun e s => Out h (W.close f) s fun _ s => h e s) (W.seek f t.size) s fun _ s => Out (fun e s => Out h (W.close f) s fun _ s => h e s) (W.truncate f) s fun _ s => Out h (W.close f) s k := by
        funext _ s; apply propext; pushO []
      exact iff_of_eq (congrArg _ e)
/-- As `makefile`, and then a line of level 1 -/
def MakeunknownIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  MakefileIs W t target h s fun _ s => DbgIs W.toFileW 1 (cs "tarfile: Unknown file type " ++ PyLean.TextLibs.Re.bytesRepr t.type ++ cs ", extracted as regular file.") h s k
theorem makeunknown_iff {t : TI Nat} {target : T} {k : Unit → TF F × U → Prop} : Tries (makeunknown W t target s) k h ↔ MakeunknownIs W t target h s k := by
  unfold makeunknown MakeunknownIs; pushO [makefile_iff, dbg_iff]
end
section
variable {U F E G : Type} {W : ExW U F E G} {h : PyExc → U → Prop} {u : U}
/-- mkfifo, if `os` has it; else an ExtractError -/
def FifoIs (W : ExW U F E G) (target : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := if W.hasMkfifo = true then Go h (W.mkfifo target) u k else h (exErr "fifo not supported by system") u
theorem fifo_iff {target : T} {k : Unit → U → Prop} : Tries (makefifo W target u) k h ↔ FifoIs W target h u k := by unfold makefifo FifoIs; pushO []
/-- An ExtractError if `os` has no mknod or no makedev. The device number is made; then mknod gets the mode, or 0o600, with the bit of a block device or else of a character device. -/
def DeviceIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  if W.hasMknod = true ∧ W.hasMakedev = true then Go h (W.makedev t.devmajor t.devminor) u fun d u => Go h (W.mknod target (Zf.orI (t.mode.getD 0o600) (if t.type = [52] then 0o060000 else 0o020000)) d) u k
  else h (exErr "special devices not supported by system") u
theorem device_iff {t : TI Nat} {target : T} {k : Unit → U → Prop} : Tries (makedevice W t target u) k h ↔ DeviceIs W t target h u k := by
  have e : (if isblk t = true then Zf.orI (t.mode.getD 0o600) 0o060000 else Zf.orI (t.mode.getD 0o600) 0o020000) = Zf.orI (t.mode.getD 0o600) (if t.type = [52] then 0o060000 else 0o020000) := by unfold isblk; by_cases c : t.type = [52] <;> simp [c]
  unfold makedevice DeviceIs; dsimp only; rw [e, tries_ite]; refine ite_swap' ?_ tries_raise ?_
  · cases W.hasMknod <;> cases W.hasMakedev <;> simp
  · pushO []
/-- An id: the old one if the name is None or '', or if the module is missing, or for a KeyError; else what the module says for the name -/
def IdIs (W : ExW U F E G) (has : Bool) (ask : T → M U Int) (name : Option T) (old : Option Int) (h : PyExc → U → Prop) (u : U) (k : Option Int → U → Prop) : Prop :=
  match name with
  | some n => if n ≠ [] ∧ has = true then Tries (ask n u) (fun i u => k (some i) u) (fun e u => if W.isA "KeyError" e = true then k old u else h e u) else k old u
  | none => k old u
theorem id_iff {has : Bool} {ask : T → M U Int} {name : Option T} {old : Option Int} {k : Option Int → U → Prop} : Tries (idOf W has ask name old u) k h ↔ IdIs W has ask name old h u k := by
  unfold idOf IdIs; rcases name with _ | _ | ⟨c, r⟩
  · exact tries_pure
  · simp [tries_pure]
  · cases has
    · simp [tries_pure]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, ite_true]; pushC []
/-- Only if `os` has geteuid and it gives 0. Without `numeric` the group is asked for the name of the group and then the user for that of the user; -1 stands for None. lchown for a symbolic link, if `os` has it, else chown. An OSError or an OverflowError of this last call is an ExtractError. -/
def ChownIs (W : ExW U F E G) (t : TI Nat) (target : T) (numeric : Bool) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let own := fun (us gr : Option Int) u => Tries ((if t.type = [50] ∧ W.hasLchown = true then W.lchown else W.chown) target (us.getD (-1)) (gr.getD (-1)) u) k fun e u => if W.isA "OSError" e = true ∨ W.isA "OverflowError" e = true then h (exErr "could not change owner") u else h e u
  if W.hasGeteuid = true then Go h W.geteuid u fun i u => if i = 0 then
      (if numeric = true then own t.uid t.gid u else IdIs W W.hasGrp W.grnam t.gname t.gid h u fun gr u => IdIs W W.hasPwd W.pwnam t.uname t.uid h u fun us u => own us gr u) else k () u
  else k () u
theorem chown_iff {t : TI Nat} {target : T} {numeric : Bool} {k : Unit → U → Prop} : Tries (chown W t target numeric u) k h ↔ ChownIs W t target numeric h u k := by
  have own : ∀ (us gr : Option Int) u, Tries (catch_ (fun e => W.isA "OSError" e || W.isA "OverflowError" e) (if issym t = true ∧ W.hasLchown = true then W.lchown target (us.getD (-1)) (gr.getD (-1)) else W.chown target (us.getD (-1)) (gr.getD (-1))) (fun _ => raise (exErr "could not change owner")) u) k h ↔ Tries ((if t.type = [50] ∧ W.hasLchown = true then W.lchown else W.chown) target (us.getD (-1)) (gr.getD (-1)) u) k fun e u => if W.isA "OSError" e = true ∨ W.isA "OverflowError" e = true then h (exErr "could not change owner") u else h e u := by
    intro us gr u; rw [tries_catch]; unfold issym
    have e : (if decide (t.type = [50]) = true ∧ W.hasLchown = true then W.lchown target (us.getD (-1)) (gr.getD (-1)) else W.chown target (us.getD (-1)) (gr.getD (-1))) = (if t.type = [50] ∧ W.hasLchown = true then W.lchown else W.chown) target (us.getD (-1)) (gr.getD (-1)) := by by_cases c : t.type = [50] <;> cases W.hasLchown <;> simp [c]
    rw [e]; simp only [tries_raise, Bool.or_eq_true]
  unfold chown ChownIs; dsimp only
  cases W.hasGeteuid with
  | false => pushO [Bool.false_eq_true, ite_false]
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, tries_bind, tries_bind]; refine tries_congr (fun i u => ?_) fun _ _ => Iff.rfl
    rw [tries_pure, tries_ite]; refine ite_iff' (by simp) ?_ tries_pure
    cases numeric with
    | true => pushO [own, reduceCtorEq, ite_false, ite_true, Bool.true_eq_false]
    | false => pushO [own, id_iff, reduceCtorEq, ite_false, ite_true, Bool.false_eq_true]
/-- Nothing without a mode; else chmod, whose OSError is an ExtractError -/
def ChmodIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := match t.mode with
  | none => k () u
  | some m => Tries (W.chmod target m u) k fun e u => h (if W.isA "OSError" e = true then exErr "could not change mode" else e) u
theorem chmod_iff {t : TI Nat} {target : T} {k : Unit → U → Prop} : Tries (chmod W t target u) k h ↔ ChmodIs W t target h u k := by
  unfold chmod ChmodIs; cases t.mode with
  | none => exact tries_pure
  | some m => dsimp only; rw [tries_catch]; refine tries_congr (fun _ _ => Iff.rfl) fun e u => ?_; rw [tries_raise]; cases W.isA "OSError" e <;> simp
/-- Nothing without a time, or if `os` has no utime; else utime with it as both times, whose OSError is an ExtractError -/
def UtimeIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  if t.mtime = .none ∨ W.hasUtime = false then k () u else Tries (W.utime target t.mtime u) k fun e u => h (if W.isA "OSError" e = true then exErr "could not change modification time" else e) u
theorem utime_iff {t : TI Nat} {target : T} {k : Unit → U → Prop} : Tries (utime W t target u) k h ↔ UtimeIs W t target h u k := by
  unfold utime UtimeIs; rw [tries_ite, tries_ite, tries_catch]
  have e : Tries (W.utime target t.mtime u) k (fun e s => if W.isA "OSError" e = true then Tries (raise (exErr "could not change modification time") s) k h else h e s) ↔ Tries (W.utime target t.mtime u) k fun e u => h (if W.isA "OSError" e = true then exErr "could not change modification time" else e) u :=
    tries_congr (fun _ _ => Iff.rfl) fun e u => by rw [tries_raise]; cases W.isA "OSError" e <;> simp
  rw [e, tries_pure]; by_cases a : t.mtime = .none <;> cases W.hasUtime <;> simp [a]
end

/-! ### Links, and one member -/

section
variable {U F E G : Type} {W : ExW U F E G}
/-- For a symbolic link: what is at the target goes away; symlink with the linkname, on Windows with its separators; done. For a hard link: only if what `_link_target` names is there; what is at the target goes away; link with the real path; done. -/
def TryLinkIs (W : ExW U F E G) (t : TI Nat) (target : T) (h : PyExc → U → Prop) (u : U) (k : Bool → U → Prop) : Prop :=
  let clear := fun (go : U → Prop) u => Go h (W.lexists target) u fun b u => if b = true then Go h (W.unlink target) u fun _ u => go u else go u
  if t.type = [50] then clear (fun u => Go h (W.symlink (if W.nt = true then t.linkname.map fun c => if c = 47 then W.paths.sep else c else t.linkname) target) u fun _ u => k true u) u
  else match t.linkTarget with
    | none => h (.named "AttributeError" "'TarInfo' object has no attribute '_link_target'") u
    | some l => Go h (W.exists_ l) u fun b u => if b = true then clear (fun u => Go h (W.realpath l) u fun r u => Go h (W.link r target) u fun _ u => k true u) u else k false u
theorem tryLink_iff {t : TI Nat} {target : T} {h : PyExc → U → Prop} {u : U} {k : Bool → U → Prop} : Tries (tryLink W t target u) k h ↔ TryLinkIs W t target h u k := by
  unfold tryLink TryLinkIs issym; rw [tries_ite]; refine ite_iff' (by simp) ?_ ?_
  · pushO []
  · cases t.linkTarget with
    | none => exact tries_raise
    | some l => pushO []
variable {h : PyExc → TF F × U → Prop} {s : TF F × U}
/-- Without a filter the member is extracted. With one it needs the root; the filter gets a copy of the member with the name of the link, and then the member itself; None from one of them ends it. A FilterError, an OSError and an ExtractError of these two calls is a LinkFallbackError. -/
def FallbackIs (W : ExW U F E G) (again : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (t : TI Nat) (m : Mem) (filter : Option (Flt G)) (root : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop := match filter, root with
  | none, _ => again m h s k
  | some _, none => h (exErr "makelink_with_filter: if filter_function is not None, extraction_root must also not be None") s
  | some f, some root =>
    let bad := fun e s => if isFilterE e = true ∨ W.isA "OSError" e = true ∨ isExtractE e = true then h (fexc (fallbackErr t t.name m.ti.name)) s else h e s
    RunIs W f ⟨s.1.made, { m.ti with name := t.name }⟩ root bad ({ s.1 with made := s.1.made + 1 }, s.2) fun x s => match x with
      | none => k () s
      | some _ => RunIs W f m root bad s fun x s => match x with | none => k () s | some m => again m h s k
theorem fallback_iff {again : Mem → AM U F Unit} {step : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ m h s k, Tries (again m s) k h ↔ step m h s k) {t : TI Nat} {m : Mem} {filter : Option (Flt G)} {root : Option T} {k : Unit → TF F × U → Prop} :
    Tries (fallback W again t m filter root s) k h ↔ FallbackIs W step t m filter root h s k := by
  unfold fallback FallbackIs; cases filter with
  | none => exact H _ _ _ _
  | some f => cases root with
    | none => exact tries_raise
    | some root =>
      dsimp only; unfold copyOf; pushC []; simp only [Bool.or_eq_true, or_assoc]
      rw [← run_filter_iff]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
      cases x with
      | none => dsimp only; pushO []
      | some _ =>
        dsimp only; rw [← run_filter_iff]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
        cases x with
        | none => dsimp only; exact tries_pure
        | some m => exact H _ _ _ _
/-- The link is made; or, if it cannot be made (`linkE`) or there is nothing for a hard link, the member that it means is found. A KeyError of that is an ExtractError if making the link has failed. -/
def MakelinkIs (W : ExW U F E G) (n : Nat) (again : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (m0 : Mem) (target : T) (filter : Option (Flt G)) (root : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let find := fun (failed : Bool) u => TargetIs W.toWalkW n m0 (fun e s => h (if W.isA "KeyError" e = true ∧ failed = true then exErr "unable to resolve link inside archive" else e) s) (s.1, u) fun m s => FallbackIs W again m0.ti m filter root h s k
  TryLinkIs W m0.ti target (fun e u => if W.isA "AttributeError" e = true ∨ W.isA "NotImplementedError" e = true ∨ W.isA "OSError" e = true then find true u else h e (s.1, u)) s.2 fun made u => if made = true then k () (s.1, u) else find false u
theorem makelink_iff {n : Nat} {again : Mem → AM U F Unit} {step : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ m h s k, Tries (again m s) k h ↔ step m h s k) {m0 : Mem} {target : T} {filter : Option (Flt G)} {root : Option T} {k : Unit → TF F × U → Prop} :
    Tries (makelinkWith W n again m0 target filter root s) k h ↔ MakelinkIs W n step m0 target filter root h s k := by
  have find : ∀ failed s, Tries ((do
      let m ← catch_ (W.isA "KeyError") (linkTarget W.toWalkW n m0) fun e => raise (if failed = true then exErr "unable to resolve link inside archive" else e)
      fallback W again m0.ti m filter root : AM U F Unit) s) k h ↔ TargetIs W.toWalkW n m0 (fun e s => h (if W.isA "KeyError" e = true ∧ failed = true then exErr "unable to resolve link inside archive" else e) s) s fun m s => FallbackIs W step m0.ti m filter root h s k := by
    intro failed s; rw [tries_bind, tries_catch, ← target_iff]; refine tries_congr (fun m s => fallback_iff H) fun e s => ?_
    rw [tries_raise]; cases W.isA "KeyError" e <;> simp
  unfold makelinkWith MakelinkIs linkE; rw [tries_bind, tries_catch, tries_bind, tries_low, ← tryLink_iff]
  refine tries_congr (fun b u => ?_) fun e u => ite_iff' (by simp [or_assoc]) ?_ Iff.rfl
  · dsimp only; rw [tries_pure, tries_ite, tries_pure]; exact ite_iff Iff.rfl (find false _)
  · rw [tries_pure, tries_ite, ite_eq_right (by decide)]; exact find true _
/-- The directory above the target is made if it has a name and is not there. -/
def UpperIs (W : ExW U F E G) (target : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  Go h (W.paths.dirname target) u fun d u => if d = [] then k () u else Go h (W.exists_ d) u fun b u => if b = true then k () u else Go h (W.makedirs d) u k
theorem upper_iff {target : T} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop} : Tries (makeUpper W target u) k h ↔ UpperIs W target h u k := by
  unfold makeUpper UpperIs; pushO []; refine tries_congr (fun d u => ite_swap' Iff.rfl (tries_congr (fun b u => ite_swap' (by simp) Iff.rfl Iff.rfl) fun _ _ => Iff.rfl) Iff.rfl) fun _ _ => Iff.rfl
/-- By the type of the member, in this order: regular file ('0', NUL, '7', 'S'), directory, fifo, device, link; every other type that is not supported as a file of an unknown type, and the rest as a file -/
def MakeOneIs (W : ExW U F E G) (n : Nat) (again : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (m0 : Mem) (target : T) (filter : Option (Flt G)) (root : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let t := m0.ti
  let up := fun e u => h e (s.1, u)
  if t.type = [48] ∨ t.type = [0] ∨ t.type = [55] ∨ t.type = [83] then MakefileIs W t target h s k
  else if t.type = [53] then MakedirIs W t target h s k
  else if t.type = [54] then FifoIs W target up s.2 fun a u => k a (s.1, u)
  else if t.type = [51] ∨ t.type = [52] then DeviceIs W t target up s.2 fun a u => k a (s.1, u)
  else if t.type = [49] ∨ t.type = [50] then MakelinkIs W n again m0 target filter root h s k
  else if t.type = [76] ∨ t.type = [75] then MakefileIs W t target h s k
  else MakeunknownIs W t target h s k
theorem makeOne_iff {n : Nat} {again : Mem → AM U F Unit} {step : Mem → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ m h s k, Tries (again m s) k h ↔ step m h s k) {m0 : Mem} {target : T} {filter : Option (Flt G)} {root : Option T} {k : Unit → TF F × U → Prop} :
    Tries (makeOne W n again m0 target filter root s) k h ↔ MakeOneIs W n step m0 target filter root h s k := by
  have big : ∀ {p q a b c d : Prop} [Decidable p] [Decidable q], (p ↔ q) → (a ↔ c) → (¬q → (b ↔ d)) → ((if p then a else b) ↔ if q then c else d) := by
    intro p q a b c d _ _ e h1 h2
    by_cases x : q
    · rw [ite_eq_left (e.2 x), ite_eq_left x]; exact h1
    · rw [ite_eq_right fun y => x (e.1 y), ite_eq_right x]; exact h2 x
  unfold makeOne MakeOneIs isreg isdir isfifo ischr isblk islnk issym; simp only [tries_ite, tries_low, decide_eq_true_eq]
  refine big (by simp) makefile_iff fun a => big Iff.rfl makedir_iff fun b => big Iff.rfl fifo_iff fun c => big Iff.rfl device_iff fun d => big Iff.rfl (makelink_iff H) fun e => ?_
  refine ite_swap' ?_ makeunknown_iff makefile_iff
  simp only [not_or] at a d e
  simp [supported, a, b, c, d, e]
/-- owner, and unless it is a symbolic link mode and time -/
def SetAllIs (W : ExW U F E G) (t : TI Nat) (target : T) (numeric : Bool) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  ChownIs W t target numeric h u fun _ u => if t.type = [50] then k () u else ChmodIs W t target h u fun _ u => UtimeIs W t target h u k
theorem setAll_iff {t : TI Nat} {target : T} {numeric : Bool} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop} : Tries (setAll W t target numeric u) k h ↔ SetAllIs W t target numeric h u k := by
  unfold setAll SetAllIs issym; rw [tries_bind, ← chown_iff]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  rw [tries_ite]; refine ite_swap' (by simp) ?_ tries_pure
  rw [tries_bind, ← chmod_iff]; exact tries_congr (fun _ u => utime_iff) fun _ _ => Iff.rfl
/-- The target is without '/' at its end, and has the separators of the system. The directory above it; a line of level 1 with the name, for a link with its linkname; the file itself; and with `setAttrs` the attributes -/
def MemberOnceIs (W : ExW U F E G) (n : Nat) (again : Mem → T → Option (Flt G) → Option T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop) (m0 : Mem) (target : T) (setAttrs numeric : Bool) (filter : Option (Flt G)) (root : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let target := (rstrip [47] target).map fun c => if c = 47 then W.paths.sep else c
  UpperIs W target (fun e u => h e (s.1, u)) s.2 fun _ u => DbgIs W.toFileW 1 (if m0.ti.type = [49] ∨ m0.ti.type = [50] then m0.ti.name ++ cs " -> " ++ m0.ti.linkname else m0.ti.name) h (s.1, u) fun _ s =>
    MakeOneIs W n (fun m => again m target filter root) m0 target filter root h s fun _ s => if setAttrs = true then SetAllIs W m0.ti target numeric (fun e u => h e (s.1, u)) s.2 fun a u => k a (s.1, u) else k () s
theorem memberOnce_iff {n : Nat} {again : Mem → T → Option (Flt G) → Option T → AM U F Unit} {step : Mem → T → Option (Flt G) → Option T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop} (H : ∀ m t f r h s k, Tries (again m t f r s) k h ↔ step m t f r h s k)
    {m0 : Mem} {target : T} {setAttrs numeric : Bool} {filter : Option (Flt G)} {root : Option T} {k : Unit → TF F × U → Prop} : Tries (memberOnce W n again m0 target setAttrs numeric filter root s) k h ↔ MemberOnceIs W n step m0 target setAttrs numeric filter root h s k := by
  unfold memberOnce MemberOnceIs; dsimp only; rw [tries_bind, tries_low, ← upper_iff]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  have e : (if islnk m0.ti = true ∨ issym m0.ti = true then m0.ti.name ++ cs " -> " ++ m0.ti.linkname else m0.ti.name) = if m0.ti.type = [49] ∨ m0.ti.type = [50] then m0.ti.name ++ cs " -> " ++ m0.ti.linkname else m0.ti.name := by unfold islnk issym; simp only [decide_eq_true_eq]
  dsimp only; rw [e, tries_bind, ← dbg_iff]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, ← makeOne_iff fun m h s k => H m _ filter root h s k]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
  rw [tries_ite, tries_pure, tries_low]; exact ite_iff setAll_iff Iff.rfl
/-- The member that a link means is extracted in the same way, with the same target, with attributes, by name of the owner, and with one level less. -/
def MemberIs (W : ExW U F E G) (n : Nat) : Nat → Mem → T → Bool → Bool → Option (Flt G) → Option T → (PyExc → TF F × U → Prop) → TF F × U → (Unit → TF F × U → Prop) → Prop
  | 0 => fun _ _ _ _ _ _ h s _ => h .modelFuel s
  | j + 1 => MemberOnceIs W n fun m target filter root => MemberIs W n j m target true false filter root
theorem member_iff {n : Nat} : ∀ (j : Nat) (m : Mem) (target : T) (setAttrs numeric : Bool) (filter : Option (Flt G)) (root : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop), Tries (extractMember W n j m target setAttrs numeric filter root s) k h ↔ MemberIs W n j m target setAttrs numeric filter root h s k
  | 0, _, _, _, _, _, _, _, _, _ => tries_raise
  | j + 1, _, _, _, _, _, _, _, _, _ => memberOnce_iff fun m t f r h s k => member_iff j m t true false f r h s k
end
end PyLean.TextLibs.Taf
