import PyLean.TextLibs.Tar.ExtractSpec

/-!
The statements about `extract`, `extractall` and `extractfile`, and all of this file as statements about a run.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Zm (leT)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F E G : Type} {W : ExW U F E G} {h : PyExc → TF F × U → Prop} {s : TF F × U}
/-- A name is looked up by `getmember`; a member is taken as it is. -/
def MemberOfIs (W : ExW U F E G) (n : Nat) (member : T ⊕ Mem) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Mem → TF F × U → Prop) : Prop := match member with
  | .inl name => GetmemberIs W.toWalkW n name h s k
  | .inr m => k m s
theorem memberOf_iff {n : Nat} {member : T ⊕ Mem} {k : Mem → TF F × U → Prop} : Tries (memberOf W n member s) k h ↔ MemberOfIs W n member h s k := by
  unfold memberOf MemberOfIs; cases member with
  | inl name => exact getmember_iff
  | inr m => exact tries_pure
/-- What the filter gives. An OSError, a UnicodeEncodeError and a FilterError go to `_handle_fatal_error`, an ExtractError to `_handle_nonfatal_error`; if that returns the answer is None. -/
def TryFilterIs (W : ExW U F E G) (f : Flt G) (m : Mem) (path : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  RunIs W f m path (fun e s => if W.isA "OSError" e = true ∨ W.isA "UnicodeEncodeError" e = true ∨ isFilterE e = true then FatalIs W e h s fun _ s => k none s
    else if isExtractE e = true then NonfatalIs W.toFileW e h s fun _ s => k none s else h e s) s k
theorem tryFilter_iff {f : Flt G} {m : Mem} {path : T} {k : Option Mem → TF F × U → Prop} : Tries (tryFilter W f m path s) k h ↔ TryFilterIs W f m path h s k := by
  unfold tryFilter TryFilterIs; rw [tries_try, ← run_filter_iff]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  simp only [Bool.or_eq_true, or_assoc]
  by_cases a : W.isA "OSError" e = true ∨ W.isA "UnicodeEncodeError" e = true ∨ isFilterE e = true
  · simp only [ite_eq_left a]; pushO [fatal_iff]
  · simp only [ite_eq_right a]; cases isExtractE e
    · simp
    · simp only [ite_true]; pushO [nonfatal_iff]
/-- The member as it is, or found by its name, and what the filter gives for it. For None there is a line of level 2 and the answer is None. A hard link is copied, and `_link_target` of the copy is path/linkname. -/
def GetExtractIs (W : ExW U F E G) (n : Nat) (member : T ⊕ Mem) (f : Flt G) (path : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option (Mem × Mem) → TF F × U → Prop) : Prop :=
  MemberOfIs W n member h s fun m s => TryFilterIs W f m path h s fun r s => match r with
    | none => DbgIs W.toFileW 2 (cs "tarfile: Excluded " ++ UnicodeObj.unicodeRepr m.ti.name) h s fun _ s => k none s
    | some r => if r.ti.type = [49] then Out h (W.paths.join path [r.ti.linkname]) ({ s.1 with made := s.1.made + 1 }, s.2) fun l s1 => k (some (⟨s.1.made, { r.ti with linkTarget := some l }⟩, m)) s1 else k (some (r, m)) s
theorem getExtract_iff {n : Nat} {member : T ⊕ Mem} {f : Flt G} {path : T} {k : Option (Mem × Mem) → TF F × U → Prop} : Tries (getExtract W n member f path s) k h ↔ GetExtractIs W n member f path h s k := by
  unfold getExtract GetExtractIs; rw [tries_bind, ← memberOf_iff]; refine tries_congr (fun m s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, ← tryFilter_iff]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  cases r with
  | none => pushO [dbg_iff]
  | some r => unfold copyOf islnk; pushO [decide_eq_true_eq]
/-- The archive must be of mode r. The member goes to path/name. An OSError and a UnicodeEncodeError go to `_handle_fatal_error`, an ExtractError to `_handle_nonfatal_error`; all others come out. -/
def ExtractOneIs (W : ExW U F E G) (n j : Nat) (t : Mem) (path : T) (setAttrs numeric : Bool) (f : Option (Flt G)) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let bad := fun e s => if W.isA "OSError" e = true ∨ W.isA "UnicodeEncodeError" e = true then FatalIs W e h s k else if isExtractE e = true then NonfatalIs W.toFileW e h s k else h e s
  CheckIs (some (cs "r")) h s fun _ s => Out bad (W.paths.join path [t.ti.name]) s fun p s => MemberIs W n j t p setAttrs numeric f (some path) bad s k
theorem extractOne_iff {n j : Nat} {t : Mem} {path : T} {setAttrs numeric : Bool} {f : Option (Flt G)} {k : Unit → TF F × U → Prop} : Tries (extractOne W n j t path setAttrs numeric f s) k h ↔ ExtractOneIs W n j t path setAttrs numeric f h s k := by
  unfold extractOne ExtractOneIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => ?_
  rw [tries_try]; refine (tries_congr (fun _ _ => Iff.rfl) (h' := fun e s => if W.isA "OSError" e = true ∨ W.isA "UnicodeEncodeError" e = true then FatalIs W e h s k else if isExtractE e = true then NonfatalIs W.toFileW e h s k else h e s) fun e s => ?_).trans ?_
  · simp only [Bool.or_eq_true]
    by_cases a : W.isA "OSError" e = true ∨ W.isA "UnicodeEncodeError" e = true
    · simp only [ite_eq_left a]; exact fatal_iff
    · simp only [ite_eq_right a]; cases isExtractE e
      · simp
      · simp only [ite_true]; exact nonfatal_iff
  · rw [tries_bind, tries_low]; exact tries_congr (fun p u => member_iff _ _ _ _ _ _ _ _ _ _) fun _ _ => Iff.rfl
/-- The filter function; then the member and its filtered version; if there is one it is extracted, with `set_attrs` and `numeric_owner` as they are given, and the filter for a link that is replaced. -/
def ExtractIs (W : ExW U F E G) (n j : Nat) (xf : XArg G) (member : T ⊕ Mem) (path : T) (setAttrs numeric : Bool) (a : FArg G) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Val h (getFilter xf a) s fun f s => GetExtractIs W n member f path h s fun r s => match r with
    | none => k () s
    | some (t, _) => ExtractOneIs W n j t path setAttrs numeric (some f) h s k
theorem extract_iff {n j : Nat} {xf : XArg G} {member : T ⊕ Mem} {path : T} {setAttrs numeric : Bool} {a : FArg G} {k : Unit → TF F × U → Prop} : Tries (extract W n j xf member path setAttrs numeric a s) k h ↔ ExtractIs W n j xf member path setAttrs numeric a h s k := by
  unfold extract ExtractIs; rw [tries_bind, tries_lift]; refine val_congr (fun f s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, ← getExtract_iff]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  rcases r with _ | ⟨t, _⟩
  · exact tries_pure
  · exact extractOne_iff

/-! ### `extractall` -/

/-- What is at path/name is looked at with lstat: if there is nothing, or no directory, a line says so; else it gets owner, times and mode, in this order. -/
def FixDirIs (W : ExW U F E G) (t : TI Nat) (path : T) (numeric : Bool) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Out h (W.paths.join path [t.name]) s fun p s => Tries (W.lstat p s.2) (fun st u =>
    if fileType st.mode = 4 then ChownIs W t p numeric (fun e u => h e (s.1, u)) u fun _ u => UtimeIs W t p (fun e u => h e (s.1, u)) u fun _ u => ChmodIs W t p (fun e u => h e (s.1, u)) u fun a u => k a (s.1, u)
    else NoFixupIs W.toFileW t.name (cs "not a directory") h (s.1, u) k) fun e u =>
      if W.isA "FileNotFoundError" e = true then NoFixupIs W.toFileW t.name (cs "missing") h (s.1, u) k else h e (s.1, u)
theorem fixDir_iff {t : TI Nat} {path : T} {numeric : Bool} {k : Unit → TF F × U → Prop} : Tries (fixDir W t path numeric s) k h ↔ FixDirIs W t path numeric h s k := by
  unfold fixDir FixDirIs; rw [tries_bind, tries_low]; refine tries_congr (fun p u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_catch, tries_bind, tries_low]; refine tries_congr (fun st u => ?_) fun e u => ite_iff ?_ Iff.rfl
  · dsimp only; rw [tries_pure]; dsimp only; rw [tries_ite]; refine ite_swap' Iff.rfl noFixup_iff ?_
    rw [tries_bind, tries_low, ← chown_iff]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_bind, tries_low, ← utime_iff]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_low]; exact chmod_iff
  · rw [tries_pure]; exact noFixup_iff
/-- The filter is asked again. A FilterError, an OSError or an ExtractError is a line with its repr, None one with "excluded by filter"; else the directory is set to what the filter gave. An ExtractError of all this goes to `_handle_nonfatal_error`. -/
def FixupIs (W : ExW U F E G) (f : Flt G) (path : T) (numeric : Bool) (d : Mem) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  let bad := fun e s => if isExtractE e = true then NonfatalIs W.toFileW e h s k else h e s
  RunIs W f d path (fun e s => if isFilterE e = true ∨ W.isA "OSError" e = true ∨ isExtractE e = true then NoFixupIs W.toFileW d.ti.name (W.reprE e) bad s k else bad e s) s fun r s => match r with
    | none => NoFixupIs W.toFileW d.ti.name (cs "excluded by filter") bad s k
    | some t => FixDirIs W t.ti path numeric bad s k
theorem fixup_iff {f : Flt G} {path : T} {numeric : Bool} {d : Mem} {k : Unit → TF F × U → Prop} : Tries (fixup W f path numeric d s) k h ↔ FixupIs W f path numeric d h s k := by
  unfold fixup FixupIs; rw [tries_catch]; simp only [nonfatal_iff]
  rw [tries_bind, tries_catch, tries_bind, ← run_filter_iff]; simp only [Bool.or_eq_true, or_assoc]; refine tries_congr (fun r s => ?_) fun e s => ite_iff ?_ Iff.rfl
  · rw [tries_pure]; cases r with
    | none => exact noFixup_iff
    | some t => exact fixDir_iff
  · rw [tries_pure]; exact noFixup_iff
/-- One member: filtered; if there is something it is extracted, and for a directory without attributes. What the filter gave decides whether it is a directory; the member before the filter goes into the list. -/
def PassIs (W : ExW U F E G) (n j : Nat) (f : Flt G) (path : T) (numeric : Bool) (h : PyExc → TF F × U → Prop) (m : T ⊕ Mem) (dirs : List Mem) (s : TF F × U) (k : List Mem → TF F × U → Prop) : Prop :=
  GetExtractIs W n m f path h s fun r s => match r with
    | none => k dirs s
    | some (t, m) => if t.ti.type = [53] then ExtractOneIs W n j t path false numeric (some f) h s fun _ s => k (dirs ++ [m]) s else ExtractOneIs W n j t path true numeric (some f) h s fun _ s => k dirs s
theorem pass_iff {n j : Nat} {f : Flt G} {path : T} {numeric : Bool} {m : T ⊕ Mem} {dirs : List Mem} {k : List Mem → TF F × U → Prop} : Tries (extractPass W n j f path numeric m dirs s) k h ↔ PassIs W n j f path numeric h m dirs s k := by
  unfold extractPass PassIs; rw [tries_bind, ← getExtract_iff]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  rcases r with _ | ⟨t, m⟩
  · exact tries_pure
  · dsimp only; unfold isdir; by_cases c : t.ti.type = [53]
    · simp only [c, decide_true, Bool.not_true, ite_true]; rw [tries_bind, ← extractOne_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
    · simp only [c, decide_false, Bool.not_false, ite_false, Bool.false_eq_true]; rw [tries_bind, ← extractOne_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
/-- The filter function; all members that are given, or those of the archive, one after the other; then the directories, sorted by name with the last name first. -/
def ExtractallIs (W : ExW U F E G) (n j : Nat) (xf : XArg G) (path : T) (members : Option (List (T ⊕ Mem))) (numeric : Bool) (a : FArg G) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Val h (getFilter xf a) s fun f s => OverIs W.toWalkW n .inr members h (PassIs W n j f path numeric h) [] s fun dirs s => Fold (fun d _ s k => FixupIs W f path numeric d h s k) (sortD dirs) () s k
theorem extractall_iff {n j : Nat} {xf : XArg G} {path : T} {members : Option (List (T ⊕ Mem))} {numeric : Bool} {a : FArg G} {k : Unit → TF F × U → Prop} : Tries (extractall W n j xf path members numeric a s) k h ↔ ExtractallIs W n j xf path members numeric a h s k := by
  unfold extractall ExtractallIs; rw [tries_bind, tries_lift]; refine val_congr (fun f s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, over_iff (step := PassIs W n j f path numeric h) (fun _ _ _ _ => pass_iff)]
  have e : (fun (dirs : List Mem) s => Tries (eachIn (fun d (_ : Unit) => fixup W f path numeric d) (sortD dirs) () s) k h) = fun dirs s => Fold (fun d _ s k => FixupIs W f path numeric d h s k) (sortD dirs) () s k := by
    funext dirs s; exact propext (fold_iff (fun _ _ _ _ => fixup_iff) _ _ _ _)
  rw [e]
/-- The order in which the directories are set: the same members, each before those with a smaller name, and those with the same name as they came -/
theorem sortD_perm (l : List Mem) : (sortD l).Perm l := by
  have one : ∀ x l, (insertD x l).Perm (x :: l) := by
    intro x l; induction l with
    | nil => exact .refl _
    | cons y r ih => unfold insertD; split
                     · exact .refl _
                     · exact (ih.cons y).trans (.swap x y r)
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (one x (sortD l)).trans (ih.cons x)

/-! ### `extractfile` -/

/-- The archive must be of mode r. A name is looked up. For a regular file, and for a type that is not supported, ExFileObject is made of the archive's file with the place of the data, size, name and sparse map; the answer is that object, and here the member. For a link the same with the member that it means, but for a stream a StreamError. For everything else None. -/
def ExtractfileIs (W : ExW U F E G) (n : Nat) : Nat → T ⊕ Mem → (PyExc → TF F × U → Prop) → TF F × U → (Option Mem → TF F × U → Prop) → Prop
  | 0, _, h, s, _ => h .modelFuel s
  | j + 1, member, h, s, k => CheckIs (some (cs "r")) h s fun _ s => MemberOfIs W n member h s fun m s =>
    if isreg m.ti = true ∨ m.ti.type ∉ supported then Out h (W.buffered (fifInit s.1.fileobj m.ti.offsetData m.ti.size m.ti.name m.ti.sparse)) s fun _ s => k (some m) s
    else if m.ti.type = [49] ∨ m.ti.type = [50] then (if W.isStream s.1.fileobj = true then h (.named "StreamError" "cannot extract (sym)link as file object") s
      else TargetIs W.toWalkW n m h s fun m s => ExtractfileIs W n j (.inr m) h s k)
    else k none s
theorem extractfile_iff {n : Nat} : ∀ (j : Nat) (member : T ⊕ Mem) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop), Tries (extractfile W n j member s) k h ↔ ExtractfileIs W n j member h s k
  | 0, _, _, _, _ => tries_raise
  | j + 1, member, h, s, k => by
    unfold extractfile ExtractfileIs; rw [tries_bind, check_iff]; refine check_congr fun _ s => ?_
    rw [tries_bind, ← memberOf_iff]; refine tries_congr (fun m s => ?_) fun _ _ => Iff.rfl
    rw [tries_bind, tries_self, tries_ite]; refine ite_iff ?_ ?_
    · pushO []; exact Iff.rfl
    · rw [tries_ite]; refine ite_iff' (by simp [islnk, issym]) ?_ tries_pure
      rw [tries_ite]; refine ite_iff tries_raise ?_
      rw [tries_bind, ← target_iff]; exact tries_congr (fun m s => extractfile_iff j (.inr m) h s k) fun _ _ => Iff.rfl
end

/-! ### `main` -/

section
variable {U H : Type} {V : MainW U H} {h : PyExc → U → Prop} {u : U}
/-- `parser.exit` prints the text; it is SystemExit with the status. -/
def QuitIs (V : MainW U H) (status : Int) (t : T) (h : PyExc → U → Prop) (u : U) : Prop := Go h (V.bye status t) u fun _ u => h (.named "SystemExit" (toString status)) u
theorem quit_iff {status : Int} {t : T} {k : Unit → U → Prop} : Tries (quit V status t u) k h ↔ QuitIs V status t h u := by unfold quit QuitIs; pushO []
/-- The archive is opened under the name in the mode and entered; after what is done with the object that `__enter__` gives `__exit__` of the archive is called, also for an exception, which comes out after it unless `__exit__` raises another. -/
def WithIs (V : MainW U H) (name mode : T) (body : H → (PyExc → U → Prop) → U → (Unit → U → Prop) → Prop) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  Go h (V.opened name mode) u fun x u => Go h (V.enter x) u fun y u => body y (fun e u => Go h (V.leave x false) u fun _ u => h e u) u fun _ u => Go h (V.leave x true) u k
theorem with_iff {name mode : T} {body : H → M U Unit} {step : H → (PyExc → U → Prop) → U → (Unit → U → Prop) → Prop} (B : ∀ x h u k, Tries (body x u) k h ↔ step x h u k) {k : Unit → U → Prop} : Tries (withTar V name mode body u) k h ↔ WithIs V name mode step h u k := by
  unfold withTar WithIs; pushO []; simp only [← B]
def SayIs (V : MainW U H) (verbose : Bool) (t : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := if verbose = true then Go h (V.say t) u k else k () u
/-- What is no archive for `is_tarfile` ends it with status 1. Else open with "r:*" and extractall into the directory with the filter as it is given; with verbose a line, in which the current directory "." is not named. -/
def UnpackIs (V : MainW U H) (verbose : Bool) (filter : Option T) (src dir : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  Go h (V.isTar src) u fun b u => if b = true then
      WithIs V src (cs "r:*") (fun x h u k => Go h (V.extractall x dir filter) u k) h u fun _ u =>
        SayIs V verbose (UnicodeObj.unicodeRepr src ++ if dir = cs "." then cs " file is extracted." else cs " file is extracted into " ++ UnicodeObj.unicodeRepr dir ++ cs " directory.") h u k
    else QuitIs V 1 (UnicodeObj.unicodeRepr src ++ cs " is not a tar archive.\n") h u
theorem unpack_iff {verbose : Bool} {filter : Option T} {src dir : T} {k : Unit → U → Prop} : Tries (unpack V verbose filter src dir u) k h ↔ UnpackIs V verbose filter src dir h u k := by
  have e : (if dir = cs "." then UnicodeObj.unicodeRepr src ++ cs " file is extracted." else UnicodeObj.unicodeRepr src ++ cs " file is extracted into " ++ UnicodeObj.unicodeRepr dir ++ cs " directory.") = UnicodeObj.unicodeRepr src ++ if dir = cs "." then cs " file is extracted." else cs " file is extracted into " ++ UnicodeObj.unicodeRepr dir ++ cs " directory." := by split <;> simp
  unfold unpack UnpackIs SayIs; rw [e]; pushO [with_iff (fun _ _ _ _ => Iff.rfl), quit_iff, isNot]
def AddAllIs (V : MainW U H) (x : H) (h : PyExc → U → Prop) : List T → U → (Unit → U → Prop) → Prop
  | [], u, k => k () u
  | f :: l, u, k => Go h (V.add x f) u fun _ u => AddAllIs V x h l u k
theorem addAll_iff {x : H} : ∀ {l : List T} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop}, Tries (addAll V x l u) k h ↔ AddAllIs V x h l u k
  | [], _, _, _ => tries_pure
  | f :: l, _, _, _ => by unfold addAll AddAllIs; rw [tries_bind]; exact tries_congr (fun _ _ => addAll_iff) fun _ _ => Iff.rfl
/-- The mode for a new archive by the ending of its name -/
def modeFor (ext : T) : T :=
  if ext = cs ".gz" ∨ ext = cs ".tgz" then cs "w:gz" else if ext = cs ".xz" ∨ ext = cs ".txz" then cs "w:xz"
  else if ext = cs ".bz2" ∨ ext = cs ".tbz" ∨ ext = cs ".tbz2" ∨ ext = cs ".tb2" then cs "w:bz2" else if ext = cs ".zst" ∨ ext = cs ".tzst" then cs "w:zst" else cs "w"
theorem ite_or {α : Type} {p q : Prop} [Decidable p] [Decidable q] {a b : α} : (if p ∨ q then a else b) = if p then a else if q then a else b := by by_cases p <;> by_cases q <;> simp [*]
theorem modeFor_eq (ext : T) : modeOf ext = modeFor ext := by
  have l : ∀ (l : List (T × T)), (match get l ext with | some c => cs "w:" ++ c | none => cs "w") = l.foldr (fun p r => if ext = p.1 then cs "w:" ++ p.2 else r) (cs "w") := by
    intro l; induction l with
    | nil => rfl
    | cons p r ih => unfold get at ih ⊢; rw [List.find?_cons]; by_cases c : p.1 = ext
                     · simp [c]
                     · simp only [c, decide_false]; rw [ih, List.foldr_cons, ite_eq_right (Ne.symm c)]
  refine (l compressions).trans ?_; unfold modeFor compressions; simp only [List.foldr, ite_or]; rfl
/-- The options are declared and parsed. A --filter that is not '' without --extract ends it with status 1. Then the first that is there of --test, --list, --extract and --create, and nothing without one.
--test: what is no archive ends it with status 1; else the archive is opened with "r", getmembers is called, and its list is printed to stderr; with verbose a line.
--list: the same check; opened with "r:*"; `list` with verbose.
--extract: one name goes to "."; two are source and directory; any other number ends it with status 1 and the help.
--create: the first is the name of the archive (without one an IndexError), whose ending gives the mode; the others are added; with verbose a line. -/
def MainIs (V : MainW U H) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  Go h (V.parse tarDescription tarDecls) u fun a u =>
    if a.extract = none ∧ a.filter ≠ none ∧ a.filter ≠ some [] then QuitIs V 1 (cs "--filter is only valid for extraction\n") h u else
    match a.test, a.list, a.extract, a.create with
    | some src, _, _, _ => Go h (V.isTar src) u fun b u => if b = true then
          WithIs V src (cs "r") (fun x h u k => Go h (V.members x) u fun _ u => Go h (V.members x) u fun t u => Go h (V.sayErr t) u k) h u fun _ u => SayIs V a.verbose (UnicodeObj.unicodeRepr src ++ cs " is a tar archive.") h u k
        else QuitIs V 1 (UnicodeObj.unicodeRepr src ++ cs " is not a tar archive.\n") h u
    | none, some src, _, _ => Go h (V.isTar src) u fun b u => if b = true then WithIs V src (cs "r:*") (fun x h u k => Go h (V.list x a.verbose) u k) h u k
        else QuitIs V 1 (UnicodeObj.unicodeRepr src ++ cs " is not a tar archive.\n") h u
    | none, none, some l, _ => match l with
      | [src] => UnpackIs V a.verbose a.filter src (cs ".") h u k
      | [src, dir] => UnpackIs V a.verbose a.filter src dir h u k
      | _ => Go h V.help u fun t u => QuitIs V 1 t h u
    | none, none, none, some l => match l with
      | [] => h (.indexError "pop from empty list") u
      | name :: files => Go h (V.ext name) u fun e u => WithIs V name (modeFor e) (fun x h u k => AddAllIs V x h files u k) h u fun _ u => SayIs V a.verbose (UnicodeObj.unicodeRepr name ++ cs " file created.") h u k
    | none, none, none, none => k () u
theorem main_iff {k : Unit → U → Prop} : Tries (main V u) k h ↔ MainIs V h u k := by
  unfold main MainIs; rw [tries_bind]; refine tries_congr (fun a u => ?_) fun _ _ => Iff.rfl
  rw [tries_ite]; refine ite_iff' ?_ (by pushO [quit_iff, QuitIs]) ?_
  · cases a.filter <;> simp [and_comm]
  · rcases a.test with _ | src
    · rcases a.list with _ | src
      · rcases a.extract with _ | l
        · rcases a.create with _ | l
          · exact tries_pure
          · rcases l with _ | ⟨name, files⟩
            · exact tries_raise
            · dsimp only; rw [tries_bind]; refine tries_congr (fun e u => ?_) fun _ _ => Iff.rfl
              unfold SayIs; rw [modeFor_eq]; pushO [with_iff (fun _ _ _ _ => addAll_iff)]
        · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
          · dsimp only; pushO [quit_iff]
          · exact unpack_iff
          · exact unpack_iff
          · dsimp only; pushO [quit_iff]
      · dsimp only; pushO [with_iff (fun _ _ _ _ => Iff.rfl), quit_iff, isNot]
    · dsimp only; unfold SayIs
      have b : ∀ (x : H) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop), Tries ((do let _ ← V.members x; V.sayErr (← V.members x) : M U Unit) u) k h ↔ Go h (V.members x) u fun _ u => Go h (V.members x) u fun t u => Go h (V.sayErr t) u k := by intro x h u k; pushO []
      pushO [with_iff b, quit_iff, isNot]
end

/-! ### As statements about a run -/

def GetFilterSpec (g : ∀ {G : Type}, XArg G → FArg G → Py (Flt G)) : Prop := ∀ (G : Type) (xf : XArg G) (a : FArg G) (R : Py (Flt G)), GetFilterIs xf a R ↔ R = g xf a
theorem getFilter_spec : GetFilterSpec getFilter := fun _ _ _ _ => getFilter_iff
/-- What a method over the world of extraction with these arguments must be -/
def ExOnly {A α : Type} (Steps : ∀ {U F E G : Type}, ExW U F E G → A → (PyExc → TF F × U → Prop) → TF F × U → (α → TF F × U → Prop) → Prop) (f : ∀ {U F E G : Type}, ExW U F E G → A → AM U F α) : Prop :=
  ∀ (U F E G : Type) (W : ExW U F E G), Only (fun a s R => Steps W a (Err R) s (Ret R)) (f W)
def LowOnly {A α : Type} (Steps : ∀ {U F E G : Type}, ExW U F E G → A → (PyExc → U → Prop) → U → (α → U → Prop) → Prop) (f : ∀ {U F E G : Type}, ExW U F E G → A → M U α) : Prop :=
  ∀ (U F E G : Type) (W : ExW U F E G), Only (fun a s R => Steps W a (Err R) s (Ret R)) (f W)
macro "run" t:term : tactic => `(tactic| (intro _ _ _ _ _ _ _ _; rw [run_iff]; exact ($t).symm))
def NonfatalSpec (f : ∀ {U F E G : Type}, ExW U F E G → PyExc → AM U F Unit) : Prop := ExOnly (fun W e => NonfatalIs W.toFileW e) f
theorem nonfatal_spec : NonfatalSpec nonfatal := by run nonfatal_iff
def FatalSpec (f : ∀ {U F E G : Type}, ExW U F E G → PyExc → AM U F Unit) : Prop := ExOnly (fun W e => FatalIs W e) f
theorem fatal_spec : FatalSpec fatal := by run fatal_iff
def NoFixupSpec (f : ∀ {U F E G : Type}, ExW U F E G → T × T → AM U F Unit) : Prop := ExOnly (fun W a => NoFixupIs W.toFileW a.1 a.2) f
theorem noFixup_spec : NoFixupSpec fun W a => noFixup W a.1 a.2 := by run noFixup_iff
def MakedirSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → AM U F Unit) : Prop := ExOnly (fun W a => MakedirIs W a.1 a.2) f
theorem makedir_spec : MakedirSpec fun W a => makedir W a.1 a.2 := by run makedir_iff
def MakefileSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → AM U F Unit) : Prop := ExOnly (fun W a => MakefileIs W a.1 a.2) f
theorem makefile_spec : MakefileSpec fun W a => makefile W a.1 a.2 := by run makefile_iff
def MakeunknownSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → AM U F Unit) : Prop := ExOnly (fun W a => MakeunknownIs W a.1 a.2) f
theorem makeunknown_spec : MakeunknownSpec fun W a => makeunknown W a.1 a.2 := by run makeunknown_iff
def FifoSpec (f : ∀ {U F E G : Type}, ExW U F E G → T → M U Unit) : Prop := LowOnly (fun W a => FifoIs W a) f
theorem fifo_spec : FifoSpec makefifo := by run fifo_iff
def DeviceSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → M U Unit) : Prop := LowOnly (fun W a => DeviceIs W a.1 a.2) f
theorem device_spec : DeviceSpec fun W a => makedevice W a.1 a.2 := by run device_iff
def ChownSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T × Bool → M U Unit) : Prop := LowOnly (fun W a => ChownIs W a.1 a.2.1 a.2.2) f
theorem chown_spec : ChownSpec fun W a => chown W a.1 a.2.1 a.2.2 := by run chown_iff
def ChmodSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → M U Unit) : Prop := LowOnly (fun W a => ChmodIs W a.1 a.2) f
theorem chmod_spec : ChmodSpec fun W a => chmod W a.1 a.2 := by run chmod_iff
def UtimeSpec (f : ∀ {U F E G : Type}, ExW U F E G → TI Nat × T → M U Unit) : Prop := LowOnly (fun W a => UtimeIs W a.1 a.2) f
theorem utime_spec : UtimeSpec fun W a => utime W a.1 a.2 := by run utime_iff
/-- Over the filter: the arguments of the methods below have it in them. -/
def FltOnly {α : Type} (A : Type → Type) (Steps : ∀ {U F E G : Type}, ExW U F E G → A G → (PyExc → TF F × U → Prop) → TF F × U → (α → TF F × U → Prop) → Prop) (f : ∀ {U F E G : Type}, ExW U F E G → A G → AM U F α) : Prop :=
  ∀ (U F E G : Type) (W : ExW U F E G), Only (fun a s R => Steps W a (Err R) s (Ret R)) (f W)
/-- n, j, member, target, filter_function, extraction_root -/
abbrev LinkA (G : Type) := Nat × Nat × Mem × T × Option (Flt G) × Option T
def MakelinkSpec (f : ∀ {U F E G : Type}, ExW U F E G → LinkA G → AM U F Unit) : Prop := FltOnly LinkA (fun W a => MakelinkIs W a.1 (fun m => MemberIs W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) f
theorem makelink_spec : MakelinkSpec fun W a => makelinkWith W a.1 (fun m => extractMember W a.1 a.2.1 m a.2.2.2.1 true false a.2.2.2.2.1 a.2.2.2.2.2) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  run (makelink_iff fun m h s k => member_iff _ m _ true false _ _ h s k)
/-- `makelink` is `makelink_with_filter` with None for the filter and the root. -/
def MakelinkPlainSpec (f : ∀ {U F E G : Type}, ExW U F E G → Nat × Nat × Mem × T → AM U F Unit) : Prop := FltOnly (fun _ => Nat × Nat × Mem × T) (fun W a => MakelinkIs W a.1 (fun m => MemberIs W a.1 a.2.1 m a.2.2.2 true false none none) a.2.2.1 a.2.2.2 none none) f
theorem makelinkPlain_spec : MakelinkPlainSpec fun W a => makelink W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  run (makelink_iff fun m h s k => member_iff _ m _ true false _ _ h s k)
/-- n, j, member, target, set_attrs, numeric_owner, filter_function, extraction_root -/
abbrev MemberA (G : Type) := Nat × Nat × Mem × T × Bool × Bool × Option (Flt G) × Option T
def MemberSpec (f : ∀ {U F E G : Type}, ExW U F E G → MemberA G → AM U F Unit) : Prop := FltOnly MemberA (fun W a => MemberIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) f
theorem member_spec : MemberSpec fun W a => extractMember W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2 := by run (member_iff _ _ _ _ _ _ _ _ _ _)
def GetExtractSpec (f : ∀ {U F E G : Type}, ExW U F E G → Nat × (T ⊕ Mem) × Flt G × T → AM U F (Option (Mem × Mem))) : Prop := FltOnly (fun G => Nat × (T ⊕ Mem) × Flt G × T) (fun W a => GetExtractIs W a.1 a.2.1 a.2.2.1 a.2.2.2) f
theorem getExtract_spec : GetExtractSpec fun W a => getExtract W a.1 a.2.1 a.2.2.1 a.2.2.2 := by run getExtract_iff
/-- n, j, member, path, set_attrs, numeric_owner, filter_function -/
abbrev OneA (G : Type) := Nat × Nat × Mem × T × Bool × Bool × Option (Flt G)
def ExtractOneSpec (f : ∀ {U F E G : Type}, ExW U F E G → OneA G → AM U F Unit) : Prop := FltOnly OneA (fun W a => ExtractOneIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) f
theorem extractOne_spec : ExtractOneSpec fun W a => extractOne W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 := by run extractOne_iff
/-- n, j, extraction_filter, member, path, set_attrs, numeric_owner, filter -/
abbrev PullA (G : Type) := Nat × Nat × XArg G × (T ⊕ Mem) × T × Bool × Bool × FArg G
def ExtractSpec (f : ∀ {U F E G : Type}, ExW U F E G → PullA G → AM U F Unit) : Prop := FltOnly PullA (fun W a => ExtractIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2) f
theorem extract_spec : ExtractSpec fun W a => extract W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2 := by run extract_iff
/-- n, j, extraction_filter, path, members, numeric_owner, filter -/
abbrev AllA (G : Type) := Nat × Nat × XArg G × T × Option (List (T ⊕ Mem)) × Bool × FArg G
def ExtractallSpec (f : ∀ {U F E G : Type}, ExW U F E G → AllA G → AM U F Unit) : Prop := FltOnly AllA (fun W a => ExtractallIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) f
theorem extractall_spec : ExtractallSpec fun W a => extractall W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 := by run extractall_iff
def ExtractfileSpec (f : ∀ {U F E G : Type}, ExW U F E G → Nat × Nat × (T ⊕ Mem) → AM U F (Option Mem)) : Prop := FltOnly (fun _ => Nat × Nat × (T ⊕ Mem)) (fun W a => ExtractfileIs W a.1 a.2.1 a.2.2) f
theorem extractfile_spec : ExtractfileSpec fun W a => extractfile W a.1 a.2.1 a.2.2 := by run (extractfile_iff _ _ _ _ _)
def MainSpec (f : ∀ {U H : Type}, MainW U H → M U Unit) : Prop := ∀ (U H : Type) (V : MainW U H), Only (fun (_ : Unit) u R => MainIs V (Err R) u (Ret R)) fun _ => f V
theorem main_spec : MainSpec main := fun _ _ _ _ _ _ => by rw [run_iff]; exact main_iff.symm
end PyLean.TextLibs.Taf
