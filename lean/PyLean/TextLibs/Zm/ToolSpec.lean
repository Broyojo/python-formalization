import PyLean.TextLibs.Zm.ExtractSpec

/-! What `PyZipFile` and `main` do (Lib/zipfile/__init__.py:2239-2436), step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt C α β : Type} (W : ZW U O P Mt) (V : TW U P C Mt)

/-- `ZipFile.__init__` with the four arguments and the defaults of the others; then `_optimize` is kept. -/
def PyInitSteps : FileArg P × T × Int × Bool × Int → Zip × U → ZR U Unit → Prop := fun a s R =>
  Then (zInit W { file := a.1, mode := a.2.1, compression := a.2.2.1, allow64 := a.2.2.2.1, level := none, strict := true, menc := none } s) R fun _ s => Ret R () ({ s.1 with optimize := some a.2.2.2.2 }, s.2)
theorem pyInit_only : Only (PyInitSteps W) fun a => pyInit W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro a s R
  rw [then_run]
  simp only [pyInit, PyInitSteps]
  ways []
/-- `if self.debug: print(...)` -/
def Say (l : List T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := if s.1.debug ≠ 0 then Wv.Sub (V.say l) s.1 s.2 R fun _ u => k (s.1, u) else k s
theorem say_iff (l : List T) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (debugSay V l s) R k ↔ Say V l s R (k ()) := by
  unfold debugSay Say; ways []
/-- `path + '.py'` is read by the loader. In a `try`, "Compiling" is printed if `debug` is on, and the source is compiled under the name `<module>.pyc`. If an Exception comes from either, the text of a PyCompileError of it is printed, and the source goes into the archive under the name with `.py`. Else the code is written with
the time and size that the loader gives, under the name with `.pyc`. `basename/` comes before the name if there is one. `_optimize` is not asked. -/
def CodeSteps : T × T → Zip × U → ZR U (T × B) → Prop := fun a s R =>
  let py := a.1 ++ cs ".py"
  let named := fun f => if a.2 ≠ [] then a.2 ++ cs "/" ++ f else f
  Wv.Sub (V.getData py) s.1 s.2 R fun src u =>
    let failed := fun e (s : Zip × U) => if V.isException e = true then Wv.Sub (V.errText e py) s.1 s.2 R fun t u => Wv.Sub (V.say [t]) s.1 u R fun _ u => Ret R (named (V.split py).2, src) (s.1, u) else Err R e s
    Tries (debugSay V [cs "Compiling", py] (s.1, u)) (fun _ s => Tries (low (V.toCode src (V.split (a.1 ++ cs ".pyc")).2) s) (fun c s =>
      Wv.Sub (V.stats py) s.1 s.2 R fun t u => Wv.Sub (V.pyc c t.1 t.2) s.1 u R fun b u => Ret R (named (V.split (a.1 ++ cs ".pyc")).2, b) (s.1, u)) failed) failed
theorem code_only : Only (CodeSteps V) fun a => getCode V a.1 a.2 := by
  intro a s R
  rw [then_run]
  simp only [getCode, CodeSteps, dotPy, under]
  ways [then_try, tries_bind, tries_pure]
  refine Wv.sub_congr fun src u => ?_
  refine tries_congr (fun _ s => tries_congr (fun c s => ?_) ?_) ?_
  · exact Iff.rfl
  all_goals
    intro e s
    by_cases h : V.isException e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> ways [] <;> exact Iff.rfl
/-- The code goes into the archive by `writestr`, without a method or level, after a line that names it. -/
def AddSteps (text path base : T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop :=
  Then (getCode V path base s) R fun p s => Say V [text, p.1] s R fun s => Then (writestr W (.inl p.1) (.inr p.2) none none s) R fun _ s => k s
theorem add_iff (text path base : T) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (addCode W V text path base s) R k ↔ AddSteps W V text path base s R (k ()) := by
  unfold addCode AddSteps
  ways [say_iff]
theorem say_congr {l : List T} {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : Say V l s R k ↔ Say V l s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]
theorem add_congr {text path base : T} {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : AddSteps W V text path base s R k ↔ AddSteps W V text path base s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]
/-- Without a filter nothing is left out; else what it does not want. -/
def Wanted (filter : Option (T → M U Bool)) (path : T) (s : Zip × U) (R : ZR U β) (k : Bool → Zip × U → Prop) : Prop := match filter with
  | none => k true s
  | some f => Wv.Sub (f path) s.1 s.2 R fun b u => k b (s.1, u)
theorem wanted_iff (filter : Option (T → M U Bool)) (path : T) (s : Zip × U) (R : ZR U β) (k : Bool → Zip × U → Prop) : Then (leftOut filter path s) R k ↔ Wanted filter path s R fun b => k !b := by
  cases filter <;> simp only [leftOut, Wanted] <;> ways [] <;> exact Iff.rfl
theorem wanted_congr {filter : Option (T → M U Bool)} {path : T} {s : Zip × U} {R : ZR U β} {k k' : Bool → Zip × U → Prop} (h : ∀ b s, k b s ↔ k' b s) : Wanted filter path s R k ↔ Wanted filter path s R k' := by
  rw [show k = k' from funext fun b => funext fun s => propext (h b s)]
/-- The steps of a loop over a list -/
def Each (step : T → Zip × U → (Zip × U → Prop) → Prop) : List T → Zip × U → (Zip × U → Prop) → Prop
  | [], s, k => k s
  | f :: l, s, k => step f s fun s => Each step l s k
/-- A `.py` file of a directory: if the filter does not want it, a line says so if `debug` is on; else it is added. -/
def FileSteps (filter : Option (T → M U Bool)) (path base : T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop :=
  Wanted filter path s R fun b s => if b = true then AddSteps W V (cs "Adding") (path.take (path.length - 3)) base s R k else Say V [cs "file " ++ unicodeRepr path ++ cs " skipped by filterfunc"] s R k
theorem file_iff (filter : Option (T → M U Bool)) (path base : T) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (addPy W V filter path base s) R k ↔ FileSteps W V filter path base s R (k ()) := by
  unfold addPy FileSteps
  rw [then_bind, wanted_iff]
  cases filter <;> simp only [Wanted]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]; exact add_iff W V _ _ _ _ _ _
  · refine Wv.sub_congr fun b u => ?_
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    · exact say_iff V _ _ _ _
    · exact add_iff W V _ _ _ _ _ _
/-- One call of `writepy`; `again` is the call for a package inside. A path that the filter does not want is left out, with a line if `debug` is on. For a directory with an `__init__.py` this file comes first, under the name of the directory after `basename/`; then, in the order of their names, each directory that has an `__init__.py` by another
call, and each `.py` file; other directories and files are passed over. For any other directory each `.py` file is added, and no directory. A file must end with `.py`, a RuntimeError. -/
def WritepySteps (filter : Option (T → M U Bool)) (again : P → T → Z U Unit) : P × T → Zip × U → ZR U Unit → Prop := fun a s R =>
  Wv.Sub (W.fspath a.1) s.1 s.2 R fun path u => Wanted filter path (s.1, u) R fun want s =>
  if want = false then (if s.1.debug ≠ 0 then Wv.Sub (W.paths.isdir path) s.1 s.2 R fun d u => Wv.Sub (V.say [(if d = true then cs "path " else cs "file ") ++ unicodeRepr path ++ cs " skipped by filterfunc"]) s.1 u R fun _ u => Ret R () (s.1, u) else Ret R () s)
  else Wv.Sub (W.paths.isdir path) s.1 s.2 R fun d u =>
  if d = false then (if path.drop (path.length - 3) ≠ cs ".py" then Err R (.named "RuntimeError" "Files added with writepy() must end with \".py\"") (s.1, u) else AddSteps W V (cs "Adding file") (path.take (path.length - 3)) a.2 (s.1, u) R fun s => Ret R () s)
  else let init := W.paths.join path (cs "__init__.py")
  Wv.Sub (V.isfile init) s.1 u R fun i u =>
  if i = true then
    let base := if a.2 ≠ [] then a.2 ++ cs "/" ++ (V.split path).2 else (V.split path).2
    Say V [cs "Adding package in", path, cs "as", base] (s.1, u) R fun s => AddSteps W V (cs "Adding") (init.take (init.length - 3)) base s R fun s =>
    Wv.Sub (V.listdir path) s.1 s.2 R fun l u => if cs "__init__.py" ∉ sortT l then Err R (.valueError "list.remove(x): x not in list") (s.1, u)
      else Each (fun f s k => let p := W.paths.join path f
        Wv.Sub (W.paths.isdir p) s.1 s.2 R fun d u =>
          if d = true then Wv.Sub (V.isfile (W.paths.join p (cs "__init__.py"))) s.1 u R fun i u => if i = true then Then (again (V.ofT p) base (s.1, u)) R fun _ s => k s else k (s.1, u)
          else if (V.splitext f).2 = cs ".py" then FileSteps W V filter p base (s.1, u) R k else k (s.1, u)) ((sortT l).erase (cs "__init__.py")) (s.1, u) fun s => Ret R () s
  else Say V [cs "Adding files from directory", path] (s.1, u) R fun s => Wv.Sub (V.listdir path) s.1 s.2 R fun l u =>
    Each (fun f s k => if (V.splitext f).2 = cs ".py" then FileSteps W V filter (W.paths.join path f) a.2 s R k else k s) (sortT l) (s.1, u) fun s => Ret R () s
theorem writepy_only (filter : Option (T → M U Bool)) (k : Nat) : Only (WritepySteps W V filter (writepy W V filter k)) fun a => writepy W V filter (k + 1) a.1 a.2 := by
  intro a s R
  obtain ⟨p, b⟩ := a
  rw [then_run]
  have flat : ∀ path l s, Each (fun f s k => if (V.splitext f).2 = cs ".py" then FileSteps W V filter (W.paths.join path f) b s R k else k s) l s (fun s => Ret R () s) ↔ Then (flatLoop W V filter path b l s) R fun a s => R = (.ok a, s) := by
    intro path l
    induction l with
    | nil => intro s; simp only [Each, flatLoop, then_pure, Ret]
    | cons f l ih =>
      intro s
      simp only [Each, flatLoop]
      rw [funext fun s => propext (ih s)]
      ways [file_iff]
      exact ite_iff Iff.rfl (ih _)
  have pack : ∀ path base l s, Each (fun f s k' => let p := W.paths.join path f
        Wv.Sub (W.paths.isdir p) s.1 s.2 R fun d u =>
          if d = true then Wv.Sub (V.isfile (W.paths.join p (cs "__init__.py"))) s.1 u R fun i u => if i = true then Then (writepy W V filter k (V.ofT p) base (s.1, u)) R fun _ s => k' s else k' (s.1, u)
          else if (V.splitext f).2 = cs ".py" then FileSteps W V filter p base (s.1, u) R k' else k' (s.1, u)) l s (fun s => Ret R () s) ↔ Then (packLoop W V filter (writepy W V filter k) path base l s) R fun a s => R = (.ok a, s) := by
    intro path base l
    induction l with
    | nil => intro s; simp only [Each, packLoop, then_pure, Ret]
    | cons f l ih =>
      intro s
      simp only [Each, packLoop]
      rw [funext fun s => propext (ih s)]
      ways [file_iff]
      goz <;> exact ih _
  show _ ↔ Then (writepyOnce W V filter (writepy W V filter k) p b s) R _
  unfold writepyOnce WritepySteps
  rw [then_bind, Wv.low_iff']
  refine Wv.sub_congr fun path u => ?_
  rw [then_bind, wanted_iff]
  refine wanted_congr fun w s => ?_
  cases w <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, reduceCtorEq] <;> ways [say_iff, add_iff]
  · have h : ∀ d : Bool, skipped (if d = true then cs "path" else cs "file") path = (if d = true then cs "path " else cs "file ") ++ unicodeRepr path ++ cs " skipped by filterfunc" := by intro d; cases d <;> rfl
    simp only [h]
    goz
  · refine Wv.sub_congr fun d u => ?_
    cases d <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
    · exact Iff.rfl
    · refine Wv.sub_congr fun i u => ?_
      cases i <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
      · exact say_congr V fun s => Wv.sub_congr fun l u => flat path (sortT l) (s.1, u)
      · have hb : under b (V.split path).2 = if b ≠ [] then b ++ cs "/" ++ (V.split path).2 else (V.split path).2 := rfl
        rw [hb]
        exact say_congr V fun s => add_congr W V fun s => Wv.sub_congr fun l u => ite_iff Iff.rfl (pack path _ _ (s.1, u))
/-- Sorting puts the names in order and loses none. -/
def SortedSpec (f : List T → List T) : Prop := ∀ l, (f l).Perm l ∧ (f l).Pairwise fun a b => leT a b = true
theorem leT_total : ∀ a b, leT a b = true ∨ leT b a = true
  | [], _ => .inl (by simp [leT])
  | _ :: _, [] => .inr (by simp [leT])
  | a :: r, b :: s => by
    simp only [leT]
    rcases Nat.lt_trichotomy a b with h | h | h
    · simp [h]
    · subst h; simpa using leT_total r s
    · simp [h]
theorem leT_trans : ∀ a b c, leT a b = true → leT b c = true → leT a c = true
  | [], _, _, _, _ => by simp [leT]
  | _ :: _, [], _, h, _ => by simp [leT] at h
  | _ :: _, _ :: _, [], _, h => by simp [leT] at h
  | a :: r, b :: s, c :: t, h1, h2 => by
    simp only [leT] at *
    split at h1 <;> split at h2 <;> (try split at h1) <;> (try split at h2) <;> (try contradiction)
    all_goals first
      | (rw [if_pos (by omega)])
      | (rw [if_neg (by omega), if_neg (by omega)]; exact leT_trans r s t h1 h2)
theorem sort_proven' : SortedSpec sortT := by
  have ins : ∀ x l, (insertT x l).Perm (x :: l) := by
    intro x l
    induction l with
    | nil => exact .refl _
    | cons y l ih =>
      simp only [insertT]; split
      · exact .refl _
      · exact (ih.cons y).trans (.swap x y l)
  have ord : ∀ x l, l.Pairwise (fun a b => leT a b = true) → (insertT x l).Pairwise fun a b => leT a b = true := by
    intro x l
    induction l with
    | nil => intro _; simp [insertT]
    | cons y l ih =>
      intro h
      rw [List.pairwise_cons] at h
      simp only [insertT]; split
      · rename_i hx
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hx
        · exact leT_trans _ _ _ hx (h.1 z hz)
      · rename_i hx
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih h.2⟩
        rcases List.mem_cons.1 ((ins x l).mem_iff.1 hz) with rfl | hz
        · exact (leT_total y z).resolve_right hx
        · exact h.1 z hz
  intro l
  induction l with
  | nil => exact ⟨.refl _, .nil⟩
  | cons x l ih => exact ⟨(ins x _).trans (ih.1.cons x), ord x _ ih.2⟩

/-! ### `main` -/

/-- `with ZipFile(file, mode, metadata_encoding=enc) as zf: body`: if the archive cannot be opened there is no `with`; else it is closed after the body, and an exception of that takes the place of its outcome. -/
def Zipped (file mode : T) (enc : Option T) (body : Z U α) (u : U) : Res U α := match zInit W { file := .name file, mode, menc := enc } ({}, u) with
  | (.error e, s) => (.error e, s.2)
  | (.ok _, s) => let r := body s; let c := zClose W r.2; (match c.1 with | .ok _ => r.1 | .error e => .error e, c.2.2)
theorem zipped_eq (file mode : T) (enc : Option T) (body : Z U α) (u : U) : withZip W file mode enc body u = Zipped W file mode enc body u := by
  unfold withZip Zipped
  rw [bind_run]
  unfold within
  simp only [bind_run]
  rcases zInit W { file := .name file, mode, menc := enc } ({}, u) with ⟨e | x, s⟩ <;> dsimp only
  unfold finallyX
  rcases body s with ⟨r, s1⟩
  dsimp only
  rcases zClose W s1 with ⟨e | x, s2⟩ <;> dsimp only
  cases r <;> rfl
/-- A file is written with method 8 under its name in the archive. A directory is written, if it has a name there, with the method of the archive, and then what is in it, in the order of the names, with both paths joined. Anything else is passed over. -/
def AddToZipSteps (fuel : Nat) (again : T → T → Z U Unit) : T × T → Zip × U → ZR U Unit → Prop := fun a s R =>
  Wv.Sub (V.isfile a.1) s.1 s.2 R fun f u => if f = true then R = zWrite W fuel (V.ofT a.1) (some a.2) (some 8) none (s.1, u)
  else Wv.Sub (W.paths.isdir a.1) s.1 u R fun d u => if d = false then Ret R () (s.1, u)
  else let go := fun (s : Zip × U) => Wv.Sub (V.listdir a.1) s.1 s.2 R fun l u => Each (fun n s k => Then (again (W.paths.join a.1 n) (W.paths.join a.2 n) s) R fun _ s => k s) (sortT l) (s.1, u) fun s => Ret R () s
    if a.2 = [] then go (s.1, u) else Then (zWrite W fuel (V.ofT a.1) (some a.2) none none (s.1, u)) R fun _ s => go s
theorem addToZip_only (fuel k : Nat) : Only (AddToZipSteps W V fuel (addToZip W V fuel k)) fun a => addToZip W V fuel (k + 1) a.1 a.2 := by
  intro a s R
  obtain ⟨p, z⟩ := a
  rw [then_run]
  have go : ∀ l s, Each (fun n s k' => Then (addToZip W V fuel k (W.paths.join p n) (W.paths.join z n) s) R fun _ s => k' s) l s (fun s => Ret R () s) ↔ Then (addLoop W (addToZip W V fuel k) p z l s) R fun a s => R = (.ok a, s) := by
    intro l
    induction l with
    | nil => intro s; simp only [Each, addLoop, then_pure, Ret]
    | cons f l ih => intro s; simp only [Each, addLoop, then_bind, ih]
  show _ ↔ Then (addOnce W V fuel (addToZip W V fuel k) p z s) R _
  simp only [addOnce, AddToZipSteps]
  ways []
  refine Wv.sub_congr fun f u => ite_iff then_run (Wv.sub_congr fun d u => ?_)
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true, go, reduceCtorEq]
  by_cases h : z = [] <;> simp only [h, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true]
  · subst h; exact Wv.sub_congr fun l u => go _ _
  · exact then_congr fun _ s => Wv.sub_congr fun l u => go _ _
/-- The last part of a path; for a path that ends with a separator that of its directory; and nothing for `.` and `..` -/
def TopSpec (f : T → T) : Prop := ∀ p, let z := if V.basename p = [] then V.basename (W.paths.dirname p) else V.basename p; f p = if z = cs "." ∨ z = cs ".." then [] else z
theorem top_proven : TopSpec W V (topName W V) := by
  intro p
  simp only [topName]
  generalize (if V.basename p = [] then V.basename (W.paths.dirname p) else V.basename p) = z
  by_cases h : z = [] <;> simp [h]
/-- The files of `-c` one after another -/
def AllSteps (fuel depth : Nat) (l : List T) (s : Zip × U) (R : ZR U Unit) : Prop := Each (fun p s k => Then (addToZip W V fuel depth p (topName W V p) s) R fun _ s => k s) l s fun s => Ret R () s
theorem all_only (fuel depth : Nat) : Only (AllSteps W V fuel depth) (addAll W V fuel depth) := by
  intro l s R
  rw [then_run]
  unfold AllSteps
  induction l generalizing s with
  | nil => simp only [Each, addAll, then_pure, Ret]
  | cons p l ih => simp only [Each, addAll, then_bind]; exact then_congr fun _ s => ih s
/-- The options as `main` declares them; exactly one of the first four must be given. -/
def Options : List Decl := [
  { names := [cs "-l", cs "--list"], nargs := none, metavar := [cs "<zipfile>"], help := cs "Show listing of a zipfile", group := true },
  { names := [cs "-e", cs "--extract"], nargs := some (cs "2"), metavar := [cs "<zipfile>", cs "<output_dir>"], help := cs "Extract zipfile into target dir", group := true },
  { names := [cs "-c", cs "--create"], nargs := some (cs "+"), metavar := [cs "<name>", cs "<file>"], help := cs "Create zipfile from sources", group := true },
  { names := [cs "-t", cs "--test"], nargs := none, metavar := [cs "<zipfile>"], help := cs "Test if a zipfile is valid", group := true },
  { names := [cs "--metadata-encoding"], nargs := none, metavar := [cs "<encoding>"], help := cs "Specify encoding of member names for `-l`, `-e` and `-t`", group := false }]
/-- The parser gets the description and the options. The first option that is there, in the order test, list, extract, create, is done with an archive that is opened for it and closed after it. `-t`: `testzip`, a line with the repr of a name that it gives (none for an empty name), and "Done testing". `-l`: `printdir`. `-e`: `extractall` into
the directory. The three get the encoding. `-c`: an encoding is refused with a line on stderr and SystemExit 1; else a new archive with the first name is written from the other ones. -/
def MainSteps (fuel depth : Nat) (u : U) (R : Res U Unit) : Prop :=
  Then (V.parse (cs "A simple command-line interface for zipfile module.") Options u) R fun a u =>
  match a.test with
  | some f => Then (Zipped W f (cs "r") a.encoding (testzip W fuel) u) R fun bad u =>
      let done := fun u => R = V.say [cs "Done testing"] u
      match bad with
      | some (c :: n) => Then (V.say [cs "The following enclosed file is corrupted: " ++ unicodeRepr (c :: n)] u) R fun _ u => done u
      | _ => done u
  | none => match a.list with
    | some f => R = Zipped W f (cs "r") a.encoding (printdir fun l => V.say [l]) u
    | none => match a.extract with
      | some (f, dir) => R = Zipped W f (cs "r") a.encoding (extractall W fuel (some (V.ofT dir)) none .none_) u
      | none => match a.create with
        | none => R = (.ok (), u)
        | some l => if a.encoding = none ∨ a.encoding = some [] then (match l with
            | [] => R = (.error (.indexError "pop from empty list"), u)
            | f :: l => R = Zipped W f (cs "w") none (addAll W V fuel depth l) u)
          else Then (V.sayErr [cs "Non-conforming encodings not supported with -c."] u) R fun _ u => R = (.error (.named "SystemExit" "1"), u)
theorem main_only (fuel depth : Nat) : Only (fun (_ : Unit) => MainSteps W V fuel depth) fun _ => main W V fuel depth := by
  intro _ u R
  rw [then_run]
  simp only [main, MainSteps]
  rw [then_bind]
  refine then_congr fun a u => ?_
  obtain ⟨li, ex, cr, te, en⟩ := a
  rcases te with _ | te
  · rcases li with _ | li
    · rcases ex with _ | ⟨f, d⟩
      · rcases cr with _ | cr
        · dsimp only; rw [then_pure]
        · dsimp only
          rcases en with _ | _ | ⟨c, en⟩ <;> simp [then_bind, then_raise, then_ite]
          all_goals rcases cr with _ | ⟨f, l⟩ <;> simp [then_raise, ← zipped_eq, then_last, raise_run]
      · dsimp only; rw [← zipped_eq, then_last]
    · dsimp only; rw [← zipped_eq, then_last]
  · dsimp only
    rw [then_bind, zipped_eq]
    refine then_congr fun bad u => ?_
    rcases bad with _ | _ | ⟨c, n⟩ <;> simp [then_bind, then_ite, then_last, then_pure]
    rw [then_run (m := _ >>= _), then_bind]
    exact then_congr fun _ _ => then_run
end
end PyLean.TextLibs.Zm
