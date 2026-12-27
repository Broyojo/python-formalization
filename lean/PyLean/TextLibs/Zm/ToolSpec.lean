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
  exact Iff.rfl
/-- `if self.debug: print(...)` -/
def Say (l : List T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := if s.1.debug ≠ 0 then Wv.Sub (V.say l) s.1 s.2 R fun _ u => k (s.1, u) else k s
theorem say_iff (l : List T) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (debugSay V l s) R k ↔ Say V l s R (k ()) := by
  unfold debugSay Say; ways []; exact Iff.rfl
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
  exact Iff.rfl
/-- Without a filter nothing is left out; else what it does not want. -/
def Wanted (filter : Option (T → M U Bool)) (path : T) (s : Zip × U) (R : ZR U β) (k : Bool → Zip × U → Prop) : Prop := match filter with
  | none => k true s
  | some f => Wv.Sub (f path) s.1 s.2 R fun b u => k b (s.1, u)
theorem wanted_iff (filter : Option (T → M U Bool)) (path : T) (s : Zip × U) (R : ZR U β) (k : Bool → Zip × U → Prop) : Then (leftOut filter path s) R k ↔ Wanted filter path s R fun b => k !b := by
  cases filter <;> simp only [leftOut, Wanted] <;> ways [] <;> exact Iff.rfl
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
  sorry
/-- Sorting puts the names in order and loses none. -/
def SortedSpec (f : List T → List T) : Prop := ∀ l, (f l).Perm l ∧ (f l).Pairwise fun a b => leT a b = true

/-! ### `main` -/

/-- `with ZipFile(file, mode, metadata_encoding=enc) as zf: body`: if the archive cannot be opened there is no `with`; else it is closed after the body, and an exception of that takes the place of its outcome. -/
def Zipped (file mode : T) (enc : Option T) (body : Z U α) (u : U) : Res U α := match zInit W { file := .name file, mode, menc := enc } ({}, u) with
  | (.error e, s) => (.error e, s.2)
  | (.ok _, s) => let r := body s; let c := zClose W r.2; (match c.1 with | .ok _ => r.1 | .error e => .error e, c.2.2)
theorem zipped_eq (file mode : T) (enc : Option T) (body : Z U α) (u : U) : withZip W file mode enc body u = Zipped W file mode enc body u := by
  unfold withZip Zipped within
  rw [bind_run]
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
  sorry
end
end PyLean.TextLibs.Zm
