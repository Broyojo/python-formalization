import PyLean.TextLibs.Sn.Base

/-! Lib/multiprocessing/spawn.py:36-307, CPython 3.15.2: the command line, the data for a child and what the child does with them, over the outside: os, sys, runpy, util, process, the pickler and set_start_method() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- set_executable (:36-43) -/
def setExecutable (e : V) : L V := do if e = V.none then do let _ ← sets (cls "spawn") "_python_exe" e; return V.none else do let v ← fn "os.fsencode" [e] []; let _ ← sets (cls "spawn") "_python_exe" v; return V.none
def SetExecutableAt (e : V) (w : World) (s : S) (y : R V) : Prop := (e = V.none → Put (cls "spawn") "_python_exe" e w s y fun s => y = (.ok V.none, s)) ∧ (¬(e = V.none) → On (w.ask "os.fsencode" [e] s []) y fun v s => Put (cls "spawn") "_python_exe" v w s y fun s => y = (.ok V.none, s))
theorem setExecutable_iff {e w s y} : SetExecutableAt e w s y ↔ Gives (setExecutable e) w s y := by unfold SetExecutableAt setExecutable; cz

/-- get_executable (:45-46) -/
def getExecutable (_ : Unit) : L V := do let v ← rd (cls "spawn") "_python_exe"; return v
def GetExecutableAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "spawn") "_python_exe" w s y fun v s => y = (.ok v, s)
theorem getExecutable_iff {u w s y} : GetExecutableAt u w s y ↔ Gives (getExecutable u) w s y := by unfold GetExecutableAt getExecutable; cz

/-- is_forking (:57-64) -/
def isForking (a : V) : L V := do let n ← lift (lenZ a); if 2 ≤ n then do let x ← lift (memberM a (.int 1)); let b ← lift (eqM x (st "--multiprocessing-fork")); do if (← is b) = true then return (V.bool true) else return (V.bool false) else return (V.bool false)
def IsForkingAt (a : V) (w : World) (s : S) (y : R V) : Prop := LenZ a w s y fun n s => (2 ≤ n → MemberV a (.int 1) w s y fun x s => Compared x (st "--multiprocessing-fork") w s y fun b s => Truth b w s y fun b0 s => (b0 = true → y = (.ok (V.bool true), s)) ∧ (¬b0 = true → y = (.ok (V.bool false), s))) ∧ (¬(2 ≤ n) → y = (.ok (V.bool false), s))
theorem isForking_iff {a w s y} : IsForkingAt a w s y ↔ Gives (isForking a) w s y := by unfold IsForkingAt isForking; cz

/-- `name, value = arg.split('=')`, and the value: None for the text None, else what int() gives. The arguments of a command line are texts. -/
def freezeArg (k : Names) (a : V) : L Names := match a with
  | .str t => (match parts 61 t with
    | [n, v] => if v = cs "None" then return putKw n .none k else do let i ← fn "int" [.str v]; return putKw n i k
    | l => if l.length < 2 then fail (builtinX "ValueError" [] (cs "not enough values to unpack (expected 2, got 1)")) else fail (builtinX "ValueError" [] (cs "too many values to unpack (expected 2, got " ++ (Bd.num l.length ++ cs ")"))))
  | _ => fail badShape
def FreezeArgAt (k : Names) (a : V) (w : World) (s : S) (y : R Names) : Prop :=
  (∀ t, a = .str t → ∀ l, Parts 61 t l →
    (∀ n v, l = [n, v] → (v = cs "None" → ∀ r, PutKw n .none k r → y = (.ok r, s)) ∧ (¬v = cs "None" → On (w.ask "int" [.str v] s) y fun i s => ∀ r, PutKw n i k r → y = (.ok r, s))) ∧
    (l.length < 2 → y = (.error (builtinX "ValueError" [] (cs "not enough values to unpack (expected 2, got 1)")), s)) ∧
    (2 < l.length → y = (.error (builtinX "ValueError" [] (cs "too many values to unpack (expected 2, got " ++ (Bd.num l.length ++ cs ")"))), s))) ∧
  ((∀ t, a ≠ .str t) → y = (.error badShape, s))
theorem freezeArg_iff {k a w s y} : FreezeArgAt k a w s y ↔ Gives (freezeArg k a) w s y := by
  unfold FreezeArgAt freezeArg; cases a with
  | str t =>
    refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => (n t rfl).elim⟩⟩ ?_
    rw [one_iff fun _ => parts_iff]; dsimp only
    rcases e : parts 61 t with _ | ⟨n, _ | ⟨v, _ | ⟨u, l⟩⟩⟩
    · exact Iff.trans ⟨fun g => g.2.1 (by simp), fun g => ⟨nofun, fun _ => g, fun m => by simp at m⟩⟩ gives_raise
    · exact Iff.trans ⟨fun g => g.2.1 (by simp), fun g => ⟨nofun, fun _ => g, fun m => by simp at m⟩⟩ gives_raise
    · refine Iff.trans ⟨fun g => g.1 n v rfl, fun g => ⟨fun _ _ e => (by cases e; exact g), fun m => by simp at m, fun m => by simp at m⟩⟩ ?_
      simp only [one_iff fun _ => putKw_iff]; exact gives_if gives_pure (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
    · refine Iff.trans ⟨fun g => g.2.2 (by simp), fun g => ⟨nofun, fun m => (by simp only [List.length_cons] at m; omega), fun _ => g⟩⟩ ?_
      dsimp only; rw [if_neg (by simp)]; exact gives_raise
  | _ => exact Iff.trans ⟨fun g => g.2 nofun, fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise

/-- freeze_support (:67-80) -/
def freezeSupport (_ : Unit) : L V := do let a ← rd (cls "sys") "argv"; let b ← isForking a; do if (← is b) = true then do let a ← rd (cls "sys") "argv"; let l ← lift (restM a); let k ← foldL freezeArg l []; let _ ← fn "spawn_main" [] k; let _ ← fn "sys.exit" [] []; return V.none else return V.none
def FreezeSupportAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "sys") "argv" w s y fun a s => Behind (IsForkingAt a w s) y fun b s => Truth b w s y fun b1 s => (b1 = true → ReadP (cls "sys") "argv" w s y fun a s => Rest a s y fun l s => Behind (Fold (fun a x s r => FreezeArgAt a x w s r) l [] s) y fun k s => On (w.ask "spawn_main" [] s k) y fun _ s => On (w.ask "sys.exit" [] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b1 = true → y = (.ok V.none, s))
theorem freezeSupport_iff {u w s y} : FreezeSupportAt u w s y ↔ Gives (freezeSupport u) w s y := by unfold FreezeSupportAt freezeSupport; repeat' (first | cz1 | exact isForking_iff | exact fold_iff (B := fun a x s r => FreezeArgAt a x w s r) fun _ _ _ _ => freezeArg_iff | refine behind_iff (fun _ => isForking_iff) fun _ _ => ?_ | refine behind_iff (fun _ => fold_iff (B := fun a x s r => FreezeArgAt a x w s r) fun _ _ _ _ => freezeArg_iff) fun _ _ => ?_)

/-- `'%s=%r' % item` behind those before -/
def itemText (l : List T) (p : T × V) : L (List T) := do let t ← lift (repA p.2); return (l ++ [p.1 ++ (cs "=" ++ t)])
def ItemTextAt (l : List T) (p : T × V) (w : World) (s : S) (y : R (List T)) : Prop := RepW w y .whole p.2 s fun t s => y = (.ok (l ++ [p.1 ++ (cs "=" ++ t)]), s)
theorem itemText_iff {l p w s y} : ItemTextAt l p w s y ↔ Gives (itemText l p) w s y := by unfold ItemTextAt itemText; cz

/-- The members of the generator expression (:92): a StopIteration that a __repr__() raises becomes a RuntimeError. -/
def joined (a : Names) : L (List T) := do match ← tryL (foldL itemText a []) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr l => (return l)
def JoinedAt (a : Names) (w : World) (s : S) (y : R (List T)) : Prop := Caught (fun z2 : R (List T) => Fold (fun a x s r => ItemTextAt a x w s r) a [] s z2) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun l s => y = (.ok l, s)
theorem joined_iff {a w s y} : JoinedAt a w s y ↔ Gives (joined a) w s y := by
  unfold JoinedAt joined; exact caught_iff (fun _ => fold_iff (B := fun a x s r => ItemTextAt a x w s r) fun _ _ _ _ => itemText_iff) (fun _ _ => gives_raise) fun _ _ => gives_pure

/-- get_command_line (:83-95); a are the keywords. -/
def getCommandLine (a : Names) : L V := do let f ← lift (getOr (cls "sys") "frozen" (.bool false)); do if (← is f) = true then do let e ← rd (cls "sys") "executable"; let l ← foldL itemText a []; let v ← lift (newM 0 (V.list (e :: st "--multiprocessing-fork" :: l.map .str))); return v else do let l ← joined a; let o ← fn "util._args_from_interpreter_flags" [] []; let e ← getExecutable (); let o ← lift (addedM o); let v ← lift (newM 0 (V.list (e :: (o ++ [st "-c", .str (cs "from multiprocessing.spawn import spawn_main; spawn_main(" ++ (List.intercalate (cs ", ") l ++ cs ")")), st "--multiprocessing-fork"])))); return v
def GetCommandLineAt (a : Names) (w : World) (s : S) (y : R V) : Prop := GetOr (cls "sys") "frozen" (.bool false) w s y fun f s => Truth f w s y fun b3 s => (b3 = true → ReadP (cls "sys") "executable" w s y fun e s => Behind (Fold (fun a x s r => ItemTextAt a x w s r) a [] s) y fun l s => NewIs (V.list (e :: st "--multiprocessing-fork" :: l.map .str)) s y fun v s => y = (.ok v, s)) ∧ (¬b3 = true → Behind (JoinedAt a w s) y fun l s => On (w.ask "util._args_from_interpreter_flags" [] s []) y fun o s => Behind (GetExecutableAt () w s) y fun e s => Added o s y fun o s => NewIs (V.list (e :: (o ++ [st "-c", .str (cs "from multiprocessing.spawn import spawn_main; spawn_main(" ++ (List.intercalate (cs ", ") l ++ cs ")")), st "--multiprocessing-fork"]))) s y fun v s => y = (.ok v, s))
theorem getCommandLine_iff {a w s y} : GetCommandLineAt a w s y ↔ Gives (getCommandLine a) w s y := by unfold GetCommandLineAt getCommandLine; repeat' (first | cz1 | exact getExecutable_iff | exact joined_iff | exact fold_iff (B := fun a x s r => ItemTextAt a x w s r) fun _ _ _ _ => itemText_iff | refine behind_iff (fun _ => getExecutable_iff) fun _ _ => ?_ | refine behind_iff (fun _ => joined_iff) fun _ _ => ?_ | refine behind_iff (fun _ => fold_iff (B := fun a x s r => ItemTextAt a x w s r) fun _ _ _ _ => itemText_iff) fun _ _ => ?_)

/-- _check_not_importing_main (:138-157) -/
def checkMain (_ : Unit) : L V := do let p ← fn "process.current_process" [] []; let b ← lift (getOr p "_inheriting" (.bool false)); do if (← is b) = true then fail (builtinX "RuntimeError" [] (cs "\n        An attempt has been made to start a new process before the\n        current process has finished its bootstrapping phase.\n\n        This probably means that you are not using fork to start your\n        child processes and you have forgotten to use the proper idiom\n        in the main module:\n\n            if __name__ == '__main__':\n                freeze_support()\n                ...\n\n        The \"freeze_support()\" line can be omitted if the program\n        is not going to be frozen to produce an executable.\n\n        To fix this issue, refer to the \"Safe importing of main module\"\n        section in https://docs.python.org/3/library/multiprocessing.html\n        ")) else return V.none
def CheckMainAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "process.current_process" [] s []) y fun p s => GetOr p "_inheriting" (.bool false) w s y fun b s => Truth b w s y fun b4 s => (b4 = true → y = (.error (builtinX "RuntimeError" [] (cs "\n        An attempt has been made to start a new process before the\n        current process has finished its bootstrapping phase.\n\n        This probably means that you are not using fork to start your\n        child processes and you have forgotten to use the proper idiom\n        in the main module:\n\n            if __name__ == '__main__':\n                freeze_support()\n                ...\n\n        The \"freeze_support()\" line can be omitted if the program\n        is not going to be frozen to produce an executable.\n\n        To fix this issue, refer to the \"Safe importing of main module\"\n        section in https://docs.python.org/3/library/multiprocessing.html\n        ")), s)) ∧ (¬b4 = true → y = (.ok V.none, s))
theorem checkMain_iff {u w s y} : CheckMainAt u w s y ↔ Gives (checkMain u) w s y := by unfold CheckMainAt checkMain; cz

/-- The entry log_level, when there is a logger (:170-171) -/
def levelOf (_ : Unit) : L (List V) := do let g ← rd (cls "util") "_logger"; if g = V.none then return ([] : List V) else do let g ← rd (cls "util") "_logger"; let v ← me g "getEffectiveLevel" [] []; return [kv "log_level" v]
def LevelOfAt (_ : Unit) (w : World) (s : S) (y : R (List V)) : Prop := ReadP (cls "util") "_logger" w s y fun g s => (g = V.none → y = (.ok [], s)) ∧ (¬(g = V.none) → ReadP (cls "util") "_logger" w s y fun g s => MethK g "getEffectiveLevel" [] [] w s y fun v s => y = (.ok [kv "log_level" v], s))
theorem levelOf_iff {u w s y} : LevelOfAt u w s y ↔ Gives (levelOf u) w s y := by unfold LevelOfAt levelOf; cz

/-- The copy of sys.path in which the first empty text is the first folder of the process (:173-179) -/
def pathOf (_ : Unit) : L (List V) := do let p ← rd (cls "sys") "path"; let l ← lift (listOnly p); do match ← tryL (lift (blankM l)) ["ValueError"] with | .inl _e => (return l) | .inr i => (match i with | some j => (do let d ← rd (cls "process") "ORIGINAL_DIR"; return (l.set j d)) | none => (return l))
def PathOfAt (_ : Unit) (w : World) (s : S) (y : R (List V)) : Prop := ReadP (cls "sys") "path" w s y fun p s => ListOnly p s y fun l s => Caught (fun z5 : R (Option Nat) => Blank w z5 l (fun i s => z5 = (.ok i, s)) s) ["ValueError"] y (fun _e s => y = (.ok l, s)) fun i s => (∀ j, i = some j → ReadP (cls "process") "ORIGINAL_DIR" w s y fun d s => y = (.ok (l.set j d), s)) ∧ (i = none → y = (.ok l, s))
theorem pathOf_iff {u w s y} : PathOfAt u w s y ↔ Gives (pathOf u) w s y := by
  unfold PathOfAt pathOf; cz1; cz1; refine caught_iff (fun _ => last_iff (blank_iff fun _ _ => Iff.rfl)) (fun _ _ => gives_pure) fun i _ => ?_
  cases i with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_pure
  | some i => exact Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ q => (by cases q; exact g), nofun⟩⟩ (by cz)

/-- A relative path begins in the first folder of the process (:199-201). -/
def joinDir (p : V) : L V := do let b ← fn "os.path.isabs" [p] []; do if (← is b) = true then return p else do let d ← rd (cls "process") "ORIGINAL_DIR"; if d = V.none then return p else do let d ← rd (cls "process") "ORIGINAL_DIR"; let v ← fn "os.path.join" [d, p] []; return v
def JoinDirAt (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.isabs" [p] s []) y fun b s => Truth b w s y fun b6 s => (b6 = true → y = (.ok p, s)) ∧ (¬b6 = true → ReadP (cls "process") "ORIGINAL_DIR" w s y fun d s => (d = V.none → y = (.ok p, s)) ∧ (¬(d = V.none) → ReadP (cls "process") "ORIGINAL_DIR" w s y fun d s => On (w.ask "os.path.join" [d, p] s []) y fun v s => y = (.ok v, s)))
theorem joinDir_iff {p w s y} : JoinDirAt p w s y ↔ Gives (joinDir p) w s y := by unfold JoinDirAt joinDir; cz

/-- The entry for the main module, when there is one (:192-202) -/
def mainOf (_ : Unit) : L (List V) := do let m ← rd (cls "sys") "modules"; let m ← lift (itemGet m (st "__main__")); let q ← rd m "__spec__"; let n ← lift (getOr q "name" .none); if n = V.none then do let p ← lift (getOr m "__file__" .none); if p = V.none then return ([] : List V) else do let p ← joinDir p; let v ← fn "os.path.normpath" [p] []; return [kv "init_main_from_path" v] else return [kv "init_main_from_name" n]
def MainOfAt (_ : Unit) (w : World) (s : S) (y : R (List V)) : Prop := ReadP (cls "sys") "modules" w s y fun m s => ItemGet m (st "__main__") w s y fun m s => ReadP m "__spec__" w s y fun q s => GetOr q "name" .none w s y fun n s => (n = V.none → GetOr m "__file__" .none w s y fun p s => (p = V.none → y = (.ok [], s)) ∧ (¬(p = V.none) → Behind (JoinDirAt p w s) y fun p s => On (w.ask "os.path.normpath" [p] s []) y fun v s => y = (.ok [kv "init_main_from_path" v], s))) ∧ (¬(n = V.none) → y = (.ok [kv "init_main_from_name" n], s))
theorem mainOf_iff {u w s y} : MainOfAt u w s y ↔ Gives (mainOf u) w s y := by unfold MainOfAt mainOf; repeat' (first | cz1 | exact joinDir_iff | refine behind_iff (fun _ => joinDir_iff) fun _ _ => ?_)

/-- get_preparation_data (:160-204) -/
def getPreparationData (n : V) : L V := do let _ ← checkMain (); let l ← rd (cls "util") "_log_to_stderr"; let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; let g ← levelOf (); let p ← pathOf (); let a ← rd (cls "sys") "argv"; let o ← rd (cls "process") "ORIGINAL_DIR"; let d ← fn "os.getcwd" [] []; let m ← fn "get_start_method" [] [(cs "allow_none", V.bool true)]; let i ← mainOf (); let p ← lift (newM 1 (V.list p)); let v ← lift (newM 0 (V.dict (V.list ([kv "log_to_stderr" l, kv "authkey" k] ++ (g ++ ([kv "name" n, kv "sys_path" p, kv "sys_argv" a, kv "orig_dir" o, kv "dir" d, kv "start_method" m] ++ i)))))); return v
def GetPreparationDataAt (n : V) (w : World) (s : S) (y : R V) : Prop := Behind (CheckMainAt () w s) y fun _ s => ReadP (cls "util") "_log_to_stderr" w s y fun l s => On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => Behind (LevelOfAt () w s) y fun g s => Behind (PathOfAt () w s) y fun p s => ReadP (cls "sys") "argv" w s y fun a s => ReadP (cls "process") "ORIGINAL_DIR" w s y fun o s => On (w.ask "os.getcwd" [] s []) y fun d s => On (w.ask "get_start_method" [] s [(cs "allow_none", V.bool true)]) y fun m s => Behind (MainOfAt () w s) y fun i s => Rd.NewAt 1 (V.list p) s y fun p s => NewIs (V.dict (V.list ([kv "log_to_stderr" l, kv "authkey" k] ++ (g ++ ([kv "name" n, kv "sys_path" p, kv "sys_argv" a, kv "orig_dir" o, kv "dir" d, kv "start_method" m] ++ i))))) s y fun v s => y = (.ok v, s)
theorem getPreparationData_iff {n w s y} : GetPreparationDataAt n w s y ↔ Gives (getPreparationData n) w s y := by unfold GetPreparationDataAt getPreparationData; repeat' (first | cz1 | exact checkMain_iff | exact levelOf_iff | exact pathOf_iff | exact mainOf_iff | refine behind_iff (fun _ => checkMain_iff) fun _ _ => ?_ | refine behind_iff (fun _ => levelOf_iff) fun _ _ => ?_ | refine behind_iff (fun _ => pathOf_iff) fun _ _ => ?_ | refine behind_iff (fun _ => mainOf_iff) fun _ _ => ?_)

/-- `a == b` asks the object of the two: a when it is one, else b. -/
def swap (a b : V) : V × V := if isObj a = false ∧ isObj b = true then (b, a) else (a, b)
/-- The module is run as __mp_main__ (:266-272). -/
def nameRun (c n : V) : L V := do let _ ← me (cls "old_main_modules") "append" [c] []; let m ← fn "types.ModuleType" [st "__mp_main__"] []; let v ← fn "runpy.run_module" [n] [(cs "run_name", V.str (cs "__mp_main__")), (cs "alter_sys", V.bool true)]; let d ← rd m "__dict__"; let _ ← me d "update" [v] []; let d ← rd (cls "sys") "modules"; let _ ← lift (itemSet d (st "__main__") m); let d ← rd (cls "sys") "modules"; let _ ← lift (itemSet d (st "__mp_main__") m); return V.none
def NameRunAt (c n : V) (w : World) (s : S) (y : R V) : Prop := MethK (cls "old_main_modules") "append" [c] [] w s y fun _ s => On (w.ask "types.ModuleType" [st "__mp_main__"] s []) y fun m s => On (w.ask "runpy.run_module" [n] s [(cs "run_name", V.str (cs "__mp_main__")), (cs "alter_sys", V.bool true)]) y fun v s => ReadP m "__dict__" w s y fun d s => MethK d "update" [v] [] w s y fun _ s => ReadP (cls "sys") "modules" w s y fun d s => ItemSet d (st "__main__") m w s y fun s => ReadP (cls "sys") "modules" w s y fun d s => ItemSet d (st "__mp_main__") m w s y fun s => y = (.ok V.none, s)
theorem nameRun_iff {c n w s y} : NameRunAt c n w s y ↔ Gives (nameRun c n) w s y := by unfold NameRunAt nameRun; cz

/-- Unless it is the main module already (:260-261) -/
def nameNew (c n : V) : L V := do let q ← rd c "__spec__"; let q ← lift (getOr q "name" .none); let z := swap q n; let b ← lift (eqM z.1 z.2); do if (← is b) = true then return V.none else nameRun c n
def NameNewAt (c n : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__spec__" w s y fun q s => GetOr q "name" .none w s y fun q s => let z := swap q n; Compared z.1 z.2 w s y fun b s => Truth b w s y fun b7 s => (b7 = true → y = (.ok V.none, s)) ∧ (¬b7 = true → NameRunAt c n w s y)
theorem nameNew_iff {c n w s y} : NameNewAt c n w s y ↔ Gives (nameNew c n) w s y := by unfold NameNewAt nameNew; repeat' (first | cz1 | exact nameRun_iff | refine behind_iff (fun _ => nameRun_iff) fun _ _ => ?_)

/-- _fixup_main_from_name (:250-272) -/
def fixupName (n : V) : L V := do let m ← rd (cls "sys") "modules"; let c ← lift (itemGet m (st "__main__")); let b ← lift (eqM n (st "__main__")); do if (← is b) = true then return V.none else do let e ← endsL n (cs ".__main__"); do if (← is e) = true then return V.none else nameNew c n
def FixupNameAt (n : V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "sys") "modules" w s y fun m s => ItemGet m (st "__main__") w s y fun c s => Compared n (st "__main__") w s y fun b s => Truth b w s y fun b9 s => (b9 = true → y = (.ok V.none, s)) ∧ (¬b9 = true → Behind (EndsAt n (cs ".__main__") w s) y fun e s => Truth e w s y fun b8 s => (b8 = true → y = (.ok V.none, s)) ∧ (¬b8 = true → NameNewAt c n w s y))
theorem fixupName_iff {n w s y} : FixupNameAt n w s y ↔ Gives (fixupName n) w s y := by unfold FixupNameAt fixupName; repeat' (first | cz1 | exact nameNew_iff | refine behind_iff (fun _ => nameNew_iff) fun _ _ => ?_)

/-- The file is run as __mp_main__ (:295-300). -/
def pathRun (c p : V) : L V := do let _ ← me (cls "old_main_modules") "append" [c] []; let m ← fn "types.ModuleType" [st "__mp_main__"] []; let v ← fn "runpy.run_path" [p] [(cs "run_name", V.str (cs "__mp_main__"))]; let d ← rd m "__dict__"; let _ ← me d "update" [v] []; let d ← rd (cls "sys") "modules"; let _ ← lift (itemSet d (st "__main__") m); let d ← rd (cls "sys") "modules"; let _ ← lift (itemSet d (st "__mp_main__") m); return V.none
def PathRunAt (c p : V) (w : World) (s : S) (y : R V) : Prop := MethK (cls "old_main_modules") "append" [c] [] w s y fun _ s => On (w.ask "types.ModuleType" [st "__mp_main__"] s []) y fun m s => On (w.ask "runpy.run_path" [p] s [(cs "run_name", V.str (cs "__mp_main__"))]) y fun v s => ReadP m "__dict__" w s y fun d s => MethK d "update" [v] [] w s y fun _ s => ReadP (cls "sys") "modules" w s y fun d s => ItemSet d (st "__main__") m w s y fun s => ReadP (cls "sys") "modules" w s y fun d s => ItemSet d (st "__mp_main__") m w s y fun s => y = (.ok V.none, s)
theorem pathRun_iff {c p w s y} : PathRunAt c p w s y ↔ Gives (pathRun c p) w s y := by unfold PathRunAt pathRun; cz

/-- _fixup_main_from_path (:275-300) -/
def fixupPath (p : V) : L V := do let m ← rd (cls "sys") "modules"; let c ← lift (itemGet m (st "__main__")); let b ← fn "os.path.basename" [p] []; let x ← fn "os.path.splitext" [b] []; let n ← lift (memberM x (.int 0)); let b ← lift (eqM n (st "ipython")); do if (← is b) = true then return V.none else do let f ← lift (getOr c "__file__" .none); let z := swap f p; let b ← lift (eqM z.1 z.2); do if (← is b) = true then return V.none else pathRun c p
def FixupPathAt (p : V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "sys") "modules" w s y fun m s => ItemGet m (st "__main__") w s y fun c s => On (w.ask "os.path.basename" [p] s []) y fun b s => On (w.ask "os.path.splitext" [b] s []) y fun x s => MemberV x (.int 0) w s y fun n s => Compared n (st "ipython") w s y fun b s => Truth b w s y fun b11 s => (b11 = true → y = (.ok V.none, s)) ∧ (¬b11 = true → GetOr c "__file__" .none w s y fun f s => let z := swap f p; Compared z.1 z.2 w s y fun b s => Truth b w s y fun b10 s => (b10 = true → y = (.ok V.none, s)) ∧ (¬b10 = true → PathRunAt c p w s y))
theorem fixupPath_iff {p w s y} : FixupPathAt p w s y ↔ Gives (fixupPath p) w s y := by unfold FixupPathAt fixupPath; repeat' (first | cz1 | exact pathRun_iff | refine behind_iff (fun _ => pathRun_iff) fun _ _ => ?_)

/-- import_main_path (:303-307) -/
def importMain (p : V) : L V := do let _ ← fixupPath p; return V.none
def ImportMainAt (p : V) (w : World) (s : S) (y : R V) : Prop := Behind (FixupPathAt p w s) y fun _ s => y = (.ok V.none, s)
theorem importMain_iff {p w s y} : ImportMainAt p w s y ↔ Gives (importMain p) w s y := by unfold ImportMainAt importMain; repeat' (first | cz1 | exact fixupPath_iff | refine behind_iff (fun _ => fixupPath_iff) fun _ _ => ?_)

/-- (:216-217) -/
def prepName (d : V) : L Unit := do let b ← lift (inN (st "name") d); if b = true then do let v ← lift (itemGet d (st "name")); let p ← fn "process.current_process" [] []; let _ ← sets p "name" v; return () else return ()
def PrepNameAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "name") d w s y fun b s => (b = true → ItemGet d (st "name") w s y fun v s => On (w.ask "process.current_process" [] s []) y fun p s => Put p "name" v w s y fun s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepName_iff {d w s y} : PrepNameAt d w s y ↔ Gives (prepName d) w s y := by unfold PrepNameAt prepName; cz

/-- (:219-220) -/
def prepKey (d : V) : L Unit := do let b ← lift (inN (st "authkey") d); if b = true then do let v ← lift (itemGet d (st "authkey")); let p ← fn "process.current_process" [] []; let _ ← sets p "authkey" v; return () else return ()
def PrepKeyAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "authkey") d w s y fun b s => (b = true → ItemGet d (st "authkey") w s y fun v s => On (w.ask "process.current_process" [] s []) y fun p s => Put p "authkey" v w s y fun s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepKey_iff {d w s y} : PrepKeyAt d w s y ↔ Gives (prepKey d) w s y := by unfold PrepKeyAt prepKey; cz

/-- (:222-223) -/
def prepStderr (d : V) : L Unit := do let b ← lift (inN (st "log_to_stderr") d); if b = true then do let v ← lift (itemGet d (st "log_to_stderr")); do if (← is v) = true then do let _ ← fn "util.log_to_stderr" [] []; return () else return () else return ()
def PrepStderrAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "log_to_stderr") d w s y fun b s => (b = true → ItemGet d (st "log_to_stderr") w s y fun v s => Truth v w s y fun b12 s => (b12 = true → On (w.ask "util.log_to_stderr" [] s []) y fun _ s => y = (.ok (), s)) ∧ (¬b12 = true → y = (.ok (), s))) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepStderr_iff {d w s y} : PrepStderrAt d w s y ↔ Gives (prepStderr d) w s y := by unfold PrepStderrAt prepStderr; cz

/-- (:225-226) -/
def prepLevel (d : V) : L Unit := do let b ← lift (inN (st "log_level") d); if b = true then do let g ← fn "util.get_logger" [] []; let f ← rd g "setLevel"; let v ← lift (itemGet d (st "log_level")); let _ ← app f [v] []; return () else return ()
def PrepLevelAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "log_level") d w s y fun b s => (b = true → On (w.ask "util.get_logger" [] s []) y fun g s => ReadP g "setLevel" w s y fun f s => ItemGet d (st "log_level") w s y fun v s => Called f [v] [] w s y fun _ s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepLevel_iff {d w s y} : PrepLevelAt d w s y ↔ Gives (prepLevel d) w s y := by unfold PrepLevelAt prepLevel; cz

/-- (:228-229) -/
def prepPath (d : V) : L Unit := do let b ← lift (inN (st "sys_path") d); if b = true then do let v ← lift (itemGet d (st "sys_path")); let _ ← sets (cls "sys") "path" v; return () else return ()
def PrepPathAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "sys_path") d w s y fun b s => (b = true → ItemGet d (st "sys_path") w s y fun v s => Put (cls "sys") "path" v w s y fun s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepPath_iff {d w s y} : PrepPathAt d w s y ↔ Gives (prepPath d) w s y := by unfold PrepPathAt prepPath; cz

/-- (:231-232) -/
def prepArgv (d : V) : L Unit := do let b ← lift (inN (st "sys_argv") d); if b = true then do let v ← lift (itemGet d (st "sys_argv")); let _ ← sets (cls "sys") "argv" v; return () else return ()
def PrepArgvAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "sys_argv") d w s y fun b s => (b = true → ItemGet d (st "sys_argv") w s y fun v s => Put (cls "sys") "argv" v w s y fun s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepArgv_iff {d w s y} : PrepArgvAt d w s y ↔ Gives (prepArgv d) w s y := by unfold PrepArgvAt prepArgv; cz

/-- (:234-235) -/
def prepDir (d : V) : L Unit := do let b ← lift (inN (st "dir") d); if b = true then do let v ← lift (itemGet d (st "dir")); let _ ← fn "os.chdir" [v] []; return () else return ()
def PrepDirAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "dir") d w s y fun b s => (b = true → ItemGet d (st "dir") w s y fun v s => On (w.ask "os.chdir" [v] s []) y fun _ s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepDir_iff {d w s y} : PrepDirAt d w s y ↔ Gives (prepDir d) w s y := by unfold PrepDirAt prepDir; cz

/-- (:237-238) -/
def prepOrig (d : V) : L Unit := do let b ← lift (inN (st "orig_dir") d); if b = true then do let v ← lift (itemGet d (st "orig_dir")); let _ ← sets (cls "process") "ORIGINAL_DIR" v; return () else return ()
def PrepOrigAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "orig_dir") d w s y fun b s => (b = true → ItemGet d (st "orig_dir") w s y fun v s => Put (cls "process") "ORIGINAL_DIR" v w s y fun s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepOrig_iff {d w s y} : PrepOrigAt d w s y ↔ Gives (prepOrig d) w s y := by unfold PrepOrigAt prepOrig; cz

/-- (:240-241) -/
def prepStart (d : V) : L Unit := do let b ← lift (inN (st "start_method") d); if b = true then do let v ← lift (itemGet d (st "start_method")); let _ ← fn "set_start_method" [v] [(cs "force", V.bool true)]; return () else return ()
def PrepStartAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "start_method") d w s y fun b s => (b = true → ItemGet d (st "start_method") w s y fun v s => On (w.ask "set_start_method" [v] s [(cs "force", V.bool true)]) y fun _ s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepStart_iff {d w s y} : PrepStartAt d w s y ↔ Gives (prepStart d) w s y := by unfold PrepStartAt prepStart; cz

/-- (:245-246) -/
def prepFile (d : V) : L Unit := do let b ← lift (inN (st "init_main_from_path") d); if b = true then do let v ← lift (itemGet d (st "init_main_from_path")); let _ ← fixupPath v; return () else return ()
def PrepFileAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "init_main_from_path") d w s y fun b s => (b = true → ItemGet d (st "init_main_from_path") w s y fun v s => Behind (FixupPathAt v w s) y fun _ s => y = (.ok (), s)) ∧ (¬(b = true) → y = (.ok (), s))
theorem prepFile_iff {d w s y} : PrepFileAt d w s y ↔ Gives (prepFile d) w s y := by unfold PrepFileAt prepFile; repeat' (first | cz1 | exact fixupPath_iff | refine behind_iff (fun _ => fixupPath_iff) fun _ _ => ?_)

/-- (:243-246) -/
def prepMain (d : V) : L Unit := do let b ← lift (inN (st "init_main_from_name") d); if b = true then do let v ← lift (itemGet d (st "init_main_from_name")); let _ ← fixupName v; return () else prepFile d
def PrepMainAt (d : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "init_main_from_name") d w s y fun b s => (b = true → ItemGet d (st "init_main_from_name") w s y fun v s => Behind (FixupNameAt v w s) y fun _ s => y = (.ok (), s)) ∧ (¬(b = true) → PrepFileAt d w s y)
theorem prepMain_iff {d w s y} : PrepMainAt d w s y ↔ Gives (prepMain d) w s y := by unfold PrepMainAt prepMain; repeat' (first | cz1 | exact fixupName_iff | exact prepFile_iff | refine behind_iff (fun _ => fixupName_iff) fun _ _ => ?_ | refine behind_iff (fun _ => prepFile_iff) fun _ _ => ?_)

/-- prepare (:212-246) -/
def prepare (d : V) : L V := do let _ ← prepName d; let _ ← prepKey d; let _ ← prepStderr d; let _ ← prepLevel d; let _ ← prepPath d; let _ ← prepArgv d; let _ ← prepDir d; let _ ← prepOrig d; let _ ← prepStart d; let _ ← prepMain d; return V.none
def PrepareAt (d : V) (w : World) (s : S) (y : R V) : Prop := Behind (PrepNameAt d w s) y fun _ s => Behind (PrepKeyAt d w s) y fun _ s => Behind (PrepStderrAt d w s) y fun _ s => Behind (PrepLevelAt d w s) y fun _ s => Behind (PrepPathAt d w s) y fun _ s => Behind (PrepArgvAt d w s) y fun _ s => Behind (PrepDirAt d w s) y fun _ s => Behind (PrepOrigAt d w s) y fun _ s => Behind (PrepStartAt d w s) y fun _ s => Behind (PrepMainAt d w s) y fun _ s => y = (.ok V.none, s)
theorem prepare_iff {d w s y} : PrepareAt d w s y ↔ Gives (prepare d) w s y := by
  unfold PrepareAt prepare
  refine behind_iff (fun _ => prepName_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepKey_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepStderr_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepLevel_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepPath_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepArgv_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepDir_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepOrig_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepStart_iff) fun _ _ => ?_
  refine behind_iff (fun _ => prepMain_iff) fun _ _ => ?_
  exact gives_pure

/-- The block under with (:128-134) -/
def mainLoad (x : V) : L (Option V) := do let p ← fn "process.current_process" [] []; let _ ← sets p "_inheriting" (.bool true); do match ← tryL (do let d ← fn "reduction.pickle.load" [x] []; let _ ← prepare d; let v ← fn "reduction.pickle.load" [x] []; return v) ["BaseException"] with | .inl e => (do let p ← fn "process.current_process" [] (handling e); let _ ← fn "delattr" [p, st "_inheriting"] (handling e); fail (e)) | .inr v => (do let p ← fn "process.current_process" [] []; let _ ← fn "delattr" [p, st "_inheriting"] []; return (some v))
def MainLoadAt (x : V) (w : World) (s : S) (y : R (Option V)) : Prop := On (w.ask "process.current_process" [] s []) y fun p s => Put p "_inheriting" (.bool true) w s y fun s => Caught (fun z13 : R V => On (w.ask "reduction.pickle.load" [x] s []) z13 fun d s => Behind (PrepareAt d w s) z13 fun _ s => On (w.ask "reduction.pickle.load" [x] s []) z13 fun v s => z13 = (.ok v, s)) ["BaseException"] y (fun e s => On (w.ask "process.current_process" [] s (handling e)) y fun p s => On (w.ask "delattr" [p, st "_inheriting"] s (handling e)) y fun _ s => y = (.error (e), s)) fun v s => On (w.ask "process.current_process" [] s []) y fun p s => On (w.ask "delattr" [p, st "_inheriting"] s []) y fun _ s => y = (.ok (some v), s)
theorem mainLoad_iff {x w s y} : MainLoadAt x w s y ↔ Gives (mainLoad x) w s y := by unfold MainLoadAt mainLoad; repeat' (first | cz1 | exact prepare_iff | refine behind_iff (fun _ => prepare_iff) fun _ _ => ?_)

/-- _main (:126-135); a is fd and parent_sentinel. -/
def mainF (a : V × V) : L V := do let f ← fn "os.fdopen" [a.1, st "rb"] [(cs "closefd", V.bool true)]; let r ← withB f none (fun x => mainLoad x); match r with | some o => (do let v ← me o "_bootstrap" [a.2] []; return v) | none => (fail (badShape))
def MainFAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.fdopen" [a.1, st "rb"] s [(cs "closefd", V.bool true)]) y fun f s => WithB f none (fun x s (z14 : R (Option V)) => MainLoadAt x w s z14) w s y fun r s => (∀ o, r = some o → MethK o "_bootstrap" [a.2] [] w s y fun v s => y = (.ok v, s)) ∧ (r = none → y = (.error (badShape), s))
theorem mainF_iff {a w s y} : MainFAt a w s y ↔ Gives (mainF a) w s y := by
  unfold MainFAt mainF; cz1; refine withB_iff (fun _ _ _ => mainLoad_iff) fun r _ => ?_
  cases r with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise
  | some o => exact Iff.trans ⟨fun g => g.1 o rfl, fun g => ⟨fun _ q => (by cases q; exact g), nofun⟩⟩ (by cz)

/-- spawn_main (:98-123) on Linux; a is pipe_handle, parent_pid and tracker_fd. -/
def spawnMain (a : V × Option V × Option V) : L V := do let t := dflt a.2.2 .none; let l ← rd (cls "sys") "argv"; let b ← isForking l; do if (← is b) = true then do let _ ← sets (cls "_resource_tracker") "_fd" t; let d ← fn "os.dup" [a.1] []; let c ← mainF (a.1, d); let _ ← fn "sys.exit" [c] []; return V.none else fail (builtinX "AssertionError" [] (cs "Not forking"))
def SpawnMainAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2 .none t → ReadP (cls "sys") "argv" w s y fun l s => Behind (IsForkingAt l w s) y fun b s => Truth b w s y fun b15 s => (b15 = true → Put (cls "_resource_tracker") "_fd" t w s y fun s => On (w.ask "os.dup" [a.1] s []) y fun d s => Behind (MainFAt (a.1, d) w s) y fun c s => On (w.ask "sys.exit" [c] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b15 = true → y = (.error (builtinX "AssertionError" [] (cs "Not forking")), s))
theorem spawnMain_iff {a w s y} : SpawnMainAt a w s y ↔ Gives (spawnMain a) w s y := by unfold SpawnMainAt spawnMain; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact isForking_iff | exact mainF_iff | refine behind_iff (fun _ => isForking_iff) fun _ _ => ?_ | refine behind_iff (fun _ => mainF_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn
