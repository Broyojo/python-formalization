import PyLean.TextLibs.Wh.WrongEnviron

/-! Lib/site.py, CPython 3.15.2: messages and warnings, makepath, the methods of StartupState that hand on, the user base, the site-packages, the builtins and the custom modules, with their laws. The globals USER_BASE, USER_SITE, ENABLE_USER_SITE and PREFIXES are in the state. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

abbrev sysV : V := .meth (cs "sys")
abbrev osV : V := .meth (cs "os")
abbrev builtinsV : V := .meth (cs "builtins")
def fileKw (v : V) : Names := [(cs "file", v)]
/-- `print(t, file=sys.stderr)` -/
def errPrint (t : V) : M V := do call "print" [t] (fileKw (← readP sysV "stderr"))
def ErrPrint {β : Type} (t : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP (.meth (cs "sys")) "stderr" w s y fun e s => On (w.ask "print" [t] s [(cs "file", e)]) y fun _ s => K s
theorem errPrint_iff {β : Type} {t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ErrPrint t w s y K ↔ y = Then (errPrint t w s) k := by unfold ErrPrint errPrint; rw [bind_run, then_then]; exact readP_iff fun _ _ => on_iff fun _ _ => h _ _

/-! ### _trace, _print_error, _warn, _warn_future_us, makepath (:69-103) -/
/-- a is message and exc. -/
def traceM (a : V × Option V) : M V := do if (← truthM (← readP (← readP sysV "flags") "verbose")) = true then do let _ ← call "_print_error" [a.1, dflt a.2 .none]; return .none else return .none
def TraceAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 .none e → ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "verbose" w s y fun v s => Truth v w s y fun b s => (b = true → On (w.ask "_print_error" [a.1, e] s) y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem trace_iff {a w s y} : TraceAt a w s y ↔ y = traceM a w s := by unfold TraceAt traceM; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
def lineOut (x : V) : M Unit := match x with | .str t => do let _ ← errPrint (.str (cs "  " ++ t)); return () | _ => raise badShape
def recordOut (r : V) : M Unit := textOr r (fun t => Ut.eachM lineOut ((StrSearch.strSplitlines t false).map .str)) (raise badShape)
def LineOut {β : Type} (w : World) (y : R β) (x : V) (s : S) (K : S → Prop) : Prop := TextOr x (fun t => ErrPrint (.str (cs "  " ++ t)) w s y K) (y = (.error badShape, s))
theorem lineOut_iff {β : Type} {w} {y : R β} (x : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : LineOut w y x s K ↔ y = Then (lineOut x w s) k := by
  unfold LineOut; refine (textOr_then (a := fun t => (do let _ ← errPrint (.str (cs "  " ++ t)); return () : M Unit)) (b := raise badShape) (k := k) (w := w) (s := s) (fun t => ?_) Iff.rfl).trans (by cases x <;> exact Iff.rfl)
  rw [bind_run, then_then]; exact errPrint_iff fun _ _ => h _
theorem recordOut_iff {β : Type} {w} {y : R β} (r : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : TextOr r (fun t => Ut.Each (LineOut w y) ((StrSearch.strSplitlines t false).map .str) s K) (y = (.error badShape, s)) ↔ y = Then (recordOut r w s) k :=
  textOr_then (fun _ => Ut.each_iff (fun x s K k h => lineOut_iff x s K k h) h) Iff.rfl
def printError (a : V × Option V) : M V := do
  let _ ← errPrint a.1; let e := dflt a.2 .none
  if e = .none then return .none else do let _ ← Ut.eachM recordOut (← iterM (← call "traceback.format_exception" [e])); return .none
def PrintErrorAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 .none e → ErrPrint a.1 w s y fun s => (e = .none → y = (.ok .none, s)) ∧
  (¬e = .none → On (w.ask "traceback.format_exception" [e] s) y fun l s => Iter l w s y fun l s => Ut.Each (fun r s K => TextOr r (fun t => Ut.Each (LineOut w y) ((StrSearch.strSplitlines t false).map .str) s K) (y = (.error badShape, s))) l s fun s => y = (.ok .none, s))
theorem printError_iff {a w s y} : PrintErrorAt a w s y ↔ y = printError a w s := by
  unfold PrintErrorAt printError; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  exact errPrint_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun r s K k h => recordOut_iff r s K k h) fun _ => Iff.rfl)
/-- a is the positional arguments and the keywords. -/
def warnM (a : List V × Names) : M V := do let _ ← call "warnings.warn" a.1 a.2; return .none
def WarnAt (a : List V × Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.warn" a.1 s a.2) y fun _ s => y = (.ok .none, s)
theorem warn_iff {a w s y} : WarnAt a w s y ↔ y = warnM a w s := by unfold WarnAt warnM; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- a is message, major and minor: remove is (major, minor). -/
def deprecate (a : V × Int × Int) : M V := do let _ ← call "warnings._deprecated" [a.1] [(cs "remove", V.list [.int a.2.1, .int a.2.2])]; return .none
/-- The version is a tuple, of any length: member 3 is read only when the first two are those of remove. -/
def warnFuture (a : V × Int × Int) : M V := do
  match ← readP sysV "version_info" with
  | .nil => return .none
  | .cons (.int m) .nil => if a.2.1 < m then deprecate a else return .none
  | .cons (.int m) (.cons (.int n) l) =>
    if a.2.1 < m ∨ (m = a.2.1 ∧ a.2.2 < n) then deprecate a
    else if m = a.2.1 ∧ n = a.2.2 then
      match l with
      | .nil | .cons _ .nil => raise (Ut.indexX "tuple")
      | .cons _ (.cons r _) =>
        if isObj r = true then (do if (← truthM (← call "!=" [r, st "alpha"])) = true then deprecate a else return .none)
        else if r = st "alpha" then return .none else deprecate a
      | _ => raise badShape
    else return .none
  | _ => raise badShape
def Deprecate (a : V × Int × Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [a.1] s [(cs "remove", V.list [.int a.2.1, .int a.2.2])]) y fun _ s => y = (.ok .none, s)
theorem deprecate_iff {a w s y} : Deprecate a w s y ↔ y = deprecate a w s := by unfold Deprecate deprecate; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def WarnFutureAt (a : V × Int × Int) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "version_info" w s y fun v s => match v with
  | .nil => y = (.ok .none, s)
  | .cons (.int m) .nil => (a.2.1 < m → Deprecate a w s y) ∧ (¬a.2.1 < m → y = (.ok .none, s))
  | .cons (.int m) (.cons (.int n) l) => (a.2.1 < m ∨ (m = a.2.1 ∧ a.2.2 < n) → Deprecate a w s y) ∧ (¬(a.2.1 < m ∨ (m = a.2.1 ∧ a.2.2 < n)) →
      (m = a.2.1 ∧ n = a.2.2 → match l with
        | .nil | .cons _ .nil => y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s)
        | .cons _ (.cons r _) => (isObj r = true → On (w.ask "!=" [r, .str (cs "alpha")] s) y fun b s => Truth b w s y fun b s => (b = true → Deprecate a w s y) ∧ (¬b = true → y = (.ok .none, s))) ∧
          (¬isObj r = true → (r = .str (cs "alpha") → y = (.ok .none, s)) ∧ (¬r = .str (cs "alpha") → Deprecate a w s y))
        | _ => y = (.error badShape, s)) ∧
      (¬(m = a.2.1 ∧ n = a.2.2) → y = (.ok .none, s)))
  | _ => y = (.error badShape, s)
theorem warnFuture_iff {a w s y} : WarnFutureAt a w s y ↔ y = warnFuture a w s := by
  unfold WarnFutureAt warnFuture; rw [bind_run]; refine readP_iff fun v s => ?_; split
  · exact Iff.rfl
  · simp only [ite_run]; exact if_iff deprecate_iff Iff.rfl
  · simp only [ite_run]; refine if_iff deprecate_iff (if_iff ?_ Iff.rfl); split
    · exact Iff.rfl
    · exact Iff.rfl
    · simp only [bind_run, ite_run]; exact if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff deprecate_iff Iff.rfl) (if_iff Iff.rfl deprecate_iff)
    · exact Iff.rfl
  · exact Iff.rfl
def makepath (paths : List V) : M V := do
  let d ← call "os.path.join" paths
  let rest : V → M V := fun d => do return V.list [d, ← call "os.path.normcase" [d]]
  match ← tryE (call "os.path.abspath" [d]) ["OSError"] with | .inl _ => rest d | .inr a => rest a
def MakepathAt (paths : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.join" paths s) y fun d s =>
  let Rest : V → S → Prop := fun d s => On (w.ask "os.path.normcase" [d] s) y fun c s => y = (.ok (V.list [d, c]), s)
  Or (w.ask "os.path.abspath" [d] s) ["OSError"] y (fun _ s => Rest d s) Rest
theorem makepath_iff {a w s y} : MakepathAt a w s y ↔ y = makepath a w s := by
  unfold MakepathAt makepath; simp only [bind_run]; refine on_iff fun d s => ?_
  rw [tryE_run]; exact or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### StartupState: the public methods (:259-329, 463-473), and the functions that use it (:580-612, 725-735, 778-788, 956-961) -/
/-- a is self and known_paths. -/
def stateInit (a : V × Option V) : M V := do
  let k := dflt a.2 .none; let k ← (if k = .none then call "_init_pathinfo" else return k); let _ ← setV a.1 "_known_paths" k
  let _ ← setV a.1 "_processed_sitedirs" (← newM 0 (V.list [cls "set"])); let _ ← setV a.1 "_path_entries" (← newM 0 (V.list [])); let _ ← setV a.1 "_importexecs" (← newM 0 (.dict .nil)); let _ ← setV a.1 "_entrypoints" (← newM 0 (.dict .nil)); return .none
def StateInitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.2 .none k →
  let Rest : V → S → Prop := fun k s => Put a.1 "_known_paths" k w s y fun s => Put a.1 "_processed_sitedirs" (newV s 0 (V.list [.meth (cs "set")])) w s y fun s => Put a.1 "_path_entries" (newV s 0 (V.list [])) w s y fun s =>
    Put a.1 "_importexecs" (newV s 0 (.dict .nil)) w s y fun s => Put a.1 "_entrypoints" (newV s 0 (.dict .nil)) w s y fun s => y = (.ok .none, s)
  (k = .none → On (w.ask "_init_pathinfo" [] s) y Rest) ∧ (¬k = .none → Rest k s)
theorem stateInit_iff {a w s y} : StateInitAt a w s y ↔ y = stateInit a w s := by
  unfold StateInitAt stateInit; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run, then_ite]
  have go : ∀ k s, (Put a.1 "_known_paths" k w s y fun s => Put a.1 "_processed_sitedirs" (newV s 0 (V.list [.meth (cs "set")])) w s y fun s => Put a.1 "_path_entries" (newV s 0 (V.list [])) w s y fun s =>
    Put a.1 "_importexecs" (newV s 0 (.dict .nil)) w s y fun s => Put a.1 "_entrypoints" (newV s 0 (.dict .nil)) w s y fun s => y = (.ok .none, s)) ↔ _ := fun k s => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
  exact if_iff (on_iff fun _ _ => go _ _) (go _ _)
def Told (w : World) (s : S) (y : R V) (K : S → Prop) (t : T) : Prop := On (w.ask "_trace" [.str t] s) y fun _ s => K s
def stateAdd (a : V × V) : M V := do let _ ← methK a.1 "_addsitedir" [a.2] [(cs "process_known_sitedirs", .bool true)]; return .none
def StateAddAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_addsitedir" w s y fun f s => Called f [a.2] [(cs "process_known_sitedirs", .bool true)] w s y fun _ s => y = (.ok .none, s)
theorem stateAdd_iff {a w s y} : StateAddAt a w s y ↔ y = stateAdd a w s := by unfold StateAddAt stateAdd methK; simp only [bind_run, then_then]; exact readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl
def noGlobalX (n : String) : X := builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))
def globalM (n : String) : M V := heldM ("site." ++ n) (noGlobalX n)
def GlobalAt {β : Type} (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := Held s ("site." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y K
/-- The state in which the global n is v -/
def nowIs (n : String) (v : V) (s : S) : S := s.put [(cs ("site." ++ n), v)]
theorem global_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : GlobalAt n s y K ↔ y = Then (globalM n w s) k := held_iff h
/-- What is a directory is added to the state o. -/
def addIfDir (o v : V) : M Unit := do if (← truthM (← call "os.path.isdir" [v])) = true then do let _ ← meth o "addsitedir" [v]; return () else return ()
def AddIfDir {β : Type} (o : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := On (w.ask "os.path.isdir" [v] s) y fun b s => Truth b w s y fun b s => (b = true → Meth o "addsitedir" [v] w s y fun _ s => K s) ∧ (¬b = true → K s)
theorem addIfDir_iff {β : Type} {o w} {y : R β} (v : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : AddIfDir o w y v s K ↔ y = Then (addIfDir o v w s) k := by
  unfold AddIfDir addIfDir; simp only [bind_run, ite_run, then_then, then_ite]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (h _)
def stateUser (o : V) : M V := do
  let _ ← call "_trace" [st "Processing user site-packages"]; let u ← call "getusersitepackages"
  if (← truthM (← globalM "ENABLE_USER_SITE")) = true then do let _ ← addIfDir o u; return .none else return .none
def StateUserAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_trace" [.str (cs "Processing user site-packages")] s) y fun _ s => On (w.ask "getusersitepackages" [] s) y fun u s => GlobalAt "ENABLE_USER_SITE" s y fun e => Truth e w s y fun b s =>
  (b = true → AddIfDir o w y u s fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem stateUser_iff {o w s y} : StateUserAt o w s y ↔ y = stateUser o w s := by unfold StateUserAt stateUser; simp only [bind_run, ite_run]; exact on_iff fun _ _ => on_iff fun _ _ => global_iff fun _ => truth_iff fun _ _ => if_iff (addIfDir_iff _ _ _ _ fun _ => Iff.rfl) Iff.rfl
/-- a is self and prefixes. -/
def stateSites (a : V × Option V) : M V := do let _ ← call "_trace" [st "Processing global site-packages"]; let _ ← Ut.eachM (addIfDir a.1) (← iterM (← call "getsitepackages" [dflt a.2 .none])); return .none
def StateSitesAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → On (w.ask "_trace" [.str (cs "Processing global site-packages")] s) y fun _ s => On (w.ask "getsitepackages" [p] s) y fun l s => Iter l w s y fun l s => Ut.Each (AddIfDir a.1 w y) l s fun s => y = (.ok .none, s)
theorem stateSites_iff {a w s y} : StateSitesAt a w s y ↔ y = stateSites a w s := by unfold StateSitesAt stateSites; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => addIfDir_iff v s K k h) fun _ => Iff.rfl
def processM (o : V) : M V := do let _ ← meth o "_extend_syspath"; let _ ← meth o "_exec_imports"; let _ ← meth o "_execute_start_entrypoints"; return .none
def ProcessAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_extend_syspath" [] w s y fun _ s => Meth o "_exec_imports" [] w s y fun _ s => Meth o "_execute_start_entrypoints" [] w s y fun _ s => y = (.ok .none, s)
theorem process_iff {o w s y} : ProcessAt o w s y ↔ y = processM o w s := by unfold ProcessAt processM; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- A new StartupState(known), the method n of it with these arguments, and process() -/
def batch (known : V) (n : String) (args : List V) (kw : Names) (r : V) : M V := do let o ← call "StartupState" [known]; let _ ← methK o n args kw; let _ ← meth o "process"; return r
def Batch (known : V) (n : String) (args : List V) (kw : Names) (r : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "StartupState" [known] s) y fun o s => ReadP o n w s y fun f s => Called f args kw w s y fun _ s => Meth o "process" [] w s y fun _ s => y = (.ok r, s)
theorem batch_iff {known n args kw r w s y} : Batch known n args kw r w s y ↔ y = batch known n args kw r w s := by unfold Batch batch methK; simp only [bind_run, then_then]; exact on_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- a is sitedir, name and known_paths. -/
def addpackage (a : V × V × V) : M V := do if a.2.2 = .none then do batch (← call "_init_pathinfo") "_read_pth_file" [a.1, a.2.1] [] .none else batch a.2.2 "_read_pth_file" [a.1, a.2.1] [] a.2.2
def AddpackageAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := (a.2.2 = .none → On (w.ask "_init_pathinfo" [] s) y fun k s => Batch k "_read_pth_file" [a.1, a.2.1] [] .none w s y) ∧ (¬a.2.2 = .none → Batch a.2.2 "_read_pth_file" [a.1, a.2.1] [] a.2.2 w s y)
theorem addpackage_iff {a w s y} : AddpackageAt a w s y ↔ y = addpackage a w s := by unfold AddpackageAt addpackage; simp only [bind_run, ite_run]; exact if_iff (on_iff fun _ _ => batch_iff) batch_iff
/-- a is sitedir and known_paths. -/
def addsitedir (a : V × Option V) : M V := do
  let r ← repA a.1; let _ ← call "_trace" [.str (cs "Adding directory: " ++ r)]; let k := dflt a.2 .none
  if k = .none then do batch (← call "_init_pathinfo") "addsitedir" [a.1] [] .none else batch k "_addsitedir" [a.1] [(cs "process_known_sitedirs", .bool false)] k
def AddsitedirAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.2 .none k → RepW w y .whole a.1 s fun r s => On (w.ask "_trace" [.str (cs "Adding directory: " ++ r)] s) y fun _ s =>
  (k = .none → On (w.ask "_init_pathinfo" [] s) y fun p s => Batch p "addsitedir" [a.1] [] .none w s y) ∧ (¬k = .none → Batch k "_addsitedir" [a.1] [(cs "process_known_sitedirs", .bool false)] k w s y)
theorem addsitedir_iff {a w s y} : AddsitedirAt a w s y ↔ y = addsitedir a w s := by unfold AddsitedirAt addsitedir; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]; exact repW_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => batch_iff) batch_iff
def addUser (known : V) : M V := batch known "addusersitepackages" [] [] known
def AddUserAt (known : V) (w : World) (s : S) (y : R V) : Prop := Batch known "addusersitepackages" [] [] known w s y
/-- a is known_paths and prefixes. -/
def addSites (a : V × Option V) : M V := batch a.1 "addsitepackages" [dflt a.2 .none] [] a.1
def AddSitesAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → Batch a.1 "addsitepackages" [p] [] a.1 w s y
theorem addSites_iff {a w s y} : AddSitesAt a w s y ↔ y = addSites a w s := by unfold AddSitesAt addSites; rw [one_iff fun _ => arg_iff]; exact batch_iff
def venvM (known : V) : M V := do let o ← call "StartupState" [known]; let _ ← call "_venv" [o]; let _ ← meth o "process"; return known
def VenvAt (known : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "StartupState" [known] s) y fun o s => On (w.ask "_venv" [o] s) y fun _ s => Meth o "process" [] w s y fun _ s => y = (.ok known, s)
theorem venv_iff {a w s y} : VenvAt a w s y ↔ y = venvM a w s := by unfold VenvAt venvM; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => Iff.rfl

/-! ### The user base and the user site (:615-722) -/
/-- os has both functions, and what they give is not the same: the first in the source is e. -/
def idsDiffer (g e : String) : M Bool := do if (← hasM osV g) = true then do if (← hasM osV e) = true then do let a ← meth osV e; truthM (← Ut.neM a (← meth osV g)) else return false else return false
def IdsDiffer (g e : String) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := Ut.Has (.meth (cs "os")) g w s y fun b s => (b = true → Ut.Has (.meth (cs "os")) e w s y fun b s => (b = true → Meth (.meth (cs "os")) e [] w s y fun a s => Meth (.meth (cs "os")) g [] w s y fun c s => Ut.NotSame a c w s y fun d s => Truth d w s y K) ∧ (¬b = true → K false s)) ∧ (¬b = true → K false s)
theorem idsDiffer_iff {g e w s} {y : R V} {K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : IdsDiffer g e w s y K ↔ y = Then (idsDiffer g e w s) k := by
  unfold IdsDiffer idsDiffer; simp only [bind_run, ite_run, then_then, then_ite]; exact has_iff fun _ _ => if_iff (has_iff fun _ _ => if_iff (meth_iff fun _ _ => meth_iff fun _ _ => notSame_iff fun _ _ => truth_iff h) (h _ _)) (h _ _)
def enableUser (_ : Unit) : M V := do
  if (← truthM (← readP (← readP sysV "flags") "no_user_site")) = true then return .bool false
  else do if (← idsDiffer "getuid" "geteuid") = true then return .none else do if (← idsDiffer "getgid" "getegid") = true then return .none else return .bool true
def EnableUserAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "no_user_site" w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true →
  IdsDiffer "getuid" "geteuid" w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → IdsDiffer "getgid" "getegid" w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.ok (.bool true), s))))
theorem enableUser_iff {a w s y} : EnableUserAt a w s y ↔ y = enableUser a w s := by unfold EnableUserAt enableUser; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (idsDiffer_iff fun _ _ => if_iff Iff.rfl (idsDiffer_iff fun _ _ => if_iff Iff.rfl Iff.rfl))
def implM (_ : Unit) : M V := return st "Python"
def ImplAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.str (cs "Python")), s)
/-- An attribute of os or sys that is a text -/
def textAttr (o : V) (n : String) : M T := do textOr (← readP o n) (fun t => return t) (raise badShape)
def TextAttr {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP o n w s y fun v s => TextOr v (fun t => K t s) (y = (.error badShape, s))
theorem textAttr_iff {β : Type} {o n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TextAttr o n w s y K ↔ y = Then (textAttr o n w s) k := by unfold TextAttr textAttr; rw [bind_run, then_then]; exact readP_iff fun _ _ => textOr_then (fun _ => h _ _) Iff.rfl
/-- The text '<major>.<minor>' of sys.version_info, as %d and as format() write it -/
def twoOf (v : V) : M T := match v with | .cons (.int a) (.cons (.int b) _) => do let x ← numT a; let z ← numT b; return x ++ (cs "." ++ z) | _ => raise badShape
def TwoOf {β : Type} (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ a b l, v = .cons (.int a) (.cons (.int b) l) → IsNumT a s y fun x => IsNumT b s y fun z => K (x ++ (cs "." ++ z)) s) ∧ ((∀ a b l, v ≠ .cons (.int a) (.cons (.int b) l)) → y = (.error badShape, s))
theorem twoOf_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TwoOf v s y K ↔ y = Then (twoOf v w s) k := by
  unfold TwoOf twoOf; split
  · rename_i a b l; refine Iff.trans ⟨fun g => g.1 a b l rfl, fun g => ⟨fun _ _ _ e => (by cases e; exact g), fun e => absurd rfl (e a b l)⟩⟩ ?_
    simp only [bind_run, then_then]; exact num_iff fun _ => num_iff fun _ => h _ _
  · rename_i ne; exact ⟨fun g => g.2 fun a b l e => ne a b l e, fun g => ⟨fun a b l e => absurd e (ne a b l), fun _ => g⟩⟩
def joinUser (args : List V) : M V := do call "os.path.expanduser" [← call "os.path.join" args]
def JoinUser (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.join" args s) y fun p s => On (w.ask "os.path.expanduser" [p] s) y fun v s => y = (.ok v, s)
theorem joinUser_iff {args w s y} : JoinUser args w s y ↔ y = joinUser args w s := by unfold JoinUser joinUser; rw [bind_run]; exact on_iff fun _ _ => ask_end
def homeless : List T := [cs "emscripten", cs "ios", cs "tvos", cs "vxworks", cs "wasi", cs "watchos"]
def findBase (_ : Unit) : M V := do
  let e ← call "os.environ.get" [st "PYTHONUSERBASE", .none]
  if (← truthM e) = true then return e
  else do
    let p ← textAttr sysV "platform"
    if p ∈ homeless then return .none
    else do
      let n ← textAttr osV "name"
      if n = cs "nt" then do
        let b ← call "os.environ.get" [st "APPDATA"]
        if (← truthM b) = true then do joinUser [b, ← call "_get_implementation"] else do joinUser [st "~", ← call "_get_implementation"]
      else do
        let p ← textAttr sysV "platform"
        if p = cs "darwin" then do
          if (← truthM (← readP sysV "_framework")) = true then do let f ← readP sysV "_framework"; let v ← twoOf (← readP sysV "version_info"); joinUser [st "~", st "Library", f, .str v] else joinUser [st "~", st ".local"]
        else joinUser [st "~", st ".local"]
def FindBaseAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.environ.get" [.str (cs "PYTHONUSERBASE"), .none] s) y fun e s => Truth e w s y fun b s => (b = true → y = (.ok e, s)) ∧ (¬b = true → TextAttr (.meth (cs "sys")) "platform" w s y fun p s =>
  (p ∈ [cs "emscripten", cs "ios", cs "tvos", cs "vxworks", cs "wasi", cs "watchos"] → y = (.ok .none, s)) ∧ (¬p ∈ [cs "emscripten", cs "ios", cs "tvos", cs "vxworks", cs "wasi", cs "watchos"] → TextAttr (.meth (cs "os")) "name" w s y fun n s =>
    (n = cs "nt" → On (w.ask "os.environ.get" [.str (cs "APPDATA")] s) y fun v s => Truth v w s y fun b s => (b = true → On (w.ask "_get_implementation" [] s) y fun i s => JoinUser [v, i] w s y) ∧ (¬b = true → On (w.ask "_get_implementation" [] s) y fun i s => JoinUser [.str (cs "~"), i] w s y)) ∧
    (¬n = cs "nt" → TextAttr (.meth (cs "sys")) "platform" w s y fun p s => (p = cs "darwin" → ReadP (.meth (cs "sys")) "_framework" w s y fun f s => Truth f w s y fun b s =>
        (b = true → ReadP (.meth (cs "sys")) "_framework" w s y fun f s => ReadP (.meth (cs "sys")) "version_info" w s y fun v s => TwoOf v s y fun v s => JoinUser [.str (cs "~"), .str (cs "Library"), f, .str v] w s y) ∧ (¬b = true → JoinUser [.str (cs "~"), .str (cs ".local")] w s y)) ∧
      (¬p = cs "darwin" → JoinUser [.str (cs "~"), .str (cs ".local")] w s y))))
theorem findBase_iff {a w s y} : FindBaseAt a w s y ↔ y = findBase a w s := by
  unfold FindBaseAt findBase homeless; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (textAttr_iff fun _ _ => if_iff Iff.rfl (textAttr_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => joinUser_iff) (on_iff fun _ _ => joinUser_iff))
    (textAttr_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => twoOf_iff fun _ _ => joinUser_iff) joinUser_iff) joinUser_iff)))
/-- 't' when sys has abiflags with a 't' in it, else '' -/
def abiM : M T := do if (← hasM sysV "abiflags") = true then do if (← inM (st "t") (← readP sysV "abiflags")) = true then return cs "t" else return [] else return []
def AbiAt {β : Type} (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Ut.Has (.meth (cs "sys")) "abiflags" w s y fun b s => (b = true → ReadP (.meth (cs "sys")) "abiflags" w s y fun f s => InAt (.str (cs "t")) f w s y fun b s => (b = true → K (cs "t") s) ∧ (¬b = true → K [] s)) ∧ (¬b = true → K [] s)
theorem abi_iff {β : Type} {w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AbiAt w s y K ↔ y = Then (abiM w s) k := by unfold AbiAt abiM; simp only [bind_run, ite_run, then_then, then_ite]; exact has_iff fun _ _ => if_iff (readP_iff fun _ _ => in_iff fun _ _ => if_iff (h _ _) (h _ _)) (h _ _)
def pathTail (base low ver : V) (t : T) : M V := do let b ← fmtA base; let i ← fmtA low; let v ← twoOf ver; return .str (b ++ (cs "/lib/" ++ (i ++ (v ++ (t ++ cs "/site-packages")))))
def PathTail (base low ver : V) (t : T) (w : World) (s : S) (y : R V) : Prop := FmtA base w s y fun b s => FmtA low w s y fun i s => TwoOf ver s y fun v s => y = (.ok (.str (b ++ (cs "/lib/" ++ (i ++ (v ++ (t ++ cs "/site-packages")))))), s)
theorem pathTail_iff {base low ver t w s y} : PathTail base low ver t w s y ↔ y = pathTail base low ver t w s := by unfold PathTail pathTail; simp only [bind_run]; exact fmtA_iff fun _ _ => fmtA_iff fun _ _ => twoOf_iff fun _ _ => Iff.rfl
def getPath (base : V) : M V := do
  let ver ← readP sysV "version_info"; let t ← abiM; let i ← call "_get_implementation"; let low ← lowerM i; let n ← textAttr osV "name"
  if n = cs "nt" then do let v ← textAttr sysV "winver"; let b ← fmtA base; let i ← fmtA i; return .str (b ++ (cs "\\" ++ (i ++ (v.filter (· ≠ 46) ++ cs "\\site-packages"))))
  else do
    let p ← textAttr sysV "platform"
    if p = cs "darwin" then do if (← truthM (← readP sysV "_framework")) = true then do let b ← fmtA base; let i ← fmtA low; return .str (b ++ (cs "/lib/" ++ (i ++ cs "/site-packages"))) else pathTail base low ver t
    else pathTail base low ver t
def GetPathAt (base : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "version_info" w s y fun ver s => AbiAt w s y fun t s => On (w.ask "_get_implementation" [] s) y fun i s => Lower i w s y fun low s => TextAttr (.meth (cs "os")) "name" w s y fun n s =>
  (n = cs "nt" → TextAttr (.meth (cs "sys")) "winver" w s y fun v s => FmtA base w s y fun b s => FmtA i w s y fun i s => y = (.ok (.str (b ++ (cs "\\" ++ (i ++ (v.filter (· ≠ 46) ++ cs "\\site-packages"))))), s)) ∧
  (¬n = cs "nt" → TextAttr (.meth (cs "sys")) "platform" w s y fun p s => (p = cs "darwin" → ReadP (.meth (cs "sys")) "_framework" w s y fun f s => Truth f w s y fun b s =>
      (b = true → FmtA base w s y fun b s => FmtA low w s y fun i s => y = (.ok (.str (b ++ (cs "/lib/" ++ (i ++ cs "/site-packages")))), s)) ∧ (¬b = true → PathTail base low ver t w s y)) ∧ (¬p = cs "darwin" → PathTail base low ver t w s y))
theorem getPath_iff {a w s y} : GetPathAt a w s y ↔ y = getPath a w s := by
  unfold GetPathAt getPath; simp only [bind_run, ite_run]; refine readP_iff fun ver _ => abi_iff fun t _ => on_iff fun _ _ => lower_iff fun low _ => textAttr_iff fun _ _ => ?_
  exact if_iff (textAttr_iff fun _ _ => fmtA_iff fun _ _ => fmtA_iff fun _ _ => Iff.rfl) (textAttr_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (fmtA_iff fun _ _ => fmtA_iff fun _ _ => Iff.rfl) pathTail_iff) pathTail_iff)
/-- The global is read, set and given; nothing is called between the setting and the last reading. -/
def userBase (_ : Unit) : M V := do let v ← globalM "USER_BASE"; if v = .none then do let b ← call "_getuserbase"; set "site.USER_BASE" b; return b else return v
def UserBaseAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GlobalAt "USER_BASE" s y fun v => (v = .none → On (w.ask "_getuserbase" [] s) y fun b s => y = (.ok b, nowIs "USER_BASE" b s)) ∧ (¬v = .none → y = (.ok v, s))
theorem userBase_iff {a w s y} : UserBaseAt a w s y ↔ y = userBase a w s := by unfold UserBaseAt userBase; simp only [bind_run, ite_run, set_run, then_ok]; exact global_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
def userSite (_ : Unit) : M V := do
  let b ← call "getuserbase"; let v ← globalM "USER_SITE"
  if v = .none then do if b = .none then do set "site.ENABLE_USER_SITE" (.bool false); return .none else do let p ← call "_get_path" [b]; set "site.USER_SITE" p; return p else return v
def UserSiteAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getuserbase" [] s) y fun b s => GlobalAt "USER_SITE" s y fun v => (v = .none → (b = .none → y = (.ok .none, nowIs "ENABLE_USER_SITE" (.bool false) s)) ∧
  (¬b = .none → On (w.ask "_get_path" [b] s) y fun p s => y = (.ok p, nowIs "USER_SITE" p s))) ∧ (¬v = .none → y = (.ok v, s))
theorem userSite_iff {a w s y} : UserSiteAt a w s y ↔ y = userSite a w s := by unfold UserSiteAt userSite; simp only [bind_run, ite_run, set_run, then_ok]; exact on_iff fun _ _ => global_iff fun _ => if_iff (if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)) Iff.rfl

/-! ### getsitepackages (:738-775) -/
/-- The paths for the prefix p and these library directories, behind what is there -/
def libPaths (p low ver : V) (t : T) : List V → List V → M (List V)
  | [], out => return out
  | d :: l, out => do let i ← fmtA low; let v ← twoOf ver; let r ← call "os.path.join" [p, d, .str (i ++ (v ++ t)), st "site-packages"]; libPaths p low ver t l (out ++ [r])
def LibPaths {β : Type} (p low ver : V) (t : T) (w : World) (y : R β) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], out, s => K out s
  | d :: l, out, s => FmtA low w s y fun i s => TwoOf ver s y fun v s => On (w.ask "os.path.join" [p, d, .str (i ++ (v ++ t)), .str (cs "site-packages")] s) y fun r s => LibPaths p low ver t w y K l (out ++ [r]) s
theorem libPaths_iff {β : Type} {p low ver t w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l out s}, LibPaths p low ver t w y K l out s ↔ y = Then (libPaths p low ver t l out w s) k
  | [], _, _ => h _ _
  | _ :: _, _, _ => by unfold LibPaths libPaths; simp only [bind_run, then_then]; exact fmtA_iff fun _ _ => twoOf_iff fun _ _ => on_iff fun _ _ => libPaths_iff h
/-- The paths of one prefix that is new -/
def ofPrefix (p : V) (out : List V) : M (List V) := do
  let low ← lowerM (← call "_get_implementation"); let ver ← readP sysV "version_info"; let t ← abiM; let sep ← textAttr osV "sep"
  if sep = cs "/" then do
    let d ← readP sysV "platlibdir"
    if (← truthM (← Ut.neM (← readP sysV "platlibdir") (st "lib"))) = true then libPaths p low ver t [d, st "lib"] out else libPaths p low ver t [d] out
  else do let r ← call "os.path.join" [p, st "Lib", st "site-packages"]; return out ++ [p, r]
def OfPrefix {β : Type} (p : V) (out : List V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := On (w.ask "_get_implementation" [] s) y fun i s => Lower i w s y fun low s => ReadP (.meth (cs "sys")) "version_info" w s y fun ver s => AbiAt w s y fun t s => TextAttr (.meth (cs "os")) "sep" w s y fun sep s =>
  (sep = cs "/" → ReadP (.meth (cs "sys")) "platlibdir" w s y fun d s => ReadP (.meth (cs "sys")) "platlibdir" w s y fun e s => Ut.NotSame e (.str (cs "lib")) w s y fun b s => Truth b w s y fun b s =>
    (b = true → LibPaths p low ver t w y K [d, .str (cs "lib")] out s) ∧ (¬b = true → LibPaths p low ver t w y K [d] out s)) ∧ (¬sep = cs "/" → On (w.ask "os.path.join" [p, .str (cs "Lib"), .str (cs "site-packages")] s) y fun r s => K (out ++ [p, r]) s)
theorem ofPrefix_iff {β : Type} {p out w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OfPrefix p out w s y K ↔ y = Then (ofPrefix p out w s) k := by
  unfold OfPrefix ofPrefix; simp only [bind_run, ite_run, then_then, then_ite]
  exact on_iff fun _ _ => lower_iff fun _ _ => readP_iff fun _ _ => abi_iff fun _ _ => textAttr_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (libPaths_iff h) (libPaths_iff h)) (on_iff fun _ _ => h _ _)
/-- The loop over the prefixes, with the prefixes seen and the paths so far -/
def sitesLoop (k : Kinds) : List V → List V → List V → M V
  | [], _, out => newM 0 (V.list out)
  | p :: l, seen, out => do
    if (← truthM p) = true then do Hs.hashed k p; if seen.any (sameKey k p) = true then sitesLoop k l seen out else do sitesLoop k l (p :: seen) (← ofPrefix p out)
    else sitesLoop k l seen out
def SitesLoop (k : Kinds) (w : World) (y : R V) : List V → List V → List V → S → Prop
  | [], _, out, s => y = (.ok (newV s 0 (V.list out)), s)
  | p :: l, seen, out, s => Truth p w s y fun b s => (b = true → Hs.Hashed k p s y ((seen.any (sameKey k p) = true → SitesLoop k w y l seen out s) ∧ (¬seen.any (sameKey k p) = true → OfPrefix p out w s y fun out s => SitesLoop k w y l (p :: seen) out s))) ∧ (¬b = true → SitesLoop k w y l seen out s)
theorem sitesLoop_iff {k w} {y : R V} : ∀ {l seen out s}, SitesLoop k w y l seen out s ↔ y = sitesLoop k l seen out w s
  | [], _, _, _ => Iff.rfl
  | _ :: _, _, _, _ => by unfold SitesLoop sitesLoop; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (Hs.hashed_iff (if_iff sitesLoop_iff (ofPrefix_iff fun _ _ => sitesLoop_iff))) sitesLoop_iff
def getSites (a : Kinds × Option V) : M V := do let p := dflt a.2 .none; if p = .none then do sitesLoop a.1 (← iterM (← globalM "PREFIXES")) [] [] else do sitesLoop a.1 (← iterM p) [] []
def GetSitesAt (a : Kinds × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → (p = .none → GlobalAt "PREFIXES" s y fun v => Iter v w s y fun l s => SitesLoop a.1 w y l [] [] s) ∧ (¬p = .none → Iter p w s y fun l s => SitesLoop a.1 w y l [] [] s)
theorem getSites_iff {a w s y} : GetSitesAt a w s y ↔ y = getSites a w s := by unfold GetSitesAt getSites; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]; exact if_iff (global_iff fun _ => iter_iff fun _ _ => sitesLoop_iff) (iter_iff fun _ _ => sitesLoop_iff)

/-! ### The builtins, the history file, the hook and the custom modules (:791-850, 1022-1059) -/
def setQuit (_ : Unit) : M V := do
  let sep ← textAttr osV "sep"
  let go (e : V) : M V := do let _ ← setV builtinsV "quit" (← call "_sitebuiltins.Quitter" [st "quit", e]); let _ ← setV builtinsV "exit" (← call "_sitebuiltins.Quitter" [st "exit", e]); return .none
  if sep = cs "\\" then go (st "Ctrl-Z plus Return") else go (st "Ctrl-D (i.e. EOF)")
def SetQuitAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := TextAttr (.meth (cs "os")) "sep" w s y fun sep s =>
  let Go : V → Prop := fun e => On (w.ask "_sitebuiltins.Quitter" [.str (cs "quit"), e] s) y fun q s => Put (.meth (cs "builtins")) "quit" q w s y fun s => On (w.ask "_sitebuiltins.Quitter" [.str (cs "exit"), e] s) y fun q s => Put (.meth (cs "builtins")) "exit" q w s y fun s => y = (.ok .none, s)
  (sep = cs "\\" → Go (.str (cs "Ctrl-Z plus Return"))) ∧ (¬sep = cs "\\" → Go (.str (cs "Ctrl-D (i.e. EOF)")))
theorem setQuit_iff {a w s y} : SetQuitAt a w s y ↔ y = setQuit a w s := by
  unfold SetQuitAt setQuit; simp only [bind_run, ite_run]; exact textAttr_iff fun _ _ => if_iff (on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Iff.rfl)
def creditsT : T := cs "Thanks to CWI, CNRI, BeOpen, Zope Corporation, the Python Software\nFoundation, and a cast of thousands for supporting Python\ndevelopment.  See www.python.org for more information."
/-- The licence, with a new list of files and another new list of directories -/
def licence (files dirs : List V) : M V := do
  let f ← newM 0 (V.list files); let d ← newM 1 (V.list dirs)
  let _ ← setV builtinsV "license" (← call "_sitebuiltins._Printer" [st "license", st "See https://www.python.org/psf/license/", f, d]); return .none
def Licence (files dirs : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_sitebuiltins._Printer" [.str (cs "license"), .str (cs "See https://www.python.org/psf/license/"), newV s 0 (V.list files), newV s 1 (V.list dirs)] s) y fun v s => Put (.meth (cs "builtins")) "license" v w s y fun s => y = (.ok .none, s)
theorem licence_iff {f d w s y} : Licence f d w s y ↔ y = licence f d w s := by unfold Licence licence; simp only [bind_run]; exact on_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def withHere (h : V) : M V := do
  if (← truthM h) = true then do let a ← call "os.path.join" [h, ← readP osV "pardir"]; let c ← readP osV "curdir"; licence [st "LICENSE.txt", st "LICENSE"] [a, h, c] else licence [] []
def WithHere (h : V) (w : World) (s : S) (y : R V) : Prop := Truth h w s y fun b s => (b = true → ReadP (.meth (cs "os")) "pardir" w s y fun p s => On (w.ask "os.path.join" [h, p] s) y fun a s => ReadP (.meth (cs "os")) "curdir" w s y fun c s => Licence [.str (cs "LICENSE.txt"), .str (cs "LICENSE")] [a, h, c] w s y) ∧ (¬b = true → Licence [] [] w s y)
theorem withHere_iff {h w s y} : WithHere h w s y ↔ y = withHere h w s := by unfold WithHere withHere; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => licence_iff) licence_iff
def setCopyright (_ : Unit) : M V := do
  let _ ← setV builtinsV "copyright" (← call "_sitebuiltins._Printer" [st "copyright", ← readP sysV "copyright"]); let _ ← setV builtinsV "credits" (← call "_sitebuiltins._Printer" [st "credits", .str creditsT])
  let h ← Ut.getOr sysV "_stdlib_dir" .none
  if (← truthM h) = true then withHere h else do if (← hasM osV "__file__") = true then do withHere (← call "os.path.dirname" [← readP osV "__file__"]) else withHere h
def SetCopyrightAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "copyright" w s y fun c s => On (w.ask "_sitebuiltins._Printer" [.str (cs "copyright"), c] s) y fun p s => Put (.meth (cs "builtins")) "copyright" p w s y fun s =>
  On (w.ask "_sitebuiltins._Printer" [.str (cs "credits"), .str (cs "Thanks to CWI, CNRI, BeOpen, Zope Corporation, the Python Software\nFoundation, and a cast of thousands for supporting Python\ndevelopment.  See www.python.org for more information.")] s) y fun p s => Put (.meth (cs "builtins")) "credits" p w s y fun s =>
  Ut.GetOr (.meth (cs "sys")) "_stdlib_dir" .none w s y fun h s => Truth h w s y fun b s => (b = true → WithHere h w s y) ∧ (¬b = true → Ut.Has (.meth (cs "os")) "__file__" w s y fun b s => (b = true → ReadP (.meth (cs "os")) "__file__" w s y fun f s => On (w.ask "os.path.dirname" [f] s) y fun h s => WithHere h w s y) ∧ (¬b = true → WithHere h w s y))
theorem setCopyright_iff {a w s y} : SetCopyrightAt a w s y ↔ y = setCopyright a w s := by
  unfold SetCopyrightAt setCopyright creditsT; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Ut.getOr_iff fun _ _ => truth_iff fun _ _ => if_iff withHere_iff (has_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => withHere_iff) withHere_iff)
def setHelper (_ : Unit) : M V := do let _ ← setV builtinsV "help" (← call "_sitebuiltins._Helper"); return .none
def SetHelperAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_sitebuiltins._Helper" [] s) y fun h s => Put (.meth (cs "builtins")) "help" h w s y fun s => y = (.ok .none, s)
theorem setHelper_iff {a w s y} : SetHelperAt a w s y ↔ y = setHelper a w s := by unfold SetHelperAt setHelper; simp only [bind_run]; exact on_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def homeFile : M V := do call "os.path.join" [← call "os.path.expanduser" [st "~"], st ".python_history"]
def HomeFile (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.expanduser" [.str (cs "~")] s) y fun h s => On (w.ask "os.path.join" [h, .str (cs ".python_history")] s) y fun v s => y = (.ok v, s)
theorem homeFile_iff {w s y} : HomeFile w s y ↔ y = homeFile w s := by unfold HomeFile homeFile; rw [bind_run]; exact on_iff fun _ _ => ask_end
def historyFile (_ : Unit) : M V := do
  if (← truthM (← readP (← readP sysV "flags") "ignore_environment")) = true then homeFile else do let h ← call "os.environ.get" [st "PYTHON_HISTORY"]; if (← truthM h) = true then return h else homeFile
def HistoryFileAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "ignore_environment" w s y fun v s => Truth v w s y fun b s => (b = true → HomeFile w s y) ∧
  (¬b = true → On (w.ask "os.environ.get" [.str (cs "PYTHON_HISTORY")] s) y fun h s => Truth h w s y fun b s => (b = true → y = (.ok h, s)) ∧ (¬b = true → HomeFile w s y))
theorem historyFile_iff {a w s y} : HistoryFileAt a w s y ↔ y = historyFile a w s := by unfold HistoryFileAt historyFile; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff homeFile_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl homeFile_iff)
def enableRl (_ : Unit) : M V := do let _ ← setV sysV "__interactivehook__" (cls "register_readline"); return .none
def EnableRlAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Put (.meth (cs "sys")) "__interactivehook__" (.meth (cs "register_readline")) w s y fun s => y = (.ok .none, s)
theorem enableRl_iff {a w s y} : EnableRlAt a w s y ↔ y = enableRl a w s := by unfold EnableRlAt enableRl; rw [bind_run]; exact put_iff fun _ _ => Iff.rfl
/-- What the handler `except Exception as err` does with e, for the module n: sys.exc_info() and the hook ask for the exception that is being handled, and this is e. -/
def reported (n : String) (e : X) : M V := do
  if (← truthM (← readP (← readP sysV "flags") "verbose")) = true then do let f ← readP sysV "excepthook"; let i ← call "sys.exc_info" [] (handling e); let _ ← callV f (← Sl.starM i) (handling e); return .none
  else do let _ ← meth (← readP sysV "stderr") "write" [.str (cs "Error in " ++ (cs n ++ (cs "; set PYTHONVERBOSE for traceback:\n" ++ ((e.mro.head?.getD []) ++ (cs ": " ++ (e.text ++ cs "\n"))))))]; return .none
def Reported (n : String) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "verbose" w s y fun v s => Truth v w s y fun b s => (b = true → ReadP (.meth (cs "sys")) "excepthook" w s y fun f s => On (w.ask "sys.exc_info" [] s (handling e)) y fun i s => Sl.Star i w s y fun l s => Called f l (handling e) w s y fun _ s => y = (.ok .none, s)) ∧
  (¬b = true → ReadP (.meth (cs "sys")) "stderr" w s y fun f s => Meth f "write" [.str (cs "Error in " ++ (cs n ++ (cs "; set PYTHONVERBOSE for traceback:\n" ++ ((e.mro.head?.getD []) ++ (cs ": " ++ (e.text ++ cs "\n"))))))] w s y fun _ s => y = (.ok .none, s))
theorem reported_iff {n e w s y} : Reported n e w s y ↔ y = reported n e w s := by unfold Reported reported; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => Sl.star_iff fun _ _ => called_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl)
/-- `import n`, where an ImportError whose name is n is passed over -/
def tryImport (n : String) : M V := do
  match ← tryE (call "import" [st n]) ["ImportError"] with | .inr _ => return .none | .inl e => do if (← truthM (← eqM (← call "exc.name" [excObj e]) (st n))) = true then return .none else raise e
def TryImport (n : String) (w : World) (s : S) (x : R V) : Prop := Or (w.ask "import" [.str (cs n)] s) ["ImportError"] x (fun e s => On (w.ask "exc.name" [excObj e] s) x fun v s => Compared v (.str (cs n)) w s x fun b s => Truth b w s x fun b s => (b = true → x = (.ok .none, s)) ∧ (¬b = true → x = (.error e, s))) fun _ s => x = (.ok .none, s)
theorem tryImport_iff {n w s x} : TryImport n w s x ↔ x = tryImport n w s := by
  unfold TryImport tryImport; rw [bind_run, tryE_run]; refine or_iff (fun _ _ => ?_) fun _ _ => Iff.rfl; simp only [bind_run, ite_run]; exact on_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def custom (n : String) (_ : Unit) : M V := tryX (tryImport n) ["Exception"] (reported n)
def CustomAt (n : String) (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Attempt (TryImport n w s) ["Exception"] y (fun e s => Reported n e w s y) fun v s => y = (.ok v, s)
theorem custom_iff {n a w s y} : CustomAt n a w s y ↔ y = custom n a w s := by unfold CustomAt custom; exact (attempt_iff (fun _ => tryImport_iff) (fun _ _ => reported_iff) fun _ _ => Iff.rfl).trans (by rw [try_run])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
