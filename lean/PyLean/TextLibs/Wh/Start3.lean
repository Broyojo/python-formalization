import PyLean.TextLibs.Wh.Start2
import PyLean.TextLibs.Wh.Simple

/-! Lib/site.py: register_readline and write_history, _venv, main and _script (:853-1156), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### register_readline (:853-953) -/
/-- errno.EROFS, as on Linux and macOS -/
def erofs : Int := 30
/-- write_history() with what it holds: a is readline_module and history. -/
def writeHistory (a : V × V) : M V := do
  match ← tryE (meth a.1 "write_history_file" [a.2]) ["FileNotFoundError", "PermissionError", "OSError"] with
  | .inr _ => return .none
  | .inl e => if e.is "FileNotFoundError" = true ∨ e.is "PermissionError" = true then return .none else if erofs ≠ 0 then return .none else raise e
def WriteHistoryAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun x => Meth a.1 "write_history_file" [a.2] w s x fun v s => x = (.ok v, s)) ["FileNotFoundError", "PermissionError", "OSError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
theorem writeHistory_iff {a w s y} : WriteHistoryAt a w s y ↔ y = writeHistory a w s := by
  unfold WriteHistoryAt writeHistory; rw [bind_run, tryE_run]; refine attempt_iff (fun _ => meth_last) (fun e s => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [if_pos (show erofs ≠ 0 by decide), ite_self]; exact Iff.rfl
/-- `import n`: what the name in front is bound to -/
def importM (n : String) : M V := call "import" [st n]
def ImportAt {β : Type} (n : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "import" [.str (cs n)] s) y K
/-- `try: m except c: h finally: f` without the except, for any answer of m -/
def lastly {α : Type} (m : M α) (f : M V) : M α := fun w s => Then (f w (m w s).2) fun _ s' => ((m w s).1, s')
def Lastly {α β : Type} (A : R α → Prop) (y : R β) (B : S → (S → Prop) → Prop) (K : R α → Prop) : Prop := ∀ r, A r → B r.2 fun s => K (r.1, s)
/-- What the imports of _pyrepl give: CAN_USE_PYREPL, the package and the errors of its console. -/
structure Repl where
  can : V := .bool false
  pkg : V := .none
  errs : V := .none
def consoleM : M Repl := do
  let _ ← importM "_pyrepl.readline"
  if (← textAttr osV "name") = cs "nt" then do let p ← importM "_pyrepl.windows_console"; let e ← readP (← readP p "windows_console") "_error"; let c ← call "import" [st "_pyrepl.main", st "CAN_USE_PYREPL"]; return ⟨c, p, V.list [e]⟩
  else do let p ← importM "_pyrepl.unix_console"; let e ← readP (← readP p "unix_console") "_error"; let c ← call "import" [st "_pyrepl.main", st "CAN_USE_PYREPL"]; return ⟨c, p, e⟩
def ConsoleAt (w : World) (s : S) (x : R Repl) : Prop := ImportAt "_pyrepl.readline" w s x fun _ s => TextAttr (.meth (cs "os")) "name" w s x fun n s =>
  let Go : String → String → (V → V) → Prop := fun m a f => ImportAt m w s x fun p s => ReadP p a w s x fun q s => ReadP q "_error" w s x fun e s => On (w.ask "import" [.str (cs "_pyrepl.main"), .str (cs "CAN_USE_PYREPL")] s) x fun c s => x = (.ok ⟨c, p, f e⟩, s)
  (n = cs "nt" → Go "_pyrepl.windows_console" "windows_console" fun e => V.list [e]) ∧ (¬n = cs "nt" → Go "_pyrepl.unix_console" "unix_console" fun e => e)
theorem console_iff {w s x} : ConsoleAt w s x ↔ x = consoleM w s := by
  unfold ConsoleAt consoleM ImportAt importM; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => textAttr_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
/-- `p != ''` -/
def noEmpty (v : V) : M Bool := do truthM (← Ut.neM v (st ""))
def NoEmpty {β : Type} (w : World) (y : R β) (v : V) (s : S) (K : Bool → S → Prop) : Prop := Ut.NotSame v (.str []) w s y fun b s => Truth b w s y K
/-- The part with sys.path changed for the time of the imports (:878-897) -/
def replM : M Repl := do
  let p ← readP sysV "path"; let l ← keepM noEmpty (← iterM p); let _ ← setV sysV "path" (← newM 0 (V.list l))
  lastly (tryX consoleM ["ModuleNotFoundError"] fun _ => return {}) (setV sysV "path" p)
def ReplAt (w : World) (s : S) (x : R Repl) : Prop := ReadP (.meth (cs "sys")) "path" w s x fun p s => Iter p w s x fun l s => Keep (NoEmpty w x) l s fun l s => Put (.meth (cs "sys")) "path" (newV s 0 (V.list l)) w s x fun s =>
  ∀ r, Attempt (ConsoleAt w s) ["ModuleNotFoundError"] r (fun _ s => r = (.ok {}, s)) (fun v s => r = (.ok v, s)) → Put (.meth (cs "sys")) "path" p w r.2 x fun s => x = (r.1, s)
theorem repl_iff {w s x} : ReplAt w s x ↔ x = replM w s := by
  unfold ReplAt replM; simp only [bind_run, newM_run, then_ok]
  refine readP_iff fun p s => iter_iff fun l s => keep_iff (fun v s K k h => ?_) fun l s => put_iff fun _ s => ?_
  · unfold NoEmpty noEmpty; rw [bind_run, then_then]; exact notSame_iff fun _ _ => truth_iff h
  · rw [one_iff (c := tryX consoleM ["ModuleNotFoundError"] (fun _ => return {}) w s) fun r => ?_]
    · exact put_iff fun _ _ => Iff.rfl
    · exact (attempt_iff (fun _ => console_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (by rw [try_run]; exact Iff.rfl)
/-- `import readline`, and `import rlcompleter` when it is there -/
def readlineM : M V := do match ← tryE (importM "readline") ["ImportError"] with | .inl _ => return .none | .inr r => do let _ ← importM "rlcompleter"; return r
def ReadlineAt (w : World) (s : S) (x : R V) : Prop := Or (w.ask "import" [.str (cs "readline")] s) ["ImportError"] x (fun _ s => x = (.ok .none, s)) fun r s => ImportAt "rlcompleter" w s x fun _ s => x = (.ok r, s)
theorem readline_iff {w s x} : ReadlineAt w s x ↔ x = readlineM w s := by unfold ReadlineAt readlineM ImportAt importM; rw [bind_run, tryE_run]; refine or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- The key and the file of the configuration, for a readline that is there -/
def configM (r : V) : M Unit := do
  let c ← (do if (← truthM (← eqM (← readP r "backend") (st "editline"))) = true then return "bind ^I rl_complete" else return "tab: complete" : M String)
  let _ ← meth r "parse_and_bind" [st c]; tryX (do let _ ← meth r "read_init_file"; return ()) ["OSError"] fun _ => return ()
def Config {β : Type} (r : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP r "backend" w s y fun b s => Compared b (.str (cs "editline")) w s y fun b s => Truth b w s y fun b s =>
  let Go : String → Prop := fun c => Meth r "parse_and_bind" [.str (cs c)] w s y fun _ s => Attempt (fun x => Meth r "read_init_file" [] w s x fun _ s => x = (.ok (), s)) ["OSError"] y (fun _ s => K s) fun _ s => K s
  (b = true → Go "bind ^I rl_complete") ∧ (¬b = true → Go "tab: complete")
theorem config_iff {β : Type} {r w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Config r w s y K ↔ y = Then (configM r w s) k := by
  unfold Config configM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, try_run, then_else]
  exact readP_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => attempt_iff (fun _ => meth_iff fun _ _ => Iff.rfl) (fun _ _ => h _) fun _ _ => h _) (meth_iff fun _ _ => attempt_iff (fun _ => meth_iff fun _ _ => Iff.rfl) (fun _ _ => h _) fun _ _ => h _)
/-- `except <the classes l>`: the names of classes of exceptions -/
def nameOf : V → Option T | .meth n => some n | _ => none
def writer (m h : V) : V := V.list [cls "register_readline.<locals>.write_history", m, h]
/-- The history is read by the module m, where OSError and the classes l are passed over, and write_history is registered. -/
def historyM (a m h : V) (l : List V) : M V := do
  let go : M V := do let _ ← meth a "register" [writer m h]; return .none
  match ← tryE (meth m "read_history_file" [h]) ["BaseException"] with
  | .inr _ => go
  | .inl e => match l.mapM nameOf with | none => raise badShape | some ns => if e.is "OSError" = true ∨ ∃ n ∈ ns, n ∈ e.mro then go else raise e
def HistoryAt (a m h : V) (l : List V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => Meth a "register" [V.list [.meth (cs "register_readline.<locals>.write_history"), m, h]] w s y fun _ s => y = (.ok .none, s)
  Attempt (fun x => Meth m "read_history_file" [h] w s x fun v s => x = (.ok v, s)) ["BaseException"] y
    (fun e s => (∀ ns, l.mapM nameOf = some ns → (e.is "OSError" = true ∨ (∃ n ∈ ns, n ∈ e.mro) → Go s) ∧ (¬(e.is "OSError" = true ∨ ∃ n ∈ ns, n ∈ e.mro) → y = (.error e, s))) ∧ (l.mapM nameOf = none → y = (.error badShape, s))) fun _ s => Go s
theorem history_iff {a m h l w s y} : HistoryAt a m h l w s y ↔ y = historyM a m h l w s := by
  unfold HistoryAt historyM writer; simp only [bind_run, tryE_run]; refine attempt_iff (fun _ => meth_last) (fun e s => ?_) fun _ _ => meth_iff fun _ _ => Iff.rfl
  rw [opt_two]; cases l.mapM nameOf with | none => exact Iff.rfl | some ns => dsimp only; rw [ite_run]; exact if_iff (by rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl) Iff.rfl
/-- From gethistoryfile() on (:922-951) -/
def restM (a r : V) (p : Repl) : M V := do
  let h ← call "gethistoryfile"
  if (← truthM p.can) = true then do let m ← readP p.pkg "readline"; historyM a m h (← Sl.starM p.errs) else if r = .none then return .none else historyM a r h []
def RestAt (a r : V) (p : Repl) (w : World) (s : S) (y : R V) : Prop := On (w.ask "gethistoryfile" [] s) y fun h s => Truth p.can w s y fun b s =>
  (b = true → ReadP p.pkg "readline" w s y fun m s => Sl.Star p.errs w s y fun l s => HistoryAt a m h l w s y) ∧ (¬b = true → (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → HistoryAt a r h [] w s y))
theorem rest_iff {a r p w s y} : RestAt a r p w s y ↔ y = restM a r p w s := by unfold RestAt restM; simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => Sl.star_iff fun _ _ => history_iff) (if_iff Iff.rfl history_iff)
/-- Behind the imports (:901-951) -/
def setupReadline (a r : V) (p : Repl) : M V := if r = .none then restM a r p else do
  configM r; if (← truthM (← eqM (← meth r "get_current_history_length") (.int 0))) = true then restM a r p else return .none
def SetupReadline (a r : V) (p : Repl) (w : World) (s : S) (y : R V) : Prop := (r = .none → RestAt a r p w s y) ∧ (¬r = .none → Config r w s y fun s => Meth r "get_current_history_length" [] w s y fun n s => Compared n (.int 0) w s y fun b s => Truth b w s y fun b s =>
  (b = true → RestAt a r p w s y) ∧ (¬b = true → y = (.ok .none, s)))
theorem setupReadline_iff {a r p w s y} : SetupReadline a r p w s y ↔ y = setupReadline a r p w s := by unfold SetupReadline setupReadline; simp only [bind_run, ite_run]; exact if_iff rest_iff (config_iff fun _ => meth_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff rest_iff Iff.rfl)
def registerReadline (_ : Unit) : M V := do
  let basic ← (do if (← truthM (← readP (← readP sysV "flags") "ignore_environment")) = true then return .bool false else call "os.getenv" [st "PYTHON_BASIC_REPL"] : M V)
  let a ← importM "atexit"
  match ← tryE readlineM ["ImportError"] with
  | .inl _ => return .none
  | .inr r => do
    match ← tryE (do if (← truthM basic) = true then return {} else replM) ["ImportError"] with | .inl _ => return .none | .inr p => setupReadline a r p
def RegisterReadlineAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "ignore_environment" w s y fun v s => Truth v w s y fun b s =>
  let Go : V → S → Prop := fun basic s => ImportAt "atexit" w s y fun a s => Attempt (ReadlineAt w s) ["ImportError"] y (fun _ s => y = (.ok .none, s)) fun r s =>
    Attempt (fun x => Truth basic w s x fun b s => (b = true → x = (.ok {}, s)) ∧ (¬b = true → ReplAt w s x)) ["ImportError"] y (fun _ s => y = (.ok .none, s)) fun p s => SetupReadline a r p w s y
  (b = true → Go (.bool false) s) ∧ (¬b = true → On (w.ask "os.getenv" [.str (cs "PYTHON_BASIC_REPL")] s) y Go)
theorem registerReadline_iff {a w s y} : RegisterReadlineAt a w s y ↔ y = registerReadline a w s := by
  unfold RegisterReadlineAt registerReadline ImportAt importM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ (on_iff fun _ _ => ?_) <;> {
    refine on_iff fun a s => ?_
    rw [tryE_run]; refine attempt_iff (fun _ => readline_iff) (fun _ _ => Iff.rfl) fun r s => ?_
    dsimp only; rw [bind_run, tryE_run]; refine attempt_iff (fun _ => ?_) (fun _ _ => Iff.rfl) fun _ _ => setupReadline_iff
    simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff Iff.rfl repl_iff }

/-! ### _venv (:964-1019) -/
def launcher : V := st "__PYVENV_LAUNCHER__"
/-- The executable (:968-972) -/
def exeM : M V := do
  let env ← readP osV "environ"
  let plain : M V := readP sysV "executable"
  if (← textAttr sysV "platform") = cs "darwin" then do if (← inM launcher env) = true then do let x ← itemGet (← readP osV "environ") launcher; let _ ← setV sysV "_base_executable" x; return x else plain
  else plain
def ExeAt {β : Type} (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP (.meth (cs "os")) "environ" w s y fun env s => TextAttr (.meth (cs "sys")) "platform" w s y fun p s =>
  (p = cs "darwin" → InAt (.str (cs "__PYVENV_LAUNCHER__")) env w s y fun b s => (b = true → ReadP (.meth (cs "os")) "environ" w s y fun env s => ItemGet env (.str (cs "__PYVENV_LAUNCHER__")) w s y fun x s => Put (.meth (cs "sys")) "_base_executable" x w s y fun s => K x s) ∧
    (¬b = true → ReadP (.meth (cs "sys")) "executable" w s y K)) ∧ (¬p = cs "darwin" → ReadP (.meth (cs "sys")) "executable" w s y K)
theorem exe_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ExeAt w s y K ↔ y = Then (exeM w s) k := by
  unfold ExeAt exeM launcher; simp only [bind_run, ite_run, then_then, then_ite]
  exact readP_iff fun _ _ => textAttr_iff fun _ _ => if_iff (in_iff fun _ _ => if_iff (readP_iff fun _ _ => itemGet_iff fun _ _ => put_iff fun _ _ => h _ _) (readP_iff h)) (readP_iff h)
/-- The first of a and b that is a file, or None. A StopIteration of isfile() cannot leave the generator. -/
def confM (a b : V) : M V := noStopM (do if (← truthM (← call "os.path.isfile" [a])) = true then return a else do if (← truthM (← call "os.path.isfile" [b])) = true then return b else return .none)
def ConfAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ∀ r, (On (w.ask "os.path.isfile" [a] s) r fun v s => Truth v w s r fun t s => (t = true → r = (.ok a, s)) ∧ (¬t = true →
  On (w.ask "os.path.isfile" [b] s) r fun v s => Truth v w s r fun t s => (t = true → r = (.ok b, s)) ∧ (¬t = true → r = (.ok .none, s)))) → ∀ z, NoStop r z → On z y K
theorem conf_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ConfAt a b w s y K ↔ y = Then (confM a b w s) k := by
  unfold ConfAt confM; rw [one_iff (c := (do if (← truthM (← call "os.path.isfile" [a])) = true then return a else do if (← truthM (← call "os.path.isfile" [b])) = true then return b else return .none : M V) w s) fun r => ?_, one_iff fun _ => noStop_iff]
  · exact on_iff h
  · simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
/-- A line of pyvenv.cfg, which is a text; site is what is known of include-system-site-packages. -/
def cfgLine (site : T) (v : V) : M T := textOr v (fun t =>
  if (61 : Nat) ∈ t then do
    let key := lowerT' (strip (t.takeWhile (· ≠ 61))); let value := strip ((t.dropWhile (· ≠ 61)).drop 1)
    if key = cs "include-system-site-packages" then return lowerT' value else if key = cs "home" then do let _ ← setV sysV "_home" (.str value); return site else return site
  else return site) (raise badShape)
def CfgLine {β : Type} (site : T) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := TextOr v (fun t => ((61 : Nat) ∈ t →
    let Go : T → T → Prop := fun key value => (key = cs "include-system-site-packages" → K (lowerT' value) s) ∧ (¬key = cs "include-system-site-packages" → (key = cs "home" → Put (.meth (cs "sys")) "_home" (.str value) w s y fun s => K site s) ∧ (¬key = cs "home" → K site s))
    ∀ k r, t = k ++ 61 :: r → ¬(61 : Nat) ∈ k → ∀ a b, Trim k a → Trim r b → Go (lowerT' a) b) ∧ (¬(61 : Nat) ∈ t → K site s)) (y = (.error badShape, s))
theorem cfgLine_iff {β : Type} {q v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CfgLine q v w s y K ↔ y = Then (cfgLine q v w s) k := by
  refine textOr_then (fun t => ?_) Iff.rfl; rw [ite_run, then_ite]; refine if_iff2 (fun m => ?_) fun _ => h _ _
  have e : t = t.takeWhile (· ≠ 61) ++ 61 :: (t.dropWhile (· ≠ 61)).drop 1 := by
    clear h; induction t with
    | nil => cases m
    | cons c t ih =>
      by_cases q : c = 61
      · subst q; simp
      · have : (61 : Nat) ∈ t := by rcases List.mem_cons.1 m with r | r; exact absurd r.symm q; exact r
        rw [List.takeWhile_cons_of_pos (by simpa using q), List.dropWhile_cons_of_pos (by simpa using q), List.cons_append, ← ih this]
  have n : (61 : Nat) ∉ t.takeWhile (· ≠ 61) := fun q => by simpa using List.all_eq_true.1 (List.all_takeWhile (p := (· ≠ (61 : Nat))) (l := t)) _ q
  have g : ∀ (A : T → T → Prop), (∀ k r, t = k ++ 61 :: r → ¬(61 : Nat) ∈ k → ∀ a b, Trim k a → Trim r b → A a b) ↔ A (strip (t.takeWhile (· ≠ 61))) (strip ((t.dropWhile (· ≠ 61)).drop 1)) := fun A =>
    ⟨fun g => g _ _ e n _ _ (trim_iff.2 rfl) (trim_iff.2 rfl), fun g k r q z a b ha hb => by
      have := cut_unique (b := r) z; rw [← q] at this; rw [trim_iff.1 ha, trim_iff.1 hb, ← this.1, ← this.2]; exact g⟩
  refine (g _).trans ?_; simp only [ite_run, then_ite, bind_run, then_then]; exact if_iff (h _ _) (if_iff (put_iff fun _ _ => h _ _) (h _ _))
/-- `with f as g: ...`; what the file gives for the exception at its end is not looked at. -/
def within {α : Type} (f : V) (m : V → M α) : M α := do
  let g ← call "with" [f]
  fun w s => match m g w s with | (.ok v, s) => Then (w.ask "with end" [f, .none] s) fun _ s => (.ok v, s) | (.error e, s) => Then (w.ask "with end" [f, excObj e] s) fun _ s => (.error e, s)
def Within {α β : Type} (f : V) (P : V → S → R α → Prop) (w : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := On (w.ask "with" [f] s) y fun g s => ∀ r, P g s r →
  (∀ v s, r = (.ok v, s) → On (w.ask "with end" [f, .none] s) y fun _ s => K v s) ∧ ∀ e s, r = (.error e, s) → On (w.ask "with end" [f, excObj e] s) y fun _ s => y = (.error e, s)
theorem within_iff {α β : Type} {f w s} {m : V → M α} {P} {y : R β} {K} {k : α → S → R β} (hP : ∀ g s r, P g s r ↔ r = m g w s) (h : ∀ v s, K v s ↔ y = k v s) : Within f P w s y K ↔ y = Then (within f m w s) k := by
  unfold Within within; rw [bind_run, then_then]; refine on_iff fun g s => ?_; rw [one_iff fun _ => hP _ _ _]
  rcases m g w s with ⟨e | v, s⟩ <;> dsimp only <;> rw [then_then]
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
  · exact ⟨fun l => (on_iff fun _ _ => h _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (on_iff fun _ _ => h _ _).2 l), fun _ _ q => by cases q⟩⟩
def cfgLoop : List V → T → M T | [], q => return q | v :: l, q => do cfgLoop l (← cfgLine q v)
def CfgLoop {β : Type} (w : World) (y : R β) (K : T → S → Prop) : List V → T → S → Prop | [], q, s => K q s | v :: l, q, s => CfgLine q v w s y fun q s => CfgLoop w y K l q s
theorem cfgLoop_iff {β : Type} {w} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l q s}, CfgLoop w y K l q s ↔ y = Then (cfgLoop l q w s) k
  | [], _, _ => h _ _
  | _ :: _, _, _ => by unfold CfgLoop cfgLoop; rw [bind_run, then_then]; exact cfgLine_iff fun _ _ => cfgLoop_iff h
/-- `if sys.n != site_prefix: _warn(...)` -/
def warnPrefix (n : String) (p : V) : M Unit := do
  if (← truthM (← Ut.neM (← readP sysV n) p)) = true then do let x ← fmtA p; let z ← fmtA (← readP sysV n); let _ ← call "_warn" [.str (cs ("Unexpected value in sys." ++ n ++ ", expected ") ++ (x ++ (cs ", got " ++ z))), cls "RuntimeWarning"]; return () else return ()
def WarnPrefix {β : Type} (n : String) (p : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP (.meth (cs "sys")) n w s y fun v s => Ut.NotSame v p w s y fun b s => Truth b w s y fun b s =>
  (b = true → FmtA p w s y fun x s => ReadP (.meth (cs "sys")) n w s y fun v s => FmtA v w s y fun z s => On (w.ask "_warn" [.str (cs ("Unexpected value in sys." ++ n ++ ", expected ") ++ (x ++ (cs ", got " ++ z))), .meth (cs "RuntimeWarning")] s) y fun _ s => K s) ∧ (¬b = true → K s)
theorem warnPrefix_iff {β : Type} {n p w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : WarnPrefix n p w s y K ↔ y = Then (warnPrefix n p w s) k := by
  unfold WarnPrefix warnPrefix; simp only [bind_run, ite_run, then_then, then_ite]; exact readP_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (fmtA_iff fun _ _ => readP_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _) (h _)
/-- Behind the reading of the file (:1000-1019) -/
def afterCfg (o p : V) (q : T) : M V := do
  warnPrefix "prefix" p; warnPrefix "exec_prefix" p
  let f ← readP o "addsitepackages"; let x ← readP sysV "prefix"; let _ ← callV f [← newM 0 (V.list [x])]
  if q = cs "true" then do let g ← globalM "PREFIXES"; let a ← readP sysV "base_prefix"; let b ← readP sysV "base_exec_prefix"; let r ← plusM "+=" g (← newM 0 (V.list [a, b])); set "site.PREFIXES" r; return .none
  else do set "site.ENABLE_USER_SITE" (.bool false); return .none
def AfterCfg (o p : V) (q : T) (w : World) (s : S) (y : R V) : Prop := WarnPrefix "prefix" p w s y fun s => WarnPrefix "exec_prefix" p w s y fun s => ReadP o "addsitepackages" w s y fun f s => ReadP (.meth (cs "sys")) "prefix" w s y fun x s => Called f [newV s 0 (V.list [x])] [] w s y fun _ s =>
  (q = cs "true" → GlobalAt "PREFIXES" s y fun g => ReadP (.meth (cs "sys")) "base_prefix" w s y fun a s => ReadP (.meth (cs "sys")) "base_exec_prefix" w s y fun b s => PlusAt "+=" g (newV s 0 (V.list [a, b])) w s y fun r s => y = (.ok .none, nowIs "PREFIXES" r s)) ∧
  (¬q = cs "true" → y = (.ok .none, nowIs "ENABLE_USER_SITE" (.bool false) s))
theorem afterCfg_iff {o p q w s y} : AfterCfg o p q w s y ↔ y = afterCfg o p q w s := by
  unfold AfterCfg afterCfg; simp only [bind_run, ite_run, newM_run, then_ok, set_run]
  exact warnPrefix_iff fun _ => warnPrefix_iff fun _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => if_iff (global_iff fun _ => readP_iff fun _ _ => readP_iff fun _ _ => plusAt_iff fun _ _ => Iff.rfl) Iff.rfl
def cfgName : V := st "pyvenv.cfg"
def venvState (o : V) : M V := do
  let x ← exeM; let d ← call "os.path.dirname" [← call "os.path.abspath" [x]]; let p ← call "os.path.dirname" [d]; let _ ← setV sysV "_home" .none
  let a ← call "os.path.join" [d, cfgName]; let b ← call "os.path.join" [p, cfgName]; let c ← confM a b
  if (← truthM c) = true then do let f ← call "open" [c] [(cs "encoding", st "utf-8")]; let q ← within f (fun g => do cfgLoop (← iterM g) (cs "true")); afterCfg o p q else return .none
def VenvStateAt (o : V) (w : World) (s : S) (y : R V) : Prop := ExeAt w s y fun x s => On (w.ask "os.path.abspath" [x] s) y fun x s => On (w.ask "os.path.dirname" [x] s) y fun d s => On (w.ask "os.path.dirname" [d] s) y fun p s => Put (.meth (cs "sys")) "_home" .none w s y fun s =>
  On (w.ask "os.path.join" [d, .str (cs "pyvenv.cfg")] s) y fun a s => On (w.ask "os.path.join" [p, .str (cs "pyvenv.cfg")] s) y fun b s => ConfAt a b w s y fun c s => Truth c w s y fun t s =>
  (t = true → On (w.ask "open" [c] s [(cs "encoding", .str (cs "utf-8"))]) y fun f s => Within f (fun g s r => Iter g w s r fun l s => CfgLoop w r (fun q s => r = (.ok q, s)) l (cs "true") s) w s y fun q s => AfterCfg o p q w s y) ∧ (¬t = true → y = (.ok .none, s))
theorem venvState_iff {o w s y} : VenvStateAt o w s y ↔ y = venvState o w s := by
  unfold VenvStateAt venvState cfgName; simp only [bind_run, ite_run]
  refine exe_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => conf_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => within_iff (fun g s r => ?_) fun _ _ => afterCfg_iff) Iff.rfl
  rw [bind_run]; exact iter_iff fun _ _ => (cfgLoop_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])

/-! ### main (:1062-1097) -/
def callAll : List String → M Unit | [] => return () | n :: l => do let _ ← call n; callAll l
def CallAll {β : Type} (w : World) (y : R β) : List String → S → (S → Prop) → Prop | [], s, K => K s | n :: l, s, K => On (w.ask n [] s) y fun _ s => CallAll w y l s K
theorem callAll_iff {β : Type} {w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, CallAll w y l s K ↔ y = Then (callAll l w s) k
  | [], _ => h _
  | _ :: _, _ => by unfold CallAll callAll; rw [bind_run, then_then]; exact on_iff fun _ _ => callAll_iff h
/-- From the user's site-packages on (:1083-1097) -/
def mainRest (o : V) : M V := do
  let _ ← meth o "addusersitepackages"; let _ ← meth o "addsitepackages"; let _ ← meth o "process"; callAll ["setquit", "setcopyright", "sethelper"]
  (if (← truthM (← readP (← readP sysV "flags") "isolated")) = true then return () else callAll ["enablerlcompleter"])
  callAll ["execsitecustomize"]; if (← truthM (← globalM "ENABLE_USER_SITE")) = true then do callAll ["execusercustomize"]; return .none else return .none
def MainRest (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "addusersitepackages" [] w s y fun _ s => Meth o "addsitepackages" [] w s y fun _ s => Meth o "process" [] w s y fun _ s => CallAll w y ["setquit", "setcopyright", "sethelper"] s fun s =>
  ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "isolated" w s y fun v s => Truth v w s y fun b s =>
    let Go : S → Prop := fun s => CallAll w y ["execsitecustomize"] s fun s => GlobalAt "ENABLE_USER_SITE" s y fun e => Truth e w s y fun b s => (b = true → CallAll w y ["execusercustomize"] s fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
    (b = true → Go s) ∧ (¬b = true → CallAll w y ["enablerlcompleter"] s Go)
theorem mainRest_iff {o w s y} : MainRest o w s y ↔ y = mainRest o w s := by
  unfold MainRest mainRest; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine meth_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => callAll_iff fun _ => readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ (callAll_iff fun _ => ?_) <;> { refine callAll_iff fun _ => global_iff fun _ => ?_; exact truth_iff fun _ _ => if_iff (callAll_iff (k := fun _ s => (.ok V.none, s)) fun _ => Iff.rfl) Iff.rfl }
/-- p is a list and q is None, a number or a text: `p != q` is true, and nobody is asked. -/
def apart (p q : V) : Bool := match p with | .dict _ => plain q | _ => false
/-- `p != q` -/
def unlike (p q : V) : M V := if apart p q = true then return .bool true else Ut.neM p q
def Unlike {β : Type} (p q : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (apart p q = true → K (.bool true) s) ∧ (¬apart p q = true → Ut.NotSame p q w s y K)
theorem unlike_iff {β : Type} {p q w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Unlike p q w s y K ↔ y = Then (unlike p q w s) k := by
  unfold Unlike unlike; rw [ite_run, then_ite]; exact if_iff (h _ _) (notSame_iff h)
def mainM (_ : Unit) : M V := do
  let p ← cutM (← readP sysV "path") "slice(None, None, None)" fun _ l => l; let _ ← call "removeduppaths"
  (if (← truthM (← unlike p (← readP sysV "path"))) = true then callAll ["abs_paths"] else return ())
  let o ← call "StartupState" [← newM 0 (V.list [cls "set"])]; let _ ← call "_venv" [o]
  if (← globalM "ENABLE_USER_SITE") = .none then do let e ← call "check_enableusersite"; set "site.ENABLE_USER_SITE" e; mainRest o else mainRest o
def MainAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "path" w s y fun p s => Cut p "slice(None, None, None)" (fun _ l => l) w s y fun p s => On (w.ask "removeduppaths" [] s) y fun _ s => ReadP (.meth (cs "sys")) "path" w s y fun q s =>
  Unlike p q w s y fun b s => Truth b w s y fun b s =>
    let Go : S → Prop := fun s => On (w.ask "StartupState" [newV s 0 (V.list [.meth (cs "set")])] s) y fun o s => On (w.ask "_venv" [o] s) y fun _ s => GlobalAt "ENABLE_USER_SITE" s y fun e =>
      (e = .none → On (w.ask "check_enableusersite" [] s) y fun e s => MainRest o w (nowIs "ENABLE_USER_SITE" e s) y) ∧ (¬e = .none → MainRest o w s y)
    (b = true → CallAll w y ["abs_paths"] s Go) ∧ (¬b = true → Go s)
theorem main_iff {a w s y} : MainAt a w s y ↔ y = mainM a w s := by
  unfold MainAt mainM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, newM_run, set_run]
  exact readP_iff fun _ _ => cut_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => unlike_iff fun _ _ => truth_iff fun _ _ => if_iff (callAll_iff fun _ => (on_iff fun _ _ => on_iff fun _ _ => global_iff fun _ => if_iff (on_iff fun _ _ => mainRest_iff) mainRest_iff)) (on_iff fun _ _ => on_iff fun _ _ => global_iff fun _ => if_iff (on_iff fun _ _ => mainRest_iff) mainRest_iff)

/-! ### _script (:1104-1156) -/
/-- The text help with a and b put in -/
def helpT (a b : T) : T := cs "    " ++ (a ++ (cs " [--user-base] [--user-site]\n\n    Without arguments print some useful information\n    With arguments print the value of USER_BASE and/or USER_SITE separated\n    by '" ++ (b ++ cs "'.\n\n    Exit codes with --user-base or --user-site:\n      0 - user site directory is enabled\n      1 - user site directory is disabled by user\n      2 - user site directory is disabled by super user\n          or for security reasons\n     >2 - unknown error\n    ")))
/-- One of the members is equal to the text t: each is asked in turn, up to the first that is. -/
def anyIs (t : String) : List V → M Bool | [] => return false | v :: l => do if (← truthM (← eqM v (st t))) = true then return true else anyIs t l
def AnyIs {β : Type} (t : String) (w : World) (y : R β) (K : Bool → S → Prop) : List V → S → Prop | [], s => K false s | v :: l, s => Compared v (.str (cs t)) w s y fun b s => Truth b w s y fun b s => (b = true → K true s) ∧ (¬b = true → AnyIs t w y K l s)
theorem anyIs_iff {β : Type} {t w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, AnyIs t w y K l s ↔ y = Then (anyIs t l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by unfold AnyIs anyIs; simp only [bind_run, ite_run, then_then, then_ite]; exact compared_iff' fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (anyIs_iff h)
/-- `t in v` for a text t -/
def inList (t : String) (v : V) : M Bool := if (rawIn v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else match seqIn v with | some l => anyIs t l | none => inM (st t) v
def InList {β : Type} (t : String) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((rawIn v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧
  (¬(rawIn v).isSome = true → (∀ l, seqIn v = some l → AnyIs t w y K l s) ∧ (seqIn v = none → InAt (.str (cs t)) v w s y K))
theorem inList_iff {β : Type} {t v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : InList t v w s y K ↔ y = Then (inList t v w s) k := by
  unfold InList inList; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [opt_two]; cases seqIn v with | none => exact in_iff h | some l => exact anyIs_iff h
/-- `'%s' % v` for a value that may be a container -/
def strA (v : V) : M T := if isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" then repA v else strB v
def StrA {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" → RepW w y .whole v s K) ∧ (¬(isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict") → StrB v w s y K)
theorem strA_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : StrA v w s y K ↔ y = Then (strA v w s) k := by unfold StrA strA; rw [ite_run, then_ite]; exact if_iff (repW_iff h) (strB_iff h)
/-- The inner function exists(path) -/
def existsM (v : V) : M T := if v = .none then return cs "doesn't exist" else do if (← truthM (← call "os.path.isdir" [v])) = true then return cs "exists" else return cs "doesn't exist"
def ExistsAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (v = .none → K (cs "doesn't exist") s) ∧ (¬v = .none → On (w.ask "os.path.isdir" [v] s) y fun b s => Truth b w s y fun b s => (b = true → K (cs "exists") s) ∧ (¬b = true → K (cs "doesn't exist") s))
theorem exists_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ExistsAt v w s y K ↔ y = Then (existsM v w s) k := by unfold ExistsAt existsM; simp only [ite_run, then_ite, bind_run, then_then]; exact if_iff (h _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (h _ _))
/-- `sys.exit(n)`; when it gives an answer, the function ends with None. -/
def exitWith (n : Int) : M V := do let _ ← call "sys.exit" [.int n]; return .none
def ExitWith (n : Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.exit" [.int n] s) y fun _ s => y = (.ok .none, s)
theorem exitWith_iff {n w s y} : ExitWith n w s y ↔ y = exitWith n w s := by unfold ExitWith exitWith; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def say (t : T) : M Unit := do let _ ← call "print" [.str t]; return ()
def Say {β : Type} (t : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "print" [.str t] s) y fun _ s => K s
theorem say_iff {β : Type} {t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Say t w s y K ↔ y = Then (say t w s) k := by unfold Say say; rw [bind_run, then_then]; exact on_iff fun _ _ => h _
/-- `print(f"<n>: {v!r} ({exists(v)})")` -/
def sayDir (n : String) (v : V) : M Unit := do let r ← repA v; let e ← existsM v; say (cs (n ++ ": ") ++ (r ++ (cs " (" ++ (e ++ cs ")"))))
def SayDir {β : Type} (n : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := RepW w y .whole v s fun r s => ExistsAt v w s y fun e s => Say (cs (n ++ ": ") ++ (r ++ (cs " (" ++ (e ++ cs ")")))) w s y K
theorem sayDir_iff {β : Type} {n v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : SayDir n v w s y K ↔ y = Then (sayDir n v w s) k := by unfold SayDir sayDir; simp only [bind_run, then_then]; exact repW_iff fun _ _ => exists_iff fun _ _ => say_iff h
def pathLine (v : V) : M Unit := do let r ← repA v; say (cs "    " ++ (r ++ cs ","))
/-- Without arguments (:1121-1137) -/
def showAll : M V := do
  let b ← call "getuserbase"; let u ← call "getusersitepackages"; say (cs "sys.path = ["); Ut.eachM pathLine (← iterM (← readP sysV "path")); say (cs "]")
  sayDir "USER_BASE" b; sayDir "USER_SITE" u; let r ← repA (← globalM "ENABLE_USER_SITE"); say (cs "ENABLE_USER_SITE: " ++ r); call "sys.exit" [.int 0]
def ShowAll {β : Type} (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "getuserbase" [] s) y fun b s => On (w.ask "getusersitepackages" [] s) y fun u s => Say (cs "sys.path = [") w s y fun s => ReadP (.meth (cs "sys")) "path" w s y fun p s => Iter p w s y fun l s =>
  Ut.Each (fun v s K => RepW w y .whole v s fun r s => Say (cs "    " ++ (r ++ cs ",")) w s y K) l s fun s => Say (cs "]") w s y fun s => SayDir "USER_BASE" b w s y fun s => SayDir "USER_SITE" u w s y fun s => GlobalAt "ENABLE_USER_SITE" s y fun e => RepW w y .whole e s fun r s =>
  Say (cs "ENABLE_USER_SITE: " ++ r) w s y fun s => On (w.ask "sys.exit" [.int 0] s) y fun _ s => K s
theorem showAll_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ShowAll w s y K ↔ y = Then (showAll w s) k := by
  unfold ShowAll showAll; simp only [bind_run, then_then]
  exact on_iff fun _ _ => on_iff fun _ _ => say_iff fun _ => readP_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun _ _ _ _ h => by unfold pathLine; rw [bind_run, then_then]; exact repW_iff fun _ _ => say_iff h) fun _ => say_iff fun _ => sayDir_iff fun _ => sayDir_iff fun _ => global_iff fun _ => repW_iff fun _ _ => say_iff fun _ => on_iff h
/-- The global n, when the text t is among the arguments -/
def wantedOf (t n : String) (args : V) : M (List V) := do if (← inList t args) = true then return [← globalM n] else return []
def WantedOf {β : Type} (t n : String) (args : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := InList t args w s y fun b s => (b = true → GlobalAt n s y fun v => K [v] s) ∧ (¬b = true → K [] s)
theorem wantedOf_iff {β : Type} {t n a w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : WantedOf t n a w s y K ↔ y = Then (wantedOf t n a w s) k := by unfold WantedOf wantedOf; simp only [bind_run, ite_run, then_then, then_ite]; exact inList_iff fun _ _ => if_iff (global_iff fun _ => h _ _) (h _ _)
/-- With arguments (:1139-1156) -/
def showSome (k : Kinds) (args : V) : M V := do
  let l ← wantedOf "--user-base" "USER_BASE" args; let m ← wantedOf "--user-site" "USER_SITE" args
  if l ++ m = [] then do
    let _ ← call "import" [st "textwrap"]; let v ← itemAt (← readP sysV "argv") 0; let u ← readP osV "pathsep"
    let a ← strA v; let b ← strA u; let _ ← call "print" [← call "textwrap.dedent" [.str (helpT a b)]]; exitWith 10
  else do
    let p ← textAttr osV "pathsep"; let r ← textsK k 0 (l ++ m); say (joinT p r); let e ← globalM "ENABLE_USER_SITE"
    if (← truthM e) = true then exitWith 0 else do let e ← globalM "ENABLE_USER_SITE"; if e = .bool false then exitWith 1 else do let e ← globalM "ENABLE_USER_SITE"; if e = .none then exitWith 2 else exitWith 3
def ShowSome (k : Kinds) (args : V) (w : World) (s : S) (y : R V) : Prop := WantedOf "--user-base" "USER_BASE" args w s y fun l s => WantedOf "--user-site" "USER_SITE" args w s y fun m s =>
  (l ++ m = [] → On (w.ask "import" [.str (cs "textwrap")] s) y fun _ s => ReadP (.meth (cs "sys")) "argv" w s y fun v s => ItemAt v 0 w s y fun v s => ReadP (.meth (cs "os")) "pathsep" w s y fun u s => StrA v w s y fun a s => StrA u w s y fun b s =>
    On (w.ask "textwrap.dedent" [.str (cs "    " ++ (a ++ (cs " [--user-base] [--user-site]\n\n    Without arguments print some useful information\n    With arguments print the value of USER_BASE and/or USER_SITE separated\n    by '" ++ (b ++ cs "'.\n\n    Exit codes with --user-base or --user-site:\n      0 - user site directory is enabled\n      1 - user site directory is disabled by user\n      2 - user site directory is disabled by super user\n          or for security reasons\n     >2 - unknown error\n    "))))] s) y fun t s => On (w.ask "print" [t] s) y fun _ s => ExitWith 10 w s y) ∧
  (¬l ++ m = [] → TextAttr (.meth (cs "os")) "pathsep" w s y fun p s => TextsK k s y 0 (l ++ m) fun r => Say (joinT p r) w s y fun s => GlobalAt "ENABLE_USER_SITE" s y fun e => Truth e w s y fun b s =>
    (b = true → ExitWith 0 w s y) ∧ (¬b = true → GlobalAt "ENABLE_USER_SITE" s y fun e => (e = .bool false → ExitWith 1 w s y) ∧ (¬e = .bool false → GlobalAt "ENABLE_USER_SITE" s y fun e => (e = .none → ExitWith 2 w s y) ∧ (¬e = .none → ExitWith 3 w s y))))
theorem showSome_iff {k a w s y} : ShowSome k a w s y ↔ y = showSome k a w s := by
  unfold ShowSome showSome helpT; simp only [bind_run, ite_run]
  refine wantedOf_iff fun _ _ => wantedOf_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => itemAt_iff fun _ _ => readP_iff fun _ _ => strA_iff fun _ _ => strA_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => exitWith_iff) (textAttr_iff fun _ _ => textsK_iff fun _ => say_iff fun _ => global_iff fun _ => truth_iff fun _ _ => if_iff exitWith_iff (global_iff fun _ => if_iff exitWith_iff (global_iff fun _ => if_iff exitWith_iff exitWith_iff)))
/-- Its beginning. When sys.exit(0) gives an answer, what follows runs too. -/
def scriptMain (k : Kinds) : M V := do
  let args ← cutM (← readP sysV "argv") "slice(1, None, None)" fun _ l => l.drop 1
  if (← truthM args) = true then showSome k args else do let _ ← showAll; showSome k args
def ScriptMainAt (k : Kinds) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "argv" w s y fun v s => Cut v "slice(1, None, None)" (fun _ l => l.drop 1) w s y fun args s => Truth args w s y fun b s =>
  (b = true → ShowSome k args w s y) ∧ (¬b = true → ShowAll w s y fun s => ShowSome k args w s y)
theorem scriptMain_iff {a w s y} : ScriptMainAt a w s y ↔ y = scriptMain a w s := by unfold ScriptMainAt scriptMain; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => cut_iff fun _ _ => truth_iff fun _ _ => if_iff showSome_iff (showAll_iff fun _ _ => showSome_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
