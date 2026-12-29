import PyLean.TextLibs.Pdb.Target
import PyLean.TextLibs.Pdb.HelpLaw

/-! The laws of the targets, of the functions of the module, and of main -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A try statement around m: P says what m gives, H and K what comes behind it. -/
def Tried {α β : Type} (P : R α → Prop) (c : List String) (y : R β) (H : X → S → Prop) (K : α → S → Prop) : Prop := ∀ x, P x → Or x c y H K
theorem tried_iff {α β : Type} {P : R α → Prop} {r : R α} {c} {y : R β} {H K} {g : X → S → R β} {k : α → S → R β} (h0 : ∀ x, P x ↔ x = r) (h1 : ∀ e s, H e s ↔ y = g e s) (h : ∀ a s, K a s ↔ y = k a s) : Tried P c y H K ↔ y = Else r c g k :=
  ⟨fun l => (or_iff h1 h).1 (l _ ((h0 _).2 rfl)), fun l x hx => by rw [(h0 x).1 hx]; exact (or_iff h1 h).2 l⟩
/-- m is printed, and sys.exit gets 1; None when this gives an answer. -/
def ExitAt (m : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "print" [.str m] s) y fun _ s => On (w.ask "sys.exit" [.int 1] s) y fun _ s => y = (.ok .none, s)
theorem exit_iff {m w s y} : ExitAt m w s y ↔ y = exitWith m w s := by unfold exitWith; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### The targets -/
/-- `_ScriptTarget.__init__`: the target is checked, and its real path is kept; unless safe_path is set, the directory of this takes the place of the first item of sys.path, an IndexError when there is none. -/
def ScriptInitAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._check" [t] s) y fun _ s => On (w.ask "self._safe_realpath" [t] s) y fun p s => ∀ s1, s1 = s.put [(cs "self._target", p)] →
  ((sysV s1 "sys.flags.safe_path").truth = false → On (w.ask "os.path.dirname" [p] s1) y fun d s => IsList (sysV s "sys.path") s y fun l =>
    (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)) ∧ ∀ a r, l = a :: r → y = (.ok .none, s.put [(cs "sys.path", V.list (d :: r))])) ∧
  (¬(sysV s1 "sys.flags.safe_path").truth = false → y = (.ok .none, s1))
theorem scriptInit_iff {t w s y} : ScriptInitAt t w s y ↔ y = scriptInit t w s := by
  unfold scriptInit; simp only [bind_run, ask_run, set_run, then_ok, ite_run, pure_run, getS, get_put]
  refine on_iff fun _ _ => on_iff fun p s => ?_
  have k := @if_iff V ((sysV (s.put [(cs "self._target", p)]) "sys.flags.safe_path").truth = false) _ y _ _ _ _
    (on_iff (r := w.ask "os.path.dirname" [p] (s.put [(cs "self._target", p)])) (y := y) fun d s => isList_iff (v := sysV s "sys.path") (s := s) (y := y) (w := w)
      (K := fun l => (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)) ∧ ∀ a r, l = a :: r → y = (.ok .none, s.put [(cs "sys.path", V.list (d :: r))]))
      (k := fun l s => (match l with | [] => raise noItem | _ :: r => do set "sys.path" (V.list (d :: r)); return .none : M V) w s) fun l => by
        cases l with
        | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
        | cons a r => exact ⟨fun l => l.2 a r rfl, fun l => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩)
    (Iff.rfl (a := y = (.ok .none, s.put [(cs "self._target", p)])))
  exact ⟨fun l => k.1 (l _ rfl), fun l s1 h => by subst h; exact k.2 l⟩
/-- `_check`: a target that does not exist, and one that is a directory, are told, and the program ends with 1. -/
def CheckAt (t : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.exists" [.str t] s) y fun e s =>
  Step (fun x => (e.truth = false → ExitAt (cs "Error: " ++ t ++ cs " does not exist") w s x) ∧ (¬e.truth = false → x = (.ok .none, s))) y fun _ s => On (w.ask "os.path.isdir" [.str t] s) y fun d s =>
  (d.truth = true → ExitAt (cs "Error: " ++ t ++ cs " is a directory") w s y) ∧ (¬d.truth = true → y = (.ok .none, s))
theorem check_iff {t w s y} : CheckAt t w s y ↔ y = scriptCheck t w s := by
  unfold scriptCheck; simp only [bind_run, ask_run, ite_run]
  exact on_iff fun _ _ => step_iff (fun _ => by unfold present; rw [ite_run]; exact if_iff exit_iff Iff.rfl) fun _ _ => on_iff fun _ _ => if_iff exit_iff Iff.rfl
/-- `_safe_realpath`: the real path when this exists, else the path -/
def RealAt (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.realpath" [p] s) y fun r s => On (w.ask "os.path.exists" [r] s) y fun e s => (e.truth = true → y = (.ok r, s)) ∧ (¬e.truth = true → y = (.ok p, s))
theorem real_iff {p w s y} : RealAt p w s y ↔ y = safeRealpath p w s := by
  unfold safeRealpath; simp only [bind_run, ask_run, ite_run]; exact on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
/-- An attribute is given as it is: an AttributeError when it is not there, and nothing changes. -/
def GivesAt (n c : String) (s : S) (y : R V) : Prop := Get s n c y fun v => y = (.ok v, s)
/-- code of _ScriptTarget: the file is opened, each time anew, and read; the text is an exec of the compiled source, with the name of the file; the file is closed whatever happens, and what this raises replaces the result. -/
def CodeAt (w : World) (s : S) (y : R V) : Prop := Get s "self._target" "_ScriptTarget" y fun t => On (w.ask "io.open_code" [t] s) y fun f s => ∀ r s2,
  On (w.ask "read" [f] s) (r, s2) (fun b s => On (w.ask "repr" [b] s) (r, s2) fun b s => IsText b s (r, s2) fun b => Get s "self._target" "_ScriptTarget" (r, s2) fun t => IsText t s (r, s2) fun t =>
    (r, s2) = (.ok (.str (cs "exec(compile(" ++ b ++ cs ", " ++ quoted t ++ cs ", 'exec'))")), s)) → On (w.ask "close" [f] s2) y fun _ s => y = (r, s)
theorem scriptCode_iff {w s y} : CodeAt w s y ↔ y = scriptCode w s := by
  unfold scriptCode; simp only [bind_run, ask_run]
  refine get_iff fun _ => on_iff fun f s => ?_
  let m : M V := do
      let src ← text (← call "repr" [← call "read" [f]])
      let t ← text (← getA (cs "self._target") "_ScriptTarget")
      return .str (cs "exec(compile(" ++ src ++ cs ", " ++ quoted t ++ cs ", 'exec'))")
  have hx : ∀ x : R V, On (w.ask "read" [f] s) x (fun b s => On (w.ask "repr" [b] s) x fun b s => IsText b s x fun b => Get s "self._target" "_ScriptTarget" x fun t => IsText t s x fun t =>
      x = (.ok (.str (cs "exec(compile(" ++ b ++ cs ", " ++ quoted t ++ cs ", 'exec'))")), s)) ↔ x = m w s := fun x => by
    simp only [m, bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => get_iff fun _ => isText_iff fun _ => Iff.rfl
  have e : ∀ z : R V, (match m w s with | (r, s) => Then (w.call ⟨cs "close", [f], []⟩ s) fun _ s => ((r, s) : R V)) = z → (y = z ↔ y = match m w s with | (r, s) => Then (w.ask "close" [f] s) fun _ s => (r, s)) := fun z h => by rw [← h]; rfl
  refine Iff.trans ?_ (e _ (by simp only [m, bind_run, ask_run])).symm
  rcases hm : m w s with ⟨r, s2⟩
  exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l r s2 ((hx _).2 hm.symm)), fun l r' s' q => by have := ((hx _).1 q).trans hm; cases this; exact (on_iff fun _ _ => Iff.rfl).2 l⟩
def SpaceAt (s : S) (y : R V) : Prop := Get s "self._target" "_ScriptTarget" y fun t =>
  y = (.ok (dictV [(cs "__name__", st "__main__"), (cs "__file__", t), (cs "__builtins__", sysV s "pdb.__builtins__"), (cs "__spec__", .none)]), s)
theorem space_iff {w s y} : SpaceAt s y ↔ y = scriptNamespace w s := by unfold scriptNamespace; simp only [bind_run, getS, then_ok]; exact get_iff fun _ => Iff.rfl
/-- What `_get_module_details` or `_get_main_module_details` gives: _spec and _code are the second and the third of three values. An ImportError is told with its text, another Exception, which is the handled one when print_exc is called, with its traceback, and then the program ends with 1. -/
def DetailsAt (P : R V → Prop) (w : World) (y : R V) : Prop :=
  Tried (fun x : R V => Step P x fun v s => IsTriple v s x fun _ spec code => x = (.ok .none, s.put [(cs "self._spec", spec), (cs "self._code", code)])) ["ImportError", "Exception"] y
    (fun e s => (e.is "ImportError" = true → ExitAt (cs "ImportError: " ++ e.text) w s y) ∧ (¬e.is "ImportError" = true → On (w.ask "traceback.print_exc" [] s (handling e)) y fun _ s => On (w.ask "sys.exit" [.int 1] s) y fun _ s => y = (.ok .none, s)))
    fun v s => y = (.ok v, s)
theorem details_iff {P : R V → Prop} {m : M V} {w s y} (h : ∀ x, P x ↔ x = m w s) : DetailsAt P w y ↔ y = details m w s := by
  unfold details; simp only [try_run, bind_run, ask_run, ite_run]
  exact tried_iff (fun _ => step_iff h fun _ _ => isTriple_iff fun _ _ _ => Iff.rfl) (fun _ _ => if_iff exit_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)) fun _ _ => Iff.rfl
def ModuleInitAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import runpy" [] (s.put [(cs "self._target", t)])) y fun _ s =>
  DetailsAt (fun x => Get s "self._target" "_ModuleTarget" x fun t => x = w.ask "runpy._get_module_details" [t] s) w y
theorem moduleInit_iff {t w s y} : ModuleInitAt t w s y ↔ y = moduleInit t w s := by
  unfold moduleInit; simp only [bind_run, ask_run, set_run, then_ok]
  exact on_iff fun _ _ => details_iff fun _ => by simp only [bind_run, ask_run]; exact get_iff fun _ => Iff.rfl
/-- `_ZipTarget.__init__`: the real path is kept and comes to the front of sys.path. -/
def ZipInitAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import runpy" [] s) y fun _ s => On (w.ask "os.path.realpath" [t] s) y fun p s => ∀ s1, s1 = s.put [(cs "self._target", p)] → IsList (sysV s1 "sys.path") s1 y fun l =>
  DetailsAt (fun x => x = w.ask "runpy._get_main_module_details" [] (s1.put [(cs "sys.path", V.list (p :: l))])) w y
theorem zipInit_iff {t w s y} : ZipInitAt t w s y ↔ y = zipInit t w s := by
  unfold zipInit; simp only [bind_run, ask_run, set_run, then_ok, getS]
  refine on_iff fun _ _ => on_iff fun p s => ?_
  exact ⟨fun l => (isList_iff (k := fun l s => details (call "runpy._get_main_module_details") w (s.put [(cs "sys.path", V.list (p :: l))])) fun _ => details_iff (m := call "runpy._get_main_module_details") fun _ => Iff.rfl).1 (l _ rfl), fun l s1 h => by subst h; exact (isList_iff (k := fun l s => details (call "runpy._get_main_module_details") w (s.put [(cs "sys.path", V.list (p :: l))])) fun _ => details_iff (m := call "runpy._get_main_module_details") fun _ => Iff.rfl).2 l⟩
def FileNameAt (c : String) (w : World) (s : S) (y : R V) : Prop := Get s "self._code" c y fun k => y = w.ask "co_filename" [k] s
theorem fileName_iff {c w s y} : FileNameAt c w s y ↔ y = codeFile c w s := by unfold codeFile; simp only [bind_run, ask_run]; exact get_iff fun _ => Iff.rfl
/-- namespace of a module or an archive: the file is the normal form of the absolute path of the code's file, and package, loader and spec are those of _spec. -/
def NamespaceAt (c : String) (w : World) (s : S) (y : R V) : Prop := Step (FileNameAt c w s) y fun f s => On (w.ask "os.path.abspath" [f] s) y fun f s => On (w.ask "os.path.normcase" [f] s) y fun f s =>
  Get s "self._spec" c y fun p => On (w.ask "parent" [p] s) y fun p s => Get s "self._spec" c y fun l => On (w.ask "loader" [l] s) y fun l s => Get s "self._spec" c y fun spec =>
  y = (.ok (dictV [(cs "__name__", st "__main__"), (cs "__file__", f), (cs "__package__", p), (cs "__loader__", l), (cs "__spec__", spec), (cs "__builtins__", sysV s "pdb.__builtins__")]), s)
theorem namespace_iff {c w s y} : NamespaceAt c w s y ↔ y = codeNamespace c w s := by
  unfold codeNamespace; simp only [bind_run, ask_run, getS, then_ok]
  exact step_iff (fun _ => fileName_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => get_iff fun _ => Iff.rfl

/-! ### _run, and the functions of the module -/
/-- `_run`: mainpyfile is the canonic name of the target's file; the names of __main__ are emptied and are then those of the target; the table of the file times is emptied, and the code of the target runs. -/
def RunTargetAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "filename" [t] (s.put [(cs "self._wait_for_mainpyfile", .bool true), (cs "self._user_requested_quit", .bool false)])) y fun f s =>
  On (w.ask "self.canonic" [f] s) y fun f s => On (w.ask "import __main__" [] (s.put [(cs "self.mainpyfile", f)])) y fun _ s => On (w.ask "__main__.__dict__.clear" [] s) y fun _ s =>
  On (w.ask "namespace" [t] s) y fun n s => On (w.ask "__main__.__dict__.update" [n] s) y fun _ s => On (w.ask "self._file_mtime_table.clear" [] s) y fun _ s =>
  On (w.ask "code" [t] s) y fun c s => On (w.ask "self.run" [c] s) y fun _ s => y = (.ok .none, s)
theorem runTarget_iff {t w s y} : RunTargetAt t w s y ↔ y = runTarget t w s := by
  unfold runTarget; simp only [bind_run, ask_run, set_run, then_ok, put_put, List.singleton_append]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- A new Pdb, without arguments, gets a call; its answer is given, or dropped. -/
def NewPdbAt (fn : String) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Pdb" [] s) y fun p s => y = w.ask fn (p :: args) s kw
def Dropped (P : R V → Prop) (y : R V) : Prop := Step P y fun _ s => y = (.ok .none, s)
theorem dropped_iff {P : R V → Prop} {r y : R V} (h : ∀ x, P x ↔ x = r) : Dropped P y ↔ y = Then r fun _ s => (.ok .none, s) := step_iff h fun _ _ => Iff.rfl
theorem modRun_iff {a g l w s y} : Dropped (NewPdbAt "run" [a, g, l] [] w s) y ↔ y = modRun a g l w s := by
  unfold modRun; simp only [bind_run, ask_run]; exact (dropped_iff fun _ => on_iff fun _ _ => Iff.rfl).trans (by rw [then_then]; rfl)
theorem modRuneval_iff {a g l w s y} : NewPdbAt "runeval" [a, g, l] [] w s y ↔ y = modRuneval a g l w s := on_iff fun _ _ => Iff.rfl
theorem modRuncall_iff {a k w s y} : NewPdbAt "runcall" a k w s y ↔ y = modRuncall a k w s := on_iff fun _ _ => Iff.rfl
theorem modRunctx_iff {a g l w s y} : Dropped (fun x => x = w.ask "pdb.run" [a, g, l] s) y ↔ y = modRunctx a g l w s := dropped_iff fun _ => Iff.rfl
theorem modTest_iff {w s y} : Dropped (fun x => x = w.ask "pdb.run" [st "import x; x.main()"] s) y ↔ y = modTest w s := dropped_iff fun _ => Iff.rfl
/-- The last instance, or a new one for a break in the program; a header that is not None is told by it. -/
def InstanceAt (header : V) (w : World) (s : S) (x : R V) : Prop := Get s "Pdb._last_pdb_instance" "Pdb" x fun last =>
  Step (fun p => (last ≠ .none → p = (.ok last, s)) ∧ (¬last ≠ .none → p = w.ask "Pdb" [] s [(cs "mode", st "inline"), (cs "backend", st "monitoring"), (cs "colorize", .bool true)])) x fun p s =>
  (header ≠ .none → On (w.ask "message" [p, header] s) x fun _ s => x = (.ok p, s)) ∧ (¬header ≠ .none → x = (.ok p, s))
theorem instance_iff {h w s x} : InstanceAt h w s x ↔ x = lastOrNew h w s := by
  unfold lastOrNew; simp only [bind_run, ask_run, ite_run]
  exact get_iff fun _ => step_iff (fun _ => by unfold instanceOf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `set_trace`: the instance gets the frame of the caller and the commands. -/
def TraceAt (header commands : V) (w : World) (s : S) (y : R V) : Prop := Step (InstanceAt header w s) y fun p s => On (w.ask "sys._getframe" [] s) y fun f s => On (w.ask "f_back" [f] s) y fun f s =>
  On (w.ask "set_trace" [p, f] s [(cs "commands", commands)]) y fun _ s => y = (.ok .none, s)
theorem trace_iff {h c w s y} : TraceAt h c w s y ↔ y = modSetTrace h c w s := by
  unfold modSetTrace; simp only [bind_run, ask_run]
  exact step_iff (fun _ => instance_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `set_trace_async`: the same with set_trace_async of the instance, whose answer is waited for -/
def TraceAsyncAt (header commands : V) (w : World) (s : S) (y : R V) : Prop := Step (InstanceAt header w s) y fun p s => On (w.ask "sys._getframe" [] s) y fun f s => On (w.ask "f_back" [f] s) y fun f s =>
  On (w.ask "set_trace_async" [p, f] s [(cs "commands", commands)]) y fun c s => On (w.ask "await" [c] s) y fun _ s => y = (.ok .none, s)
theorem traceAsync_iff {h c w s y} : TraceAsyncAt h c w s y ↔ y = modSetTraceAsync h c w s := by
  unfold modSetTraceAsync; simp only [bind_run, ask_run]
  exact step_iff (fun _ => instance_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def PostAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Pdb" [] s) y fun p s => y = w.ask "pdb._post_mortem" [t, p] s
theorem post_iff {t w s y} : PostAt t w s y ↔ y = modPostMortem t w s := on_iff fun _ _ => Iff.rfl
/-! With each argument given or left out; the default of all of these is None. -/
def RunArgs (p : V → Option V → Option V → M V) : Prop := ∀ a globals locals g l, Arg globals .none g → Arg locals .none l → ∀ w s, Dropped (NewPdbAt "run" [a, g, l] [] w s) (p a globals locals w s)
def RunevalArgs (p : V → Option V → Option V → M V) : Prop := ∀ a globals locals g l, Arg globals .none g → Arg locals .none l → ∀ w s, NewPdbAt "runeval" [a, g, l] [] w s (p a globals locals w s)
def TraceArgs (p : Option V → Option V → M V) : Prop := ∀ header commands h c, Arg header .none h → Arg commands .none c → ∀ w s, TraceAt h c w s (p header commands w s)
def TraceAsyncArgs (p : Option V → Option V → M V) : Prop := ∀ header commands h c, Arg header .none h → Arg commands .none c → ∀ w s, TraceAsyncAt h c w s (p header commands w s)
def PostArgs (p : Option V → M V) : Prop := ∀ t v, Arg t .none v → ∀ w s, PostAt v w s (p t w s)
theorem runArgs_proven : RunArgs modRunA := fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact modRun_iff.2 rfl
theorem runevalArgs_proven : RunevalArgs modRunevalA := fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact modRuneval_iff.2 rfl
theorem traceArgs_proven : TraceArgs modSetTraceA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact trace_iff.2 rfl
theorem traceAsyncArgs_proven : TraceAsyncArgs modSetTraceAsyncA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact traceAsync_iff.2 rfl
theorem postArgs_proven : PostArgs modPostMortemA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact post_iff.2 rfl
/-- `_post_mortem`: for None the traceback of the exception that is being handled. A ValueError when there is none, and for an exception without a traceback; else the instance is reset, and its interaction gets None and what was given. -/
def MortemAt (t p : V) (w : World) (s : S) (y : R V) : Prop :=
  Step (fun x => (t = .none → On (w.ask "sys.exception" [] s) x fun e s => (e ≠ .none → x = w.ask "__traceback__" [e] s) ∧ (¬e ≠ .none → x = (.ok .none, s))) ∧ (¬t = .none → x = (.ok t, s))) y fun t s =>
  let No (s : S) : Prop := y = (.error (builtinX "ValueError" [] (cs "A valid traceback must be passed if no exception is being handled")), s)
  let Go (s : S) : Prop := On (w.ask "reset" [p] s) y fun _ s => On (w.ask "interaction" [p, .none, t] s) y fun _ s => y = (.ok .none, s)
  (t = .none → No s) ∧ (¬t = .none → On (w.ask "isinstance BaseException" [t] s) y fun i s => (i.truth = true → On (w.ask "__traceback__" [t] s) y fun b s => (b = .none → No s) ∧ (¬b = .none → Go s)) ∧ (¬i.truth = true → Go s))
theorem mortem_iff {t p w s y} : MortemAt t p w s y ↔ y = postMortem t p w s := by
  have e : ∀ (t : V) (s : S) (k : Bool → S → R V), Then (hasNone t w s) k = Then (w.ask "isinstance BaseException" [t] s) fun i s => if i.truth = true then Then (w.ask "__traceback__" [t] s) fun b s => k (decide (b = .none)) s else k false s := fun t s k => by
    unfold hasNone; simp only [bind_run, ask_run, ite_run, then_then]; congr 1; funext i s; split
    · rw [then_then]; rfl
    · rfl
  unfold postMortem traceOf; simp only [bind_run, ask_run, ite_run, raise_run, e]
  refine step_iff (fun _ => if_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl) fun t s => if_iff Iff.rfl (on_iff fun i s => ?_)
  refine if_iff (on_iff fun b s => ?_) ?_
  · simp only [decide_eq_true_eq]; exact if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
  · simp only [Bool.false_eq_true, if_false]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `pm`: post_mortem gets sys.last_exc; an AttributeError when there is none. -/
def PmAt (w : World) (s : S) (y : R V) : Prop := (s.attrs (cs "sys.last_exc") = none → y = (.error (builtinX "AttributeError" [] (cs "module 'sys' has no attribute 'last_exc'")), s)) ∧
  ∀ e, s.attrs (cs "sys.last_exc") = some e → On (w.ask "pdb.post_mortem" [e] s) y fun _ s => y = (.ok .none, s)
theorem pm_iff {w s y} : PmAt w s y ↔ y = modPm w s := by
  unfold modPm PmAt; simp only [bind_run, attr_run, then_ok]
  cases s.attrs (cs "sys.last_exc") with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some e =>
    have k := @on_iff V V (w.ask "pdb.post_mortem" [e] s) y _ _ fun _ s => Iff.rfl (a := y = (.ok .none, s))
    exact ⟨fun l => k.1 (l.2 e rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact k.2 l⟩⟩
/-- `help`: the pager of pydoc gets the text of the module. -/
def PagerAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "import pydoc" [] s) y fun _ s => On (w.ask "pydoc.pager" [sysV s "pdb.__doc__"] s) y fun _ s => y = (.ok .none, s)
theorem pager_iff {w s y} : PagerAt w s y ↔ y = modHelp w s := on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def deniedText : T := cs "Error: The specified process cannot be attached to due to insufficient permissions.\nSee the Python documentation for details on required privileges and troubleshooting:\nhttps://docs.python.org/3.14/howto/remote_debugging.html#permission-requirements\n"
theorem permission_iff {w s y} : ExitAt deniedText w s y ↔ y = permissionExit w s := exit_iff

/-! ### parse_args -/
/-- `parse_args`: the -c options are taken first. Without other arguments the help is printed and the program ends with 2. For -p or --pid the number is an option, and more arguments are an error. For -m the module is read from the first two, and those behind them are left. '--' is taken off, an error when nothing follows. Another option in front is an error, which names all options up to the first other argument. The answer is the options and the arguments that are left. -/
def ParseAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "import argparse" [] s) y fun _ s =>
  On (w.ask "ArgumentParser" [] s [(cs "usage", st "%(prog)s [-h] [-c command] (-m module | -p pid | pyfile) [args ...]"), (cs "description", sysV s "pdb._usage"), (cs "formatter_class", .meth (cs "RawDescriptionHelpFormatter")), (cs "allow_abbrev", .bool false)]) y fun p s =>
  On (w.ask "add_argument" [p, st "-c", st "--command"] s [(cs "action", st "append"), (cs "default", .nil), (cs "metavar", st "command"), (cs "dest", st "commands"), (cs "help", st "pdb commands to execute as if given in a `.pdbrc` file")]) y fun _ s =>
  On (w.ask "parse_known_args" [p] s) y fun v s => IsPair v s y fun opts args => IsTexts args s y fun args =>
  let Pid (s : S) (K : V → S → Prop) : Prop := On (w.ask "add_argument" [p, st "-p", st "--pid"] s [(cs "type", .meth (cs "int")), (cs "help", st "attach to the specified PID"), (cs "default", .none)]) y K
  let Module (s : S) (K : V → S → Prop) : Prop := On (w.ask "add_argument" [p, st "-m"] s [(cs "metavar", st "module"), (cs "dest", st "module")]) y K
  let Gives (opts : V) (l : List T) (s : S) : Prop := y = (.ok (V.list [opts, V.list (l.map .str)]), s)
  (args = [] → Module s fun _ s => Pid s fun _ s => On (w.ask "print_help" [p] s) y fun _ s => On (w.ask "sys.exit" [.int 2] s) y fun _ s => Gives opts [] s) ∧
  ∀ a rest, args = a :: rest →
    ((a = cs "-p" ∨ a = cs "--pid") → Pid s fun _ s => On (w.ask "parse_known_args" [p] s) y fun v s => IsPair v s y fun opts args => IsTexts args s y fun args =>
      (args ≠ [] → On (w.ask "error" [p, .str (cs "unrecognized arguments: " ++ List.intercalate (cs " ") args)] s) y fun _ s => Gives opts args s) ∧ (¬args ≠ [] → Gives opts [] s)) ∧
    (¬(a = cs "-p" ∨ a = cs "--pid") →
      (a = cs "-m" → Module s fun _ s => On (w.ask "parse_args" [p, V.list ((a :: rest.take 1).map .str)] s) y fun o s => On (w.ask "module" [o] s) y fun m s => On (w.ask "setattr" [opts, st "module", m] s) y fun _ s => Gives opts (rest.drop 1) s) ∧
      (¬a = cs "-m" →
        (a = cs "--" → (rest = [] → On (w.ask "error" [p, st "missing script or module to run"] s) y fun _ s => Gives opts [] s) ∧ (¬rest = [] → Gives opts rest s)) ∧
        (¬a = cs "--" →
          (starts (cs "-") a = true → On (w.ask "error" [p, .str (cs "unrecognized arguments: " ++ List.intercalate (cs " ") ((a :: rest).takeWhile (starts (cs "-"))))] s) y fun _ s => Gives opts (a :: rest) s) ∧
          (¬starts (cs "-") a = true → Gives opts (a :: rest) s))))
theorem parse_iff {w s y} : ParseAt w s y ↔ y = parseArgs w s := by
  unfold parseArgs; simp only [bind_run, ask_run, getS, then_ok]
  refine on_iff fun _ _ => on_iff fun p _ => on_iff fun _ _ => on_iff fun _ s => isPair_iff fun opts _ => isTexts_iff fun args => ?_
  cases args with
  | nil =>
    simp only [bind_run, ask_run]
    constructor
    · intro l; exact (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl).1 (l.1 trivial)
    · intro l; exact ⟨fun _ => (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl).2 l, fun _ _ q => by cases q⟩
  | cons a rest =>
    simp only [ite_run, bind_run, ask_run]
    constructor
    · intro l
      exact (if_iff (on_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isTexts_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)
        (if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (if_iff (if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl) (if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)))).1 (l.2 a rest rfl)
    · intro l
      refine ⟨fun q => (by cases q), fun a' rest' q => ?_⟩
      cases q
      exact (if_iff (on_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isTexts_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)
        (if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (if_iff (if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl) (if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)))).2 l

/-! ### main -/
/-- `-p`: attach gets the number and the commands. A RuntimeError is told with the number, and the program ends with 1; for a PermissionError there is the text about permissions; the answer is None then. -/
def AttachAt (opts : V) (w : World) (s : S) (y : R V) : Prop :=
  Tried (fun x : R V => On (w.ask "pid" [opts] s) x fun p s => On (w.ask "commands" [opts] s) x fun c s => On (w.ask "attach" [p, c] s) x fun _ s => x = (.ok .none, s)) ["RuntimeError", "PermissionError"] y
    (fun e s => (e.is "RuntimeError" = true → On (w.ask "pid" [opts] s) y fun p s => IsNumber p s y fun p =>
        ExitAt (cs "Cannot attach to pid " ++ cs (toString p) ++ cs ", please make sure that the process exists and is using the same Python version.") w s y) ∧
      (¬e.is "RuntimeError" = true → On (w.ask "exit_with_permission_help_text" [] s) y fun _ s => y = (.ok .none, s)))
    fun v s => y = (.ok v, s)
theorem attach_iff {o w s y} : AttachAt o w s y ↔ y = mainAttach o w s := by
  unfold mainAttach; simp only [try_run, bind_run, ask_run, ite_run]
  exact tried_iff (fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => if_iff (on_iff fun _ _ => isNumber_iff fun _ => exit_iff) (on_iff fun _ _ => Iff.rfl)) fun _ _ => Iff.rfl
/-- What a restart tells: the target, and the arguments that there are now, but for the first -/
def RestartAt (target : V) (w : World) (s : S) (x : R Unit) : Prop := On (w.ask "print" [st "Restarting", target, st "with arguments:"] s) x fun _ s => IsList (sysV s "sys.argv") s x fun a => IsTexts (V.list a.tail) s x fun l =>
  On (w.ask "print" [.str (cs "\t" ++ List.intercalate (cs " ") l)] s) x fun _ s => x = (.ok (), s)
theorem restart_iff {t w s x} : RestartAt t w s x ↔ x = restarting t w s := by
  unfold restarting; simp only [bind_run, ask_run, getS, then_ok]
  exact on_iff fun _ _ => isList_iff fun _ => isTexts_iff fun _ => on_iff fun _ _ => Iff.rfl
/-- Behind any other exception: it is printed, with colors when there can be some, and two lines; then interaction gets None and the exception. A Restart there is told, and the program runs again at once (True). -/
def AfterAt (p target : V) (e : X) (w : World) (s : S) (x : R Bool) : Prop := On (w.ask "_colorize.can_colorize" [] s) x fun c s => On (w.ask "traceback.print_exception" [excObj e] s [(cs "colorize", c)]) x fun _ s =>
  On (w.ask "print" [st "Uncaught exception. Entering post mortem debugging"] s) x fun _ s => On (w.ask "print" [st "Running 'cont' or 'step' will restart the program"] s) x fun _ s =>
  Or (w.ask "interaction" [p, .none, excObj e] s) ["Restart"] x (fun _ s => Step (RestartAt target w s) x fun _ s => x = (.ok true, s)) fun _ s => x = (.ok false, s)
theorem call_try {β : Type} (r : R V) (c) (g : X → S → R β) (k : S → R β) : Else (Then r fun _ s => k s) c g (fun a s => (.ok a, s)) = Else r c g fun _ s => Else (k s) c g fun a s => (.ok a, s) := else_then _ _ _ _ _
theorem after_iff {p t e w s x} : AfterAt p t e w s x ↔ x = afterwards p t e w s := by
  unfold afterwards; simp only [bind_run, ask_run, try_run, else_then, pure_run, else_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => or_iff (fun _ _ => step_iff (fun _ => restart_iff) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- The program runs. A Restart is told; a SystemExit is told with its status; any other exception leads to the post-mortem session. -/
def OnceAt (p target : V) (w : World) (s : S) (x : R Bool) : Prop := Or (w.ask "_run" [p, target] s) ["Restart", "SystemExit", "BaseException"] x
  (fun e s => (e.is "Restart" = true → Step (RestartAt target w s) x fun _ s => x = (.ok false, s)) ∧ (¬e.is "Restart" = true →
    (e.is "SystemExit" = true → On (w.ask "print" [st "The program exited via sys.exit(). Exit status:"] s [(cs "end", st " ")]) x fun _ s => On (w.ask "print" [excObj e] s) x fun _ s => x = (.ok false, s)) ∧
    (¬e.is "SystemExit" = true → AfterAt p target e w s x))) fun _ s => x = (.ok false, s)
theorem once_iff {p t w s x} : OnceAt p t w s x ↔ x = mainRun p t w s := by
  unfold mainRun; simp only [bind_run, ask_run, try_run, else_then, pure_run, else_ok, ite_run]
  exact or_iff (fun _ _ => if_iff (step_iff (fun _ => restart_iff) fun _ _ => Iff.rfl) (if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) after_iff)) fun _ _ => Iff.rfl
/-- One turn: the loop is over when the user has asked for the end; this is not looked at behind a restart of the post-mortem session. -/
def MainTurn (p target : V) (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := Step (OnceAt p target w s) r fun b s => (b = true → r = (.ok (.inl ()), s)) ∧ (¬b = true →
  On (w.ask "_user_requested_quit" [p] s) r fun q s => (q.truth = true → r = (.ok (.inr .none), s)) ∧ (¬q.truth = true → On (w.ask "print" [st "The program finished and will be restarted"] s) r fun _ s => r = (.ok (.inl ()), s)))
theorem mainTurn_iff {p t u w s r} : MainTurn p t u w s r ↔ r = mainTurn p t u w s := by
  unfold mainTurn; simp only [bind_run, ask_run, ite_run, pure_run]
  exact step_iff (fun _ => once_iff) fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
/-- What runs: a module, or the first argument, an archive when it ends in .pyz, else a script; an IndexError without an argument -/
def ChosenAt (opts : V) (args : List T) (w : World) (s : S) (x : R (V × V × List T)) : Prop := On (w.ask "getattr" [opts, st "module", .none] s) x fun m s =>
  (m ≠ .none → On (w.ask "module" [opts] s) x fun f s => On (w.ask "_ModuleTarget" [f] s) x fun t s => x = (.ok (f, t, args), s)) ∧
  (¬m ≠ .none → (args = [] → x = (.error (builtinX "IndexError" ["LookupError"] (cs "pop from empty list")), s)) ∧ ∀ f rest, args = f :: rest →
    (ends (cs ".pyz") f = true → On (w.ask "_ZipTarget" [.str f] s) x fun t s => x = (.ok (.str f, t, rest), s)) ∧ (¬ends (cs ".pyz") f = true → On (w.ask "_ScriptTarget" [.str f] s) x fun t s => x = (.ok (.str f, t, rest), s)))
theorem chosen_iff {o a w s x} : ChosenAt o a w s x ↔ x = mainTarget o a w s := by
  unfold mainTarget; simp only [bind_run, ask_run, ite_run]
  refine on_iff fun _ s => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) ?_
  cases a with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
  | cons f rest =>
    simp only [ite_run, bind_run, ask_run]
    constructor
    · intro l; exact (if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)).1 (l.2 f rest rfl)
    · intro l; exact ⟨fun q => (by cases q), fun _ _ q => by cases q; exact (if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)).2 l⟩
/-- `main`: the options are read; with a pid there is only `-p`. Else sys.argv is the name of what runs and the arguments behind it, a Pdb for the command line gets the commands behind those of its .pdbrc files, and then come the turns. -/
def MainAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "pdb.parse_args" [] s) y fun v s => IsPair v s y fun opts args => IsTexts args s y fun args => On (w.ask "getattr" [opts, st "pid", .none] s) y fun pid s =>
  (pid ≠ .none → AttachAt opts w s y) ∧ (¬pid ≠ .none → Step (ChosenAt opts args w s) y fun x s =>
    On (w.ask "Pdb" [] (s.put [(cs "sys.argv", V.list (x.1 :: x.2.2.map .str))]) [(cs "mode", st "cli"), (cs "backend", st "monitoring"), (cs "colorize", .bool true)]) y fun p s =>
    On (w.ask "commands" [opts] s) y fun c s => On (w.ask "rcLines.extend" [p, c] s) y fun _ s => ∃ z r, Turns (MainTurn p x.2.1) w () s z r ∧ y = r)
def MainLaw (p : Nat → World → S → Option (R V)) : Prop := ∀ w s, Fin (fun n => p n w s) (MainAt w s)
theorem fin_pair {β : Type} {v s} {w : World} {k : Nat → V × V → S → Option (R β)} {K : R β → V → V → Prop} (h : ∀ a b, Fin (fun n => k n (a, b) s) (fun y => K y a b)) : Fin (fun n => ThenO (pair v w s) (k n)) (fun y => IsPair v s y (K y)) := by
  by_cases e : ∃ a b, v = V.list [a, b]
  · obtain ⟨a, b, e⟩ := e; subst e
    exact ⟨fun y l => (h a b).1 y (l.1 a b rfl), fun n y e => ⟨fun _ _ q => (by cases q; exact (h a b).2 n y e), fun q => absurd rfl (q a b)⟩⟩
  · have e' : pair v w s = (.error badShape, s) := by
      unfold pair; split
      · exact absurd ⟨_, _, rfl⟩ e
      · rfl
    rw [e']
    exact fin_const fun y => ⟨fun l => l.2 fun a b q => e ⟨a, b, q⟩, fun l => ⟨fun a b q => absurd ⟨a, b, q⟩ e, fun _ => l⟩⟩
theorem fin_texts {β : Type} {v s} {w : World} {k : Nat → List T → S → Option (R β)} {K : R β → List T → Prop} (h : ∀ l, Fin (fun n => k n l s) (fun y => K y l)) : Fin (fun n => ThenO (textsM v w s) (k n)) (fun y => IsTexts v s y (K y)) := by
  unfold textsM IsTexts
  cases textsOf v with
  | none => exact fin_const fun y => ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun y l => (h m).1 y (l.1 m rfl), fun n y e => ⟨fun _ q => (by cases q; exact (h m).2 n y e), fun q => by cases q⟩⟩
theorem thenO_ok {α β : Type} (a : α) (s) (k : α → S → Option (R β)) : ThenO (.ok a, s) k = k a s := rfl
theorem main_proven : MainLaw pdbMain := fun w s => by
  unfold pdbMain mainHead mainStart
  simp only [bind_run, ask_run, set_run, then_ok, thenO_then, pure_run, thenO_ok]
  refine fin_then fun v s => ?_
  refine fin_pair fun o a => fin_texts fun l => ?_
  refine fin_then fun pid s => fin_if (fin_const fun _ => attach_iff) (fin_step (fun _ => chosen_iff) fun x s => fin_then fun p s => fin_then fun c s => fin_then fun _ s => ?_)
  exact fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => mainTurn_iff) fun _ _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out
