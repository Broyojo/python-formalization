import PyLean.TextLibs.Pdb.ConsoleLaw

/-! The law of `Pdb.__init__` -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The backend: the argument when it is true, else the default one -/
def BackendAt (a : Init) (w : World) (s : S) (r : R V) : Prop := (a.backend.truth = true → r = (.ok a.backend, s)) ∧ (¬a.backend.truth = true → r = w.ask "get_default_backend" [] s)
/-- use_rawinput becomes False for a stdin that is given and is not sys.stdin. -/
def RawAt (a : Init) (s : S) (r : R Unit) : Prop := ((a.stdin ≠ .none ∧ a.stdin ≠ sysV s "sys.stdin") → r = (.ok (), s.put [(cs "self.use_rawinput", .bool false)])) ∧ (¬(a.stdin ≠ .none ∧ a.stdin ≠ sysV s "sys.stdin") → r = (.ok (), s))
/-- `colorize and can_colorize(file=stdout or sys.stdout)` -/
def ColorAt (a : Init) (w : World) (s : S) (r : R V) : Prop := (a.colorize.truth = true → r = w.ask "_colorize.can_colorize" [] s [(cs "file", if a.stdout.truth = true then a.stdout else sysV s "sys.stdout")]) ∧ (¬a.colorize.truth = true → r = (.ok a.colorize, s))
/-- readline gets the delimiters; an ImportError is passed over. -/
def ReadlineAt (w : World) (s : S) (r : R Unit) : Prop := Or (w.ask "import readline" [] s) ["ImportError"] r (fun _ s => r = (.ok (), s)) fun _ s =>
  Or (w.ask "readline.set_completer_delims" [.str (cs " \t\n`@#%^&*()=+[{]}\\|;:'\",<>?")] s) ["ImportError"] r (fun _ s => r = (.ok (), s)) fun _ s => r = (.ok (), s)
/-- When _pyrepl can be used, pyrepl_input becomes a PdbPyReplInput of this object, its stdin, stdout and prompt; an Exception of that, an attribute that is missing too, is passed over. -/
def PyreplAt (w : World) (s : S) (r : R Unit) : Prop := Step (Available w s) r fun v s =>
  (v.truth = true → ((s.attrs (cs "self.stdin") = none ∨ s.attrs (cs "self.stdout") = none ∨ s.attrs (cs "self.prompt") = none) → r = (.ok (), s)) ∧
    ∀ i o p, s.attrs (cs "self.stdin") = some i → s.attrs (cs "self.stdout") = some o → s.attrs (cs "self.prompt") = some p →
      Or (w.ask "PdbPyReplInput" [.meth (cs "self"), i, o, p] s) ["Exception"] r (fun _ s => r = (.ok (), s)) fun x s => r = (.ok (), s.put [(cs "self.pyrepl_input", x)])) ∧
  (¬v.truth = true → r = (.ok (), s))
/-- One .pdbrc file, opened with encoding 'utf-8': its lines come behind rcLines, those too that were read before an exception; the file is closed. An OSError of the opening, the reading or the closing is passed over, another exception goes on. -/
def RcAt (path : V) (w : World) (s : S) (r : R Unit) : Prop := Or (w.ask "open" [path] s [(cs "encoding", st "utf-8")]) ["OSError"] r (fun _ s => r = (.ok (), s)) fun f s =>
  Or (w.ask "close" [f] (s.put [(cs "self.rcLines", grown (s.attrs (cs "self.rcLines")) (w.lines f s).1)])) ["OSError"] r (fun _ s1 => r = (.ok (), s1)) fun _ s1 =>
    ((w.lines f s).2 = none → r = (.ok (), s1)) ∧ ∀ e, (w.lines f s).2 = some e → (e.is "OSError" = true → r = (.ok (), s1)) ∧ (¬e.is "OSError" = true → r = (.error e, s1))
/-- Both files, unless readrc is not true: ~/.pdbrc, and .pdbrc of the current directory when this is another path -/
def RcsAt (a : Init) (w : World) (s : S) (r : R Unit) : Prop := (a.readrc.truth = true →
    On (w.ask "os.path.expanduser" [st "~/.pdbrc"] s) r fun home s => On (w.ask "os.path.abspath" [st ".pdbrc"] s) r fun here s =>
    Step (RcAt home w s) r fun _ s => (here ≠ home → RcAt here w s r) ∧ (¬here ≠ home → r = (.ok (), s))) ∧
  (¬a.readrc.truth = true → r = (.ok (), s))
/-- `Pdb.__init__`, for any arguments, left out or given: the calls in this order, each exception of which goes on with what was set before it; behind the last one all attributes have their first values. -/
def InitAt (a : Init) (w : World) (s : S) (y : R V) : Prop :=
  Step (BackendAt a w s) y fun b s =>
  On (w.ask "bdb.Bdb.__init__" [] s [(cs "skip", a.skip), (cs "backend", b)]) y fun _ s =>
  On (w.ask "cmd.Cmd.__init__" [a.completekey, a.stdin, a.stdout] s) y fun _ s =>
  On (w.ask "sys.audit" [st "pdb.Pdb"] s) y fun _ s =>
  Step (RawAt a s) y fun _ s =>
  Step (ColorAt a w (s.put [(cs "self.prompt", st "(Pdb) "), (cs "self.aliases", .dict .nil), (cs "self.displaying", .dict .nil), (cs "self.mainpyfile", .str []), (cs "self._wait_for_mainpyfile", .bool false), (cs "self.tb_lineno", .dict .nil), (cs "self.mode", a.mode)])) y fun c s =>
  Step (ReadlineAt w (s.put [(cs "self.colorize", c)])) y fun _ s =>
  Step (PyreplAt w (s.put [(cs "self.pyrepl_input", .none)])) y fun _ s =>
  Step (RcsAt a w (s.put [(cs "self.allow_kbdint", .bool false), (cs "self.nosigint", a.nosigint), (cs "self.identchars", st "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_=.[](),\"'+-*/%@&|<>~^"), (cs "self.rcLines", .nil)])) y fun _ s =>
  y = (.ok .none, s.put [(cs "self.commands", .dict .nil), (cs "self.commands_defining", .bool false), (cs "self.commands_bnum", .none), (cs "self.async_shim_frame", .none), (cs "self.async_awaitable", .none), (cs "self._chained_exceptions", .nil),
    (cs "self._chained_exception_index", .int 0), (cs "self._current_task", .none), (cs "self.lineno", .none), (cs "self.stack", .nil), (cs "self.curindex", .int 0), (cs "self.curframe", .none), (cs "self._user_requested_quit", .bool false)])
theorem backend_iff {a w s r} : BackendAt a w s r ↔ r = backendOf a w s := by unfold backendOf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
theorem raw_iff {a w s r} : RawAt a s r ↔ r = rawOf a w s := if_iff Iff.rfl Iff.rfl
theorem color_iff {a w s r} : ColorAt a w s r ↔ r = colorOf a w s := if_iff Iff.rfl Iff.rfl
theorem loadReadline_iff {w s r} : ReadlineAt w s r ↔ r = loadReadline w s := by
  unfold loadReadline; rw [try_run]
  simp only [bind_run, else_then, ask_run, pure_run, else_ok]
  exact or_iff (fun _ _ => Iff.rfl) fun _ s => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
theorem no (n : T) : ["Exception"].any (noAttr n).is = true := by
  have h : (cs "Exception" == cs "Exception") = true := beq_self_eq_true _
  simp only [X.is, noAttr, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.map_nil, List.cons_append, List.nil_append, List.contains_cons, h, Bool.or_true, Bool.true_or]
theorem repl_eq (n1 n2 n3 n4 : T) (sf : V) (w s) : (tryX (do
      let i ← getA n1; let o ← getA n2; let p ← getA n3
      puts [(n4, ← call "PdbPyReplInput" [sf, i, o, p])]) ["Exception"] fun _ => return () : M Unit) w s =
    match s.attrs n1, s.attrs n2, s.attrs n3 with
    | some i, some o, some p => Else (w.ask "PdbPyReplInput" [sf, i, o, p] s) ["Exception"] (fun _ s => (.ok (), s)) fun x s => (.ok (), s.put [(n4, x)])
    | _, _, _ => (.ok (), s) := by
  rw [try_run]; simp only [bind_run, getA]
  cases h1 : s.attrs n1 with
  | none => simp only [then_error, Else, no, if_true, pure_run]
  | some i => cases h2 : s.attrs n2 with
    | none => simp only [then_ok, then_error, h2, Else, no, if_true, pure_run]
    | some o => cases h3 : s.attrs n3 with
      | none => simp only [then_ok, then_error, h2, h3, Else, no, if_true, pure_run]
      | some p => simp only [then_ok, h2, h3, else_then, ask_run, puts_run, else_ok, pure_run]
theorem loadPyrepl_iff {w s r} : PyreplAt w s r ↔ r = loadPyrepl w s := by
  unfold loadPyrepl; rw [bind_run]
  refine step_iff (fun _ => available_iff) fun v s => ?_
  rw [ite_run]
  refine if_iff ?_ Iff.rfl
  rw [repl_eq]
  cases s.attrs (cs "self.stdin") with
  | none => exact ⟨fun l => l.1 (.inl rfl), fun l => ⟨fun _ => l, fun _ _ _ h => by cases h⟩⟩
  | some i => cases s.attrs (cs "self.stdout") with
    | none => exact ⟨fun l => l.1 (.inr (.inl rfl)), fun l => ⟨fun _ => l, fun _ _ _ _ h => by cases h⟩⟩
    | some o => cases s.attrs (cs "self.prompt") with
      | none => exact ⟨fun l => l.1 (.inr (.inr rfl)), fun l => ⟨fun _ => l, fun _ _ _ _ _ h => by cases h⟩⟩
      | some p =>
        have k := @or_iff V Unit (w.ask "PdbPyReplInput" [.meth (cs "self"), i, o, p] s) ["Exception"] r _ _ _ _ (fun _ s => Iff.rfl (a := r = (.ok (), s))) (fun x s => Iff.rfl (a := r = (.ok (), s.put [(cs "self.pyrepl_input", x)])))
        exact ⟨fun l => k.1 (l.2 i o p rfl rfl rfl), fun l => ⟨fun h => by simp at h, fun _ _ _ h1 h2 h3 => by cases h1; cases h2; cases h3; exact k.2 l⟩⟩
theorem ending_iff {e : Option X} {s : S} {r : R Unit} : ((e = none → r = (.ok (), s)) ∧ ∀ x, e = some x → (x.is "OSError" = true → r = (.ok (), s)) ∧ (¬x.is "OSError" = true → r = (.error x, s))) ↔
    r = match e with | none => (.ok (), s) | some x => if x.is "OSError" = true then (.ok (), s) else (.error x, s) := by
  cases e with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ h => by cases h⟩⟩
  | some x =>
    have k := @if_iff Unit (x.is "OSError" = true) _ r _ _ _ _ (Iff.rfl (a := r = (.ok (), s))) (Iff.rfl (a := r = (.error x, s)))
    exact ⟨fun l => k.1 (l.2 x rfl), fun l => ⟨fun h => (by cases h), fun _ h => by cases h; exact k.2 l⟩⟩
theorem rc_iff {path w s r} : RcAt path w s r ↔ r = readRc path w s := by
  unfold readRc; rw [try_run]
  simp only [bind_run, else_then, ask_run, finally_, pure_run]
  refine or_iff (fun _ _ => Iff.rfl) fun f s => ?_
  simp only [else_ok]
  refine or_iff (fun _ _ => Iff.rfl) fun _ s1 => ending_iff.trans ?_
  cases (w.lines f s).2 with
  | none => exact Iff.rfl
  | some x => simp only [Else, List.any_cons, List.any_nil, Bool.or_false]
theorem rcs_iff {a w s r} : RcsAt a w s r ↔ r = rcFiles a w s := by
  unfold rcFiles; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  simp only [bind_run, ask_run, ite_run]
  refine on_iff fun home s => on_iff fun here s => step_iff (fun _ => rc_iff) fun _ s => ?_
  exact if_iff rc_iff Iff.rfl
theorem init_iff {a w s y} : InitAt a w s y ↔ y = pdbInit a w s := by
  unfold pdbInit
  simp only [bind_run, ask_run, puts_run, then_ok, pure_run]
  refine step_iff (fun _ => backend_iff) fun b s => on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => ?_
  refine step_iff (fun _ => raw_iff) fun _ s => step_iff (fun _ => color_iff) fun c s => ?_
  refine step_iff (fun _ => loadReadline_iff) fun _ s => step_iff (fun _ => loadPyrepl_iff) fun _ s => ?_
  exact step_iff (fun _ => rcs_iff) fun _ s => Iff.rfl

/-! ### Each argument given or left out -/
/-- The defaults (:499-500): completekey 'tab', nosigint False, readrc True, colorize False, and None for the others -/
def GivenAre (g : Given) (a : Init) : Prop := Arg g.completekey (st "tab") a.completekey ∧ Arg g.stdin .none a.stdin ∧ Arg g.stdout .none a.stdout ∧ Arg g.skip .none a.skip ∧ Arg g.nosigint (.bool false) a.nosigint ∧ Arg g.readrc (.bool true) a.readrc ∧
  Arg g.mode .none a.mode ∧ Arg g.backend .none a.backend ∧ Arg g.colorize (.bool false) a.colorize
theorem given_iff {g a} : GivenAre g a ↔ a = filled g := by
  unfold GivenAre filled; simp only [arg_iff]; cases a; simp only [Init.mk.injEq]
def InitArgs (p : Given → M V) : Prop := ∀ g a, GivenAre g a → ∀ w s, InitAt a w s (p g w s)
theorem initArgs_proven : InitArgs pdbInitA := fun _ _ h _ _ => by rw [given_iff.1 h]; exact init_iff.2 rfl
end PyLean.TextLibs.Pdb.Out
