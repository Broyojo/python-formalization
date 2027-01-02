import PyLean.CoreLibs.Mrm.Model

/-! The laws of the way through Modules/main.c, their proofs, and wrong functions. -/

namespace PyLean.CoreLibs.Mrm

structure Fns where
  init : Env → Args → World → Status × World
  free : World → World
  exitSigint : Env → World → Option Int × World
  exitError : Status → World → Option Int × World
  runMain : Env → World → Option Int × World
  main : Env → Args → World → Option Int × World
  pyMain : Env → Int → Nat → World → Option Int × World
  pyBytesMain : Env → Int → Nat → World → Option Int × World
def fns : Fns := ⟨Mrm.init, Mrm.free, Mrm.exitSigint, Mrm.exitError, Mrm.runMain, Mrm.main, Mrm.pyMain, Mrm.pyBytesMain⟩

/-- The four steps of the setup that can fail -/
def step (env : Env) : Nat → Status
  | 0 => env.runtimeInit | 1 => env.preInit | 2 => env.setArgv | _ => env.start
/-- The calls of a setup in which the n-th step fails; for n = 4 none does -/
def setup (args : Args) (n : Nat) : List Ev :=
  let all := [.runtimeInit, .preconfigPython, .preInit args, .configPython, if args.useBytes then .setBytes args.argc args.bytesArgv else .setWide args.argc args.wcharArgv, .startUp, .configClear]
  match n with | 0 => all.take 1 | 1 => all.take 3 | 2 => all.take 5 ++ [.configClear] | _ => all
def freed : List Ev := [.importFini, .pathClear, .argcClear, .runtimeFinalize]
/-- What comes when the KeyboardInterrupt of the user was not handled -/
def sigint (env : Env) : List Ev := if env.setsigFails then [.setDefault 2, .perror "signal"] else [.setDefault 2, .killSelf 2]
def sigintCode (env : Env) : Option Int := if env.setsigFails = false ∧ env.killEnds = true then none else some 130
def stopped (env : Env) : Bool := (env.run 0).2 || env.finalize.2
/-- The calls and the exit code of Py_RunMain() -/
def ran (env : Env) : List Ev := [.runPython 0 false, .finalize] ++ freed ++ (if stopped env then sigint env else [])
def code (env : Env) : Option Int := if stopped env then sigintCode env else if env.finalize.1 < 0 then some 120 else some (env.run 0).1
/-- What a call from the start to the end does with these arguments -/
def Whole (f : World → Option Int × World) (env : Env) (args : Args) : Prop :=
  (∀ w, (∀ k, k < 4 → (step env k).type = .ok) → f w = (code env, ⟨w.log ++ setup args 4 ++ ran env, stopped env⟩)) ∧
  (∀ w n, n < 4 → (∀ k, k < n → (step env k).type = .ok) → (step env n).type = .exit → f w = (some (step env n).exitcode, { w with log := w.log ++ setup args n ++ freed })) ∧
  (∀ w n, n < 4 → (∀ k, k < n → (step env k).type = .ok) → (step env n).type = .error → f w = (none, { w with log := w.log ++ setup args n ++ [.exitStatus (step env n)] }))

structure Law (F : Fns) : Prop where
  initGood : ∀ env args w, (∀ k, k < 4 → (step env k).type = .ok) → F.init env args w = (⟨.ok, "", "", 0⟩, { w with log := w.log ++ setup args 4 })
  initBad : ∀ env args w n, n < 4 → (∀ k, k < n → (step env k).type = .ok) → (step env n).type ≠ .ok → F.init env args w = (step env n, { w with log := w.log ++ setup args n })
  free : ∀ w, F.free w = { w with log := w.log ++ freed }
  exitSigint : ∀ env w, F.exitSigint env w = (sigintCode env, { w with log := w.log ++ sigint env })
  exitError : ∀ s w, F.exitError s w = (none, { w with log := w.log ++ (if s.type = .exit then freed else []) ++ [.exitStatus s] })
  runMain : ∀ env w, F.runMain env w = (code env, ⟨w.log ++ ran env, stopped env⟩)
  main : ∀ env args, Whole (F.main env args) env args
  pyMain : ∀ env argc argv, Whole (F.pyMain env argc argv) env ⟨argc, false, 0, argv⟩
  pyBytesMain : ∀ env argc argv, Whole (F.pyBytesMain env argc argv) env ⟨argc, true, argv, 0⟩

theorem init_good (env : Env) (args : Args) (w : World) (h : ∀ k, k < 4 → (step env k).type = .ok) : Mrm.init env args w = (⟨.ok, "", "", 0⟩, { w with log := w.log ++ setup args 4 }) := by
  have a := h 0 (by decide); have b := h 1 (by decide); have c := h 2 (by decide); have d := h 3 (by decide)
  simp only [step] at a b c d
  cases e : args.useBytes <;> simp [Mrm.init, a, b, c, d, e, World.tell, setup, okStatus]
theorem init_bad (env : Env) (args : Args) (w : World) (n : Nat) (l : n < 4) (h : ∀ k, k < n → (step env k).type = .ok) (z : (step env n).type ≠ .ok) : Mrm.init env args w = (step env n, { w with log := w.log ++ setup args n }) := by
  have c : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have g (k : Nat) : k < n → (step env k).type = .ok := h k
  rcases c with rfl | rfl | rfl | rfl
  all_goals
    have a := g 0; have b := g 1; have d := g 2
    simp only [Nat.lt_irrefl, Nat.not_lt_zero, false_implies, Nat.reduceLT, true_implies, step] at a b d z
    cases e : args.useBytes <;> simp [Mrm.init, a, b, d, z, e, World.tell, setup, step]
theorem free_law (w : World) : Mrm.free w = { w with log := w.log ++ freed } := by simp [Mrm.free, World.tell, freed]
theorem sigint_law (env : Env) (w : World) : Mrm.exitSigint env w = (sigintCode env, { w with log := w.log ++ sigint env }) := by
  cases a : env.setsigFails <;> cases b : env.killEnds <;> simp [Mrm.exitSigint, sigintCode, sigint, World.tell, a, b, SIGINT]
theorem error_law (s : Status) (w : World) : Mrm.exitError s w = (none, { w with log := w.log ++ (if s.type = .exit then freed else []) ++ [.exitStatus s] }) := by
  by_cases a : s.type = .exit <;> simp [Mrm.exitError, free_law, World.tell, a]
theorem run_law (env : Env) (w : World) : Mrm.runMain env w = (code env, ⟨w.log ++ ran env, stopped env⟩) := by
  cases a : (env.run 0).2 <;> cases b : env.finalize.2 <;> by_cases c : env.finalize.1 < 0 <;> simp [Mrm.runMain, free_law, sigint_law, World.tell, code, ran, stopped, a, b, c]
theorem main_law (env : Env) (args : Args) : Whole (Mrm.main env args) env args := by
  refine ⟨fun w h => ?_, fun w n l h z => ?_, fun w n l h z => ?_⟩
  · unfold Mrm.main; rw [init_good env args w h]; simp [run_law]
  · unfold Mrm.main; rw [init_bad env args w n l h (by rw [z]; decide)]; simp [z, free_law]
  · unfold Mrm.main; rw [init_bad env args w n l h (by rw [z]; decide)]; simp [z, error_law]
theorem law : Law fns where
  initGood := init_good
  initBad := init_bad
  free := free_law
  exitSigint := sigint_law
  exitError := error_law
  runMain := run_law
  main := main_law
  pyMain env argc argv := main_law env ⟨argc, false, 0, argv⟩
  pyBytesMain env argc argv := main_law env ⟨argc, true, argv, 0⟩

/-! Wrong functions -/
def ok : Status := okStatus
/-- All goes well; the exit code is 3. -/
def e0 : Env := ⟨ok, ok, ok, ok, fun n => (n + 3, false), (0, false), false, false⟩
def bad : Status := ⟨.error, "f", "no memory", 0⟩
def leave : Status := ⟨.exit, "", "", 5⟩
def a0 : Args := ⟨1, true, 7, 0⟩
def w0 : World := ⟨[], true⟩
theorem good0 : ∀ k, k < 4 → (step e0 k).type = .ok := by decide
theorem init_wrong1 : ¬ Law { fns with init := fun _ _ w => (ok, w) } := fun q => absurd (congrArg (·.2.log) (q.initGood e0 a0 w0 good0)) (by decide +kernel)
/-- The config is not given back when argv cannot be set. -/
theorem init_wrong2 : ¬ Law { fns with init := fun env args w => let r := Mrm.init env args w; if env.setArgv.type = .ok then r else (r.1, { r.2 with log := r.2.log.dropLast }) } := fun q =>
  absurd (congrArg (·.2.log) (q.initBad { e0 with setArgv := bad } a0 w0 2 (by decide) (by decide) (by decide))) (by decide +kernel)
theorem init_wrong3 : ¬ Law { fns with init := fun env args w => Mrm.init env { args with useBytes := false } w } := fun q => absurd (congrArg (·.2.log) (q.initGood e0 a0 w0 good0)) (by decide +kernel)
theorem init_wrong4 : ¬ Law { fns with init := fun env args w => ((if (Mrm.init env args w).1.type = .ok then ok else bad), (Mrm.init env args w).2) } := fun q =>
  absurd (congrArg (·.1) (q.initBad { e0 with preInit := leave } a0 w0 1 (by decide) (by decide) (by decide))) (by decide +kernel)
theorem free_wrong1 : ¬ Law { fns with free := id } := fun q => absurd (congrArg (·.log) (q.free w0)) (by decide +kernel)
theorem free_wrong2 : ¬ Law { fns with free := fun w => { w with log := w.log ++ [.pathClear, .importFini, .argcClear, .runtimeFinalize] } } := fun q => absurd (congrArg (·.log) (q.free w0)) (by decide +kernel)
theorem free_wrong3 : ¬ Law { fns with free := fun w => { Mrm.free w with interrupted := false } } := fun q => absurd (congrArg (·.interrupted) (q.free w0)) (by decide +kernel)
theorem exitSigint_wrong1 : ¬ Law { fns with exitSigint := fun _ w => (some 130, w) } := fun q => absurd (congrArg (·.2.log) (q.exitSigint e0 w0)) (by decide +kernel)
theorem exitSigint_wrong2 : ¬ Law { fns with exitSigint := fun env w => ((Mrm.exitSigint env w).1.map fun _ => 2, (Mrm.exitSigint env w).2) } := fun q => absurd (congrArg (·.1) (q.exitSigint e0 w0)) (by decide +kernel)
theorem exitSigint_wrong3 : ¬ Law { fns with exitSigint := fun env w => Mrm.exitSigint { env with setsigFails := false } w } := fun q => absurd (congrArg (·.2.log) (q.exitSigint { e0 with setsigFails := true } w0)) (by decide +kernel)
theorem exitError_wrong1 : ¬ Law { fns with exitError := fun s w => (none, (Mrm.free w).tell (.exitStatus s)) } := fun q => absurd (congrArg (·.2.log) (q.exitError bad w0)) (by decide +kernel)
theorem exitError_wrong2 : ¬ Law { fns with exitError := fun s w => (none, w.tell (.exitStatus s)) } := fun q => absurd (congrArg (·.2.log) (q.exitError leave w0)) (by decide +kernel)
theorem exitError_wrong3 : ¬ Law { fns with exitError := fun s w => (some s.exitcode, (Mrm.exitError s w).2) } := fun q => absurd (congrArg (·.1) (q.exitError bad w0)) (by decide +kernel)
/-- An interrupt of an earlier run counts. -/
theorem runMain_wrong1 : ¬ Law { fns with runMain := fun env w => if w.interrupted then Mrm.runMain { env with finalize := (env.finalize.1, true) } w else Mrm.runMain env w } := fun q => absurd (congrArg (·.1) (q.runMain e0 w0)) (by decide +kernel)
theorem runMain_wrong2 : ¬ Law { fns with runMain := fun env w => Mrm.runMain { env with finalize := (0, env.finalize.2) } w } := fun q => absurd (congrArg (·.1) (q.runMain { e0 with finalize := (-1, false) } w0)) (by decide +kernel)
/-- 120 comes before the signal. -/
theorem runMain_wrong3 : ¬ Law { fns with runMain := fun env w => if env.finalize.1 < 0 then (some 120, (Mrm.runMain env w).2) else Mrm.runMain env w } := fun q => absurd (congrArg (·.1) (q.runMain { e0 with finalize := (-1, true) } w0)) (by decide +kernel)
theorem runMain_wrong4 : ¬ Law { fns with runMain := fun env w => Mrm.runMain { env with run := fun n => (0, (env.run n).2) } w } := fun q => absurd (congrArg (·.1) (q.runMain e0 w0)) (by decide +kernel)
theorem main_wrong1 : ¬ Law { fns with main := fun env args w => Mrm.runMain env (Mrm.init env args w).2 } := fun q => absurd (congrArg (·.1) ((q.main { e0 with preInit := leave } a0).2.1 w0 1 (by decide) (by decide) rfl)) (by decide +kernel)
theorem main_wrong2 : ¬ Law { fns with main := fun env args w => let r := Mrm.init env args w; if r.1.type = .ok then Mrm.runMain env r.2 else Mrm.exitError r.1 r.2 } := fun q =>
  absurd (congrArg (·.1) ((q.main { e0 with preInit := leave } a0).2.1 w0 1 (by decide) (by decide) rfl)) (by decide +kernel)
theorem main_wrong3 : ¬ Law { fns with main := fun env args w => let r := Mrm.init env args w; if r.1.type = .ok then Mrm.runMain env r.2 else (some 1, r.2) } := fun q =>
  absurd (congrArg (·.1) ((q.main { e0 with preInit := bad } a0).2.2 w0 1 (by decide) (by decide) rfl)) (by decide +kernel)
theorem pyMain_wrong1 : ¬ Law { fns with pyMain := Mrm.pyBytesMain } := fun q => absurd (congrArg (·.2.log) ((q.pyMain e0 1 7).1 w0 good0)) (by decide +kernel)
theorem pyMain_wrong2 : ¬ Law { fns with pyMain := fun env _ argv => Mrm.pyMain env 0 argv } := fun q => absurd (congrArg (·.2.log) ((q.pyMain e0 1 7).1 w0 good0)) (by decide +kernel)
theorem pyMain_wrong3 : ¬ Law { fns with pyMain := fun env argc argv => Mrm.main env ⟨argc, false, argv, argv⟩ } := fun q => absurd (congrArg (·.2.log) ((q.pyMain e0 1 7).1 w0 good0)) (by decide +kernel)
theorem pyBytesMain_wrong1 : ¬ Law { fns with pyBytesMain := Mrm.pyMain } := fun q => absurd (congrArg (·.2.log) ((q.pyBytesMain e0 1 7).1 w0 good0)) (by decide +kernel)
theorem pyBytesMain_wrong2 : ¬ Law { fns with pyBytesMain := fun env argc _ => Mrm.pyBytesMain env argc 0 } := fun q => absurd (congrArg (·.2.log) ((q.pyBytesMain e0 1 7).1 w0 good0)) (by decide +kernel)
theorem pyBytesMain_wrong3 : ¬ Law { fns with pyBytesMain := fun env argc argv w => ((Mrm.pyBytesMain env argc argv w).1.map fun _ => 0, (Mrm.pyBytesMain env argc argv w).2) } := fun q => absurd (congrArg (·.1) ((q.pyBytesMain e0 1 7).1 w0 good0)) (by decide +kernel)

end PyLean.CoreLibs.Mrm
