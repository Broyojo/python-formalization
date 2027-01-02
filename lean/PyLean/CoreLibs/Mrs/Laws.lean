import PyLean.CoreLibs.Mrs.Model

/-! The laws of the small functions of Modules/main.c, their proofs, and wrong functions. -/

namespace PyLean.CoreLibs.Mrs

structure Fns where
  checkSignals : Env → Int × List Ev
  runCode : Config → Bool
  stdinInteractive : Env → Config → Bool × List Ev
  errPrint : Env → (Int × Option Int) × List Ev
  exitErrPrint : Env → Int × List Ev
  getImporter : Env → Nat → (Int × Option Int × Option Nat) × List Ev
  addPath0 : Env → Nat → Nat → Int × List Ev
  header : Env → Config → List Ev
  importReadline : Env → Config → Int × List Ev
  setInspect : Env → Int → List Ev
def fns : Fns := ⟨Mrs.checkSignals, Mrs.runCode, Mrs.stdinInteractive, Mrs.errPrint, Mrs.exitErrPrint, Mrs.getImporter, Mrs.addPath0, Mrs.header, Mrs.importReadline, Mrs.setInspect⟩

/-- A command, a file name or a module is given on the command line. -/
def Code (c : Config) : Prop := c.runCommand ≠ 0 ∨ c.runFilename ≠ 0 ∨ c.runModule ≠ 0
def banner (env : Env) (c : Config) : List Ev :=
  .stderr ("Python " ++ env.version ++ " on " ++ env.platform ++ "\n") :: if c.siteImport = 0 then [] else [.stderr "Type \"help\", \"copyright\", \"credits\" or \"license\" for more information.\n"]
/-- One import whose failure is forgotten -/
def tried (env : Env) (name : String) : List Ev := [.importModule name, match env.module name with | none => .errClear | some o => .decref o]
def complaint : Ev := .sysStderr "Failed checking if argv[0] is an import path entry\n"

structure Law (F : Fns) : Prop where
  checkSignals : ∀ env, F.checkSignals env = (env.pending, [.makePending])
  runCode : ∀ c, F.runCode c = true ↔ Code c
  stdinInteractive : ∀ env c, (F.stdinInteractive env c).2 = [.isatty] ∧ ((F.stdinInteractive env c).1 = true ↔ env.isatty ≠ 0 ∨ c.interactive ≠ 0)
  errPrintExit : ∀ env e, env.exits = some e → F.errPrint env = ((1, some e), [.handleExit])
  errPrintOther : ∀ env, env.exits = none → F.errPrint env = ((0, none), [.handleExit, .errPrint])
  exitErrPrintExit : ∀ env e, env.exits = some e → F.exitErrPrint env = (e, [.handleExit])
  exitErrPrintOther : ∀ env, env.exits = none → F.exitErrPrint env = (1, [.handleExit, .errPrint])
  importerObject : ∀ env f p o, env.wide = some p → env.importer = .object o → F.getImporter env f = ((0, none, some p), [.fromWide f (-1), .getImporter p, .decref o])
  importerNone : ∀ env f p o, env.wide = some p → env.importer = .none o → F.getImporter env f = ((0, none, none), [.fromWide f (-1), .getImporter p, .decref p, .decref o])
  importerFails : ∀ env f p, env.wide = some p → env.importer = .null → F.getImporter env f =
    (match env.exits with | some e => ((1, some e, none), [.fromWide f (-1), .getImporter p, .decref p, complaint, .handleExit]) | none => ((0, none, none), [.fromWide f (-1), .getImporter p, .decref p, complaint, .handleExit, .errPrint]))
  importerNoText : ∀ env f, env.wide = none → F.getImporter env f =
    (match env.exits with | some e => ((1, some e, none), [.fromWide f (-1), complaint, .handleExit]) | none => ((0, none, none), [.fromWide f (-1), complaint, .handleExit, .errPrint]))
  addPath0Good : ∀ env d p l, d ≠ 0 → env.item = .found l → F.addPath0 env d p = (if env.insert = 0 then 0 else -1, [.getItem d "path", .insert l 0 p])
  addPath0None : ∀ env d p, d = 0 ∨ env.item = .missing → F.addPath0 env d p = (-1, (if d = 0 then [] else [.getItem d "path"]) ++ [.runtimeError "unable to get sys.path"])
  addPath0Raises : ∀ env d p, d ≠ 0 → env.item = .raises → F.addPath0 env d p = (-1, [.getItem d "path"])
  header : ∀ env c, F.header env c = (if c.quiet ≠ 0 then [] else if c.verbose ≠ 0 then banner env c else if c.runCommand = 0 ∧ c.runFilename = 0 ∧ c.runModule = 0 then .isatty :: (if env.isatty = 0 ∧ c.interactive = 0 then [] else banner env c) else [])
  readlineSignal : ∀ env c, env.pending < 0 → F.importReadline env c = (-1, [.makePending])
  readlineNot : ∀ env c, 0 ≤ env.pending → c.isolated ≠ 0 ∨ (c.inspect = 0 ∧ Code c) → F.importReadline env c = (0, [.makePending])
  readline : ∀ env c, 0 ≤ env.pending → c.isolated = 0 → c.inspect ≠ 0 ∨ ¬ Code c → F.importReadline env c = (0, [.makePending, .isatty] ++ (if env.isatty = 0 then [] else tried env "readline" ++ tried env "rlcompleter"))
  setInspect : ∀ env v, F.setInspect env v = .fromLong v :: (match env.long with
    | none => [.stderr "Could not set the inspect flag\n", .errPrint]
    | some o => .configSet "inspect" o :: (if env.configSet < 0 then [.stderr "Could not set the inspect flag\n", .errPrint, .decref o] else [.decref o]))

theorem code_law (c : Config) : Mrs.runCode c = true ↔ Code c := by simp [Mrs.runCode, Code, or_assoc]
theorem law : Law fns where
  checkSignals _ := rfl
  runCode := code_law
  stdinInteractive env c := by refine ⟨rfl, ?_⟩; show (Mrs.stdinInteractive env c).1 = true ↔ _; simp [Mrs.stdinInteractive]
  errPrintExit env e h := by show Mrs.errPrint env = _; simp [Mrs.errPrint, h]
  errPrintOther env h := by show Mrs.errPrint env = _; simp [Mrs.errPrint, h]
  exitErrPrintExit env e h := by show Mrs.exitErrPrint env = _; simp [Mrs.exitErrPrint, Mrs.errPrint, h]
  exitErrPrintOther env h := by show Mrs.exitErrPrint env = _; simp [Mrs.exitErrPrint, Mrs.errPrint, h]
  importerObject env f p o a b := by show Mrs.getImporter env f = _; simp [Mrs.getImporter, a, b]
  importerNone env f p o a b := by show Mrs.getImporter env f = _; simp [Mrs.getImporter, a, b]
  importerFails env f p a b := by show Mrs.getImporter env f = _; cases c : env.exits <;> simp [Mrs.getImporter, Mrs.errPrint, complaint, a, b, c]
  importerNoText env f a := by show Mrs.getImporter env f = _; cases c : env.exits <;> simp [Mrs.getImporter, Mrs.errPrint, complaint, a, c]
  addPath0Good env d p l a b := by show Mrs.addPath0 env d p = _; by_cases c : env.insert = 0 <;> simp [Mrs.addPath0, a, b, c]
  addPath0None env d p h := by
    show Mrs.addPath0 env d p = _
    by_cases a : d = 0
    · simp [Mrs.addPath0, a]
    · simp [Mrs.addPath0, a, h.resolve_left a]
  addPath0Raises env d p a b := by show Mrs.addPath0 env d p = _; simp [Mrs.addPath0, a, b]
  header env c := by
    show Mrs.header env c = _
    have t : (Ev.stderr s!"Python {env.version} on {env.platform}\n") = .stderr ("Python " ++ env.version ++ " on " ++ env.platform ++ "\n") := by simp [toString]
    by_cases a : c.quiet = 0 <;> by_cases b : c.verbose = 0 <;> by_cases d : c.siteImport = 0 <;> by_cases e : c.runCommand = 0 <;> by_cases f : c.runFilename = 0 <;> by_cases g : c.runModule = 0 <;> by_cases i : env.isatty = 0 <;> by_cases j : c.interactive = 0 <;>
      simp [Mrs.header, Mrs.runCode, Mrs.stdinInteractive, banner, toString, a, b, d, e, f, g, i, j]
  readlineSignal env c h := by show Mrs.importReadline env c = _; simp [Mrs.importReadline, Mrs.checkSignals, h]
  readlineNot env c h k := by
    show Mrs.importReadline env c = _
    have l : ¬ env.pending < 0 := by omega
    by_cases a : c.isolated = 0
    · have k := k.resolve_left (by simp [a])
      simp [Mrs.importReadline, Mrs.checkSignals, l, a, k.1, (code_law c).2 k.2]
    · simp [Mrs.importReadline, Mrs.checkSignals, l, a]
  readline env c h a k := by
    show Mrs.importReadline env c = _
    have l : ¬ env.pending < 0 := by omega
    have n : ¬ (c.inspect = 0 ∧ Mrs.runCode c = true) := fun x => k.elim (fun y => y x.1) fun y => y ((code_law c).1 x.2)
    by_cases t : env.isatty = 0
    · simp only [Mrs.importReadline, Mrs.checkSignals, l, a, n, t]; simp
    · cases u : env.module "readline" <;> cases v : env.module "rlcompleter" <;> (simp only [Mrs.importReadline, Mrs.checkSignals, l, a, n, t, u, v, tried]; simp)
  setInspect env v := by
    show Mrs.setInspect env v = _
    cases a : env.long <;> by_cases b : env.configSet < 0 <;> simp [Mrs.setInspect, a, b]

/-! Wrong functions -/
def e0 : Env := ⟨0, 1, "3", "x", fun _ => some 5, none, .found 7, 0, some 8, 0, some 9, .object 4⟩
def c0 : Config := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩
theorem checkSignals_wrong1 : ¬ Law { fns with checkSignals := fun _ => (0, [.makePending]) } := fun q => absurd (q.checkSignals { e0 with pending := -1 }) (by decide +kernel)
theorem checkSignals_wrong2 : ¬ Law { fns with checkSignals := fun env => (env.pending, []) } := fun q => absurd (q.checkSignals e0) (by decide +kernel)
theorem checkSignals_wrong3 : ¬ Law { fns with checkSignals := fun env => (if env.pending < 0 then -1 else 1, [.makePending]) } := fun q => absurd (q.checkSignals e0) (by decide +kernel)
theorem runCode_wrong1 : ¬ Law { fns with runCode := fun _ => false } := fun q => absurd ((q.runCode { c0 with runModule := 1 }).2 (.inr (.inr (by decide)))) (by decide)
theorem runCode_wrong2 : ¬ Law { fns with runCode := fun c => c.runCommand ≠ 0 || c.runModule ≠ 0 } := fun q => absurd ((q.runCode { c0 with runFilename := 1 }).2 (.inr (.inl (by decide)))) (by decide)
theorem runCode_wrong3 : ¬ Law { fns with runCode := fun _ => true } := fun q => absurd ((q.runCode c0).1 rfl) (by unfold Code; decide)
theorem stdinInteractive_wrong1 : ¬ Law { fns with stdinInteractive := fun env _ => (env.isatty ≠ 0, [.isatty]) } := fun q => absurd ((q.stdinInteractive { e0 with isatty := 0 } { c0 with interactive := 1 }).2.2 (.inr (by decide))) (by decide)
theorem stdinInteractive_wrong2 : ¬ Law { fns with stdinInteractive := fun _ c => (c.interactive ≠ 0, [.isatty]) } := fun q => absurd ((q.stdinInteractive e0 c0).2.2 (.inl (by decide))) (by decide)
theorem stdinInteractive_wrong3 : ¬ Law { fns with stdinInteractive := fun env c => (env.isatty ≠ 0 || c.interactive ≠ 0, if c.interactive ≠ 0 then [] else [.isatty]) } := fun q => absurd (q.stdinInteractive e0 { c0 with interactive := 1 }).1 (by decide)
theorem errPrint_wrong1 : ¬ Law { fns with errPrint := fun _ => ((0, none), [.handleExit, .errPrint]) } := fun q => absurd (q.errPrintExit { e0 with exits := some 3 } 3 rfl) (by decide +kernel)
theorem errPrint_wrong2 : ¬ Law { fns with errPrint := fun env => (((Mrs.errPrint env).1.1, some 1), (Mrs.errPrint env).2) } := fun q => absurd (q.errPrintOther e0 rfl) (by decide +kernel)
theorem errPrint_wrong3 : ¬ Law { fns with errPrint := fun env => ((Mrs.errPrint env).1, [.handleExit]) } := fun q => absurd (q.errPrintOther e0 rfl) (by decide +kernel)
theorem exitErrPrint_wrong1 : ¬ Law { fns with exitErrPrint := fun env => (1, (Mrs.errPrint env).2) } := fun q => absurd (q.exitErrPrintExit { e0 with exits := some 3 } 3 rfl) (by decide +kernel)
theorem exitErrPrint_wrong2 : ¬ Law { fns with exitErrPrint := fun env => ((Mrs.errPrint env).1.2.getD 0, (Mrs.errPrint env).2) } := fun q => absurd (q.exitErrPrintOther e0 rfl) (by decide +kernel)
theorem exitErrPrint_wrong3 : ¬ Law { fns with exitErrPrint := fun env => ((Mrs.errPrint env).1.1, (Mrs.errPrint env).2) } := fun q => absurd (q.exitErrPrintOther e0 rfl) (by decide +kernel)
theorem getImporter_wrong1 : ¬ Law { fns with getImporter := fun env f => ((0, none, none), (Mrs.getImporter env f).2) } := fun q => absurd (q.importerObject e0 1 9 4 rfl rfl) (by decide +kernel)
/-- The importer itself is given in the place of the path. -/
theorem getImporter_wrong2 : ¬ Law { fns with getImporter := fun env f => match env.importer with | .object o => ((0, none, some o), (Mrs.getImporter env f).2) | _ => Mrs.getImporter env f } := fun q => absurd (q.importerObject e0 1 9 4 rfl rfl) (by decide +kernel)
theorem getImporter_wrong3 : ¬ Law { fns with getImporter := fun env f => Mrs.getImporter { env with exits := none } f } := fun q => absurd (q.importerNoText { e0 with wide := none, exits := some 3 } 1 rfl) (by decide +kernel)
theorem getImporter_wrong4 : ¬ Law { fns with getImporter := fun env f => Mrs.getImporter { env with importer := match env.importer with | .none o => .object o | i => i } f } := fun q => absurd (q.importerNone { e0 with importer := .none 4 } 1 9 4 rfl rfl) (by decide +kernel)
theorem addPath0_wrong1 : ¬ Law { fns with addPath0 := fun env d p => ((Mrs.addPath0 env d p).1, [.getItem d "path", .insert 7 1 p]) } := fun q => absurd (q.addPath0Good e0 1 2 7 (by decide) rfl) (by decide +kernel)
theorem addPath0_wrong2 : ¬ Law { fns with addPath0 := fun env d p => Mrs.addPath0 { env with item := match env.item with | .raises => .missing | i => i } d p } := fun q => absurd (q.addPath0Raises { e0 with item := .raises } 1 2 (by decide) rfl) (by decide +kernel)
theorem addPath0_wrong3 : ¬ Law { fns with addPath0 := fun env d p => Mrs.addPath0 { env with insert := 0 } d p } := fun q => absurd (q.addPath0Good { e0 with insert := -1 } 1 2 7 (by decide) rfl) (by decide +kernel)
theorem addPath0_wrong4 : ¬ Law { fns with addPath0 := fun env d p => if d = 0 then (0, []) else Mrs.addPath0 env d p } := fun q => absurd (q.addPath0None e0 0 2 (.inl rfl)) (by decide +kernel)
theorem header_wrong1 : ¬ Law { fns with header := fun env c => Mrs.header env { c with quiet := 0 } } := fun q => absurd (q.header e0 { c0 with quiet := 1 }) (by decide +kernel)
theorem header_wrong2 : ¬ Law { fns with header := fun env c => Mrs.header env { c with verbose := 0 } } := fun q => absurd (q.header e0 { c0 with verbose := 1, runCommand := 1 }) (by decide +kernel)
theorem header_wrong3 : ¬ Law { fns with header := fun env c => Mrs.header env { c with siteImport := 1 } } := fun q => absurd (q.header e0 { c0 with siteImport := 0 }) (by decide +kernel)
theorem header_wrong4 : ¬ Law { fns with header := fun env c => Mrs.header { env with version := env.platform, platform := env.version } c } := fun q => absurd (q.header e0 c0) (by decide +kernel)
theorem importReadline_wrong1 : ¬ Law { fns with importReadline := fun env c => Mrs.importReadline { env with pending := 0 } c } := fun q => absurd (q.readlineSignal { e0 with pending := -1 } c0 (by decide)) (by decide +kernel)
theorem importReadline_wrong2 : ¬ Law { fns with importReadline := fun env c => Mrs.importReadline env { c with inspect := 0 } } := fun q => absurd (q.readline e0 { c0 with inspect := 1, runCommand := 1 } (by decide) rfl (.inl (by decide))) (by decide +kernel)
theorem importReadline_wrong3 : ¬ Law { fns with importReadline := fun env c => if env.module "readline" = none then (0, [.makePending, .isatty, .importModule "readline", .errClear]) else Mrs.importReadline env c } := fun q =>
  absurd (q.readline { e0 with module := fun _ => none } c0 (by decide) rfl (.inr (by unfold Code; decide))) (by decide +kernel)
theorem importReadline_wrong4 : ¬ Law { fns with importReadline := fun env c => Mrs.importReadline env { c with isolated := 0 } } := fun q => absurd (q.readlineNot e0 { c0 with isolated := 1 } (by decide) (.inl (by decide))) (by decide +kernel)
theorem setInspect_wrong1 : ¬ Law { fns with setInspect := fun env _ => Mrs.setInspect env 1 } := fun q => absurd (q.setInspect e0 0) (by decide +kernel)
theorem setInspect_wrong2 : ¬ Law { fns with setInspect := fun env v => Mrs.setInspect { env with configSet := 0 } v } := fun q => absurd (q.setInspect { e0 with configSet := -1 } 0) (by decide +kernel)
theorem setInspect_wrong3 : ¬ Law { fns with setInspect := fun env v => (Mrs.setInspect env v).filter fun e => match e with | .decref _ => false | _ => true } := fun q => absurd (q.setInspect e0 0) (by decide +kernel)

end PyLean.CoreLibs.Mrs
