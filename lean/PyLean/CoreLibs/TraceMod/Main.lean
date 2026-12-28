import PyLean.CoreLibs.ArgMod.Cmd
import PyLean.CoreLibs.TraceMod.WriteLaw

/-! `main()` of Lib/trace.py:604-746, CPython 3.15.2, on the argparse of ArgMod. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.ArgMod.Cmd (CObj Shell mkParser command flag optText thenExit)
open PyLean.CoreLibs.ArgMod (Act Parser NS Val)

/-! ### The parser -/

/-- The parser, :607-671; its help texts are left out. -/
def traceParser {E : Type} : Parser (CObj E) := mkParser [
    { kind := .version, opts := [tx "--version"], dest := tx "version", nargs := .num 0, dflt := .str ArgMod.SUPPRESS, version := some (tx "trace 2.0") },
    yes ["-c", "--count"] "count", yes ["-t", "--trace"] "trace", yes ["-l", "--listfuncs"] "listfuncs", yes ["-T", "--trackcalls"] "trackcalls",
    yes ["-r", "--report"] "report", yes ["-R", "--no-report"] "no_report",
    { opts := [tx "-f", tx "--file"], dest := tx "file" }, { opts := [tx "-C", tx "--coverdir"], dest := tx "coverdir" },
    yes ["-m", "--missing"] "missing", yes ["-s", "--summary"] "summary", yes ["-g", "--timing"] "timing",
    { kind := .append, opts := [tx "--ignore-module"], dest := tx "ignore_module", dflt := .list [] },
    { kind := .append, opts := [tx "--ignore-dir"], dest := tx "ignore_dir", dflt := .list [] },
    yes ["--module"] "module",
    { dest := tx "progname", nargs := .opt }, { dest := tx "arguments", nargs := .rem }] [6, 7]
where yes (o : List String) (d : String) : Act (CObj E) := { kind := .storeConst, opts := o.map tx, dest := tx d, nargs := .num 0, const := .bool true, dflt := .bool false }
/-- `opts` -/
structure Opts where
  count : Bool := false
  trace : Bool := false
  listfuncs : Bool := false
  trackcalls : Bool := false
  report : Bool := false
  noReport : Bool := false
  file : Option Txt := none
  coverdir : Option Txt := none
  missing : Bool := false
  summary : Bool := false
  timing : Bool := false
  ignoreModule : List Txt := []
  ignoreDir : List Txt := []
  module : Bool := false
  progname : Option Txt := none
  arguments : List Txt := []
  deriving DecidableEq, Repr
def texts {E : Type} (ns : NS (CObj E)) (d : String) : List Txt := match ns.lookup (tx d) with
  | some (.list l) => l.filterMap fun v => match v with | .str s => some s | _ => none
  | _ => []
def optsOf {E : Type} (ns : NS (CObj E)) : Opts :=
  ⟨flag ns "count", flag ns "trace", flag ns "listfuncs", flag ns "trackcalls", flag ns "report", flag ns "no_report", optText ns "file", optText ns "coverdir", flag ns "missing", flag ns "summary",
    flag ns "timing", texts ns "ignore_module", texts ns "ignore_dir", flag ns "module", optText ns "progname", texts ns "arguments"⟩

/-! ### The outside -/

/-- What `Trace(...)` gets -/
structure Traced where
  count : Bool
  trace : Bool
  countfuncs : Bool
  countcallers : Bool
  ignoremods : List Txt
  ignoredirs : List Txt
  file : Option Txt
  timing : Bool
  deriving DecidableEq, Repr
/-- What `runpy._get_module_details` gives: the code object with its `co_filename`, the spec with its `parent` and `loader`; objects are numbers. -/
structure Details where
  code : Nat
  filename : Txt
  parent : Txt
  loader : Nat
  spec : Nat
/-- A value in the globals of the program -/
inductive GVal where
  | none | txt (t : Txt) | obj (n : Nat)
  deriving DecidableEq, Repr
/-- Outside of `main`, after the arguments are read -/
structure Prog (ω : Type) where
  /-- `parser.error(msg)`: usage and message on stderr, then SystemExit(2), or the exception of writing them -/
  refuse : Txt → ω → Exc × ω
  /-- `sysconfig.get_path`, `os.path.expandvars`, `os.path.expanduser` -/
  getPath : Txt → ω → R Txt × ω
  expandvars : Txt → ω → R Txt × ω
  expanduser : Txt → ω → R Txt × ω
  /-- `CoverageResults(infile=f, outfile=f)`, `Trace(...)`, `t.results()`: an object. `t.runctx(code, globs, globs)`. `write_results(missing, summary, coverdir)` -/
  coverage : Txt → ω → R Nat × ω
  tracer : Traced → ω → R Nat × ω
  results : Nat → ω → R Nat × ω
  runctx : Nat → Nat → List (Txt × GVal) → ω → R Unit × ω
  write : Nat → Bool → Bool → Option Txt → ω → R Unit × ω
  details : Txt → ω → R Details × ω
  /-- `sys.argv = l`, `sys.path[0] = d`, `repr(sys.argv[0])` -/
  setArgv : List Txt → ω → ω
  setPath0 : Txt → ω → R Unit × ω
  argv0 : ω → R Txt × ω
  openCode : Txt → ω → R Nat × ω
  read : Nat → ω → R Nat × ω
  close : Nat → ω → Option Exc × ω
  /-- `compile(source, name, 'exec')` -/
  compile : Nat → Txt → ω → R Nat × ω
  isOS : Exc → Bool
  isExit : Exc → Bool
  str : Exc → ω → R Txt × ω

/-! ### Texts -/

/-- `t.split(c)` -/
def splitC (c : Nat) : Txt → List Txt
  | [] => [[]]
  | x :: t => if x = c then [] :: splitC c t else match splitC c t with | a :: l => (x :: a) :: l | [] => [[x]]
def isWs (c : Nat) : Bool := PyLean.UnicodeObj.isSpace c
def stripT (t : Txt) : Txt := ((t.dropWhile isWs).reverse.dropWhile isWs).reverse
/-- `t.replace(old, new)` for an `old` that is not empty; `skip` letters belong to one that was found. -/
def replaceFrom (old new : Txt) : Nat → Txt → Txt
  | _, [] => []
  | k + 1, _ :: t => replaceFrom old new k t
  | 0, c :: t => if starts old (c :: t) then new ++ replaceFrom old new (old.length - 1) t else c :: replaceFrom old new 0 t
def replaceT (old new t : Txt) : Txt := replaceFrom old new 0 t

section
variable {ω : Type} (W : Prog ω)

/-! ### The body -/

def fails {α : Type} (m : Txt) : M ω α := fun w => (.error (W.refuse m w).1, (W.refuse m w).2)
/-- `parse_ignore_dir`, :679-682 -/
def parseDir (pre exec s : Txt) : M ω Txt := do
  let s ← of (W.expandvars s)
  let s ← of (W.expanduser s)
  return PyLean.TextLibs.Path.normpathC (replaceT (tx "$exec_prefix") exec (replaceT (tx "$prefix") pre s))
def parseDirs (pre exec : Txt) : List Txt → M ω (List Txt)
  | [] => pure []
  | s :: l => do let d ← parseDir W pre exec s; let r ← parseDirs pre exec l; return d :: r
def ignoredDirs (l : List Txt) : M ω (List Txt) :=
  if l = [] then pure [] else do
    let pre ← of (W.getPath (tx "stdlib"))
    let exec ← of (W.getPath (tx "platstdlib"))
    parseDirs W pre exec (l.flatMap (splitC 58))
def needsFile : Txt := tx "-r/--report requires -f/--file"
def needsOne : Txt := tx "must specify one of --trace, --count, --report, --listfuncs, or --trackcalls"
def notBoth : Txt := tx "cannot specify both --listfuncs and (--trace or --count)"
def noSummary : Txt := tx "--summary can only be used with --count or --report"
def noProgram : Txt := tx "progname is missing: required with the main options"
/-- The globals of a module, :718-724, and of a file, :732-736 -/
def moduleGlobs (d : Details) : List (Txt × GVal) := [(tx "__name__", .txt (tx "__main__")), (tx "__file__", .txt d.filename), (tx "__package__", .txt d.parent), (tx "__loader__", .obj d.loader), (tx "__spec__", .obj d.spec)]
def fileGlobs (p : Txt) : List (Txt × GVal) := [(tx "__file__", .txt p), (tx "__name__", .txt (tx "__main__")), (tx "__package__", .none)]
/-- `with ... as fp: code = compile(fp.read(), opts.progname, 'exec')` -/
def compiled (f : Nat) (p : Txt) : M ω Nat := fun w =>
  match W.close f ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) w).2 with
  | (some e, v) => (.error e, v)
  | (none, v) => (((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) w).1, v)
def prepareFile (p : Txt) : M ω (Nat × List (Txt × GVal)) :=
  of (W.setPath0 (dirnameT p)) >>= fun _ => of (W.openCode p) >>= fun f => compiled W f p >>= fun c => pure (c, fileGlobs p)
/-- The code object and the globals, after which `sys.argv` and `sys.path` are those of the program -/
def prepare (o : Opts) (p : Txt) : M ω (Nat × List (Txt × GVal)) :=
  if o.module then of (W.details p) >>= fun d => fun w => (.ok (d.code, moduleGlobs d), W.setArgv (d.filename :: o.arguments) w)
  else fun w => prepareFile W p (W.setArgv (p :: o.arguments) w)
def exitWith (t : Txt) : Exc := .raised (tx "SystemExit") t
/-- The `try`, :712-741: only an OSError and SystemExit do not go out as they are -/
def execute (o : Opts) (p : Txt) (t : Nat) : M ω Unit := fun w =>
  match (prepare W o p >>= fun c => of (W.runctx t c.1 c.2)) w with
  | (.ok _, w) => (.ok (), w)
  | (.error e, w) =>
    if W.isOS e then (do
      let a ← of W.argv0
      let s ← of (W.str e)
      (fun w => (.error (exitWith (tx "Cannot run file " ++ a ++ tx " because: " ++ s)), w) : M ω Unit)) w
    else if W.isExit e then (.ok (), w) else (.error e, w)
/-- `main()`, :675-746, for the options that were read -/
def mainBody (o : Opts) : M ω Unit := do
  let mods := (o.ignoreModule.flatMap (splitC 44)).map stripT
  let dirs ← ignoredDirs W o.ignoreDir
  if o.report then
    match o.file with
    | some (c :: f) => do let r ← of (W.coverage (c :: f)); of (W.write r o.missing o.summary o.coverdir)
    | _ => fails W needsFile
  else if !(o.trace || o.count || o.listfuncs || o.trackcalls) then fails W needsOne
  else if o.listfuncs && (o.count || o.trace) then fails W notBoth
  else if o.summary && !o.count then fails W noSummary
  else match o.progname with
    | none => fails W noProgram
    | some p => do
      let t ← of (W.tracer ⟨o.count, o.trace, o.listfuncs, o.trackcalls, mods, dirs, o.file, o.timing⟩)
      execute W o p t
      let r ← of (W.results t)
      if !o.noReport then of (W.write r o.missing o.summary o.coverdir)

/-! ### The law -/

/-- Two lists of the same length, item by item -/
inductive Each {A B : Type} (P : A → B → Prop) : List A → List B → Prop
  | nil : Each P [] []
  | cons {a b l m} : P a b → Each P l m → Each P (a :: l) (b :: m)

/-- The parts between the letters `c`: joined with it they are the text, and none has it. -/
def Split (c : Nat) (t : Txt) (l : List Txt) : Prop := l ≠ [] ∧ [c].intercalate l = t ∧ ∀ x ∈ l, c ∉ x
/-- `r` is `t` without the white space at its ends. -/
def Strip (t r : Txt) : Prop := ∃ a b, t = a ++ r ++ b ∧ (∀ c ∈ a, isWs c = true) ∧ (∀ c ∈ b, isWs c = true) ∧ (∀ c, r.head? = some c → isWs c = false) ∧ ∀ c, r.getLast? = some c → isWs c = false
/-- `r` is `t` with `new` for each `old`, found from the left -/
inductive Replaced (old new : Txt) : Txt → Txt → Prop
  | nil : Replaced old new [] []
  | hit (t r) : Replaced old new t r → Replaced old new (old ++ t) (new ++ r)
  | keep (c t r) : ¬(∃ u, c :: t = old ++ u) → Replaced old new t r → Replaced old new (c :: t) (c :: r)
/-- Every directory in turn: variables, then the home directory, then the two names of Python's own directories; then normalized -/
inductive Dirs (pre exec : Txt) : List Txt → ω → R (List Txt) → ω → Prop
  | nil (w) : Dirs pre exec [] w (.ok []) w
  | vars (s l w e v) : W.expandvars s w = (.error e, v) → Dirs pre exec (s :: l) w (.error e) v
  | user (s l w a v e u) : W.expandvars s w = (.ok a, v) → W.expanduser a v = (.error e, u) → Dirs pre exec (s :: l) w (.error e) u
  | next (s l w a v b u c d r z) : W.expandvars s w = (.ok a, v) → W.expanduser a v = (.ok b, u) → Replaced (tx "$prefix") pre b c → Replaced (tx "$exec_prefix") exec c d →
      Dirs pre exec l u r z → Dirs pre exec (s :: l) w (r.map (PyLean.TextLibs.Path.normpathC d :: ·)) z
/-- The directories of `--ignore-dir`: without one nothing is asked. -/
inductive AllDirs (l : List Txt) (w : ω) : R (List Txt) → ω → Prop
  | none : l = [] → AllDirs l w (.ok []) w
  | lib (e v) : l ≠ [] → W.getPath (tx "stdlib") w = (.error e, v) → AllDirs l w (.error e) v
  | plat (p v e u) : l ≠ [] → W.getPath (tx "stdlib") w = (.ok p, v) → W.getPath (tx "platstdlib") v = (.error e, u) → AllDirs l w (.error e) u
  | all (p v x u ps r z) : l ≠ [] → W.getPath (tx "stdlib") w = (.ok p, v) → W.getPath (tx "platstdlib") v = (.ok x, u) → Each (Split 58) l ps → Dirs W p x ps.flatten u r z → AllDirs l w r z
/-- The options that are refused, with the text -/
def Refused (o : Opts) (m : Txt) : Prop :=
  let one := o.trace = true ∨ o.count = true ∨ o.listfuncs = true ∨ o.trackcalls = true
  let both := o.listfuncs = true ∧ (o.count = true ∨ o.trace = true)
  let lone := o.summary = true ∧ o.count = false
  (o.report = true ∧ (o.file = none ∨ o.file = some []) ∧ m = needsFile) ∨
  (o.report = false ∧ ((¬one ∧ m = needsOne) ∨ (one ∧ both ∧ m = notBoth) ∨ (one ∧ ¬both ∧ lone ∧ m = noSummary) ∨ (one ∧ ¬both ∧ ¬lone ∧ o.progname = none ∧ m = noProgram)))
/-- The program runs, up to the end of the `try`. For a module: its details, then `sys.argv` with the file of its code, then the run. For a file: `sys.argv`, `sys.path[0]`, then it is opened, read, compiled and closed whatever happens, then the run. -/
def Runs (o : Opts) (p : Txt) (t : Nat) (x : R Unit × ω) (w : ω) : Prop :=
  (o.module = true → Then x (W.details p) w fun d w => x = W.runctx t d.code
    [(tx "__name__", .txt (tx "__main__")), (tx "__file__", .txt d.filename), (tx "__package__", .txt d.parent), (tx "__loader__", .obj d.loader), (tx "__spec__", .obj d.spec)] (W.setArgv (d.filename :: o.arguments) w)) ∧
  (o.module = false → Then x (W.setPath0 (dirnameT p)) (W.setArgv (p :: o.arguments) w) fun _ w => Then x (W.openCode p) w fun f w =>
    ∀ y : R Nat × ω, Then y (W.read f) w (fun s w => y = W.compile s p w) →
      (∀ e v, W.close f y.2 = (some e, v) → x = (.error e, v)) ∧
      ∀ v, W.close f y.2 = (none, v) → (∀ e, y.1 = .error e → x = (.error e, v)) ∧
        ∀ c, y.1 = .ok c → x = W.runctx t c [(tx "__file__", .txt p), (tx "__name__", .txt (tx "__main__")), (tx "__package__", .none)] v)
/-- What comes after the run: the results, and their report unless there is to be none -/
def Reports (o : Opts) (t : Nat) (x : R Unit × ω) (w : ω) : Prop :=
  Then x (W.results t) w fun r w => (o.noReport = true → x = (.ok (), w)) ∧ (o.noReport = false → x = W.write r o.missing o.summary o.coverdir w)
end
abbrev MainFn := ∀ {ω : Type}, Prog ω → Opts → ω → R Unit × ω
/-- First the directories. Then options that do not fit are refused with the first text that applies. `--report` reads the file and reports. Else: the tracer; the program; after its end or its SystemExit the results; an OSError ends in a SystemExit with a text; every other exception goes out. -/
def MainLaw (f : MainFn) : Prop := ∀ (ω : Type) (W : Prog ω) o w, ∀ ps mods, Each (Split 44) o.ignoreModule ps → Each Strip ps.flatten mods → ∀ q v, AllDirs W o.ignoreDir w q v →
  let x := f W o w
  (∀ e, q = .error e → x = (.error e, v)) ∧
  ∀ dirs, q = .ok dirs →
    (∀ m, Refused o m → x = (.error (W.refuse m v).1, (W.refuse m v).2)) ∧
    (∀ file, o.report = true → o.file = some file → file ≠ [] → Then x (W.coverage file) v fun r v => x = W.write r o.missing o.summary o.coverdir v) ∧
    ∀ p, o.report = false → (∀ m, ¬Refused o m) → o.progname = some p →
      Then x (W.tracer ⟨o.count, o.trace, o.listfuncs, o.trackcalls, mods, dirs, o.file, o.timing⟩) v fun t v => ∀ y, Runs W o p t y v →
        (∀ u, y.1 = .ok u → Reports W o t x y.2) ∧
        ∀ e, y.1 = .error e →
          (W.isOS e = true → Then x W.argv0 y.2 fun a w => Then x (W.str e) w fun s w => x = (.error (exitWith (tx "Cannot run file " ++ a ++ tx " because: " ++ s)), w)) ∧
          (W.isOS e = false → W.isExit e = true → Reports W o t x y.2) ∧ (W.isOS e = false → W.isExit e = false → x = (.error e, y.2))

/-! ### The laws of the texts -/

theorem split_law (c : Nat) (t : Txt) : Split c t (splitC c t) := by
  induction t with
  | nil => exact ⟨by simp [splitC], rfl, by simp [splitC]⟩
  | cons x t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    unfold splitC
    split
    · rename_i hx; subst hx
      refine ⟨by simp, ?_, fun y hy => ?_⟩
      · rcases hs : splitC x t with _ | ⟨a, l⟩
        · exact absurd hs h1
        · rw [hs] at h2; simp only [List.intercalate, List.intersperse, List.flatten_cons, List.nil_append, List.singleton_append] at h2 ⊢; rw [← h2]
      · rcases List.mem_cons.1 hy with rfl | hy
        · simp
        · exact h3 y hy
    · rename_i hx
      rcases hs : splitC c t with _ | ⟨a, l⟩
      · exact absurd hs h1
      · rw [hs] at h2 h3
        refine ⟨by simp, ?_, fun y hy => ?_⟩
        · rw [← h2]; cases l <;> simp [List.intercalate, List.intersperse]
        · rcases List.mem_cons.1 hy with rfl | hy
          · have := h3 a (by simp); simp [this]; exact fun h => hx h.symm
          · exact h3 y (by simp [hy])
theorem split_one {c : Nat} {t : Txt} {l : List Txt} (h : Split c t l) : l = splitC c t := by
  obtain ⟨h1, h2, h3⟩ := h
  induction l generalizing t with
  | nil => exact absurd rfl h1
  | cons a l ih =>
    have one : ∀ a : Txt, c ∉ a → splitC c a = [a] := by
      intro a ha
      induction a with
      | nil => rfl
      | cons x a ih => simp only [List.mem_cons, not_or] at ha; rw [splitC, if_neg (fun h => ha.1 h.symm), ih ha.2]
    have two : ∀ (a r : Txt), c ∉ a → splitC c (a ++ c :: r) = a :: splitC c r := by
      intro a r ha
      induction a with
      | nil => rw [List.nil_append, splitC, if_pos rfl]
      | cons x a ih => simp only [List.mem_cons, not_or] at ha; rw [List.cons_append, splitC, if_neg (fun h => ha.1 h.symm), ih ha.2]
    cases l with
    | nil => simp [List.intercalate] at h2; subst h2; exact (one a (h3 a (by simp))).symm
    | cons b l =>
      have : t = a ++ c :: [c].intercalate (b :: l) := by rw [← h2]; simp [List.intercalate, List.intersperse]
      rw [this, two a _ (h3 a (by simp)), ← ih (t := [c].intercalate (b :: l)) (by simp) rfl fun x hx => h3 x (by simp [hx])]
theorem splits_one {c : Nat} {l : List Txt} {ps : List (List Txt)} (h : Each (Split c) l ps) : ps.flatten = l.flatMap (splitC c) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons, List.flatMap_cons, ih, split_one h]
theorem drop_ws (a r : Txt) (ha : ∀ c ∈ a, isWs c = true) (hr : ∀ c, r.head? = some c → isWs c = false) : (a ++ r).dropWhile isWs = r := by
  induction a with
  | nil => cases r with
    | nil => rfl
    | cons c r => rw [List.nil_append, List.dropWhile_cons, hr c rfl]; rfl
  | cons c a ih => rw [List.cons_append, List.dropWhile_cons, if_pos (ha c (by simp))]; exact ih fun d hd => ha d (by simp [hd])
theorem strip_one {t r : Txt} (h : Strip t r) : r = stripT t := by
  obtain ⟨a, b, rfl, ha, hb, h1, h2⟩ := h
  unfold stripT
  cases r with
  | nil =>
    rw [List.append_nil, show (a ++ b).dropWhile isWs = [] from ?_]; rfl
    rw [← List.append_nil (a ++ b)]
    exact drop_ws (a ++ b) [] (fun c hc => by rcases List.mem_append.1 hc with h | h; exact ha c h; exact hb c h) (by simp)
  | cons x r =>
    rw [List.append_assoc, drop_ws a _ ha (by simpa using h1), List.reverse_append, drop_ws b.reverse _ (by simpa using hb) (by rw [List.head?_reverse]; exact h2), List.reverse_reverse]
theorem strip_all (t : Txt) : ∃ r, Strip t r := by
  have cut : ∀ t : Txt, ∃ a r, t = a ++ r ∧ (∀ c ∈ a, isWs c = true) ∧ ∀ c, r.head? = some c → isWs c = false := by
    intro t
    induction t with
    | nil => exact ⟨[], [], rfl, by simp, by simp⟩
    | cons c t ih =>
      by_cases hc : isWs c = true
      · obtain ⟨a, r, h, h1, h2⟩ := ih
        exact ⟨c :: a, r, by rw [h]; rfl, by simpa [hc] using h1, h2⟩
      · exact ⟨[], c :: t, rfl, by simp, by simpa using hc⟩
  obtain ⟨a, r, rfl, h1, h2⟩ := cut t
  obtain ⟨b, s, h, h3, h4⟩ := cut r.reverse
  have hr : r = s.reverse ++ b.reverse := by rw [← List.reverse_append, ← h, List.reverse_reverse]
  refine ⟨s.reverse, a, b.reverse, by rw [hr, List.append_assoc], h1, by simpa using h3, fun c hc => ?_, fun c hc => h4 c (by simpa using hc)⟩
  apply h2; rw [hr]
  cases hs : s.reverse with
  | nil => rw [hs] at hc; simp at hc
  | cons d l => rw [hs] at hc; simpa using hc
theorem strips_one {l m : List Txt} (h : Each Strip l m) : m = l.map stripT := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ← ih, strip_one h]
theorem from_skip (old new a t : Txt) : replaceFrom old new a.length (a ++ t) = replaceFrom old new 0 t := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.length_cons, List.cons_append, replaceFrom, ih]
theorem replaced_one {old new t r : Txt} (ho : old ≠ []) (h : Replaced old new t r) : r = replaceT old new t := by
  unfold replaceT
  induction h with
  | nil => rfl
  | hit t r _ ih =>
    cases old with
    | nil => exact absurd rfl ho
    | cons c o =>
      have : starts (c :: o) (c :: (o ++ t)) = true := (starts_iff _ _).2 ⟨t, rfl⟩
      rw [List.cons_append, replaceFrom, if_pos this, List.length_cons, Nat.add_sub_cancel, from_skip, ih]
  | keep c t r h _ ih =>
    rw [replaceFrom, if_neg (fun hh => h ((starts_iff _ _).1 hh)), ih]
theorem replaced_all (old new t : Txt) (ho : old ≠ []) : ∃ r, Replaced old new t r := by
  generalize hn : t.length = n
  induction n using Nat.strongRecOn generalizing t with
  | _ n ih =>
    cases t with
    | nil => exact ⟨_, .nil⟩
    | cons c t =>
      by_cases h : ∃ u, c :: t = old ++ u
      · obtain ⟨u, hu⟩ := h
        have hl : u.length < n := by
          have := congrArg List.length hu
          rw [List.length_append] at this
          have : 0 < old.length := List.length_pos_iff.2 ho
          omega
        obtain ⟨r, hr⟩ := ih _ hl u rfl
        exact ⟨new ++ r, by rw [hu]; exact .hit u r hr⟩
      · obtain ⟨r, hr⟩ := ih t.length (by rw [← hn]; simp) t rfl
        exact ⟨_, .keep c t r h hr⟩

/-! ### The law holds -/

section
variable {ω : Type} (W : Prog ω)
theorem dirs_eq {pre exec l w r v} (h : Dirs W pre exec l w r v) : parseDirs W pre exec l w = (r, v) := by
  induction h with
  | nil => rfl
  | vars s l w e v h => exact bind_err _ _ (bind_err _ _ h)
  | user s l w a v e u h g => exact bind_err _ _ ((bind_ok _ _ h).trans (bind_err _ _ g))
  | next s l w a v b u c d r z h g h1 h2 _ ih =>
    have h1 := replaced_one (by decide) h1; subst h1
    have h2 := replaced_one (by decide) h2; subst h2
    refine (bind_ok _ _ ((bind_ok _ _ h).trans (bind_ok _ _ g))).trans ?_
    cases r with
    | error e => exact bind_err _ _ ih
    | ok l => exact bind_ok _ _ ih
theorem dirs_all (pre exec l w) : ∃ r v, Dirs W pre exec l w r v := by
  induction l generalizing w with
  | nil => exact ⟨_, _, .nil w⟩
  | cons s l ih =>
    rcases h : W.expandvars s w with ⟨e | a, v⟩
    · exact ⟨_, _, .vars s l w e v h⟩
    · rcases g : W.expanduser a v with ⟨e | b, u⟩
      · exact ⟨_, _, .user s l w a v e u h g⟩
      · obtain ⟨c, hc⟩ := replaced_all (tx "$prefix") pre b (by decide)
        obtain ⟨d, hd⟩ := replaced_all (tx "$exec_prefix") exec c (by decide)
        obtain ⟨r, z, hr⟩ := ih u
        exact ⟨_, _, .next s l w a v b u c d r z h g hc hd hr⟩
theorem alldirs_eq {l w r v} (h : AllDirs W l w r v) : ignoredDirs W l w = (r, v) := by
  unfold ignoredDirs
  cases h with
  | none h => rw [if_pos h]; rfl
  | lib e v h g => rw [if_neg h]; exact bind_err _ _ g
  | plat p v e u h g g2 => rw [if_neg h]; exact (bind_ok _ _ g).trans (bind_err _ _ g2)
  | all p v x u ps r z h g g2 hp hd => rw [if_neg h]; refine (bind_ok _ _ g).trans ((bind_ok _ _ g2).trans ?_); rw [← splits_one hp]; exact dirs_eq W hd
theorem forall_split (c : Nat) (l : List Txt) : Each (Split c) l (l.map (splitC c)) := by
  induction l with
  | nil => exact .nil
  | cons t l ih => exact .cons (split_law c t) ih
theorem alldirs_all (l w) : ∃ r v, AllDirs W l w r v := by
  by_cases h : l = []
  · exact ⟨_, _, .none h⟩
  · rcases g : W.getPath (tx "stdlib") w with ⟨e | p, v⟩
    · exact ⟨_, _, .lib e v h g⟩
    · rcases g2 : W.getPath (tx "platstdlib") v with ⟨e | x, u⟩
      · exact ⟨_, _, .plat p v e u h g g2⟩
      · obtain ⟨r, z, hr⟩ := dirs_all W p x (l.map (splitC 58)).flatten u
        exact ⟨r, z, .all p v x u _ r z h g g2 (forall_split 58 l) hr⟩
def tried (o : Opts) (p : Txt) (t : Nat) : M ω Unit := prepare W o p >>= fun c => of (W.runctx t c.1 c.2)
theorem compiled_err (f p w e v) (h : W.close f ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) w).2 = (some e, v)) : compiled W f p w = (.error e, v) := by unfold compiled; simp only [h]
theorem compiled_val (f p w v) (h : W.close f ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) w).2 = (none, v)) :
    compiled W f p w = (((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) w).1, v) := by unfold compiled; simp only [h]
theorem prepare_module {o p} (hm : o.module = true) : prepare W o p = (of (W.details p) >>= fun d => fun w => (.ok (d.code, moduleGlobs d), W.setArgv (d.filename :: o.arguments) w)) := by unfold prepare; exact if_pos hm
theorem prepare_file {o p} (hm : o.module = false) : prepare W o p = fun w => prepareFile W p (W.setArgv (p :: o.arguments) w) := by unfold prepare; exact if_neg (by simp [hm])
theorem bind3 {α β γ : Type} (m : M ω α) (k : α → M ω β) (l : β → M ω γ) (w : ω) : ((m >>= k) >>= l) w = (m >>= fun a => k a >>= l) w := by
  rcases h : m w with ⟨e | a, v⟩
  · rw [bind_err _ _ (bind_err _ _ h), bind_err _ _ h]
  · rw [bind_ok _ _ h]
    show (match (m >>= k) w with | (.ok a, w) => l a w | (.error e, w) => (.error e, w)) = _
    rw [bind_ok _ _ h]; rfl
theorem bindc {α β : Type} (m : M ω α) (k l : α → M ω β) (w : ω) (h : ∀ a v, k a v = l a v) : (m >>= k) w = (m >>= l) w := by rw [show k = l from funext fun a => funext fun v => h a v]
theorem tried_module {o p t w} (hm : o.module = true) : tried W o p t w = (of (W.details p) >>= fun d => fun w => W.runctx t d.code (moduleGlobs d) (W.setArgv (d.filename :: o.arguments) w) : M ω Unit) w := by
  unfold tried
  rw [prepare_module W hm]; exact bind3 _ _ _ w
theorem tried_file {o p t w} (hm : o.module = false) : tried W o p t w = (of (W.setPath0 (dirnameT p)) >>= fun _ => of (W.openCode p) >>= fun f => compiled W f p >>= fun c => of (W.runctx t c (fileGlobs p)) : M ω Unit) (W.setArgv (p :: o.arguments) w) := by
  unfold tried
  rw [prepare_file W hm]
  exact (bind3 _ _ _ (W.setArgv (p :: o.arguments) w)).trans (bindc _ _ _ _ fun _ v => (bind3 _ _ _ v).trans (bindc _ _ _ _ fun f u => bind3 _ _ _ u))
theorem runs_eq {o p t x w} (h : Runs W o p t x w) : x = tried W o p t w := by
  cases hm : o.module with
  | true => rw [tried_module W hm]; exact then_conv (m := of _) (h.1 hm) fun _ _ h => h
  | false =>
    rw [tried_file W hm]
    refine then_conv (m := of _) (h.2 hm) fun _ v h => then_conv (m := of _) h fun f u h => ?_
    have h := h ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) u) (then_of (m := of _) rfl fun _ _ h => h)
    rcases h3 : W.close f ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) u).2 with ⟨_ | e, z⟩
    · have h := h.2 _ h3
      have hc := compiled_val W _ _ _ _ h3
      rcases h4 : ((of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) u).1 with e | c
      · rw [h4] at hc; exact (h.1 _ h4).trans (bind_err _ _ hc).symm
      · rw [h4] at hc; exact (h.2 _ h4).trans (bind_ok _ (fun c => of (W.runctx t c (fileGlobs p))) hc).symm
    · exact (h.1 _ _ h3).trans (bind_err _ _ (compiled_err W _ _ _ _ _ h3)).symm
theorem runs_all (o p t w) : Runs W o p t (tried W o p t w) w := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [tried_module W hm]; exact then_of (m := of _) rfl fun _ _ h => h
  · rw [tried_file W hm]
    refine then_of (m := of _) rfl fun _ v h => then_of (m := of _) h fun f u h y hy => ?_
    have hy : y = (of (W.read f) >>= fun s => of (W.compile s p) : M ω Nat) u := then_conv (m := of _) hy fun _ _ h => h
    subst hy
    refine ⟨fun e z h3 => h.trans (bind_err _ _ (compiled_err W _ _ _ _ _ h3)), fun z h3 => ⟨fun e h4 => ?_, fun c h4 => ?_⟩⟩
    · have hc := compiled_val W _ _ _ _ h3; rw [h4] at hc; exact h.trans (bind_err _ _ hc)
    · have hc := compiled_val W _ _ _ _ h3; rw [h4] at hc; exact h.trans (bind_ok _ _ hc)
/-- `mainBody` after the directories -/
def rest (o : Opts) (mods dirs : List Txt) : M ω Unit :=
  if o.report then
    match o.file with
    | some (c :: f) => do let r ← of (W.coverage (c :: f)); of (W.write r o.missing o.summary o.coverdir)
    | _ => fails W needsFile
  else if !(o.trace || o.count || o.listfuncs || o.trackcalls) then fails W needsOne
  else if o.listfuncs && (o.count || o.trace) then fails W notBoth
  else if o.summary && !o.count then fails W noSummary
  else match o.progname with
    | none => fails W noProgram
    | some p => do
      let t ← of (W.tracer ⟨o.count, o.trace, o.listfuncs, o.trackcalls, mods, dirs, o.file, o.timing⟩)
      execute W o p t
      let r ← of (W.results t)
      if !o.noReport then of (W.write r o.missing o.summary o.coverdir)
theorem body_rest (o : Opts) : mainBody W o = (ignoredDirs W o.ignoreDir >>= rest W o ((o.ignoreModule.flatMap (splitC 44)).map stripT)) := rfl
theorem rest_refused {o m} (mods dirs) (h : Refused o m) : rest W o mods dirs = fails W m := by
  unfold Refused at h; unfold rest
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h⟩
  · rw [if_pos h1]; rcases h2 with h2 | h2 <;> rw [h2]
  · rw [if_neg (by simp [h1])]
    rcases h with ⟨h, rfl⟩ | ⟨h, h2, rfl⟩ | ⟨h, h2, h3, rfl⟩ | ⟨h, h2, h3, h4, rfl⟩
    · rw [if_pos]; simp only [not_or, Bool.not_eq_true] at h; simp [h]
    · rw [if_neg, if_pos]
      · simpa using h2
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, not_and, Bool.not_eq_false]; intro a; rcases h with h | h | h | h <;> simp_all
    · rw [if_neg, if_neg, if_pos]
      · simpa using h3
      · simpa using h2
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, not_and, Bool.not_eq_false]; intro a; rcases h with h | h | h | h <;> simp_all
    · rw [if_neg, if_neg, if_neg, h4]
      · simpa using h3
      · simpa using h2
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, not_and, Bool.not_eq_false]; intro a; rcases h with h | h | h | h <;> simp_all
def reporting (o : Opts) (t : Nat) : M ω Unit := do
  let r ← of (W.results t)
  if !o.noReport then of (W.write r o.missing o.summary o.coverdir)
theorem rest_fine {o p} (mods dirs) (h0 : o.report = false) (h : ∀ m, ¬Refused o m) (hp : o.progname = some p) :
    rest W o mods dirs = (of (W.tracer ⟨o.count, o.trace, o.listfuncs, o.trackcalls, mods, dirs, o.file, o.timing⟩) >>= fun t => execute W o p t >>= fun _ => reporting W o t) := by
  have a1 : (!(o.trace || o.count || o.listfuncs || o.trackcalls)) = false := by
    cases hh : (!(o.trace || o.count || o.listfuncs || o.trackcalls)) with
    | false => rfl
    | true => exact absurd (.inr ⟨h0, .inl ⟨by simp at hh; simp [hh], rfl⟩⟩) (h needsOne)
  have b1 : o.trace = true ∨ o.count = true ∨ o.listfuncs = true ∨ o.trackcalls = true := by simp at a1; grind
  have a2 : (o.listfuncs && (o.count || o.trace)) = false := by
    cases hh : (o.listfuncs && (o.count || o.trace)) with
    | false => rfl
    | true => exact absurd (.inr ⟨h0, .inr (.inl ⟨b1, by simpa using hh, rfl⟩)⟩) (h notBoth)
  have b2 : ¬(o.listfuncs = true ∧ (o.count = true ∨ o.trace = true)) := fun hh => by simp [hh.1] at a2; rcases hh.2 with h | h <;> simp [h] at a2
  have a3 : (o.summary && !o.count) = false := by
    cases hh : (o.summary && !o.count) with
    | false => rfl
    | true => exact absurd (.inr ⟨h0, .inr (.inr (.inl ⟨b1, b2, by simpa using hh, rfl⟩))⟩) (h noSummary)
  unfold rest
  rw [h0, a1, a2, a3, hp]; rfl
theorem reporting_law {o t x w} (hx : x = reporting W o t w) : Reports W o t x w :=
  then_of hx fun r w hx => ⟨fun h => by rw [h] at hx; exact hx, fun h => by rw [h] at hx; exact hx⟩
end
theorem main_law : MainLaw @mainBody := by
  intro ω W o w ps mods hps hmods q v hq
  have hm := strips_one hmods; rw [splits_one hps] at hm; subst hm
  have hd := alldirs_eq W hq
  refine ⟨fun e he => ?_, fun dirs he => ?_⟩
  · subst he; exact bind_err _ _ hd
  · subst he
    have hx : mainBody W o w = rest W o ((o.ignoreModule.flatMap (splitC 44)).map stripT) dirs v := bind_ok _ _ hd
    show _ ∧ _ ∧ _
    generalize mainBody W o w = x at hx
    refine ⟨fun m hr => by rw [hx, rest_refused W _ _ hr]; rfl, fun file h1 h2 h3 => ?_, fun p h0 hr hp => ?_⟩
    · cases file with
      | nil => exact absurd rfl h3
      | cons c f => unfold rest at hx; rw [if_pos h1, h2] at hx; exact then_of hx fun _ _ h => h
    · rw [rest_fine W _ _ h0 hr hp] at hx
      refine then_of hx fun t v hx y hy => ?_
      have hy := runs_eq W hy; subst hy
      have he : execute W o p t v = (match tried W o p t v with
          | (.ok _, w) => (.ok (), w)
          | (.error e, w) => if W.isOS e then (of W.argv0 >>= fun a => of (W.str e) >>= fun s => (fun w => (.error (exitWith (tx "Cannot run file " ++ a ++ tx " because: " ++ s)), w) : M ω Unit)) w
            else if W.isExit e then (.ok (), w) else (.error e, w)) := rfl
      rcases ht : tried W o p t v with ⟨e | u, z⟩
      · rw [ht] at he; dsimp only at he
        refine ⟨fun _ h => (by cases h), fun e' h => ?_⟩
        cases h
        refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
        · rw [if_pos h] at he
          refine ⟨fun e' v' ha => hx.trans (bind_err _ _ (he.trans (bind_err _ _ ha))), fun a v' ha => ⟨fun e' u' hs => hx.trans (bind_err _ _ (he.trans ((bind_ok _ _ ha).trans (bind_err _ _ hs)))), fun s u' hs => ?_⟩⟩
          exact hx.trans (bind_err _ _ (he.trans ((bind_ok _ _ ha).trans (bind_ok _ _ hs))))
        · rw [if_neg (by simp [h1]), if_pos h2] at he
          exact reporting_law W (hx.trans (bind_ok _ _ he))
        · rw [if_neg (by simp [h1]), if_neg (by simp [h2])] at he
          exact hx.trans (bind_err _ _ he)
      · rw [ht] at he
        exact ⟨fun _ _ => reporting_law W (hx.trans (bind_ok _ _ he)), fun _ h => by cases h⟩
end PyLean.CoreLibs.TraceMod
