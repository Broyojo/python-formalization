import PyLean.CoreLibs.Cli.Argparse
import PyLean.CoreLibs.Cli.Demo

/-!
The `main` functions of Lib/py_compile.py:176-210 and Lib/pickletools.py:2888-2930: a list of files after some options.

Their positional has `nargs='+'`. For `argparse` that is `nargs='*'` whose empty list is an error: both patterns take the same arguments
when there is one (`-*A[A-]*` and `-*[A-]*`), and without one the list is empty and the positional is among the required ones that are
missing, `_parse_known_args` :2448-2487. That error comes before the one for arguments that are left over, :2148-2156.
-/

namespace PyLean.CoreLibs.Cli.Files

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

variable {E σ O F α β : Type}

def files (ns : NS F) (d : String) : List PStr := match ns.get d with
  | some (.list l) => l
  | _ => []

/-- `parse_args(args)` of a parser whose positional `d` has `nargs='+'` and is written with `nargs := .star` here. -/
def parsePlus (V : Env F) (P : Parser F) (d : String) (args : List PStr) : Except Stop (NS F) :=
  match (loop V P (args.length + 1) (classify V P args) P.start).getD (.error (.error [])) with
  | .error e => .error e
  | .ok st =>
    if files st.ns d = [] then .error (.error (cs "the following arguments are required: " ++ cs d))
    else if st.extras = [] then .ok st.ns
    else .error (.error (cs "unrecognized arguments: " ++ join [32] st.extras))

/-- `ArgumentParser(...)`, `add_argument(...)`, `parser.parse_args(args)`. -/
def parseFiles (W : CliSys E σ O F) (P : Parser F) (d : String) (args : Option (List PStr)) : XM E σ (NS F) := do
  W.newParser
  let args ← match args with
    | none => W.argv1
    | some l => pure l
  match parsePlus W.toEnv P d args with
  | .ok ns => return ns
  | .error .help => do W.printHelp P; raise (W.sysExit 0)
  | .error (.error msg) => W.error P msg

/-- The parser as a step, as `ParseThen` says it for `parse`. -/
def FilesThen (W : CliSys E σ O F) (P : Parser F) (d : String) (args : Option (List PStr)) (s : σ) (R : Out E σ α) (k : NS F → σ → Prop) : Prop :=
  let go (l : List PStr) (s : σ) : Prop :=
    (∀ ns, parsePlus W.toEnv P d l = .ok ns → k ns s) ∧
    (parsePlus W.toEnv P d l = .error .help → Then (W.printHelp P s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
    (∀ m, parsePlus W.toEnv P d l = .error (.error m) → Then (W.printError P m s) R fun _ s => R = (.error (W.sysExit 2), s))
  Then (W.newParser s) R fun _ s => (∀ l, args = some l → go l s) ∧ (args = none → Then (W.argv1 s) R go)

theorem files_iff (W : CliSys E σ O F) (P : Parser F) (d : String) (args : Option (List PStr)) (s : σ) (R : Out E σ α)
    (k : NS F → σ → Prop) : FilesThen W P d args s R k ↔ Then (parseFiles W P d args s) R k := by
  have go (l : List PStr) (s : σ) :
      ((∀ ns, parsePlus W.toEnv P d l = .ok ns → k ns s) ∧
      (parsePlus W.toEnv P d l = .error .help → Then (W.printHelp P s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
      (∀ m, parsePlus W.toEnv P d l = .error (.error m) → Then (W.printError P m s) R fun _ s => R = (.error (W.sysExit 2), s))) ↔
      Then ((match parsePlus W.toEnv P d l with
        | .ok ns => pure ns
        | .error .help => do W.printHelp P; raise (W.sysExit 0)
        | .error (.error msg) => W.error P msg : XM E σ (NS F)) s) R k := by
    cases h : parsePlus W.toEnv P d l with
    | ok ns => simp [then_pure]
    | error e => cases e <;> simp [CliSys.error, then_bind, then_raise]
  cases args with
  | none => simp only [FilesThen, parseFiles, then_bind, reduceCtorEq, false_implies, implies_true, true_and, true_implies, go]
  | some l =>
    simp only [FilesThen, parseFiles, then_bind, then_pure, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, go]

/-- `-h`, which `ArgumentParser` adds. -/
def helpAct : Act F :=
  { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help, help := some (cs "show this help message and exit") }

/-! ## py_compile -/

/-- What `py_compile.main` uses. `compile name cfile` is `compile(name, cfile, doraise=True)`; `msg e` is `e.msg`, a `str`. -/
structure PycSys (E σ O F : Type) extends CliSys E σ O F where
  readlines : XM E σ (List PStr)
  cacheTag : XM E σ O
  compile : PStr → Option PStr → XM E σ Unit
  msg : E → XM E σ PStr
  /-- `parser._print_message(text, sys.stderr)`, Lib/argparse.py:2918-2924. -/
  printStderr : PStr → XM E σ Unit

def pycParser : Parser F where
  acts := [helpAct,
    { opts := [cs "-q", cs "--quiet"], dest := "quiet", nargs := .zero, kind := .const true, dflt := .bool false, help := some (cs "Suppress error output") },
    { dest := "filenames", nargs := .star, help := some (cs "Files to compile") }]

/-- `s.rstrip('\n')`. -/
def rstripNL (s : PStr) : PStr := (s.reverse.dropWhile (· = 10)).reverse
/-- `s.rpartition('.')[0]`. -/
def beforeDot (s : PStr) : PStr := ((s.reverse.dropWhile (· ≠ 46)).drop 1).reverse

/-- `parser.exit(1, text)`, Lib/argparse.py:2936-2940. -/
def exit1 (W : PycSys E σ O F) (text : PStr) : XM E σ Unit := do
  if text ≠ [] then W.printStderr text
  raise (W.sysExit 1)

/-- The two `except` clauses, :200-210. -/
def pycHandler (W : PycSys E σ O F) (quiet : Bool) (e : E) : Option (XM E σ Unit) :=
  if W.isA "PyCompileError" e then some (if quiet then raise (W.sysExit 1) else do exit1 W (← W.msg e))
  else if W.isA "OSError" e then some (if quiet then raise (W.sysExit 1) else do exit1 W (← W.excText e))
  else none

/-- The body of the loop, :196-210. -/
def compileOne (W : PycSys E σ O F) (quiet : Bool) (name : PStr) : XM E σ Unit := do
  let tag ← W.cacheTag
  let has ← W.truth tag
  tryX (W.compile name (if has then none else some (beforeDot name ++ cs ".pyc"))) (pycHandler W quiet)

/-- `py_compile.main()`, Lib/py_compile.py:176-210. -/
def pycMain (W : PycSys E σ O F) : XM E σ Unit := do
  let ns ← parseFiles W.toCliSys pycParser "filenames" none
  let names ← if files ns "filenames" = [[45]] then do let l ← W.readlines; pure (l.map rstripNL) else pure (files ns "filenames")
  foldX (fun _ name => compileOne W (ns.bool "quiet") name) () names

abbrev PycFn := {E σ O F : Type} → PycSys E σ O F → XM E σ Unit

/-- The end of the program for a file that did not compile: exit code 1, after the text of the error unless there is none or `--quiet`. -/
def FailThen (W : PycSys E σ O F) (quiet : Bool) (text : XM E σ PStr) (s : σ) (R : Out E σ Unit) : Prop :=
  (quiet = true → R = (.error (W.sysExit 1), s)) ∧
  (quiet = false → Then (text s) R fun t s =>
    (t = [] → R = (.error (W.sysExit 1), s)) ∧
    (t ≠ [] → Then (W.printStderr t s) R fun _ s => R = (.error (W.sysExit 1), s)))

/-- One file: `sys.implementation.cache_tag` is read; `compile` gets no name for the result if it is true, and otherwise the file's name up
to its last dot (all of it is dropped if there is none) and `.pyc`. -/
def FileThen (W : PycSys E σ O F) (quiet : Bool) (name : PStr) (s : σ) (R : Out E σ Unit) (k : σ → Prop) : Prop :=
  Then (W.cacheTag s) R fun tag s => Then (W.truth tag s) R fun has s =>
    ∃ cfile : Option PStr, (has = true → cfile = none) ∧
      (has = false → ∃ stem, cfile = some (stem ++ cs ".pyc") ∧
        ((46 ∉ name ∧ stem = []) ∨ ∃ ext, name = stem ++ 46 :: ext ∧ 46 ∉ ext)) ∧
      Tries (W.compile name cfile s) (fun _ s => k s) fun e s =>
        (W.isA "PyCompileError" e = true → FailThen W quiet (W.msg e) s R) ∧
        (W.isA "PyCompileError" e = false → W.isA "OSError" e = true → FailThen W quiet (W.excText e) s R) ∧
        (W.isA "PyCompileError" e = false → W.isA "OSError" e = false → R = (.error e, s))

/-- The lines without the newlines at their ends. -/
def Stripped (l names : List PStr) : Prop := names.length = l.length ∧ ∀ i, i < l.length →
  ∃ n, l.getD i [] = names.getD i [] ++ List.replicate n 10 ∧ (names.getD i []).getLast? ≠ some 10

def PycIs (f : PycFn) : Prop :=
  ∀ (E σ O F : Type) (W : PycSys E σ O F) (s : σ), let R := f W s
    FilesThen W.toCliSys pycParser "filenames" none s R fun ns s =>
      let run (names : List PStr) (s : σ) : Prop :=
        FoldThen (fun (_ : Unit) name s k => FileThen W (ns.bool "quiet") name s R (k ())) () names s fun _ s => R = (.ok (), s)
      (files ns "filenames" = [cs "-"] → Then (W.readlines s) R fun l s => ∃ names, Stripped l names ∧ run names s) ∧
      (files ns "filenames" ≠ [cs "-"] → run (files ns "filenames") s)

/-! ### Proof -/

theorem strip_unique {a b : PStr} {n m : Nat} (h : a ++ List.replicate n 10 = b ++ List.replicate m 10) (ha : a.getLast? ≠ some 10)
    (hb : b.getLast? ≠ some 10) : a = b := by
  have key : ∀ (n m : Nat) (a b : List Nat), a ++ List.replicate n 10 = b ++ List.replicate m 10 → a.getLast? ≠ some 10 → b.getLast? ≠ some 10 → a = b := by
    intro n
    induction n with
    | zero =>
      intro m a b h ha _
      cases m with
      | zero => simpa using h
      | succ m =>
        exfalso; apply ha
        simp only [List.replicate_zero, List.append_nil] at h
        rw [h, List.replicate_succ', ← List.append_assoc]; simp
    | succ n ih =>
      intro m a b h ha hb
      cases m with
      | zero =>
        exfalso; apply hb
        simp only [List.replicate_zero, List.append_nil] at h
        rw [← h, List.replicate_succ', ← List.append_assoc]; simp
      | succ m =>
        rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc, ← List.append_assoc] at h
        exact ih m a b (List.append_inj_left' h rfl) ha hb
  exact key n m a b h ha hb

theorem rstrip_is (s : PStr) : ∃ n, s = rstripNL s ++ List.replicate n 10 ∧ (rstripNL s).getLast? ≠ some 10 := by
  have h (l : List Nat) : ∃ n, l = List.replicate n 10 ++ l.dropWhile (· = 10) ∧ (l.dropWhile (· = 10)).head? ≠ some 10 := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons c l ih =>
      by_cases hc : c = 10
      · subst hc; obtain ⟨n, h1, h2⟩ := ih
        refine ⟨n + 1, ?_, by simpa using h2⟩
        simp only [List.dropWhile, decide_true, List.replicate_succ, List.cons_append]; rw [← h1]
      · exact ⟨0, by simp [hc], by simp [hc]⟩
  obtain ⟨n, h1, h2⟩ := h s.reverse
  refine ⟨n, ?_, by simpa [rstripNL] using h2⟩
  have := congrArg List.reverse h1
  simpa [rstripNL] using this

theorem stripped_iff : ∀ (l names : List PStr), Stripped l names ↔ names = l.map rstripNL := by
  intro l names
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem (by simp [h1])
    intro i a b
    simp only [List.length_map] at b
    obtain ⟨n, e, e2⟩ := h2 i b
    obtain ⟨m, f, f2⟩ := rstrip_is l[i]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.getD_some] at e e2
    rw [List.getElem_map]
    exact strip_unique (e.symm.trans f) e2 f2
  · rintro rfl
    refine ⟨by simp, fun i hi => ?_⟩
    obtain ⟨m, f, f2⟩ := rstrip_is l[i]
    refine ⟨m, ?_, ?_⟩ <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    · exact f
    · exact f2

theorem find46 : ∀ l : List Nat, (46 ∉ l ∧ l.dropWhile (· ≠ 46) = []) ∨ ∃ a b, l = a ++ 46 :: b ∧ 46 ∉ a ∧ l.dropWhile (· ≠ 46) = 46 :: b
  | [] => .inl ⟨by simp, rfl⟩
  | c :: l => by
    by_cases hc : c = 46
    · subst hc; exact .inr ⟨[], l, rfl, by simp, by simp⟩
    · rcases find46 l with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
      · exact .inl ⟨by simp [h1, Ne.symm hc], by rw [List.dropWhile_cons_of_pos (by simp [hc])]; exact h2⟩
      · exact .inr ⟨c :: a, b, by rw [h1]; rfl, by simp [h2, Ne.symm hc], by rw [List.dropWhile_cons_of_pos (by simp [hc])]; exact h3⟩

/-- What `rpartition` gives is fixed by the last dot. -/
theorem last_dot {a a' b b' : List Nat} (h : a ++ 46 :: b = a' ++ 46 :: b') (hb : 46 ∉ b) (hb' : 46 ∉ b') : a = a' := by
  rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · cases c with
    | nil => simpa using h1.symm
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h2.2]; simp) hb
  · cases c with
    | nil => simpa using h1
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h2.2]; simp) hb'

theorem beforeDot_iff (name stem : PStr) : ((46 ∉ name ∧ stem = []) ∨ ∃ ext, name = stem ++ 46 :: ext ∧ 46 ∉ ext) ↔ stem = beforeDot name := by
  rcases find46 name.reverse with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
  · have hb : beforeDot name = [] := by unfold beforeDot; rw [h2]; rfl
    have h1 : 46 ∉ name := fun h => h1 (List.mem_reverse.2 h)
    rw [hb]
    constructor
    · rintro (⟨_, h⟩ | ⟨ext, h, _⟩)
      · exact h
      · exact absurd (by rw [h]; simp) h1
    · exact fun h => .inl ⟨h1, h⟩
  · have hb : beforeDot name = b.reverse := by unfold beforeDot; rw [h3]; rfl
    have hn : name = b.reverse ++ 46 :: a.reverse := by
      have := congrArg List.reverse h1
      simpa using this
    rw [hb]
    constructor
    · rintro (⟨h, _⟩ | ⟨ext, h, he⟩)
      · exact absurd (by rw [hn]; simp) h
      · exact last_dot (h.symm.trans hn) he (by simpa using h2)
    · rintro rfl
      exact .inr ⟨a.reverse, hn, by simpa using h2⟩

theorem fail_iff (W : PycSys E σ O F) (quiet : Bool) (text : XM E σ PStr) (s : σ) (R : Out E σ Unit) (k : Unit → σ → Prop) :
    FailThen W quiet text s R ↔ Then ((if quiet then raise (W.sysExit 1) else do exit1 W (← text)) s) R k := by
  cases quiet with
  | true => simp [FailThen, then_raise]
  | false =>
    simp only [FailThen, Bool.false_eq_true, false_implies, true_and, true_implies, if_false, then_bind]
    refine then_congr fun t s => ?_
    unfold exit1
    by_cases ht : t = []
    · subst ht; simp [then_raise, then_bind, then_pure]
    · simp [ht, then_raise, then_bind]

theorem file_iff (W : PycSys E σ O F) (quiet : Bool) (name : PStr) (s : σ) (R : Out E σ Unit) (k : Unit → σ → Prop) :
    FileThen W quiet name s R (k ()) ↔ Then (compileOne W quiet name s) R k := by
  simp only [FileThen, compileOne, then_bind]
  refine then_congr fun tag s => then_congr fun has s => ?_
  have h (cfile : Option PStr) : Tries (W.compile name cfile s) (fun _ s => k () s) (fun e s =>
        (W.isA "PyCompileError" e = true → FailThen W quiet (W.msg e) s R) ∧
        (W.isA "PyCompileError" e = false → W.isA "OSError" e = true → FailThen W quiet (W.excText e) s R) ∧
        (W.isA "PyCompileError" e = false → W.isA "OSError" e = false → R = (.error e, s))) ↔
      Then (tryX (W.compile name cfile) (pycHandler W quiet) s) R k := by
    rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    unfold pycHandler
    cases h1 : W.isA "PyCompileError" e with
    | true => simpa using fail_iff W quiet (W.msg e) s R k
    | false =>
      cases h2 : W.isA "OSError" e with
      | true => simpa using fail_iff W quiet (W.excText e) s R k
      | false => simp
  cases has with
  | true =>
    simp only [true_implies, Bool.true_eq_false, false_implies, true_and, if_true, exists_eq_left, h]
  | false =>
    simp only [true_implies, Bool.false_eq_true, false_implies, true_and, if_false, h, beforeDot_iff]
    constructor
    · rintro ⟨c, ⟨stem, rfl, rfl⟩, h⟩; exact h
    · exact fun h => ⟨_, ⟨_, rfl, rfl⟩, h⟩

theorem pyc_iff (W : PycSys E σ O F) (s : σ) (R : Out E σ Unit) :
    (FilesThen W.toCliSys pycParser "filenames" none s R fun ns s =>
      let run (names : List PStr) (s : σ) : Prop :=
        FoldThen (fun (_ : Unit) name s k => FileThen W (ns.bool "quiet") name s R (k ())) () names s fun _ s => R = (.ok (), s)
      (files ns "filenames" = [cs "-"] → Then (W.readlines s) R fun l s => ∃ names, Stripped l names ∧ run names s) ∧
      (files ns "filenames" ≠ [cs "-"] → run (files ns "filenames") s)) ↔ R = pycMain W s := by
  rw [← then_last (pycMain W s) R, files_iff]
  simp only [pycMain, then_bind]
  refine then_congr fun ns s => ?_
  have hd : cs "-" = [45] := rfl
  have run (names : List PStr) (s : σ) := fold_iff (R := R) (f := fun (_ : Unit) name => compileOne W (ns.bool "quiet") name)
    (fun b x s k => file_iff W (ns.bool "quiet") x s R k) names () s fun _ s => R = (.ok (), s)
  simp only [stripped_iff, exists_eq_left, hd, run]
  by_cases h : files ns "filenames" = [[45]]
  · simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true, if_true, then_bind, then_pure]
  · simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and, if_false]
    rw [then_bind, then_pure]

theorem pyc_is : PycIs @pycMain := fun _ _ _ _ W s => (pyc_iff W s _).2 rfl
theorem pyc_unique {f : PycFn} (h : PycIs f) (W : PycSys E σ O F) (s : σ) : f W s = pycMain W s := (pyc_iff W s _).1 (h E σ O F W s)

/-! ### Wrong functions -/

/-- `Demo.cli` with a `compile` that fails for `bad` with a `PyCompileError` (201) and for `gone` with an `OSError` (202). -/
def pycDemo (tag : PStr) (argv : List PStr) : PycSys Int Demo.Log PStr Nat where
  toCliSys := { Demo.cli argv with isA := fun c e => c = "PyCompileError" ∧ e = 201 ∨ c = "OSError" ∧ e = 202, out_isA := fun c => by simp [Demo.cli, Demo.sys] }
  readlines := pure [cs "a.py\n", cs "b"]
  cacheTag := pure tag
  compile n c := fun s => (if n = cs "bad" then .error 201 else if n = cs "gone" then .error 202 else .ok (), s ++ [n, c.getD (cs "None")])
  msg _ := pure (cs "text")
  printStderr t := Demo.logX (cs "stderr " ++ t) ()

def runPyc (f : PycFn) (tag : String) (args : List String) : Out Int Demo.Log Unit := f (pycDemo (cs tag) (cs "prog" :: args.map cs)) []

theorem wrongPyc_of {f : PycFn} (tag : String) (args : List String) (h : runPyc f tag args ≠ runPyc @pycMain tag args) : ¬ PycIs f :=
  fun hf => h (pyc_unique hf _ _)

def pycWith (P : {F : Type} → Parser F) (body : {E σ O F : Type} → PycSys E σ O F → Bool → List PStr → XM E σ Unit) : PycFn := fun W => do
  let ns ← parseFiles W.toCliSys P "filenames" none
  body W (ns.bool "quiet") (files ns "filenames")
def pycBody {E σ O F : Type} (W : PycSys E σ O F) (quiet : Bool) (l : List PStr) : XM E σ Unit := do
  let names ← if l = [[45]] then do let l ← W.readlines; pure (l.map rstripNL) else pure l
  foldX (fun _ name => compileOne W quiet name) () names

/-- `--silent` in place of `--quiet`. -/
def pycSilent : PycFn := pycWith { acts := [helpAct, { opts := [cs "-q", cs "--silent"], dest := "quiet", nargs := .zero, kind := .const true, dflt := .bool false, help := none }, { dest := "filenames", nargs := .star, help := none }] } pycBody
/-- `-` is a file name like any other. -/
def pycNoStdin : PycFn := pycWith pycParser fun W q l => foldX (fun _ name => compileOne W q name) () l
/-- The next file is compiled after one that failed. -/
def pycGoOn : PycFn := pycWith pycParser fun W q l => foldX (fun _ name => tryX (compileOne W q name) fun _ => some (pure ())) () l
/-- The result has a name whatever the tag of the cache. -/
def pycNamed : PycFn := pycWith pycParser fun W q l => pycBody { W with truth := fun _ => pure false } q l
/-- The newline stays at the end of a name from standard input. -/
def pycNewline : PycFn := pycWith pycParser fun W q l => do
  let names ← if l = [[45]] then W.readlines else pure l
  foldX (fun _ name => compileOne W q name) () names
/-- The errors are printed under `--quiet` too. -/
def pycLoud : PycFn := pycWith pycParser fun W _ l => pycBody W false l

theorem pycSilent_wrong : ¬ PycIs @pycSilent := wrongPyc_of "t" ["--quiet", "bad"] (by decide +kernel)
theorem pycNoStdin_wrong : ¬ PycIs @pycNoStdin := wrongPyc_of "t" ["-"] (by decide +kernel)
theorem pycGoOn_wrong : ¬ PycIs @pycGoOn := wrongPyc_of "t" ["bad", "a"] (by decide +kernel)
theorem pycNamed_wrong : ¬ PycIs @pycNamed := wrongPyc_of "t" ["a"] (by decide +kernel)
theorem pycNewline_wrong : ¬ PycIs @pycNewline := wrongPyc_of "t" ["-"] (by decide +kernel)
theorem pycLoud_wrong : ¬ PycIs @pycLoud := wrongPyc_of "t" ["-q", "gone"] (by decide +kernel)

def PycLaw : Prop := PycIs @pycMain ∧ ∀ f : PycFn, PycIs f → ∀ (E σ O F : Type) (W : PycSys E σ O F) s, f W s = pycMain W s
theorem pycLaw_proven : PycLaw := ⟨pyc_is, fun _ h _ _ _ _ W s => pyc_unique h W s⟩

/-! ## pickletools -/

/-- What `pickletools._main` uses. `dis f out memo indent annotate` is the function of the module; `memo` is `None` or the one dict of the run. -/
structure PtSys (E σ O F : Type) extends CliSys E σ O F where
  /-- `{}`. -/
  newDict : XM E σ O
  /-- `open(path, 'w')`. -/
  openW : PStr → XM E σ O
  /-- `o is not sys.stdout`, which reads `sys.stdout` again. -/
  notStdout : O → XM E σ Bool
  /-- `template.format(name=name)`. -/
  format : PStr → PStr → XM E σ PStr
  /-- `o.write(text)`, `o.close()`. -/
  write : O → PStr → XM E σ Unit
  close : O → XM E σ Unit
  dis : O → O → Option O → Int → Int → XM E σ Unit

def ptParser : Parser F where
  acts := [helpAct,
    { dest := "pickle_file", nargs := .star, help := some (cs "the pickle file") },
    { opts := [cs "-o", cs "--output"], dest := "output", help := some (cs "the file where the output should be written") },
    { opts := [cs "-m", cs "--memo"], dest := "memo", nargs := .zero, kind := .const true, dflt := .bool false
      help := some (cs "preserve memo between disassemblies") },
    { opts := [cs "-l", cs "--indentlevel"], dest := "indentlevel", ty := .int, dflt := .int 4
      help := some (cs "the number of blanks by which to indent a new `MARK` level") },
    { opts := [cs "-a", cs "--annotate"], dest := "annotate", nargs := .zero, kind := .const true, dflt := .bool false
      help := some (cs "annotate each line with a short opcode description") },
    { opts := [cs "-p", cs "--preamble"], dest := "preamble", dflt := .str (cs "==> {name} <==")
      help := some (cs "if more than one pickle file is specified, print this before each disassembly") }]

/-- The body of the loop, :2914-2926. -/
def ptOne (W : PtSys E σ O F) (many : Bool) (preamble : PStr) (out : O) (memo : Option O) (indent annotate : Int) (arg : PStr) : XM E σ Unit := do
  if many then do
    let t ← W.format preamble (if arg = [45] then cs "<stdin>" else arg)
    W.write out (t ++ [10])
  if arg = [45] then do
    let i ← W.attr "stdin"
    let b ← W.get i "buffer"
    W.dis b out memo indent annotate
  else do
    let f ← W.openRb arg
    W.enter f
    finallyX (W.dis f out memo indent annotate) (W.exit f)

/-- `pickletools._main(args)`, Lib/pickletools.py:2888-2930. -/
def ptMain (W : PtSys E σ O F) (args : Option (List PStr)) : XM E σ Unit := do
  let ns ← parseFiles W.toCliSys ptParser "pickle_file" args
  let annotate : Int := if ns.bool "annotate" then 30 else 0
  let memo ← if ns.bool "memo" then do let d ← W.newDict; pure (some d) else pure none
  let out ← match ns.get "output" with
    | some (.str p) => W.openW p
    | _ => W.attr "stdout"
  let l := files ns "pickle_file"
  finallyX (foldX (fun _ arg => ptOne W (decide (1 < l.length)) (ns.str "preamble") out memo (ns.int "indentlevel") annotate arg) () l) do
    let b ← W.notStdout out
    if b then W.close out

abbrev PtFn := {E σ O F : Type} → PtSys E σ O F → Option (List PStr) → XM E σ Unit

/-- One file: the line in front of it, if there are several; then `dis` on `sys.stdin.buffer` for `-`, and else on the file, opened for bytes and
closed however `dis` ends. -/
def PickleThen (W : PtSys E σ O F) (several : Prop) (preamble : PStr) (out : O) (memo : Option O) (indent annotate : Int) (arg : PStr) (s : σ)
    (R : Out E σ Unit) (k : Unit → σ → Prop) : Prop :=
  let show_ (s : σ) : Prop :=
    (arg = cs "-" → Then (W.attr "stdin" s) R fun i s => Then (W.get i "buffer" s) R fun b s => Then (W.dis b out memo indent annotate s) R k) ∧
    (arg ≠ cs "-" → Then (W.openRb arg s) R fun f s => Then (W.enter f s) R fun _ s =>
      ∃ r s1, W.dis f out memo indent annotate s = (r, s1) ∧ Then (W.exit f s1) R fun _ s2 => Then (r, s2) R k)
  (several → ∃ name, (arg = cs "-" → name = cs "<stdin>") ∧ (arg ≠ cs "-" → name = arg) ∧
    Then (W.format preamble name s) R fun t s => Then (W.write out (t ++ cs "\n") s) R fun _ s => show_ s) ∧
  (¬ several → show_ s)

def PtIs (f : PtFn) : Prop :=
  ∀ (E σ O F : Type) (W : PtSys E σ O F) (args : Option (List PStr)) (s : σ), let R := f W args s
    FilesThen W.toCliSys ptParser "pickle_file" args s R fun ns s =>
      let l := files ns "pickle_file"
      let run (memo : Option O) (out : O) (s : σ) : Prop :=
        ∃ R1 : Out E σ Unit,
          (FoldThen (fun (_ : Unit) arg s k => PickleThen W (2 ≤ l.length) (ns.str "preamble") out memo (ns.int "indentlevel")
            (if ns.bool "annotate" = true then 30 else 0) arg s R1 k) () l s fun _ s => R1 = (.ok (), s)) ∧
          Then (W.notStdout out R1.2) R fun other s =>
            (other = true → Then (W.close out s) R fun _ s => R = (R1.1, s)) ∧ (other = false → R = (R1.1, s))
      let open_ (memo : Option O) (s : σ) : Prop :=
        (∀ p, ns.get "output" = some (.str p) → Then (W.openW p s) R fun out s => run memo out s) ∧
        ((∀ p, ns.get "output" ≠ some (.str p)) → Then (W.attr "stdout" s) R fun out s => run memo out s)
      (ns.bool "memo" = true → Then (W.newDict s) R fun d s => open_ (some d) s) ∧ (ns.bool "memo" = false → open_ none s)

theorem pickle_iff (W : PtSys E σ O F) (n : Nat) (preamble : PStr) (out : O) (memo : Option O) (indent annotate : Int) (arg : PStr) (s : σ)
    (R : Out E σ Unit) (k : Unit → σ → Prop) :
    PickleThen W (2 ≤ n) preamble out memo indent annotate arg s R k ↔ Then (ptOne W (decide (1 < n)) preamble out memo indent annotate arg s) R k := by
  have hd : cs "-" = [45] := rfl
  have hn : cs "\n" = [10] := rfl
  have body (s : σ) : ((arg = cs "-" → Then (W.attr "stdin" s) R fun i s => Then (W.get i "buffer" s) R fun b s => Then (W.dis b out memo indent annotate s) R k) ∧
    (arg ≠ cs "-" → Then (W.openRb arg s) R fun f s => Then (W.enter f s) R fun _ s =>
      ∃ r s1, W.dis f out memo indent annotate s = (r, s1) ∧ Then (W.exit f s1) R fun _ s2 => Then (r, s2) R k)) ↔
      Then ((if arg = [45] then do
          let i ← W.attr "stdin"
          let b ← W.get i "buffer"
          W.dis b out memo indent annotate
        else do
          let f ← W.openRb arg
          W.enter f
          finallyX (W.dis f out memo indent annotate) (W.exit f) : XM E σ Unit) s) R k := by
    rw [hd]
    by_cases h : arg = [45]
    · simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true, if_true, then_bind]
    · simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and, if_false, then_bind, then_finally]
      refine then_congr fun f s => then_congr fun _ s => ?_
      constructor
      · rintro ⟨r, s1, h1, h2⟩; rw [h1]; exact h2
      · exact fun h => ⟨_, _, rfl, h⟩
  unfold PickleThen ptOne
  simp only [body]
  by_cases h : 2 ≤ n
  · have h' : 1 < n := h
    simp only [h, h', decide_true, if_true, true_implies, not_true_eq_false, false_implies, and_true, then_bind, hn, hd]
    by_cases ha : arg = [45]
    · simp only [ha, true_implies, ne_eq, not_true_eq_false, false_implies, true_and, exists_eq_left, if_true, then_bind]
    · simp only [ha, true_implies, ne_eq, not_false_eq_true, false_implies, true_and, exists_eq_left, if_false, then_bind]
  · have h' : ¬ 1 < n := h
    simp only [h, h', decide_false, Bool.false_eq_true, if_false, false_implies, not_false_eq_true, true_implies, true_and, then_bind, then_pure]

theorem pt_iff (W : PtSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ Unit) :
    (FilesThen W.toCliSys ptParser "pickle_file" args s R fun ns s =>
      let l := files ns "pickle_file"
      let run (memo : Option O) (out : O) (s : σ) : Prop :=
        ∃ R1 : Out E σ Unit,
          (FoldThen (fun (_ : Unit) arg s k => PickleThen W (2 ≤ l.length) (ns.str "preamble") out memo (ns.int "indentlevel")
            (if ns.bool "annotate" = true then 30 else 0) arg s R1 k) () l s fun _ s => R1 = (.ok (), s)) ∧
          Then (W.notStdout out R1.2) R fun other s =>
            (other = true → Then (W.close out s) R fun _ s => R = (R1.1, s)) ∧ (other = false → R = (R1.1, s))
      let open_ (memo : Option O) (s : σ) : Prop :=
        (∀ p, ns.get "output" = some (.str p) → Then (W.openW p s) R fun out s => run memo out s) ∧
        ((∀ p, ns.get "output" ≠ some (.str p)) → Then (W.attr "stdout" s) R fun out s => run memo out s)
      (ns.bool "memo" = true → Then (W.newDict s) R fun d s => open_ (some d) s) ∧ (ns.bool "memo" = false → open_ none s)) ↔
      R = ptMain W args s := by
  rw [← then_last (ptMain W args s) R, files_iff]
  simp only [ptMain, then_bind]
  refine then_congr fun ns s => ?_
  have run (memo : Option O) (out : O) (s : σ) :
      (∃ R1 : Out E σ Unit,
          (FoldThen (fun (_ : Unit) arg s k => PickleThen W (2 ≤ (files ns "pickle_file").length) (ns.str "preamble") out memo (ns.int "indentlevel")
            (if ns.bool "annotate" = true then 30 else 0) arg s R1 k) () (files ns "pickle_file") s fun _ s => R1 = (.ok (), s)) ∧
          Then (W.notStdout out R1.2) R fun other s =>
            (other = true → Then (W.close out s) R fun _ s => R = (R1.1, s)) ∧ (other = false → R = (R1.1, s))) ↔
      Then (finallyX (foldX (fun _ arg => ptOne W (decide (1 < (files ns "pickle_file").length)) (ns.str "preamble") out memo (ns.int "indentlevel")
          (if ns.bool "annotate" = true then 30 else 0) arg) () (files ns "pickle_file"))
        (do let b ← W.notStdout out; if b then W.close out) s) R fun a s => R = (.ok a, s) := by
    rw [then_last, ← finally_ex (P := fun R1 => FoldThen (fun (_ : Unit) arg s k => PickleThen W (2 ≤ (files ns "pickle_file").length) (ns.str "preamble") out memo (ns.int "indentlevel")
            (if ns.bool "annotate" = true then 30 else 0) arg s R1 k) () (files ns "pickle_file") s fun _ s => R1 = (.ok (), s))
        (fun R1 => by rw [fold_iff (R := R1) (fun b x s k => pickle_iff W _ _ out memo _ _ x s R1 k)]; exact then_last _ _)]
    refine exists_congr fun R1 => and_congr Iff.rfl ?_
    rw [then_bind]
    refine then_congr fun b s => ?_
    cases b with
    | true => simp
    | false => simp [then_pure]
  simp only [run]
  cases hm : ns.bool "memo" with
  | true =>
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true, if_true, then_bind, then_pure]
    refine then_congr fun d s => ?_
    rcases ho : ns.get "output" with _ | v
    · simp [then_bind, then_pure]
    · cases v <;> simp [then_bind, then_pure]
  | false =>
    simp only [true_implies, Bool.false_eq_true, false_implies, true_and, if_false, then_pure]
    rcases ho : ns.get "output" with _ | v
    · simp [then_bind, then_pure]
    · cases v <;> simp [then_bind, then_pure]

theorem pt_is : PtIs @ptMain := fun _ _ _ _ W args s => (pt_iff W args s _).2 rfl
theorem pt_unique {f : PtFn} (h : PtIs f) (W : PtSys E σ O F) (args : Option (List PStr)) (s : σ) : f W args s = ptMain W args s :=
  (pt_iff W args s _).1 (h E σ O F W args s)

/-! ### Wrong functions -/

/-- `Demo.cli`: every operation writes a line, `bad` cannot be read by `dis`. -/
def ptDemo : PtSys Int Demo.Log PStr Nat where
  toCliSys := Demo.cli [cs "prog", cs "x"]
  newDict := pure (cs "dict")
  openW p := Demo.logX (cs "openW " ++ p) p
  notStdout o := pure (o ≠ cs "stdout")
  format t n := pure (t ++ n)
  write o t := Demo.logX (o ++ cs " <- " ++ t) ()
  close o := Demo.logX (cs "close " ++ o) ()
  dis f o m i a := fun s => (if f = cs "bad" then .error 101 else .ok (), s ++ [cs "dis " ++ f ++ o ++ m.getD [] ++ cs (toString i) ++ cs (toString a)])

def runPt (f : PtFn) (args : List String) : Out Int Demo.Log Unit := f ptDemo (some (args.map cs)) []
theorem wrongPt_of {f : PtFn} (args : List String) (h : runPt f args ≠ runPt @ptMain args) : ¬ PtIs f := fun hf => h (pt_unique hf _ _ _)

/-- `_main` with a change to the action of `d`. -/
def ptChange (d : String) (g : {F : Type} → Act F → Act F) : PtFn := fun {E σ O F} W args => do
  let P : Parser F := { acts := (ptParser : Parser F).acts.map fun a => if a.dest = d then g a else a }
  match (parsePlus W.toEnv P "pickle_file" (args.getD [])) with
  | .ok ns =>
    let out ← match ns.get "output" with
      | some (.str p) => W.openW p
      | _ => W.attr "stdout"
    let l := files ns "pickle_file"
    let memo ← if ns.bool "memo" then do let d ← W.newDict; pure (some d) else pure none
    finallyX (foldX (fun _ arg => ptOne W (decide (1 < l.length)) (ns.str "preamble") out memo (ns.int "indentlevel") (if ns.bool "annotate" then 30 else 0) arg) () l) do
      let b ← W.notStdout out
      if b then W.close out
  | .error _ => raise (W.sysExit 2)

/-- No `-a`. -/
def ptNoAnnotate : PtFn := ptChange "annotate" fun a => { a with opts := [cs "--annotate"] }
/-- `-o` without a value. -/
def ptOutFlag : PtFn := ptChange "output" fun a => { a with nargs := .zero, kind := .const true }
/-- `--indentlevel` is 0 by default. -/
def ptIndent : PtFn := ptChange "indentlevel" fun a => { a with dflt := .int 0 }
/-- The file of `-o` stays open when `dis` fails. -/
def ptNoClose : PtFn := fun W args => do
  let ns ← parseFiles W.toCliSys ptParser "pickle_file" args
  let memo ← if ns.bool "memo" then do let d ← W.newDict; pure (some d) else pure none
  let out ← match ns.get "output" with
    | some (.str p) => W.openW p
    | _ => W.attr "stdout"
  let l := files ns "pickle_file"
  foldX (fun _ arg => ptOne W (decide (1 < l.length)) (ns.str "preamble") out memo (ns.int "indentlevel") (if ns.bool "annotate" then 30 else 0) arg) () l
  let b ← W.notStdout out
  if b then W.close out
/-- The line in front of a file is written for one file too. -/
def ptAlways : PtFn := fun W args => do
  let ns ← parseFiles W.toCliSys ptParser "pickle_file" args
  let out ← match ns.get "output" with
    | some (.str p) => W.openW p
    | _ => W.attr "stdout"
  foldX (fun _ arg => ptOne W true (ns.str "preamble") out none (ns.int "indentlevel") 0 arg) () (files ns "pickle_file")

theorem ptNoAnnotate_wrong : ¬ PtIs @ptNoAnnotate := wrongPt_of ["-a", "f"] (by decide +kernel)
theorem ptOutFlag_wrong : ¬ PtIs @ptOutFlag := wrongPt_of ["-o", "f", "g"] (by decide +kernel)
theorem ptIndent_wrong : ¬ PtIs @ptIndent := wrongPt_of ["f"] (by decide +kernel)
theorem ptNoClose_wrong : ¬ PtIs @ptNoClose := wrongPt_of ["-o", "f", "bad"] (by decide +kernel)
theorem ptAlways_wrong : ¬ PtIs @ptAlways := wrongPt_of ["f"] (by decide +kernel)

def PtLaw : Prop := PtIs @ptMain ∧ ∀ f : PtFn, PtIs f → ∀ (E σ O F : Type) (W : PtSys E σ O F) args s, f W args s = ptMain W args s
theorem ptLaw_proven : PtLaw := ⟨pt_is, fun _ h _ _ _ _ W args s => pt_unique h W args s⟩

end PyLean.CoreLibs.Cli.Files
