import PyLean.TextLibs.Base64Main
import PyLean.TextLibs.MainDemo

/-!
`main()` of Lib/quopri.py:188-230, `python -m quopri`, over an arbitrary world, in the manner of Base64Main.lean: `encode` and
`decode` are the bodies of QuopriEff.lean on the files, which are any objects.

Limits: those of Base64Main.lean; `a2b_qp` and `b2a_qp` do not change while `main` runs.
-/

namespace PyLean.TextLibs.QuopriMain

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (getopt Opts)
open PyLean.TextLibs.Base64 (Val)
open PyLean.TextLibs.Quopri.Any (QWorld QFiles encodeE decodeE)
open PyLean.TextLibs.Base64Main (ofEM)

/-- What `main` uses: `sys` and the files, the operations of `quopri`, what an input and an output do, whether `binascii` has
`a2b_qp` and `b2a_qp`, and a bound for the loops. -/
structure QSys (σ : Type) extends Sys PyExc σ Val where
  Q : QWorld σ
  files : Val → Val → QFiles σ
  a2b : Bool
  b2a : Bool
  fuel : Nat

variable {σ : Type}

/-- `decode(fp, out)` or `encode(fp, out, tabs)`. -/
def func (W : QSys σ) (deco tabs : Bool) (i o : Val) : XM PyExc σ Unit :=
  if deco then ofEM (decodeE W.Q (W.files i o) W.a2b W.fuel none)
  else ofEM (encodeE W.Q (W.files i o) W.b2a W.fuel (.bool tabs) none)

/-- `sys.stdout = sys.stderr`, the lines, `sys.exit(2)`: Lib/quopri.py:194-199 and :205-208. -/
def refuse (W : QSys σ) (lines : List PStr) : XM PyExc σ Unit := do
  let e ← W.attr "stderr"
  W.setStdout e
  foldX (fun _ l => W.print (W.str l)) () lines
  raise (W.sysExit 2)

def usageLines : List PStr := [cs "usage: quopri [-t | -d] [file] ...", cs "-t: quote tabs", cs "-d: decode; default encode"]

/-- Lib/quopri.py:217-220. -/
def cantOpen (W : QSys σ) (file : PStr) (msg : PyExc) : XM PyExc σ (Option Val) := do
  let e ← W.attr "stderr"
  let w ← W.get e "write"
  let m ← W.excText msg
  W.call w (file ++ cs ": can't open (" ++ m ++ cs ")\n")
  return none

/-- A pass of the loop over the files, Lib/quopri.py:211-228: the new `sts`. -/
def oneFile (W : QSys σ) (deco tabs : Bool) (sts : Int) (file : PStr) : XM PyExc σ Int := do
  let fp ← if file = [45] then (do let i ← W.attr "stdin"; let b ← W.get i "buffer"; return some b)
    else tryX (do let f ← W.openRb file; return some f) fun e => if W.isA "OSError" e then some (cantOpen W file e) else none
  match fp with
  | none => return 1
  | some fp =>
    finallyX (do let o ← W.attr "stdout"; let o ← W.get o "buffer"; func W deco tabs fp o)
      (if file ≠ [45] then (do let _ ← W.meth fp "close"; return ()) else pure ())
    return sts

/-- `main()`, Lib/quopri.py:188-230. -/
def main (W : QSys σ) : XM PyExc σ Unit := do
  let argv ← W.argv
  match getopt (argv.drop 1) (cs "td") with
  | .error msg => refuse W (msg :: usageLines)
  | .ok (opts, args) =>
    let tabs := opts.any (·.1 = cs "-t")
    let deco := opts.any (·.1 = cs "-d")
    if tabs ∧ deco then refuse W [cs "-t and -d are mutually exclusive"]
    else
      let sts ← foldX (oneFile W deco tabs) 0 (if args = [] then [[45]] else args)
      if sts ≠ 0 then raise (W.sysExit sts) else return ()

/-! ### The statement -/

def RefuseThen (W : QSys σ) (lines : List PStr) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.attr "stderr" s) R fun e s =>
  Then (W.setStdout e s) R fun _ s =>
  FoldThen (fun _ l s k => Then (W.print (W.str l) s) R k) () lines s fun _ s => R = (.error (W.sysExit 2), s)

/-- What is done with an input `fp`, `R1`, then `last`, whatever `R1` is; only a success of both goes on. -/
def UseThen (W : QSys σ) (deco tabs : Bool) (fp : Val) (last : XM PyExc σ Unit) (s : σ) (R : Out PyExc σ Unit) (k : σ → Prop) : Prop :=
  ∃ R1 : Out PyExc σ Unit,
    (Then (W.attr "stdout" s) R1 fun o s => Then (W.get o "buffer" s) R1 fun o s => R1 = func W deco tabs fp o s) ∧
    Then (last R1.2) R fun _ s => Then (R1.1, s) R fun _ s => k s

/-- One file, with the `sts` so far. `-` is standard input, which stays open. A file that cannot be opened, for any `OSError`, is
named on `sys.stderr`, and the loop goes on with `sts = 1`; another exception of `open` ends `main`. -/
def FileThen (W : QSys σ) (deco tabs : Bool) (R : Out PyExc σ Unit) (sts : Int) (file : PStr) (s : σ) (k : Int → σ → Prop) : Prop :=
  (file = [45] → Then (W.attr "stdin" s) R fun i s => Then (W.get i "buffer" s) R fun b s =>
    UseThen W deco tabs b (pure ()) s R (k sts)) ∧
  (file ≠ [45] → Tries (W.openRb file s)
    (fun f s => UseThen W deco tabs f (do let _ ← W.meth f "close"; return ()) s R (k sts))
    fun e s =>
      (W.isA "OSError" e = false → R = (.error e, s)) ∧
      (W.isA "OSError" e = true →
        Then (W.attr "stderr" s) R fun o s => Then (W.get o "write" s) R fun w s => Then (W.excText e s) R fun m s =>
        Then (W.call w (file ++ cs ": can't open (" ++ m ++ cs ")\n") s) R fun _ s => k 1 s))

/-- `R` is the outcome of `main()`. -/
def MainThen (W : QSys σ) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.argv s) R fun argv s =>
    (∀ msg, getopt (argv.drop 1) (cs "td") = .error msg → RefuseThen W (msg :: usageLines) s R) ∧
    ∀ opts args, getopt (argv.drop 1) (cs "td") = .ok (opts, args) → ∀ tabs deco : Bool,
      (tabs = true ↔ ∃ p ∈ opts, p.1 = cs "-t") → (deco = true ↔ ∃ p ∈ opts, p.1 = cs "-d") →
      (tabs = true ∧ deco = true → RefuseThen W [cs "-t and -d are mutually exclusive"] s R) ∧
      (¬ (tabs = true ∧ deco = true) →
        FoldThen (FileThen W deco tabs R) 0 (if args = [] then [[45]] else args) s fun sts s =>
          (sts = 0 → R = (.ok (), s)) ∧ (sts ≠ 0 → R = (.error (W.sysExit sts), s)))

abbrev MainFn := {σ : Type} → QSys σ → XM PyExc σ Unit
def MainIs (f : MainFn) : Prop := ∀ (σ : Type) (W : QSys σ) (s : σ), MainThen W s (f W s)

theorem refuse_iff (W : QSys σ) (lines : List PStr) (s : σ) (R : Out PyExc σ Unit) : RefuseThen W lines s R ↔ R = refuse W lines s := by
  rw [← then_last (refuse W lines s) R]
  simp only [RefuseThen, refuse, then_bind, then_raise]
  exact then_congr fun _ s => then_congr fun _ s => fold_iff (fun _ _ _ _ => Iff.rfl) _ _ _ _

theorem use_iff (W : QSys σ) (deco tabs : Bool) (fp : Val) (last : XM PyExc σ Unit) (s : σ) (R : Out PyExc σ Unit) (k : σ → Prop) :
    UseThen W deco tabs fp last s R k ↔
      Then (finallyX (do let o ← W.attr "stdout"; let o ← W.get o "buffer"; func W deco tabs fp o) last s) R fun _ s => k s := by
  rw [then_finally]
  have h : ∀ R1 : Out PyExc σ Unit, (Then (W.attr "stdout" s) R1 fun o s => Then (W.get o "buffer" s) R1 fun o s =>
      R1 = func W deco tabs fp o s) ↔ R1 = (do let o ← W.attr "stdout"; let o ← W.get o "buffer"; func W deco tabs fp o : XM PyExc σ Unit) s := by
    intro R1
    rw [← then_last ((do let o ← W.attr "stdout"; let o ← W.get o "buffer"; func W deco tabs fp o : XM PyExc σ Unit) s) R1]
    simp only [then_bind]
    simp only [then_last]
  unfold UseThen
  constructor
  · rintro ⟨R1, h1, h2⟩; rw [h R1] at h1; subst h1; exact h2
  · exact fun h2 => ⟨_, (h _).2 rfl, h2⟩

theorem oneFile_iff (W : QSys σ) (deco tabs : Bool) (R : Out PyExc σ Unit) (sts : Int) (file : PStr) (s : σ) (k : Int → σ → Prop) :
    FileThen W deco tabs R sts file s k ↔ Then (oneFile W deco tabs sts file s) R k := by
  unfold FileThen oneFile
  by_cases hf : file = [45]
  · simp only [hf, forall_const, ne_eq, not_true_eq_false, false_implies, and_true, ite_true, ite_false, then_bind, then_pure, use_iff]
  · simp only [hf, false_implies, ne_eq, not_false_eq_true, forall_const, true_and, ite_false, ite_true, then_bind, then_try, then_pure, use_iff]
    rw [tries_map]
    refine tries_congr (fun f s => by simp only [then_bind, then_pure]) fun e s => ?_
    cases h : W.isA "OSError" e with
    | false => simp
    | true => simp only [Bool.true_eq_false, false_implies, true_and, forall_const, ite_true, cantOpen, then_bind, then_pure]

theorem any_opt (opts : Opts) (o : PStr) (b : Bool) : (b = true ↔ ∃ p ∈ opts, p.1 = o) ↔ b = opts.any (·.1 = o) := by
  cases b <;> cases h : opts.any (·.1 = o) <;> simp_all <;> exact fun x hx => h _ _ hx rfl

theorem main_iff (W : QSys σ) (s : σ) (R : Out PyExc σ Unit) : MainThen W s R ↔ R = main W s := by
  rw [← then_last (main W s) R]
  unfold MainThen main
  rw [then_bind]
  refine then_congr fun argv s => ?_
  cases hg : getopt (argv.drop 1) (cs "td") with
  | error msg =>
    simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true, refuse_iff, then_last]
  | ok p =>
    obtain ⟨opts, args⟩ := p
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, Prod.mk.injEq, any_opt, refuse_iff]
    generalize ht : opts.any (·.1 = cs "-t") = tabs
    generalize hd : opts.any (·.1 = cs "-d") = deco
    have e : ∀ P : List PStr → Bool → Bool → Prop,
        (∀ opts' args', opts = opts' ∧ args = args' → ∀ t d : Bool, t = opts'.any (·.1 = cs "-t") → d = opts'.any (·.1 = cs "-d") →
          P args' t d) ↔ P args tabs deco := by
      intro P
      constructor
      · exact fun h => h opts args ⟨rfl, rfl⟩ _ _ ht.symm hd.symm
      · rintro h _ _ ⟨rfl, rfl⟩ _ _ rfl rfl; rw [ht, hd]; exact h
    rw [e fun args t d => _]
    by_cases hb : tabs = true ∧ deco = true
    · simp only [hb.1, hb.2, and_self, forall_const, not_true_eq_false, false_implies, and_true, ite_true, then_last]
    · simp only [hb, false_implies, not_false_eq_true, forall_const, true_and, ite_false, then_bind]
      rw [fold_iff fun b x s k => oneFile_iff W deco tabs R b x s k]
      refine then_congr fun sts s => ?_
      by_cases h0 : sts = 0
      · simp only [h0, forall_const, ne_eq, not_true_eq_false, false_implies, and_true, ite_false, then_pure]
      · simp only [h0, false_implies, ne_eq, not_false_eq_true, forall_const, true_and, ite_true, then_raise]

theorem main_is : MainIs @main := fun _ W s => (main_iff W s _).2 rfl
theorem main_unique {f : MainFn} (h : MainIs f) (W : QSys σ) (s : σ) : f W s = main W s := (main_iff W s _).1 (h σ W s)

/-! ### Wrong functions -/

/-- `main` with other parts. -/
def mainWith (both : {σ : Type} → QSys σ → Option (XM PyExc σ Unit)) (dflt : List PStr)
    (one : {σ : Type} → QSys σ → Bool → Bool → Int → PStr → XM PyExc σ Int) : MainFn := fun W => do
  let argv ← W.argv
  match getopt (argv.drop 1) (cs "td") with
  | .error msg => refuse W (msg :: usageLines)
  | .ok (opts, args) =>
    let tabs := opts.any (·.1 = cs "-t")
    let deco := opts.any (·.1 = cs "-d")
    match (if tabs ∧ deco then both W else none) with
    | some r => r
    | none =>
      let sts ← foldX (one W deco tabs) 0 (if args = [] then dflt else args)
      if sts ≠ 0 then raise (W.sysExit sts) else return ()

def refuseBoth (W : QSys σ) : Option (XM PyExc σ Unit) := some (refuse W [cs "-t and -d are mutually exclusive"])

/-- `-t -d` decodes. -/
def bothDecodes : MainFn := mainWith (fun _ => none) [[45]] oneFile
/-- Without files nothing is read. -/
def noDefault : MainFn := mainWith refuseBoth [] oneFile
/-- A later file that can be opened sets the exit code back. -/
def lastCounts : MainFn := mainWith refuseBoth [[45]] fun W d t _ f => oneFile W d t 0 f
/-- The exit code counts the files. -/
def countsFiles : MainFn := mainWith refuseBoth [[45]] fun W d t n f => do
  let r ← oneFile W d t 0 f
  return n + r
/-- Every exception of `open` is reported. -/
def catchAll : MainFn := mainWith refuseBoth [[45]] fun W d t n f => oneFile { W with isA := fun _ e => e ≠ W.out, out_isA := by simp } d t n f
/-- `-t` does nothing. -/
def ignoresTabs : MainFn := mainWith refuseBoth [[45]] fun W d _ n f => oneFile W d false n f

open MainDemo in
def world (argv : List String) (fails : List (String × PyExc)) : QSys DS where
  toSys := sysD argv fails
  Q := worldD
  files := filesD
  a2b := true
  b2a := true
  fuel := 3

theorem wrong_of {f : MainFn} (argv : List String) (fails : List (String × PyExc))
    (h : f (world argv fails) MainDemo.start ≠ main (world argv fails) MainDemo.start) : ¬ MainIs f := fun hf => h (main_unique hf _ _)

theorem bothDecodes_wrong : ¬ MainIs @bothDecodes := wrong_of ["q", "-td"] [] (by decide +kernel)
theorem noDefault_wrong : ¬ MainIs @noDefault := wrong_of ["q"] [] (by decide +kernel)
theorem lastCounts_wrong : ¬ MainIs @lastCounts := wrong_of ["q", "x", "f"] [("x", .named "OSError" "no")] (by decide +kernel)
theorem countsFiles_wrong : ¬ MainIs @countsFiles :=
  wrong_of ["q", "x", "y"] [("x", .named "OSError" "no"), ("y", .named "OSError" "no")] (by decide +kernel)
theorem catchAll_wrong : ¬ MainIs @catchAll := wrong_of ["q", "x"] [("x", .valueError "embedded null byte")] (by decide +kernel)
theorem ignoresTabs_wrong : ¬ MainIs @ignoresTabs := wrong_of ["q", "-t"] [] (by decide +kernel)

/-- The entry: the outcome for every world and state; no other function has it; and what `getopt` gives for each command line. -/
def MainLaw : Prop :=
  MainIs @main ∧ (∀ f : MainFn, MainIs f → ∀ (σ : Type) (W : QSys σ) (s : σ), f W s = main W s) ∧
  CoreLibs.Cli.Getopt.GetoptIs getopt ∧ ∀ args, CoreLibs.Cli.Getopt.Cases (cs "td") args

theorem mainLaw_proven : MainLaw :=
  ⟨main_is, fun _ h _ W s => main_unique h W s, CoreLibs.Cli.Getopt.getopt_is, CoreLibs.Cli.Getopt.getopt_cases _⟩

def MainWrong : Prop :=
  ¬ MainIs @bothDecodes ∧ ¬ MainIs @noDefault ∧ ¬ MainIs @lastCounts ∧ ¬ MainIs @countsFiles ∧ ¬ MainIs @catchAll ∧
  ¬ MainIs @ignoresTabs

theorem mainWrong_proven : MainWrong :=
  ⟨bothDecodes_wrong, noDefault_wrong, lastCounts_wrong, countsFiles_wrong, catchAll_wrong, ignoresTabs_wrong⟩

end PyLean.TextLibs.QuopriMain
