import PyLean.CoreLibs.Cli.ArgparseLaws
import PyLean.CoreLibs.Cli.Demo

/-!
`_main(args)` of Lib/tokenize.py:559-615, `python -m tokenize`, over an arbitrary world: `sys`, the file, the tokenizers and the
lines of `_format_tokens` are operations that can raise, change anything and answer differently each time.

Limits: `import argparse` does not fail; `args` is `None` or a list of exact `str`; `err.args` is a tuple whose items are asked for one
by one; `__exit__` of an open file gives a false value.
-/

namespace PyLean.PyGrammar.TokMain

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

/-- What `_main` uses besides `sys` and the parser. -/
structure TSys (E σ O F : Type) extends CliSys E σ O F where
  /-- `list(tokenize(readline))`. -/
  tokenize : O → XM E σ O
  /-- `_generate_tokens_from_c_tokenizer(readline, extra_tokens=True)`. -/
  cTokens : O → XM E σ O
  /-- `iter(_format_tokens(tokens, color=True, exact=exact))`, and its next line, `none` at the end. -/
  lines : O → Bool → XM E σ O
  next : O → XM E σ (Option O)
  /-- `o[1:3]`, and `a, b = o`. -/
  slice13 : O → XM E σ O
  pair : O → XM E σ (O × O)
  fuel : Nat

variable {E σ O F α : Type}

/-- The parser, Lib/tokenize.py:578-583. -/
def tokParser : Parser F where
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help
      help := some (cs "show this help message and exit") },
    { dest := "filename", nargs := .opt, metavar := some (cs "filename.py")
      help := some (cs "the file to tokenize; defaults to `stdin`") },
    { opts := [cs "-e", cs "--exact"], dest := "exact", nargs := .zero, kind := .const true, dflt := .bool false, const := .bool true
      help := some (cs "display token names using the exact type") }]

/-- `perror`, :563-565: `sys.stderr.write` is looked up for each of the two calls. -/
def perror (W : TSys E σ O F) (message : PStr) : XM E σ Unit := do
  let e ← W.attr "stderr"
  let w ← W.get e "write"
  W.call w message
  let e ← W.attr "stderr"
  let w ← W.get e "write"
  W.call w [10]

/-- `error(message, filename, (line, column))`, :567-575. -/
def errorAt (W : TSys E σ O F) (message : O) (file : PStr) (line column : O) : XM E σ Unit := do
  let l ← W.decimal line
  let c ← W.decimal column
  let m ← W.text message
  perror W (file ++ [58] ++ l ++ [58] ++ c ++ cs ": error: " ++ m)
  raise (W.sysExit 1)

/-- The name in the messages. -/
def nameOf (file : PStr) : PStr := if file = [] then cs "<stdin>" else file

/-- The `try` block, :586-600. -/
def tokBody (W : TSys E σ O F) (file : PStr) (exact : Bool) : XM E σ Unit := do
  let tokens ← if file ≠ [] then do
      let f ← W.openRb file
      W.enter f
      finallyX (do let r ← W.get f "readline"; W.tokenize r) (W.exit f)
    else do
      let i ← W.attr "stdin"
      let r ← W.get i "readline"
      W.cTokens r
  let it ← W.lines tokens exact
  iterX (W.next it) W.print W.out W.fuel

/-- The `except` clauses, :601-615, in their order. -/
def handler (W : TSys E σ O F) (file : PStr) (err : E) : Option (XM E σ Unit) :=
  if W.isA "IndentationError" err then some do
    let p ← W.excArg err 1
    let p ← W.slice13 p
    let (line, column) ← W.pair p
    let m ← W.excArg err 0
    errorAt W m (nameOf file) line column
  else if W.isA "TokenError" err then some do
    let p ← W.excArg err 1
    let (line, column) ← W.pair p
    let m ← W.excArg err 0
    errorAt W m (nameOf file) line column
  else if W.isA "SyntaxError" err then some do
    let m ← W.excText err
    perror W (nameOf file ++ cs ": error: " ++ m)
    raise (W.sysExit 1)
  else if W.isA "OSError" err then some do
    let m ← W.excText err
    perror W (cs "error: " ++ m)
    raise (W.sysExit 1)
  else if W.isA "KeyboardInterrupt" err then some (W.print (W.str (cs "interrupted\n")))
  else if W.isA "Exception" err then some do
    let m ← W.excText err
    perror W (cs "unexpected error: " ++ m)
    raise err
  else none

/-- `_main(args)`, Lib/tokenize.py:559-615. -/
def main (W : TSys E σ O F) (args : Option (List PStr)) : XM E σ Unit := do
  let ns ← parseArgs W.toCliSys tokParser args
  tryX (tokBody W (ns.str "filename") (ns.bool "exact")) (handler W (ns.str "filename"))

/-! ### The statement -/

/-- The two writes of a message, each to the `sys.stderr` of that moment. -/
def PerrorThen (W : TSys E σ O F) (m : PStr) (s : σ) (R : Out E σ Unit) (k : σ → Prop) : Prop :=
  Then (W.attr "stderr" s) R fun e s => Then (W.get e "write" s) R fun w s => Then (W.call w m s) R fun _ s =>
  Then (W.attr "stderr" s) R fun e s => Then (W.get e "write" s) R fun w s => Then (W.call w [10] s) R fun _ s => k s

/-- `file:line:column: error: message` on `sys.stderr`, and exit code 1; `p` is the pair of line and column. -/
def PlaceThen (W : TSys E σ O F) (file : PStr) (err : E) (p : O) (s : σ) (R : Out E σ Unit) : Prop :=
  Then (W.pair p s) R fun p s => Then (W.excArg err 0 s) R fun m s =>
  Then (W.decimal p.1 s) R fun l s => Then (W.decimal p.2 s) R fun c s => Then (W.text m s) R fun m s =>
  PerrorThen W (file ++ [58] ++ l ++ [58] ++ c ++ cs ": error: " ++ m) s R fun s => R = (.error (W.sysExit 1), s)

/-- An exception of the `try` block. The first class that fits decides; one that is none of them goes on. -/
def ErrThen (W : TSys E σ O F) (file : PStr) (R : Out E σ Unit) (err : E) (s : σ) : Prop :=
  if W.isA "IndentationError" err then Then (W.excArg err 1 s) R fun p s => Then (W.slice13 p s) R fun p s => PlaceThen W file err p s R
  else if W.isA "TokenError" err then Then (W.excArg err 1 s) R fun p s => PlaceThen W file err p s R
  else if W.isA "SyntaxError" err then Then (W.excText err s) R fun m s =>
    PerrorThen W (file ++ cs ": error: " ++ m) s R fun s => R = (.error (W.sysExit 1), s)
  else if W.isA "OSError" err then Then (W.excText err s) R fun m s =>
    PerrorThen W (cs "error: " ++ m) s R fun s => R = (.error (W.sysExit 1), s)
  else if W.isA "KeyboardInterrupt" err then R = W.print (W.str (cs "interrupted\n")) s
  else if W.isA "Exception" err then Then (W.excText err s) R fun m s =>
    PerrorThen W (cs "unexpected error: " ++ m) s R fun s => R = (.error err, s)
  else R = (.error err, s)

/-- `T` is the outcome of the `try` block: with a file its tokens are all made before the first line is printed, and it is closed
whatever happens; without one the tokens come from standard input, while the lines are printed one by one. -/
def TryIs (W : TSys E σ O F) (file : PStr) (exact : Bool) (s : σ) (T : Out E σ Unit) : Prop :=
  let print : O → σ → Prop := fun tokens s =>
    Then (W.lines tokens exact s) T fun it s => IterThen (W.next it) W.print W.out T (fun s => T = (.ok (), s)) W.fuel s
  (file ≠ [] →
    Then (W.openRb file s) T fun f s => Then (W.enter f s) T fun _ s =>
    ∃ R1 : Out E σ O, (Then (W.get f "readline" s) R1 fun r s => R1 = W.tokenize r s) ∧
      Then (W.exit f R1.2) T fun _ s => Then (R1.1, s) T print) ∧
  (file = [] → Then (W.attr "stdin" s) T fun i s => Then (W.get i "readline" s) T fun r s => Then (W.cTokens r s) T print)

/-- `R` is the outcome of `_main(args)`. -/
def MainThen (W : TSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ Unit) : Prop :=
  ParseThen W.toCliSys tokParser args s R fun ns s =>
    ∃ T : Out E σ Unit, TryIs W (ns.str "filename") (ns.bool "exact") s T ∧
      Tries T (fun _ s => R = (.ok (), s)) (ErrThen W (nameOf (ns.str "filename")) R)

abbrev MainFn := {E σ O F : Type} → TSys E σ O F → Option (List PStr) → XM E σ Unit
def MainIs (f : MainFn) : Prop := ∀ (E σ O F : Type) (W : TSys E σ O F) args (s : σ), MainThen W args s (f W args s)

theorem perror_iff (W : TSys E σ O F) (m : PStr) (s : σ) (R : Out E σ Unit) (k : σ → Prop) :
    PerrorThen W m s R k ↔ Then (perror W m s) R fun _ s => k s := by
  simp only [PerrorThen, perror, then_bind]

theorem err_iff (W : TSys E σ O F) (file : PStr) (err : E) (s : σ) (R : Out E σ Unit) :
    ErrThen W (nameOf file) R err s ↔ match handler W file err with
      | some c => Then (c s) R fun _ s => R = (.ok (), s)
      | none => R = (.error err, s) := by
  unfold ErrThen handler
  split
  · simp only [PlaceThen, errorAt, then_bind, then_raise, perror_iff]
  split
  · simp only [PlaceThen, errorAt, then_bind, then_raise, perror_iff]
  split
  · simp only [then_bind, then_raise, perror_iff]
  split
  · simp only [then_bind, then_raise, perror_iff]
  split
  · exact (then_last _ _).symm
  split
  · simp only [then_bind, then_raise, perror_iff]
  · rfl

theorem try_iff (W : TSys E σ O F) (file : PStr) (exact : Bool) (s : σ) (T : Out E σ Unit) :
    TryIs W file exact s T ↔ T = tokBody W file exact s := by
  rw [← then_last (tokBody W file exact s) T]
  have hp : ∀ tokens s, (Then (W.lines tokens exact s) T fun it s =>
      IterThen (W.next it) W.print W.out T (fun s => T = (.ok (), s)) W.fuel s) ↔
      Then ((do let it ← W.lines tokens exact; iterX (W.next it) W.print W.out W.fuel : XM E σ Unit) s) T fun _ s => T = (.ok (), s) := by
    intro tokens s; simp only [then_bind, iter_iff]
  unfold TryIs tokBody
  by_cases hf : file = []
  · simp only [hf, ne_eq, not_true_eq_false, false_implies, true_and, forall_const, ite_false, then_bind, hp]
  · simp only [hf, ne_eq, not_false_eq_true, forall_const, false_implies, and_true, ite_true, then_bind, hp]
    refine then_congr fun f s => then_congr fun _ s => ?_
    rw [then_finally]
    have h : ∀ R1 : Out E σ O, (Then (W.get f "readline" s) R1 fun r s => R1 = W.tokenize r s) ↔
        R1 = (do let r ← W.get f "readline"; W.tokenize r : XM E σ O) s := by
      intro R1
      rw [← then_last ((do let r ← W.get f "readline"; W.tokenize r : XM E σ O) s) R1]
      simp only [then_bind]
      simp only [then_last]
    constructor
    · rintro ⟨R1, h1, h2⟩; rw [h R1] at h1; subst h1; exact h2
    · exact fun h2 => ⟨_, (h _).2 rfl, h2⟩

theorem main_iff (W : TSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ Unit) :
    MainThen W args s R ↔ R = main W args s := by
  rw [← then_last (main W args s) R]
  unfold MainThen main
  rw [then_bind, parse_iff]
  refine then_congr fun ns s => ?_
  rw [then_try]
  simp only [try_iff, exists_eq_left]
  exact tries_congr (fun _ _ => Iff.rfl) fun e s => (err_iff W _ e s R).trans (by cases handler W (ns.str "filename") e <;> rfl)

theorem main_is : MainIs @main := fun _ _ _ _ W args s => (main_iff W args s _).2 rfl
theorem main_unique {f : MainFn} (h : MainIs f) (W : TSys E σ O F) (args : Option (List PStr)) (s : σ) : f W args s = main W args s :=
  (main_iff W args s _).1 (h E σ O F W args s)

/-! ### The command line -/

theorem tok_dash : (tokParser : Parser F).byOpt [45] = none := rfl

/-- What a command line without options means: no argument is standard input, one is the file, and more are refused. -/
def PlainLaw : Prop :=
  ∀ (F : Type) (V : Env F) (args : List PStr), (∀ s ∈ args, Plain s) →
    parse V tokParser args = match args with
      | [] => .ok [("filename", .none), ("exact", .bool false)]
      | [f] => .ok [("filename", .str f), ("exact", .bool false)]
      | _ :: rest => .error (.error (cs "unrecognized arguments: " ++ join [32] rest))

theorem plainLaw_proven : PlainLaw := by
  intro F V args h
  have := parse_plain V (tokParser : Parser F) tok_dash { dest := "filename", nargs := .opt, metavar := some (cs "filename.py")
                                                          help := some (cs "the file to tokenize; defaults to `stdin`") } rfl rfl args h
  dsimp only at this
  rw [this]
  match args with
  | [] => rfl
  | [f] => rfl
  | f :: g :: rest =>
    rw [ite_eq_left rfl, show min (f :: g :: rest).length 1 = 1 by simp only [List.length_cons]; omega]
    rfl

/-- `-e` before or after the file asks for the exact types. -/
def ExactLaw : Prop :=
  ∀ (F : Type) (V : Env F) (o f : PStr), (o = cs "-e" ∨ o = cs "--exact") → f.head? ≠ some 45 →
    parse V tokParser [o] = .ok [("filename", .none), ("exact", .bool true)] ∧
    parse V tokParser [o, f] = .ok [("filename", .str f), ("exact", .bool true)] ∧
    parse V tokParser [f, o] = .ok [("filename", .str f), ("exact", .bool true)]

theorem exactLaw_proven : ExactLaw := by
  intro F V o f ho hf
  have hp : parseOptional V (tokParser : Parser F) f = none := plain_positional V _ tok_dash (.inl hf)
  have hd : f ≠ [45, 45] := by rintro rfl; exact hf rfl
  let a : Act F := { opts := [cs "-e", cs "--exact"], dest := "exact", nargs := .zero, kind := .const true, dflt := .bool false
                     const := .bool true, help := some (cs "display token names using the exact type") }
  have c1 : classify V (tokParser : Parser F) [o] = [(o, .O [⟨some a, o, false, none⟩])] := by
    rcases ho with rfl | rfl <;> rfl
  have cf : ∀ l, classify V (tokParser : Parser F) (f :: l) = (f, .A) :: classify V tokParser l := by
    intro l; rw [classify, ite_eq_right hd, hp]; rfl
  have co : ∀ l, classify V (tokParser : Parser F) (o :: l) = (o, .O [⟨some a, o, false, none⟩]) :: classify V tokParser l := by
    intro l; rcases ho with rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold parse parse?; rw [c1]; rfl
  · unfold parse parse?; rw [co, cf]; rfl
  · unfold parse parse?; rw [cf, c1]; rfl

/-! ### Wrong functions -/

/-- `_main` with other parts. -/
def mainWith (P : {F : Type} → Parser F) (body : {E σ O F : Type} → TSys E σ O F → PStr → Bool → XM E σ Unit)
    (h : {E σ O F : Type} → TSys E σ O F → PStr → E → Option (XM E σ Unit)) : MainFn := fun W args => do
  let ns ← parseArgs W.toCliSys P args
  tryX (body W (ns.str "filename") (ns.bool "exact")) (h W (ns.str "filename"))

/-- An `OSError` names the file too. -/
def osNamesFile : MainFn := mainWith tokParser tokBody fun W file err =>
  if W.isA "OSError" err then some do
    let m ← W.excText err
    perror W (nameOf file ++ cs ": error: " ++ m)
    raise (W.sysExit 1)
  else handler W file err
/-- An unknown exception ends with exit code 1. -/
def swallows : MainFn := mainWith tokParser tokBody fun W file err =>
  if ¬ W.isA "OSError" err ∧ ¬ W.isA "SyntaxError" err ∧ ¬ W.isA "TokenError" err ∧ ¬ W.isA "IndentationError" err ∧ W.isA "Exception" err then some do
    let m ← W.excText err
    perror W (cs "unexpected error: " ++ m)
    raise (W.sysExit 1)
  else handler W file err
/-- Ctrl-C goes on. -/
def noInterrupt : MainFn := mainWith tokParser tokBody fun W file err =>
  if W.isA "KeyboardInterrupt" err then none else handler W file err
/-- The exact types are always shown. -/
def alwaysExact : MainFn := mainWith tokParser (fun W file _ => tokBody W file true) handler
/-- All lines are made before the first is printed. -/
def collects : MainFn := mainWith tokParser (fun W file exact => do
  let tokens ← if file ≠ [] then do
      let f ← W.openRb file
      W.enter f
      finallyX (do let r ← W.get f "readline"; W.tokenize r) (W.exit f)
    else do
      let i ← W.attr "stdin"
      let r ← W.get i "readline"
      W.cTokens r
  let it ← W.lines tokens exact
  let _ ← W.next it
  iterX (W.next it) W.print W.out W.fuel) handler
/-- More than one file is allowed, and the others are ignored. -/
def manyFiles : MainFn := fun W args => do
  let ns ← parseArgs W.toCliSys { formatter := "HelpFormatter", acts := tokParser.acts.map fun a =>
    if a.dest = "filename" then { a with nargs := .star } else a } args
  let file := match ns.get "filename" with
    | some (.list (f :: _)) => f
    | _ => []
  tryX (tokBody W file (ns.bool "exact")) (handler W file)

open Demo in
/-- `list(tokenize(...))` raises `e` when it is given; `_format_tokens` gives one line. -/
def world (argv : List String) (fails : List (PStr × Int)) (e : Option Int) : TSys Int Log PStr Nat where
  toCliSys := cli (argv.map cs) fails
  tokenize r := match e with
    | some e => fun s => (.error e, s ++ [cs "tokenize " ++ r])
    | none => logX (cs "tokenize " ++ r) (cs "tokens")
  cTokens r := logX (cs "c_tokens " ++ r) (cs "generator")
  lines t x := logX (cs s!"lines {x} " ++ t) (cs "it")
  next it := fun s => (.ok (if s.contains (cs "next") then none else some (cs "line")), s ++ [cs "next"])
  slice13 o := pure o
  pair o := pure (o, o)
  fuel := 3

theorem wrong_of {f : MainFn} (argv : List String) (fails : List (PStr × Int)) (e : Option Int)
    (h : f (world argv fails e) none [] ≠ main (world argv fails e) none []) : ¬ MainIs f := fun hf => h (main_unique hf _ _ _)

theorem osNamesFile_wrong : ¬ MainIs @osNamesFile := wrong_of ["t", "f"] [(cs "f", 101)] none (by decide +kernel)
theorem swallows_wrong : ¬ MainIs @swallows := wrong_of ["t", "f"] [] (some 102) (by decide +kernel)
theorem noInterrupt_wrong : ¬ MainIs @noInterrupt := wrong_of ["t", "f"] [] (some 103) (by decide +kernel)
theorem alwaysExact_wrong : ¬ MainIs @alwaysExact := wrong_of ["t", "f"] [] none (by decide +kernel)
theorem collects_wrong : ¬ MainIs @collects := wrong_of ["t"] [] none (by decide +kernel)
theorem manyFiles_wrong : ¬ MainIs @manyFiles := wrong_of ["t", "f", "g"] [] none (by decide +kernel)

/-- The entry: the outcome for every world, state and list of arguments; no other function has it; and what the command line
means. -/
def MainLaw : Prop :=
  MainIs @main ∧
  (∀ f : MainFn, MainIs f → ∀ (E σ O F : Type) (W : TSys E σ O F) args (s : σ), f W args s = main W args s) ∧ PlainLaw ∧ ExactLaw

theorem mainLaw_proven : MainLaw :=
  ⟨main_is, fun _ h _ _ _ _ W args s => main_unique h W args s, plainLaw_proven, exactLaw_proven⟩

def MainWrong : Prop :=
  ¬ MainIs @osNamesFile ∧ ¬ MainIs @swallows ∧ ¬ MainIs @noInterrupt ∧ ¬ MainIs @alwaysExact ∧ ¬ MainIs @collects ∧ ¬ MainIs @manyFiles

theorem mainWrong_proven : MainWrong :=
  ⟨osNamesFile_wrong, swallows_wrong, noInterrupt_wrong, alwaysExact_wrong, collects_wrong, manyFiles_wrong⟩

end PyLean.PyGrammar.TokMain
