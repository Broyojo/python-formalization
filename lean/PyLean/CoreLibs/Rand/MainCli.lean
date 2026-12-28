import PyLean.CoreLibs.Rand.ParseArgs

/-!
`main(arg_list)` of Lib/random.py:1047-1083, from the arguments of the command line to what it returns. `_parse_args` is the one of
ParseArgs.lean; `choice`, `randint`, `uniform` and `_test`, the names of the module, are operations of the world: any functions, that may
raise anything.
-/

namespace PyLean.CoreLibs.Rand.Cli

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

variable {E σ O F : Type}

/-- What `main` calls. -/
structure RandSys (E σ O F : Type) extends CliSys E σ O F where
  choice : List PStr → XM E σ O
  randint : Int → Int → XM E σ O
  /-- `uniform(0, x)`: the first argument is an `int`. -/
  uniform : Int → F → XM E σ O
  test : Int → XM E σ Unit
  /-- `float(n)` of an `int`; `none` is the `OverflowError`. -/
  floatOfInt : Int → Option F
  tooLarge : E
  /-- `s.split()`. -/
  split : PStr → List PStr
  /-- The `AttributeError` of `val.split` on a `float`. -/
  noSplit : E

/-- :1073-1075, the body of the inner `try` after `val` is an `int`: `val = float(val)` and `uniform(0, val)`; a `ValueError` of `uniform`
reaches the last handler, :1076-1078, with a `float` in `val`. -/
def tryUniform (W : RandSys E σ O F) (x : F) : XM E σ O :=
  tryX (W.uniform 0 x) fun e => if W.isA "ValueError" e then some (raise W.noSplit) else none

/-- One argument without an option, :1065-1078. `except ValueError` at :1071 takes that of `int(val)` and that of `randint(1, val)`, and in the
second case `val` is the `int` by then. -/
def mainSingle (W : RandSys E σ O F) (val : PStr) : XM E σ O :=
  match W.toInt val with
  | some n => tryX (W.randint 1 n) fun e =>
      if W.isA "ValueError" e then some (match W.floatOfInt n with
        | some x => tryUniform W x
        | none => raise W.tooLarge)
      else none
  | none => match W.toFloat val with
    | some x => tryUniform W x
    | none => W.choice (W.split val)

/-- The rest of `main`, :1050-1083, after `args, help_text = _parse_args(arg_list)`. -/
def dispatch (W : RandSys E σ O F) (ns : NS F) (help : PStr) : XM E σ O :=
  match ns.get "choice" with
  | some (.list (c :: l)) => W.choice (c :: l)
  | _ => match ns.get "integer" with
    | some (.int n) => W.randint 1 n
    | _ => match ns.get "float" with
      | some (.flt x) => W.uniform 0 x
      | _ =>
        let rest : XM E σ O := match ns.get "input" with
          | some (.list [val]) => mainSingle W val
          | some (.list (a :: b :: l)) => W.choice (a :: b :: l)
          | _ => pure (W.str help)
        match ns.get "test" with
        | some (.int n) => if n ≠ 0 then do W.test n; return W.str [] else rest
        | _ => rest

/-- `main(arg_list)`, Lib/random.py:1047-1083. -/
def mainR (W : RandSys E σ O F) (args : Option (List PStr)) : XM E σ O := do
  let (ns, help) ← parseArgsR W.toCliSys args
  dispatch W ns help

abbrev MainFn := {E σ O F : Type} → RandSys E σ O F → Option (List PStr) → XM E σ O

/-! ### The specification -/

/-- The outcome `R` of `uniform(0, x)` for an argument without an option: its value, or its exception, which is an `AttributeError` in place of
a `ValueError`. -/
def UniformThen (W : RandSys E σ O F) (x : F) (s : σ) (R : Out E σ O) : Prop :=
  Tries (W.uniform 0 x s) (fun r s => R = (.ok r, s)) fun e s =>
    (W.isA "ValueError" e = true → R = (.error W.noSplit, s)) ∧ (W.isA "ValueError" e = false → R = (.error e, s))

/-- The outcome for one argument without an option. -/
def SingleThen (W : RandSys E σ O F) (val : PStr) (s : σ) (R : Out E σ O) : Prop :=
  (∀ n, W.toInt val = some n → Tries (W.randint 1 n s) (fun r s => R = (.ok r, s)) fun e s =>
    (W.isA "ValueError" e = false → R = (.error e, s)) ∧
    (W.isA "ValueError" e = true →
      (W.floatOfInt n = none → R = (.error W.tooLarge, s)) ∧ ∀ x, W.floatOfInt n = some x → UniformThen W x s R)) ∧
  (W.toInt val = none → (∀ x, W.toFloat val = some x → UniformThen W x s R) ∧
    (W.toFloat val = none → R = W.choice (W.split val) s))

/-- `f` is `main`: the arguments (`sys.argv[1:]` for `None`) go through the parser, the help text is made, and then the first of these that is
given decides: a list for `-c`, a number for `-i` (0 too), for `-f` (0.0 too), for `--test` (but not 0), and the arguments without an
option: one, more, or none, which gives the help text. -/
def MainIs (f : MainFn) : Prop :=
  ∀ (E σ O F : Type) (W : RandSys E σ O F) (args : Option (List PStr)) (s : σ),
    let R := f W args s
    ParseThen W.toCliSys randParser args s R fun ns s => Then (W.formatHelp randParser s) R fun help s =>
      ∀ (choice integer float test : AVal F) (input : List PStr),
        ns = [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] →
        (∀ c l, choice = .list (c :: l) → R = W.choice (c :: l) s) ∧
        (choice = .none ∨ choice = .list [] →
          (∀ n, integer = .int n → R = W.randint 1 n s) ∧
          (integer = .none →
            (∀ x, float = .flt x → R = W.uniform 0 x s) ∧
            (float = .none →
              (∀ n, test = .int n → n ≠ 0 → Then (W.test n s) R fun _ s => R = (.ok (W.str []), s)) ∧
              (test = .none ∨ test = .int 0 →
                (input = [] → R = (.ok (W.str help), s)) ∧
                (∀ v, input = [v] → SingleThen W v s R) ∧
                (2 ≤ input.length → R = W.choice input s)))))

theorem tryUniform_iff (W : RandSys E σ O F) (x : F) (s : σ) (R : Out E σ O) : UniformThen W x s R ↔ R = tryUniform W x s := by
  unfold UniformThen tryUniform tryX
  rcases W.uniform 0 x s with ⟨e | a, s1⟩
  · rw [tries_error]
    cases hv : W.isA "ValueError" e <;> simp [hv, raise_run]
  · rw [tries_ok]

theorem single_iff (W : RandSys E σ O F) (v : PStr) (s : σ) (R : Out E σ O) : SingleThen W v s R ↔ R = mainSingle W v s := by
  unfold SingleThen mainSingle
  cases hi : W.toInt v with
  | some n =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
    unfold tryX
    rcases W.randint 1 n s with ⟨e | a, s1⟩
    · rw [tries_error]
      cases hv : W.isA "ValueError" e with
      | false => simp [hv]
      | true =>
        cases hf : W.floatOfInt n with
        | none => simp [hv, raise_run]
        | some x => simp [hv, tryUniform_iff]
    · rw [tries_ok]
  | none =>
    cases hf : W.toFloat v with
    | none => simp
    | some x => simp [tryUniform_iff]

theorem then_congr_of {α β : Type} {r : Out E σ α} {R : Out E σ β} {k k' : α → σ → Prop} (h : ∀ a s, r = (.ok a, s) → (k a s ↔ k' a s)) :
    Then r R k ↔ Then r R k' :=
  ⟨fun H => ⟨H.1, fun a s e => (h a s e).1 (H.2 a s e)⟩, fun H => ⟨H.1, fun a s e => (h a s e).2 (H.2 a s e)⟩⟩

theorem bind_ok {α β : Type} {m : XM E σ α} {f : α → XM E σ β} {s s' : σ} {b : β} (h : (m >>= f) s = (.ok b, s')) :
    ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_run] at h
  rcases hm : m s with ⟨e | a, s1⟩ <;> rw [hm] at h
  · cases h
  · exact ⟨a, s1, rfl, h⟩

/-- A namespace that `parse_args` returns comes out of `parse`. -/
theorem parseArgs_ok {W : CliSys E σ O F} {P : Parser F} {args : Option (List PStr)} {s s' : σ} {ns : NS F}
    (h : parseArgs W P args s = (.ok ns, s')) : ∃ l, parse W.toEnv P l = .ok ns := by
  have fin (l : List PStr) (s2 : σ) (h : (match parse W.toEnv P l with
      | .ok ns => pure ns
      | .error .help => do W.printHelp P; raise (W.sysExit 0)
      | .error (.error msg) => W.error P msg : XM E σ (NS F)) s2 = (.ok ns, s')) : ∃ l, parse W.toEnv P l = .ok ns := by
    refine ⟨l, ?_⟩
    cases hp : parse W.toEnv P l with
    | ok ns' => rw [hp] at h; simp only [pure_run, Prod.mk.injEq, Except.ok.injEq] at h; rw [h.1]
    | error e =>
      rw [hp] at h
      cases e with
      | help => obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
      | error m =>
        dsimp only at h
        unfold CliSys.error at h
        obtain ⟨_, _, _, h⟩ := bind_ok h; cases h
  unfold parseArgs at h
  obtain ⟨_, s1, _, h⟩ := bind_ok h
  cases args with
  | none => obtain ⟨l, s2, _, h⟩ := bind_ok h; exact fin l s2 h
  | some l => exact fin l s1 h

theorem dispatch_iff (W : RandSys E σ O F) (choice integer float test : AVal F) (input : List PStr) (help : PStr) (s : σ) (R : Out E σ O)
    (h1 : optList choice) (h2 : integer = .none ∨ ∃ n, integer = .int n) (h3 : float = .none ∨ ∃ x, float = .flt x)
    (h4 : test = .none ∨ ∃ n, test = .int n) :
    ((∀ c l, choice = .list (c :: l) → R = W.choice (c :: l) s) ∧
        (choice = .none ∨ choice = .list [] →
          (∀ n, integer = .int n → R = W.randint 1 n s) ∧
          (integer = .none →
            (∀ x, float = .flt x → R = W.uniform 0 x s) ∧
            (float = .none →
              (∀ n, test = .int n → n ≠ 0 → Then (W.test n s) R fun _ s => R = (.ok (W.str []), s)) ∧
              (test = .none ∨ test = .int 0 →
                (input = [] → R = (.ok (W.str help), s)) ∧
                (∀ v, input = [v] → SingleThen W v s R) ∧
                (2 ≤ input.length → R = W.choice input s)))))) ↔
      R = dispatch W [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] help s := by
  have g1 : NS.get [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] "choice" = some choice := rfl
  have g2 : NS.get [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] "integer" = some integer := rfl
  have g3 : NS.get [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] "float" = some float := rfl
  have g4 : NS.get [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] "test" = some test := rfl
  have g5 : NS.get [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] "input" = some (.list input) := rfl
  unfold dispatch
  rw [g1, g2, g3, g4, g5]
  have rest : ((input = [] → R = (.ok (W.str help), s)) ∧ (∀ v, input = [v] → SingleThen W v s R) ∧ (2 ≤ input.length → R = W.choice input s)) ↔
      R = (match (some (.list input) : Option (AVal F)) with
          | some (.list [val]) => mainSingle W val
          | some (.list (a :: b :: l)) => W.choice (a :: b :: l)
          | _ => pure (W.str help) : XM E σ O) s := by
    match input with
    | [] => simp [pure_run]
    | [v] => simp [single_iff]
    | a :: b :: l => simp
  have testRun (n : Int) : Then (W.test n s) R (fun _ s => R = (.ok (W.str []), s)) ↔ R = (do W.test n; return W.str [] : XM E σ O) s := by
    rw [← then_last (_) R, then_bind]
    exact then_congr fun _ s => (then_pure (W.str []) s R fun a s => R = (.ok a, s)).symm
  have low : ((integer = .none →
            (∀ x, float = .flt x → R = W.uniform 0 x s) ∧
            (float = .none →
              (∀ n, test = .int n → n ≠ 0 → Then (W.test n s) R fun _ s => R = (.ok (W.str []), s)) ∧
              (test = .none ∨ test = .int 0 →
                (input = [] → R = (.ok (W.str help), s)) ∧
                (∀ v, input = [v] → SingleThen W v s R) ∧
                (2 ≤ input.length → R = W.choice input s)))) ∧ (∀ n, integer = .int n → R = W.randint 1 n s)) ↔
      R = (match some integer with
        | some (.int n) => W.randint 1 n
        | _ => match some float with
          | some (.flt x) => W.uniform 0 x
          | _ =>
            let rest : XM E σ O := match (some (.list input) : Option (AVal F)) with
              | some (.list [val]) => mainSingle W val
              | some (.list (a :: b :: l)) => W.choice (a :: b :: l)
              | _ => pure (W.str help)
            match some test with
            | some (.int n) => if n ≠ 0 then do W.test n; return W.str [] else rest
            | _ => rest : XM E σ O) s := by
    rw [rest]
    rcases h2 with rfl | ⟨n, rfl⟩
    · rcases h3 with rfl | ⟨x, rfl⟩
      · rcases h4 with rfl | ⟨n, rfl⟩
        · simp
        · by_cases hn : n = 0
          · subst hn; simp
          · simp [hn, testRun]
      · simp
    · simp
  rcases h1 with rfl | ⟨l, rfl⟩
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, true_or, true_implies]
    rw [And.comm]; exact low
  · cases l with
    | nil =>
      simp only [AVal.list.injEq, reduceCtorEq, false_implies, implies_true, true_and, or_true, true_implies]
      rw [And.comm]; exact low
    | cons c l => simp

theorem main_iff (W : RandSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ O) :
    (ParseThen W.toCliSys randParser args s R fun ns s => Then (W.formatHelp randParser s) R fun help s =>
      ∀ (choice integer float test : AVal F) (input : List PStr),
        ns = [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] →
        (∀ c l, choice = .list (c :: l) → R = W.choice (c :: l) s) ∧
        (choice = .none ∨ choice = .list [] →
          (∀ n, integer = .int n → R = W.randint 1 n s) ∧
          (integer = .none →
            (∀ x, float = .flt x → R = W.uniform 0 x s) ∧
            (float = .none →
              (∀ n, test = .int n → n ≠ 0 → Then (W.test n s) R fun _ s => R = (.ok (W.str []), s)) ∧
              (test = .none ∨ test = .int 0 →
                (input = [] → R = (.ok (W.str help), s)) ∧
                (∀ v, input = [v] → SingleThen W v s R) ∧
                (2 ≤ input.length → R = W.choice input s)))))) ↔ R = mainR W args s := by
  rw [← then_last (mainR W args s) R, parse_iff]
  simp only [mainR, parseArgsR, then_bind, then_pure]
  refine then_congr_of fun ns s1 hns => then_congr fun help s2 => ?_
  obtain ⟨l, hl⟩ := parseArgs_ok hns
  obtain ⟨choice, integer, float, test, input, rfl, h1, h2, h3, h4, _⟩ := namespaceLaw_proven F W.toEnv l ns hl
  rw [then_last]
  rw [← dispatch_iff W choice integer float test input help s2 R h1 (h2.imp id fun ⟨n, _, h, _⟩ => ⟨n, h⟩) (h3.imp id fun ⟨n, _, h, _⟩ => ⟨n, h⟩)
    (h4.elim (fun h => .inr ⟨_, h⟩) fun h => h.imp id fun ⟨n, _, h, _⟩ => ⟨n, h⟩)]
  constructor
  · intro h; exact h _ _ _ _ _ rfl
  · intro h c i f t inp e
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, AVal.list.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    exact h

theorem mainR_is : MainIs @mainR := fun _ _ _ _ W args s => (main_iff W args s _).2 rfl

theorem main_unique {f : MainFn} (h : MainIs f) (W : RandSys E σ O F) (args : Option (List PStr)) (s : σ) :
    f W args s = mainR W args s := (main_iff W args s _).1 (h E σ O F W args s)

/-! ### Wrong functions -/

/-- The small world of Cli/Demo.lean: every operation writes a line; the exception 104 is a `ValueError`, 105 the `OverflowError`, 106 the
`AttributeError`. `randint` refuses an empty range, and `uniform(0, 0)` is a `ValueError`. -/
def demoR : RandSys Int Demo.Log PStr Nat where
  toCliSys := { Demo.cli [cs "random", cs "x"] with isA := fun c e => c = "ValueError" ∧ e = 104, out_isA := fun c => by simp [Demo.cli, Demo.sys] }
  choice l := Demo.logX (cs "choice " ++ l.flatten) (cs "picked")
  randint a b := if b < a then (fun s => (.error 104, s ++ [cs "empty"])) else Demo.logX (cs s!"randint {a} {b}") (cs "n")
  uniform a x := if x = 0 then (fun s => (.error 104, s)) else Demo.logX (cs s!"uniform {a} {x}") (cs "u")
  test n := Demo.logX (cs s!"test {n}") ()
  floatOfInt n := some n.toNat
  tooLarge := 105
  split s := [s, s]
  noSplit := 106

def runM (f : MainFn) (args : List String) : Out Int Demo.Log PStr := f demoR (some (args.map cs)) []

theorem wrongM_of {f : MainFn} (args : List String) (h : runM f args ≠ runM @mainR args) : ¬ MainIs f :=
  fun hf => h (main_unique hf _ _ _)

/-- `main` with another rest. -/
def withRest (d : {E σ O F : Type} → RandSys E σ O F → NS F → PStr → XM E σ O) : MainFn := fun W args => do
  let (ns, help) ← parseArgsR W.toCliSys args
  d W ns help

/-- `--integer` gives the help text, or anything in 1..n without a draw: here the call is `randint(1, 1)`. -/
def intOne : MainFn := withRest fun W ns help => match ns.get "integer" with
  | some (.int _) => W.randint 1 1
  | _ => dispatch W ns help
/-- `--float` is not looked at. -/
def noFloat : MainFn := withRest fun W ns help => dispatch W (ns.set "float" .none) help
/-- `if args.integer:`, so that `-i 0` counts as not given. -/
def intTruth : MainFn := withRest fun W ns help => match ns.get "integer" with
  | some (.int 0) => dispatch W (ns.set "integer" .none) help
  | _ => dispatch W ns help
/-- One argument is always a choice of its words. -/
def oneIsChoice : MainFn := withRest fun W ns help => match ns.get "input" with
  | some (.list [v]) => W.choice (W.split v)
  | _ => dispatch W ns help
/-- The `ValueError` of `randint(1, 0)` goes to the caller for `random 0`. -/
def noFallback : MainFn := withRest fun W ns help => match ns.get "input" with
  | some (.list [v]) => match W.toInt v with
    | some n => W.randint 1 n
    | none => dispatch W ns help
  | _ => dispatch W ns help
/-- After `--test` the help text is returned. -/
def testHelp : MainFn := withRest fun W ns help => match ns.get "test" with
  | some (.int n) => if n ≠ 0 then do W.test n; return W.str help else dispatch W ns help
  | _ => dispatch W ns help
/-- `'0'` with a `uniform` that refuses: the word itself is chosen. -/
def splitAfter : MainFn := withRest fun W ns help => match ns.get "input" with
  | some (.list [v]) => tryX (dispatch W ns help) fun _ => some (W.choice (W.split v))
  | _ => dispatch W ns help

theorem intOne_wrong : ¬ MainIs @intOne := wrongM_of ["-i", "2"] (by decide +kernel)
theorem noFloat_wrong : ¬ MainIs @noFloat := wrongM_of ["-f", "2"] (by decide +kernel)
theorem intTruth_wrong : ¬ MainIs @intTruth := wrongM_of ["-i", "0"] (by decide +kernel)
theorem oneIsChoice_wrong : ¬ MainIs @oneIsChoice := wrongM_of ["5"] (by decide +kernel)
theorem noFallback_wrong : ¬ MainIs @noFallback := wrongM_of ["0"] (by decide +kernel)
theorem testHelp_wrong : ¬ MainIs @testHelp := wrongM_of ["--test"] (by decide +kernel)
theorem splitAfter_wrong : ¬ MainIs @splitAfter := wrongM_of ["0"] (by decide +kernel)

/-- The entry: the outcome for every world and command line; no other function has it. -/
def MainLaw : Prop :=
  MainIs @mainR ∧ ∀ f : MainFn, MainIs f → ∀ (E σ O F : Type) (W : RandSys E σ O F) args s, f W args s = mainR W args s

theorem mainLaw_proven : MainLaw := ⟨mainR_is, fun _ h _ _ _ _ W args s => main_unique h W args s⟩

end PyLean.CoreLibs.Rand.Cli
