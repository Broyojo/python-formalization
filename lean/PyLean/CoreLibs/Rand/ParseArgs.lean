import PyLean.CoreLibs.Cli.ArgparseLaws
import PyLean.CoreLibs.Cli.Demo

/-!
`_parse_args(arg_list)` of Lib/random.py:1020-1044, the options of `python -m random`: the parser it makes, `parse_args` of
Lib/argparse.py on it (Cli/Argparse.lean), and the help text.
-/

namespace PyLean.CoreLibs.Rand.Cli

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

variable {E σ O F : Type}

/-- The text of `input`, Lib/random.py:1038-1042. -/
def inputHelp : PStr := cs ("if no options given, output depends on the input\n" ++
  "    string or multiple: same as `--choice`\n" ++
  "    integer: same as `--integer`\n" ++
  "    float: same as `--float`")

/-- The parser, Lib/random.py:1022-1042, after the `-h` of `ArgumentParser`. -/
def randParser : Parser F where
  formatter := "RawTextHelpFormatter"
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help
      help := some (cs "show this help message and exit") },
    { opts := [cs "-c", cs "--choice"], dest := "choice", nargs := .plus, mutex := true
      help := some (cs "print a random choice") },
    { opts := [cs "-i", cs "--integer"], dest := "integer", ty := .int, metavar := some (cs "N"), mutex := true
      help := some (cs "print a random integer between 1 and `N` inclusive") },
    { opts := [cs "-f", cs "--float"], dest := "float", ty := .float, metavar := some (cs "N"), mutex := true
      help := some (cs "print a random floating-point number between 0 and `N` inclusive") },
    { opts := [cs "--test"], dest := "test", ty := .int, const := .int 10000, nargs := .opt, mutex := true, help := none },
    { dest := "input", nargs := .star, help := some inputHelp }]

/-- `_parse_args(arg_list)`, Lib/random.py:1020-1044: the namespace and the help text. -/
def parseArgsR (W : CliSys E σ O F) (args : Option (List PStr)) : XM E σ (NS F × PStr) := do
  let ns ← parseArgs W randParser args
  let help ← W.formatHelp randParser
  return (ns, help)

/-- The type of `_parse_args`. -/
abbrev ParseArgsFn := {E σ O F : Type} → CliSys E σ O F → Option (List PStr) → XM E σ (NS F × PStr)

/-- `f` is `_parse_args`: the arguments, `sys.argv[1:]` when they are `None`, go through `parse_args` of this parser; only after
that, and only when it ends without `SystemExit`, the help text is made. -/
def ParseArgsIs (f : ParseArgsFn) : Prop :=
  ∀ (E σ O F : Type) (W : CliSys E σ O F) (args : Option (List PStr)) (s : σ),
    let R := f W args s
    ParseThen W randParser args s R fun ns s => Then (W.formatHelp randParser s) R fun help s => R = (.ok (ns, help), s)

theorem body_iff (W : CliSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ (NS F × PStr)) :
    (ParseThen W randParser args s R fun ns s => Then (W.formatHelp randParser s) R fun help s => R = (.ok (ns, help), s)) ↔
      R = parseArgsR W args s := by
  rw [← then_last (parseArgsR W args s) R]
  simp only [parseArgsR, then_bind, then_pure, parse_iff]

theorem parseArgs_is : ParseArgsIs @parseArgsR := fun _ _ _ _ W args s => (body_iff W args s _).2 rfl

theorem parseArgs_unique {f : ParseArgsFn} (h : ParseArgsIs f) (W : CliSys E σ O F) (args : Option (List PStr)) (s : σ) :
    f W args s = parseArgsR W args s := (body_iff W args s _).1 (h E σ O F W args s)

/-! ### What the namespace is -/

/-- `rfl` for the options of the parser. -/
theorem rand_dash : (randParser : Parser F).byOpt [45] = none := rfl

theorem rand_distinct : (randParser : Parser F).Distinct := by
  intro a ha b hb h
  simp only [randParser, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only at h; exact absurd h (by decide))

def optList (v : AVal F) : Prop := v = .none ∨ ∃ l, v = .list l
def optInt (V : Env F) (v : AVal F) : Prop := v = .none ∨ ∃ n s, v = .int n ∧ V.toInt s = some n
def optFloat (V : Env F) (v : AVal F) : Prop := v = .none ∨ ∃ x s, v = .flt x ∧ V.toFloat s = some x

/-- For every list of arguments that `parse_args` accepts: `choice` is `None` or a list, `integer` `None` or `int()` of a text,
`float` `None` or `float()` of a text, `test` `None`, 10000 or `int()` of a text, `input` a list; and at most one of the first
four is not `None`. -/
def NamespaceLaw : Prop :=
  ∀ (F : Type) (V : Env F) (args : List PStr) (ns : NS F), parse V randParser args = .ok ns →
    ∃ choice integer float test : AVal F, ∃ input : List PStr,
      ns = [("choice", choice), ("integer", integer), ("float", float), ("test", test), ("input", .list input)] ∧
      optList choice ∧ optInt V integer ∧ optFloat V float ∧ (test = .int 10000 ∨ optInt V test) ∧
      ∀ i j, i < j → j < 4 → [choice, integer, float, test][i]? ≠ some .none → [choice, integer, float, test][j]? = some .none

theorem poss_list {V : Env F} {a : Act F} {v : AVal F} (h : Possible V a v) (hn : a.nargs = .plus)
    (hd : a.dflt = .none) (hk : a.kind = .store) : optList v := by
  rcases h with h | ⟨b, h, _⟩ | ⟨_, args, _, h⟩
  · exact .inl (h.trans hd)
  · rw [hk] at h; cases h
  · right
    unfold getValues at h; rw [hn] at h
    split at h <;> first | contradiction | (simp only [Except.ok.injEq] at h; exact ⟨_, h.symm⟩)

/-- A value of an option with one argument or none: the default, the constant, or the converted argument. -/
theorem poss_one {V : Env F} {a : Act F} {v : AVal F} (h : Possible V a v) (hn : a.nargs = .one ∨ a.nargs = .opt)
    (hk : a.kind = .store) (ho : a.opts ≠ []) :
    v = a.dflt ∨ (a.nargs = .opt ∧ v = a.const) ∨ ∃ s, getValue V a s = .ok v := by
  rcases h with h | ⟨b, h, _⟩ | ⟨_, args, hf, h⟩
  · exact .inl h
  · rw [hk] at h; cases h
  · right
    unfold Fits at hf
    unfold getValues at h
    rcases hn with hn | hn <;> rw [hn] at hf h <;> dsimp only at hf
    · match args, hf with
      | [t], _ =>
        dsimp only at h
        obtain ⟨w, h1, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .inr ⟨t, h1⟩
    · match args, hf with
      | [], _ =>
        dsimp only at h
        rw [ite_eq_left ho] at h; simp only [Except.ok.injEq] at h
        exact .inl ⟨hn, h.symm⟩
      | [t], _ =>
        dsimp only at h
        obtain ⟨w, h1, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .inr ⟨t, h1⟩

theorem getValue_int {V : Env F} {a : Act F} {s : PStr} {v : AVal F} (ht : a.ty = .int) (h : getValue V a s = .ok v) :
    ∃ n, v = .int n ∧ V.toInt s = some n := by
  unfold getValue at h; rw [ht] at h; dsimp only at h
  split at h
  · rename_i n hn; simp only [Except.ok.injEq] at h; exact ⟨n, h.symm, hn⟩
  · simp [argErr] at h

theorem getValue_float {V : Env F} {a : Act F} {s : PStr} {v : AVal F} (ht : a.ty = .float) (h : getValue V a s = .ok v) :
    ∃ x, v = .flt x ∧ V.toFloat s = some x := by
  unfold getValue at h; rw [ht] at h; dsimp only at h
  split at h
  · rename_i n hn; simp only [Except.ok.injEq] at h; exact ⟨n, h.symm, hn⟩
  · simp [argErr] at h

theorem rand_pos : (randParser : Parser F).PosOk := by
  intro a ha
  have : (randParser : Parser F).positional = some { dest := "input", nargs := .star, help := some inputHelp } := rfl
  rw [this] at ha; simp only [Option.some.injEq] at ha; subst ha; exact .inr rfl

theorem rand_onePos : (randParser : Parser F).OnePos := by
  intro a ha hao b hb hbo
  simp only [randParser, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only at hao; exact absurd hao (List.cons_ne_nil _ _)) | (dsimp only at hbo; exact absurd hbo (List.cons_ne_nil _ _))

theorem namespaceLaw_proven : NamespaceLaw := by
  intro F V args ns h
  obtain ⟨val, h1, h2, h3, h4⟩ := parse_good V randParser rand_distinct rand_onePos rand_pos h
  -- two different options of the group are not both given
  have ex : ∀ a b : Act F, a ∈ (randParser : Parser F).acts → b ∈ (randParser : Parser F).acts → a.mutex = true → b.mutex = true →
      a.opts ≠ [] → b.opts ≠ [] → a.dflt = .none → b.dflt = .none → a.dest ≠ b.dest → val a.dest ≠ .none → val b.dest = .none := by
    intro a b ha hb ham hbm hao hbo had hbd hne hav
    refine Classical.byContradiction fun hbv => hne ?_
    rw [h3 a ha b hb ham hbm hao hbo (had ▸ hav) (hbd ▸ hbv)]
  have m (i : Nat) (h : i < 6) : (randParser : Parser F).acts[i]'h ∈ (randParser : Parser F).acts := List.getElem_mem _
  have ne (o : PStr) (l : List PStr) : o :: l ≠ [] := List.cons_ne_nil _ _
  have x12 : val "choice" ≠ .none → val "integer" = .none := ex _ _ (m 1 (by decide)) (m 2 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "choice" ≠ "integer" by decide)
  have x13 : val "choice" ≠ .none → val "float" = .none := ex _ _ (m 1 (by decide)) (m 3 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "choice" ≠ "float" by decide)
  have x14 : val "choice" ≠ .none → val "test" = .none := ex _ _ (m 1 (by decide)) (m 4 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "choice" ≠ "test" by decide)
  have x23 : val "integer" ≠ .none → val "float" = .none := ex _ _ (m 2 (by decide)) (m 3 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "integer" ≠ "float" by decide)
  have x24 : val "integer" ≠ .none → val "test" = .none := ex _ _ (m 2 (by decide)) (m 4 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "integer" ≠ "test" by decide)
  have x34 : val "float" ≠ .none → val "test" = .none := ex _ _ (m 3 (by decide)) (m 4 (by decide)) rfl rfl (ne _ _) (ne _ _) rfl rfl (show "float" ≠ "test" by decide)
  clear ex h3 m
  generalize hacts : (randParser : Parser F).acts = acts at h1 h2 h4
  simp only [randParser] at hacts
  subst hacts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h2 h4
  obtain ⟨_, c1, c2, c3, c4, _⟩ := h2
  have hinput : ∃ l, val "input" = .list l := by
    obtain ⟨args, _, h⟩ := h4.2.2.2.2.2 trivial trivial
    unfold getValues at h
    split at h
    · contradiction
    · simp only [AVal.isNone, Bool.true_eq_false, ite_false, Except.ok.injEq] at h; exact ⟨_, h.symm⟩
    · contradiction
    · contradiction
    · simp only [Except.ok.injEq] at h; exact ⟨_, h.symm⟩
  obtain ⟨input, hi⟩ := hinput
  have c2' := poss_one c2 (.inl rfl) rfl (List.cons_ne_nil _ _)
  have c3' := poss_one c3 (.inl rfl) rfl (List.cons_ne_nil _ _)
  have c4' := poss_one c4 (.inr rfl) rfl (List.cons_ne_nil _ _)
  refine ⟨val "choice", val "integer", val "float", val "test", input, ?_, poss_list c1 rfl rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [h1, ← hi]; rfl
  · rcases c2' with h | ⟨h, _⟩ | ⟨s, h⟩
    · exact .inl h
    · cases h
    · obtain ⟨n, e, e'⟩ := getValue_int rfl h; exact .inr ⟨n, s, e, e'⟩
  · rcases c3' with h | ⟨h, _⟩ | ⟨s, h⟩
    · exact .inl h
    · cases h
    · obtain ⟨n, e, e'⟩ := getValue_float rfl h; exact .inr ⟨n, s, e, e'⟩
  · rcases c4' with h | ⟨_, h⟩ | ⟨s, h⟩
    · exact .inr (.inl h)
    · exact .inl h
    · obtain ⟨n, e, e'⟩ := getValue_int rfl h; exact .inr (.inr ⟨n, s, e, e'⟩)
  · intro i j hij hj
    have f (v : AVal F) (h : some v ≠ some .none) : v ≠ .none := fun e => h (e ▸ rfl)
    match i, j, hij, hj with
    | 0, 1, _, _ => exact fun h => congrArg some (x12 (f _ h))
    | 0, 2, _, _ => exact fun h => congrArg some (x13 (f _ h))
    | 0, 3, _, _ => exact fun h => congrArg some (x14 (f _ h))
    | 1, 2, _, _ => exact fun h => congrArg some (x23 (f _ h))
    | 1, 3, _, _ => exact fun h => congrArg some (x24 (f _ h))
    | 2, 3, _, _ => exact fun h => congrArg some (x34 (f _ h))
    | i + 3, j, _, _ => omega

/-! ### Arguments that are no options -/

/-- When no argument starts with a dash (the dash alone may), the namespace is four `None`s and the list of all the arguments. -/
def PlainLaw : Prop :=
  ∀ (F : Type) (V : Env F) (args : List PStr), (∀ s ∈ args, Plain s) →
    parse V randParser args = .ok [("choice", .none), ("integer", .none), ("float", .none), ("test", .none), ("input", .list args)]

theorem plainLaw_proven : PlainLaw := by
  intro F V args h
  have := parse_plain V (randParser : Parser F) rand_dash { dest := "input", nargs := .star, help := some inputHelp } rfl rfl args h
  dsimp only at this
  rw [this]
  have hv : getValues V ({ dest := "input", nargs := .star, help := some inputHelp } : Act F) (args.take args.length) =
      .ok (.list args) := by
    rw [List.take_length]; unfold getValues; split <;> first | contradiction | rfl
  simp only [ite_false, reduceCtorEq, hv, List.drop_length]
  rfl

/-! ### Wrong functions -/

/-- `_parse_args` with a parser `P` in place of its own. -/
def withParser (P : {F : Type} → Parser F) : ParseArgsFn := fun W args => do
  let ns ← parseArgs W P args
  let help ← W.formatHelp P
  return (ns, help)

/-- The parser with the action of `dest` changed. -/
def change (d : String) (f : {F : Type} → Act F → Act F) {F : Type} : Parser F :=
  { formatter := (randParser : Parser F).formatter, acts := (randParser : Parser F).acts.map fun a => if a.dest = d then f a else a }

def noMutex : ParseArgsFn := withParser (change "float" fun a => { a with mutex := false })
def constWrong : ParseArgsFn := withParser (change "test" fun a => { a with const := .int 1000 })
def intIsFloat : ParseArgsFn := withParser (change "integer" fun a => { a with ty := .float })
def inputOne : ParseArgsFn := withParser (change "input" fun a => { a with nargs := .opt })
def choiceOne : ParseArgsFn := withParser (change "choice" fun a => { a with nargs := .one })
def plainHelp : ParseArgsFn := withParser { formatter := "HelpFormatter", acts := randParser.acts }
/-- The help text is made before the arguments are parsed. -/
def helpFirst : ParseArgsFn := fun W args => do
  let help ← W.formatHelp randParser
  let ns ← parseArgs W randParser args
  return (ns, help)
/-- `sys.argv` is used for an empty list too, as `args or sys.argv[1:]` would. -/
def emptyIsArgv : ParseArgsFn := fun W args => parseArgsR W (if args = some [] then none else args)

/-- The result of `f` on `args`, with the options `-f 3` in `sys.argv`. -/
def run (f : ParseArgsFn) (args : List String) : Out Int Demo.Log (NS Nat × PStr) :=
  f (Demo.cli [cs "random", cs "-f", cs "3"]) (some (args.map cs)) []

theorem wrong_of {f : ParseArgsFn} (args : List String) (h : run f args ≠ run @parseArgsR args) : ¬ ParseArgsIs f :=
  fun hf => h (parseArgs_unique hf _ _ _)

theorem noMutex_wrong : ¬ ParseArgsIs @noMutex := wrong_of ["-i", "2", "-f", "3"] (by decide +kernel)
theorem constWrong_wrong : ¬ ParseArgsIs @constWrong := wrong_of ["--test"] (by decide +kernel)
theorem intIsFloat_wrong : ¬ ParseArgsIs @intIsFloat := wrong_of ["-i", "2"] (by decide +kernel)
theorem inputOne_wrong : ¬ ParseArgsIs @inputOne := wrong_of ["a", "b"] (by decide +kernel)
theorem choiceOne_wrong : ¬ ParseArgsIs @choiceOne := wrong_of ["-c", "a", "b"] (by decide +kernel)
theorem plainHelp_wrong : ¬ ParseArgsIs @plainHelp := wrong_of ["a"] (by decide +kernel)
theorem helpFirst_wrong : ¬ ParseArgsIs @helpFirst := wrong_of ["-h"] (by decide +kernel)
theorem emptyIsArgv_wrong : ¬ ParseArgsIs @emptyIsArgv := wrong_of [] (by decide +kernel)

/-- The entry: the outcome for every world, state and list of arguments; no other function has it; and what the namespace is. -/
def ParseArgsLaw : Prop :=
  ParseArgsIs @parseArgsR ∧
  (∀ f : ParseArgsFn, ParseArgsIs f → ∀ (E σ O F : Type) (W : CliSys E σ O F) args s, f W args s = parseArgsR W args s) ∧
  NamespaceLaw ∧ PlainLaw

theorem parseArgsLaw_proven : ParseArgsLaw :=
  ⟨parseArgs_is, fun _ h _ _ _ _ W args s => parseArgs_unique h W args s, namespaceLaw_proven, plainLaw_proven⟩

/-- The wrong functions of the entry. -/
def ParseArgsWrong : Prop :=
  ¬ ParseArgsIs @noMutex ∧ ¬ ParseArgsIs @constWrong ∧ ¬ ParseArgsIs @intIsFloat ∧ ¬ ParseArgsIs @inputOne ∧
  ¬ ParseArgsIs @choiceOne ∧ ¬ ParseArgsIs @plainHelp ∧ ¬ ParseArgsIs @helpFirst ∧ ¬ ParseArgsIs @emptyIsArgv

theorem parseArgsWrong_proven : ParseArgsWrong :=
  ⟨noMutex_wrong, constWrong_wrong, intIsFloat_wrong, inputOne_wrong, choiceOne_wrong, plainHelp_wrong, helpFirst_wrong,
    emptyIsArgv_wrong⟩

end PyLean.CoreLibs.Rand.Cli
