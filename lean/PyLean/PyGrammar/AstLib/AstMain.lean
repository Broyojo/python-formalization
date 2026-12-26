import PyLean.CoreLibs.Cli.ArgparseLaws
import PyLean.CoreLibs.Cli.Demo

/-!
`main(args)` of Lib/ast.py:663-715, `python -m ast`, over an arbitrary world: `sys`, the file, `ast.parse`, `ast.dump` and
`can_colorize` are operations that can raise, change anything and answer differently each time.

Limits: `import argparse`, `import sys` and the import of `_colorize` do not fail; `args` is `None` or a list of exact `str`;
`__exit__` of an open file gives a false value.
-/

namespace PyLean.PyGrammar.AstMain

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

/-- What `main` uses besides `sys` and the parser. -/
structure ASys (E σ O F : Type) extends CliSys E σ O F where
  /-- `parse(source, name, mode, type_comments=, feature_version=, optimize=)`. -/
  parseA : O → PStr → PStr → Bool → Option (Int × Int) → Int → XM E σ O
  /-- `can_colorize(file=o)`. -/
  canColorize : O → XM E σ O
  /-- `dump(tree, include_attributes=, color=, indent=, show_empty=)`. -/
  dump : O → Bool → O → Int → Bool → XM E σ O

variable {E σ O F α : Type}

/-- The parser, Lib/ast.py:667-688. -/
def astParser : Parser F where
  formatter := "ArgumentDefaultsHelpFormatter"
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help
      help := some (cs "show this help message and exit") },
    { dest := "infile", nargs := .opt, dflt := .str (cs "-"), help := some (cs "the file to parse; defaults to `stdin`") },
    { opts := [cs "-m", cs "--mode"], dest := "mode", dflt := .str (cs "exec")
      choices := some [cs "exec", cs "single", cs "eval", cs "func_type"]
      help := some (cs "specify what kind of code must be parsed") },
    { opts := [cs "--no-type-comments"], dest := "no_type_comments", nargs := .zero, kind := .const false, dflt := .bool true
      const := .bool false, help := some (cs "don't add information about type comments") },
    { opts := [cs "-a", cs "--include-attributes"], dest := "include_attributes", nargs := .zero, kind := .const true
      dflt := .bool false, const := .bool true
      help := some (cs "include attributes such as line numbers and column offsets") },
    { opts := [cs "-i", cs "--indent"], dest := "indent", ty := .int, dflt := .int 3
      help := some (cs "indentation of nodes (number of spaces)") },
    { opts := [cs "--feature-version"], dest := "feature_version", metavar := some (cs "VERSION")
      help := some (cs "Python version in the format `3.x` (for example, `3.10`)") },
    { opts := [cs "-O", cs "--optimize"], dest := "optimize", ty := .int, dflt := .int (-1), metavar := some (cs "LEVEL")
      help := some (cs "optimization level for parser") },
    { opts := [cs "--show-empty"], dest := "show_empty", nargs := .zero, kind := .const true, dflt := .bool false
      const := .bool true, help := some (cs "show empty lists and fields in dump output") }]

/-- `s.split('.', 1)`: before the first dot, and after it if there is one. -/
def splitDot : PStr → PStr × Option PStr
  | [] => ([], none)
  | c :: l => if c = 46 then ([], some l) else (c :: (splitDot l).1, (splitDot l).2)

/-- `major, minor = map(int, s.split('.', 1))`: `none` for a `ValueError`, of `int` or because there is one part only. -/
def version (V : Env F) (s : PStr) : Option (Int × Int) :=
  match splitDot s with
  | (a, some b) => match V.toInt a, V.toInt b with
    | some x, some y => some (x, y)
    | _, _ => none
  | (_, none) => none

def badVersion : PStr := cs "Invalid format for --feature-version; expected format 3.x (for example, 3.10)"

/-- Lib/ast.py:700-708. -/
def featureVersion (W : ASys E σ O F) (v : PStr) : XM E σ (Option (Int × Int)) :=
  if v ≠ [] then
    match version W.toEnv v with
    | some p => pure (some p)
    | none => W.toCliSys.error astParser badVersion
  else pure none

/-- What `main` does after the source is read, Lib/ast.py:699-715. -/
def rest (W : ASys E σ O F) (ns : NS F) (name : PStr) (source : O) : XM E σ Unit := do
  let fv ← featureVersion W (ns.str "feature_version")
  let tree ← W.parseA source name (ns.str "mode") (ns.bool "no_type_comments") fv (ns.int "optimize")
  let o ← W.attr "stdout"
  let color ← W.canColorize o
  let text ← W.dump tree (ns.bool "include_attributes") color (ns.int "indent") (ns.bool "show_empty")
  W.print text

/-- `main(args)`, Lib/ast.py:663-715. -/
def main (W : ASys E σ O F) (args : Option (List PStr)) : XM E σ Unit := do
  let ns ← parseArgs W.toCliSys astParser args
  let infile := ns.str "infile"
  if infile = [45] then do
    let i ← W.attr "stdin"
    let b ← W.get i "buffer"
    let source ← W.meth b "read"
    rest W ns (cs "<stdin>") source
  else do
    let f ← W.openRb infile
    W.enter f
    let source ← finallyX (W.meth f "read") (W.exit f)
    rest W ns infile source

/-! ### The statement -/

/-- After the source is read: the version, `parse`, `can_colorize` of the `sys.stdout` of that moment, `dump`, `print`. -/
def RestThen (W : ASys E σ O F) (ns : NS F) (name : PStr) (R : Out E σ Unit) (source : O) (s : σ) : Prop :=
  let go : Option (Int × Int) → Prop := fun fv =>
    Then (W.parseA source name (ns.str "mode") (ns.bool "no_type_comments") fv (ns.int "optimize") s) R fun tree s =>
    Then (W.attr "stdout" s) R fun o s =>
    Then (W.canColorize o s) R fun color s =>
    Then (W.dump tree (ns.bool "include_attributes") color (ns.int "indent") (ns.bool "show_empty") s) R fun text s => R = W.print text s
  let v := ns.str "feature_version"
  (v = [] → go none) ∧
  (∀ a b x y, v = a ++ 46 :: b → 46 ∉ a → W.toInt a = some x → W.toInt b = some y → go (some (x, y))) ∧
  (v ≠ [] → (∀ a b, v = a ++ 46 :: b → 46 ∉ a → W.toInt a = none ∨ W.toInt b = none) →
    Then (W.printError astParser badVersion s) R fun _ s => R = (.error (W.sysExit 2), s))

/-- `R` is the outcome of `main(args)`: the whole source is read before anything else is looked at, and a file is closed again
whatever `read` does. -/
def MainThen (W : ASys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ Unit) : Prop :=
  ParseThen W.toCliSys astParser args s R fun ns s =>
    (ns.str "infile" = [45] →
      Then (W.attr "stdin" s) R fun i s => Then (W.get i "buffer" s) R fun b s =>
      Then (W.meth b "read" s) R (RestThen W ns (cs "<stdin>") R)) ∧
    (ns.str "infile" ≠ [45] →
      Then (W.openRb (ns.str "infile") s) R fun f s => Then (W.enter f s) R fun _ s =>
      Then (W.exit f (W.meth f "read" s).2) R fun _ s' =>
      Then ((W.meth f "read" s).1, s') R (RestThen W ns (ns.str "infile") R))

abbrev MainFn := {E σ O F : Type} → ASys E σ O F → Option (List PStr) → XM E σ Unit
def MainIs (f : MainFn) : Prop := ∀ (E σ O F : Type) (W : ASys E σ O F) args (s : σ), MainThen W args s (f W args s)

theorem splitDot_none : ∀ s : PStr, (splitDot s).2 = none ↔ 46 ∉ s
  | [] => by simp [splitDot]
  | c :: l => by
    unfold splitDot
    by_cases h : c = 46
    · simp [h]
    · simp only [h, ite_false, splitDot_none l, List.mem_cons, not_or]; exact ⟨fun k => ⟨fun e => h e.symm, k⟩, fun k => k.2⟩

theorem splitDot_some : ∀ (s a b : PStr), splitDot s = (a, some b) ↔ s = a ++ 46 :: b ∧ 46 ∉ a
  | [], a, b => by simp [splitDot]
  | c :: l, a, b => by
    unfold splitDot
    by_cases h : c = 46
    · subst h
      simp only [ite_true, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨he, hn⟩
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq, true_and] at he; exact ⟨rfl, he⟩
        | cons d a => simp only [List.cons_append, List.cons.injEq] at he; exact absurd (he.1 ▸ List.mem_cons_self ..) hn
    · simp only [h, ite_false]
      cases a with
      | nil =>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and, List.nil_append, List.cons.injEq, h]
      | cons d a =>
        have ih := splitDot_some l a b
        rw [Prod.ext_iff] at ih
        simp only [Prod.mk.injEq, List.cons.injEq, List.cons_append, List.mem_cons, not_or]
        constructor
        · rintro ⟨⟨rfl, h1⟩, h2⟩
          obtain ⟨h3, h4⟩ := ih.1 ⟨h1, h2⟩
          exact ⟨⟨rfl, h3⟩, fun e => h e.symm, h4⟩
        · rintro ⟨⟨rfl, h3⟩, _, h4⟩
          obtain ⟨h1, h2⟩ := ih.2 ⟨h3, h4⟩
          exact ⟨⟨rfl, h1⟩, h2⟩

theorem version_some (V : Env F) (v : PStr) (x y : Int) :
    version V v = some (x, y) ↔ ∃ a b, v = a ++ 46 :: b ∧ 46 ∉ a ∧ V.toInt a = some x ∧ V.toInt b = some y := by
  unfold version
  constructor
  · intro h
    split at h
    · rename_i a b hs
      split at h
      · rename_i x' y' hx hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := (splitDot_some _ _ _).1 hs
        exact ⟨a, b, h1, h2, hx, hy⟩
      · simp at h
    · simp at h
  · rintro ⟨a, b, h1, h2, hx, hy⟩
    rw [(splitDot_some _ _ _).2 ⟨h1, h2⟩]; dsimp only; rw [hx, hy]

theorem version_none (V : Env F) (v : PStr) :
    version V v = none ↔ ∀ a b, v = a ++ 46 :: b → 46 ∉ a → V.toInt a = none ∨ V.toInt b = none := by
  constructor
  · intro h a b h1 h2
    cases hx : V.toInt a with
    | none => exact .inl rfl
    | some x => cases hy : V.toInt b with
      | none => exact .inr rfl
      | some y => rw [(version_some V v x y).2 ⟨a, b, h1, h2, hx, hy⟩] at h; simp at h
  · intro h
    cases hv : version V v with
    | none => rfl
    | some p =>
      obtain ⟨a, b, h1, h2, hx, hy⟩ := (version_some V v p.1 p.2).1 hv
      rcases h a b h1 h2 with h | h
      · rw [h] at hx; simp at hx
      · rw [h] at hy; simp at hy

theorem rest_iff (W : ASys E σ O F) (ns : NS F) (name : PStr) (source : O) (s : σ) (R : Out E σ Unit) :
    RestThen W ns name R source s ↔ Then (rest W ns name source s) R fun a s => R = (.ok a, s) := by
  unfold RestThen rest featureVersion
  generalize ns.str "feature_version" = v
  dsimp only
  by_cases hv : v = []
  · subst hv
    simp only [forall_const, ne_eq, not_true_eq_false, false_implies, and_true, ite_false, then_bind, then_pure]
    simp only [then_last]
    refine ⟨fun h => h.1, fun h => ⟨h, fun a b x y he => ?_⟩⟩
    simp at he
  · simp only [hv, false_implies, true_and, ne_eq, not_false_eq_true, forall_const, ite_true]
    cases hver : version W.toEnv v with
    | none =>
      rw [version_none] at hver
      simp only [CliSys.error, then_bind, then_raise]
      constructor
      · exact fun h => h.2 hver
      · refine fun h => ⟨fun a b x y h1 h2 hx hy => ?_, fun _ => h⟩
        rcases hver a b h1 h2 with h | h
        · rw [h] at hx; simp at hx
        · rw [h] at hy; simp at hy
    | some p =>
      have hp := (version_some W.toEnv v p.1 p.2).1 hver
      obtain ⟨a, b, h1, h2, hx, hy⟩ := hp
      simp only [then_bind, then_pure]
      simp only [then_last]
      constructor
      · exact fun h => h.1 a b p.1 p.2 h1 h2 hx hy
      · refine fun h => ⟨fun a' b' x y h1' h2' hx' hy' => ?_, fun hn => ?_⟩
        · have := (version_some W.toEnv v x y).2 ⟨a', b', h1', h2', hx', hy'⟩
          rw [hver, Option.some.injEq] at this; subst this; exact h
        · rcases hn a b h1 h2 with h | h
          · rw [h] at hx; simp at hx
          · rw [h] at hy; simp at hy

theorem rest_eq (W : ASys E σ O F) (ns : NS F) (name : PStr) (R : Out E σ Unit) :
    RestThen W ns name R = fun source s => Then (rest W ns name source s) R fun a s => R = (.ok a, s) := by
  funext source s; exact propext (rest_iff W ns name source s R)

theorem main_iff (W : ASys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ Unit) :
    MainThen W args s R ↔ R = main W args s := by
  rw [← then_last (main W args s) R]
  unfold MainThen main
  rw [then_bind, parse_iff]
  refine then_congr fun ns s => ?_
  by_cases hf : ns.str "infile" = [45]
  · simp only [hf, ne_eq, not_true_eq_false, false_implies, and_true, forall_const, ite_true, then_bind, rest_eq]
  · simp only [hf, ne_eq, not_false_eq_true, false_implies, true_and, forall_const, ite_false, then_bind, then_finally, rest_eq]

theorem main_is : MainIs @main := fun _ _ _ _ W args s => (main_iff W args s _).2 rfl
theorem main_unique {f : MainFn} (h : MainIs f) (W : ASys E σ O F) (args : Option (List PStr)) (s : σ) : f W args s = main W args s :=
  (main_iff W args s _).1 (h E σ O F W args s)

/-! ### The command line -/

/-- What a command line without options means: the defaults, with the file if there is one; more are refused. -/
def PlainLaw : Prop :=
  ∀ (F : Type) (V : Env F) (args : List PStr), (∀ s ∈ args, Plain s) →
    let ns (f : PStr) : NS F := [("infile", .str f), ("mode", .str (cs "exec")), ("no_type_comments", .bool true),
      ("include_attributes", .bool false), ("indent", .int 3), ("feature_version", .none), ("optimize", .int (-1)),
      ("show_empty", .bool false)]
    parse V astParser args = match args with
      | [] => .ok (ns (cs "-"))
      | [f] => .ok (ns f)
      | _ :: rest => .error (.error (cs "unrecognized arguments: " ++ join [32] rest))

theorem plainLaw_proven : PlainLaw := by
  intro F V args h
  have := parse_plain V (astParser : Parser F) rfl { dest := "infile", nargs := .opt, dflt := .str (cs "-")
                                                     help := some (cs "the file to parse; defaults to `stdin`") } rfl rfl args h
  dsimp only at this ⊢
  rw [this]
  match args with
  | [] => rfl
  | [f] => rfl
  | f :: g :: rest =>
    rw [ite_eq_left rfl, show min (f :: g :: rest).length 1 = 1 by simp only [List.length_cons]; omega]
    rfl

/-! ### Wrong functions -/

/-- `main` with another parser and other parts. -/
def mainWith (P : {F : Type} → Parser F) (fv : {E σ O F : Type} → ASys E σ O F → PStr → XM E σ (Option (Int × Int)))
    (stdinName : PStr) (flip : Bool) : MainFn := fun W args => do
  let ns ← parseArgs W.toCliSys P args
  let infile := ns.str "infile"
  let go (name : PStr) (source : _) := do
    let v ← fv W (ns.str "feature_version")
    let tree ← W.parseA source name (ns.str "mode") (ns.bool "no_type_comments" != flip) v (ns.int "optimize")
    let o ← W.attr "stdout"
    let color ← W.canColorize o
    let text ← W.dump tree (ns.bool "include_attributes") color (ns.int "indent") (ns.bool "show_empty")
    W.print text
  if infile = [45] then do
    let i ← W.attr "stdin"
    let b ← W.get i "buffer"
    let source ← W.meth b "read"
    go stdinName source
  else do
    let f ← W.openRb infile
    W.enter f
    let source ← finallyX (W.meth f "read") (W.exit f)
    go infile source

/-- The parser with the action of `dest` changed. -/
def change (d : String) (f : {F : Type} → Act F → Act F) {F : Type} : Parser F :=
  { formatter := (astParser : Parser F).formatter, acts := (astParser : Parser F).acts.map fun a => if a.dest = d then f a else a }

/-- The flag means what its name says. -/
def flipped : MainFn := mainWith astParser featureVersion (cs "<stdin>") true
/-- `-` is the name in the tree. -/
def dashName : MainFn := mainWith astParser featureVersion (cs "-") false
def indentTwo : MainFn := mainWith (change "indent" fun a => { a with dflt := .int 2 }) featureVersion (cs "<stdin>") false
def anyMode : MainFn := mainWith (change "mode" fun a => { a with choices := none }) featureVersion (cs "<stdin>") false
/-- A wrong version is left out. -/
def ignoresBad : MainFn := mainWith astParser (fun W v => pure (version W.toEnv v)) (cs "<stdin>") false
/-- `3` is `3.0`. -/
def majorOnly : MainFn := mainWith astParser (fun W v => match W.toInt v with
  | some x => pure (some (x, 0))
  | none => featureVersion W v) (cs "<stdin>") false

open Demo in
def world (argv : List String) : ASys Int Log PStr Nat where
  toCliSys := cli (argv.map cs)
  parseA src name mode tc fv opt := logX (cs s!"parse {tc} {fv} {opt}" ++ src ++ [32] ++ name ++ [32] ++ mode) (cs "tree")
  canColorize o := logX (cs "can_colorize " ++ o) (cs "0")
  dump t a c i e := logX (cs s!"dump {a} {i} {e}" ++ t ++ c) (cs "text")

theorem wrong_of {f : MainFn} (argv : List String) (h : f (world argv) none [] ≠ main (world argv) none []) : ¬ MainIs f :=
  fun hf => h (main_unique hf _ _ _)

theorem flipped_wrong : ¬ MainIs @flipped := wrong_of ["a"] (by decide +kernel)
theorem dashName_wrong : ¬ MainIs @dashName := wrong_of ["a"] (by decide +kernel)
theorem indentTwo_wrong : ¬ MainIs @indentTwo := wrong_of ["a"] (by decide +kernel)
theorem anyMode_wrong : ¬ MainIs @anyMode := wrong_of ["a", "-m", "x"] (by decide +kernel)
theorem ignoresBad_wrong : ¬ MainIs @ignoresBad := wrong_of ["a", "--feature-version", "3"] (by decide +kernel)
theorem majorOnly_wrong : ¬ MainIs @majorOnly := wrong_of ["a", "--feature-version", "3"] (by decide +kernel)

/-- The entry: the outcome for every world, state and list of arguments; no other function has it; and the defaults. -/
def MainLaw : Prop :=
  MainIs @main ∧
  (∀ f : MainFn, MainIs f → ∀ (E σ O F : Type) (W : ASys E σ O F) args (s : σ), f W args s = main W args s) ∧ PlainLaw

theorem mainLaw_proven : MainLaw := ⟨main_is, fun _ h _ _ _ _ W args s => main_unique h W args s, plainLaw_proven⟩

def MainWrong : Prop :=
  ¬ MainIs @flipped ∧ ¬ MainIs @dashName ∧ ¬ MainIs @indentTwo ∧ ¬ MainIs @anyMode ∧ ¬ MainIs @ignoresBad ∧ ¬ MainIs @majorOnly

theorem mainWrong_proven : MainWrong :=
  ⟨flipped_wrong, dashName_wrong, indentTwo_wrong, anyMode_wrong, ignoresBad_wrong, majorOnly_wrong⟩

end PyLean.PyGrammar.AstMain
