import PyLean.CoreLibs.TraceMod.Args
import PyLean.CoreLibs.TraceMod.MainWrong

/-! `main()` of Lib/trace.py from `sys.argv` on, and wrong functions. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceArgs
open PyLean PyLean.CoreLibs
open PyLean.CoreLibs.PstatsMod (tx Txt R digits)
open PyLean.CoreLibs.TraceMod (Opts optsOf traceParser Prog MainFn MainLaw mainBody main_one main_law exitWith)
open PyLean.CoreLibs.ArgMod.Cmd
open PyLean.CoreLibs.ArgMod (Act Parser NS)

/-- An exception of argparse as one of the program: SystemExit with its number, one of the outside as it is -/
def out : ArgMod.Exc (CObj PstatsMod.Exc) → PstatsMod.Exc
  | .user (.exn e) => e
  | .exit n => exitWith (if n < 0 then 45 :: digits n.natAbs else digits n.natAbs)
  | .py c m => .raised (tx c) m
  | .argType m => .raised (tx "ArgumentTypeError") m
  | .arg _ m => .raised (tx "ArgumentError") m
  | .user .int => .raised (tx "RuntimeError") []
/-- `parser.error(msg)` -/
def refusal {ω : Type} (S : Shell ω PstatsMod.Exc) (m : Txt) (w : ω) : PstatsMod.Exc × ω := match S.printError traceParser m w with
  | (.ok _, w) => (exitWith (digits 2), w)
  | (.error e, w) => (e, w)
abbrev CmdFn := ∀ {ω : Type}, Shell ω PstatsMod.Exc → Prog ω → ω → R Unit × ω
/-- `main()`, :604-746 -/
def main : CmdFn := fun S W w => match command S traceParser none w with
  | (.error e, w) => (.error (out e), w)
  | (.ok ns, w) => mainBody { W with refuse := refusal S } (optsOf ns) w
/-- The parser is made and reads `sys.argv[1:]`; what it raises (the exit after the help, the version or a refusal) goes out. Else the body runs with the options, whose law is `MainLaw`; `parser.error` in it prints to stderr and exits with 2. -/
def CmdLaw (f : CmdFn) : Prop := ∀ (g : MainFn), MainLaw @g → ∀ (ω : Type) (S : Shell ω PstatsMod.Exc) (W : Prog ω) w,
  (∀ e v, command S traceParser none w = (.error e, v) → f S W w = (.error (out e), v)) ∧
  ∀ ns v, command S traceParser none w = (.ok ns, v) → ∀ r : Txt → ω → PstatsMod.Exc × ω,
    (∀ m u, (∀ e z, S.printError traceParser m u = (.error e, z) → r m u = (e, z)) ∧ ∀ z, S.printError traceParser m u = (.ok (), z) → r m u = (exitWith (tx "2"), z)) →
    f S W w = g { W with refuse := r } (optsOf ns) v
theorem cmd_law : CmdLaw @main := by
  intro g hg ω S W w
  refine ⟨fun e v h => by simp only [main, h], fun ns v h r hr => ?_⟩
  have : r = refusal S := by
    funext m u
    unfold refusal
    rcases hp : S.printError traceParser m u with ⟨e | ⟨⟩, z⟩
    · exact (hr m u).1 _ _ hp
    · exact (hr m u).2 _ hp
  subst this
  rw [main_one hg]; simp only [main, h]

/-! ### Wrong functions -/

def change (n : Nat) (g : ∀ {E : Type}, Act (CObj E) → Act (CObj E)) {E : Type} : Parser (CObj E) :=
  let acts := (traceParser (E := E)).acts.map fun a => if a.id = n then g a else a
  { traceParser with acts := acts, optMap := acts.flatMap fun a => a.opts.map (·, a), mutex := (traceParser (E := E)).mutex.map fun m => { m with acts := acts.filter fun a => a.id = 6 ∨ a.id = 7 } }
/-- `-l` sets another option; `-r` and `-R` go together; the options behind the program are those of trace; the last `--ignore-module` alone counts; `--missing` is on from the start -/
def wP1 {E : Type} : Parser (CObj E) := change 4 fun a => { a with dest := tx "trackcalls" }
def wP2 {E : Type} : Parser (CObj E) := { traceParser with mutex := [] }
def wP3 {E : Type} : Parser (CObj E) := change 17 fun a => { a with nargs := .star }
def wP4 {E : Type} : Parser (CObj E) := change 13 fun a => { a with kind := .store }
def wP5 {E : Type} : Parser (CObj E) := change 10 fun a => { a with dflt := .bool true }
def sh (l : List Txt) : Shell (List Nat) PstatsMod.Exc where
  toInt _ := none
  digit c := 48 ≤ c && c ≤ 57
  closest _ _ := none
  newParser w := (.ok (), w)
  argv w := (.ok l, w)
  printError _ m w := (.ok (), m ++ w)
  printHelp _ w := (.ok (), 72 :: w)
  printText t w := (.ok (), t ++ w)
def look {P : ∀ {E : Type}, Parser (CObj E)} (a : List Txt) : Except (ArgMod.Exc (CObj PstatsMod.Exc)) Opts × List Nat := ((readArgs (sh []) P (some a) []).1.map optsOf, (readArgs (sh []) P (some a) []).2)
theorem wP1_no : ¬TableLaw @wP1 := fun h => absurd ((h _ _ (sh [])).2.1 ("-l", { listfuncs := true }) (by simp [flagOpts]) []) (by decide +kernel)
theorem wP2_no : ¬TableLaw @wP2 := fun h => absurd (congrArg (fun p => (p.1.map optsOf, p.2)) ((h _ _ (sh [])).2.2.2.2.2.2.1 [])) (by decide +kernel)
theorem wP3_no : ¬TableLaw @wP3 := fun h => absurd ((h _ _ (sh [])).2.2.2.2.2.1 ("-c", { count := true }) (by simp [flagOpts]) [112] (by decide) (.inl (by decide)) []) (by decide +kernel)
theorem wP4_no : ¬TableLaw @wP4 := fun h => absurd ((h _ _ (sh [])).2.2.1 ("--ignore-module", fun v => { ignoreModule := [v] }) (by simp [textOpts]) [112] (by decide) (.inl (by decide)) []) (by decide +kernel)
theorem wP5_no : ¬TableLaw @wP5 := fun h => absurd ((h _ _ (sh [])).1 []) (by decide +kernel)
/-- The version goes on; a refusal of the body ends well; the options of a first word are lost -/
def wCm1 : CmdFn := fun S W w => match command S traceParser none w with | (.error _, w) => (.ok (), w) | (.ok ns, w) => mainBody { W with refuse := refusal S } (optsOf ns) w
def wCm2 : CmdFn := fun S W w => match command S traceParser none w with | (.error e, w) => (.error (out e), w) | (.ok ns, w) => mainBody W (optsOf ns) w
def wCm3 : CmdFn := fun S W w => match command S traceParser none w with | (.error e, w) => (.error (out e), w) | (.ok ns, w) => mainBody { W with refuse := refusal S } { optsOf ns with arguments := [] } w
theorem cmd_one {f : CmdFn} (h : CmdLaw @f) {ω : Type} (S : Shell ω PstatsMod.Exc) (W : Prog ω) (w : ω) : f S W w = main S W w := by
  obtain ⟨a, b⟩ := h _ main_law ω S W w
  obtain ⟨c, d⟩ := cmd_law _ main_law ω S W w
  rcases hc : command S traceParser none w with ⟨e | ns, v⟩
  · exact (a _ _ hc).trans (c _ _ hc).symm
  · have hr : ∀ m u, (∀ e z, S.printError traceParser m u = (.error e, z) → refusal S m u = (e, z)) ∧ ∀ z, S.printError traceParser m u = (.ok (), z) → refusal S m u = (exitWith (tx "2"), z) :=
      fun m u => ⟨fun e z h => by unfold refusal; rw [h], fun z h => by unfold refusal; rw [h]; rfl⟩
    exact (b _ _ hc _ hr).trans (d _ _ hc _ hr).symm
theorem wCm1_no : ¬CmdLaw @wCm1 := fun h => absurd (cmd_one h (sh [tx "--version"]) (TraceMod.MW none) []) (by decide +kernel)
theorem wCm2_no : ¬CmdLaw @wCm2 := fun h => absurd (cmd_one h (sh []) (TraceMod.MW none) []) (by decide +kernel)
theorem wCm3_no : ¬CmdLaw @wCm3 := fun h => absurd (cmd_one h (sh [tx "-c", tx "p", tx "a"]) (TraceMod.MW none) []) (by decide +kernel)
end PyLean.CoreLibs.TraceArgs
