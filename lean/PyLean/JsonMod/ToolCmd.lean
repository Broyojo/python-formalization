import PyLean.JsonMod.ToolArgs
import PyLean.JsonMod.ScanToolTape

/-! `main()` of Lib/json/tool.py (:44-116), the whole body: from `sys.argv` to what is written and the exit status. -/

namespace PyLean.JsonMod.ToolArgs

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (Exn)
open PyLean.CoreLibs.ArgMod (Exc Parser Kind Act NArgs Val)
open PyLean.CoreLibs.ArgMod.Cmd

/-- How the program ends early: `SystemExit(2)` or `SystemExit(0)` of argparse, or an exception of the body. -/
abbrev End (O : Type) := Exc (CObj (Ended O))

abbrev CmdFn := {σ O : Type} → [DecidableEq O] → Shell σ (Ended O) → ToolWorld σ O → σ → Except (End O) Unit × σ

/-- `main()` with any parser. -/
def cmdWith (P : {E : Type} → Parser (CObj E)) : CmdFn := fun S W s =>
  match command S P none s with
  | (.error e, s) => (.error e, s)
  | (.ok ns, s) => match mainP W (optionsOf ns) s with
    | (.ok _, s) => (.ok (), s)
    | (.error e, s) => (.error (.user (.exn e)), s)
/-- `main()`, Lib/json/tool.py:44-116. -/
def main : CmdFn := cmdWith toolParser

/-- `f` is `main()`: the parser is made and reads `sys.argv[1:]`; if it refuses them, or prints the help, that is the end. Else the body follows (`BodySteps`) with the
options that it read; a `ValueError` of it is `SystemExit` with that exception as its argument, any other exception goes out. -/
def MainCmdIs (f : CmdFn) : Prop :=
  ∀ (σ O : Type) [DecidableEq O] (S : Shell σ (Ended O)) (W : ToolWorld σ O) (s : σ),
    (∀ e s', command S toolParser none s = (.error e, s') → f S W s = (.error e, s')) ∧
    ∀ ns s', command S toolParser none s = (.ok ns, s') → ∃ r, BodySteps W (optionsOf ns) s' r ∧
      (∀ t, r = (.ok (), t) → f S W s = (.ok (), t)) ∧
      ∀ e t, r = (.error e, t) → f S W s = (.error (.user (.exn (if isValueExn W e then .systemExit e else .exc e))), t)

theorem main_is : MainCmdIs main := by
  intro σ O _ S W s
  refine ⟨fun e s' h => ?_, fun ns s' h => ?_⟩
  · unfold main cmdWith; dsimp only; rw [h]
  · refine ⟨mainBody W (optionsOf ns) s', (body_iff W _ _ _).2 rfl, fun t ht => ?_, fun e t ht => ?_⟩
    · unfold main cmdWith mainP; dsimp only; rw [h]; dsimp only; rw [ht]
    · unfold main cmdWith mainP; dsimp only; rw [h]; dsimp only; rw [ht]
theorem main_unique {f : CmdFn} (h : MainCmdIs f) {σ O : Type} [DecidableEq O] (S : Shell σ (Ended O)) (W : ToolWorld σ O) (s : σ) : f S W s = main S W s := by
  obtain ⟨h1, h2⟩ := h σ O S W s
  obtain ⟨k1, k2⟩ := main_is σ O S W s
  rcases hc : command S toolParser none s with ⟨e | ns, s'⟩
  · exact (h1 e s' hc).trans (k1 e s' hc).symm
  · obtain ⟨r, hr, h3, h4⟩ := h2 ns s' hc
    obtain ⟨q, hq, k3, k4⟩ := k2 ns s' hc
    have : r = q := ((body_iff W _ _ _).1 hr).trans ((body_iff W _ _ _).1 hq).symm
    subst this
    rcases r with ⟨e | a, t⟩
    · exact (h4 e t rfl).trans (k4 e t rfl).symm
    · exact (h3 t rfl).trans (k3 t rfl).symm

/-- The entry: the whole of `main()`, no other function has these outcomes, and what a command line means. -/
def ToolCmdLaw : Prop := MainCmdIs main ∧
  (∀ f : CmdFn, MainCmdIs f → ∀ (σ O : Type) [DecidableEq O] (S : Shell σ (Ended O)) (W : ToolWorld σ O) (s : σ), f S W s = main S W s) ∧ TableLaw
theorem toolCmdLaw_proven : ToolCmdLaw := ⟨main_is, fun _ h _ _ _ S W s => main_unique h S W s, tableLaw_proven⟩

/-! ### Wrong functions -/

/-- The parser with one action changed. -/
def change (n : Nat) (g : {E : Type} → Act (CObj E) → Act (CObj E)) {E : Type} : Parser (CObj E) :=
  let P : Parser (CObj E) := toolParser
  let h (a : Act (CObj E)) := if a.id = n then g a else a
  { P with acts := P.acts.map h, optMap := P.optMap.map fun p => (p.1, h p.2) }
/-- The indent is 2 without an option. -/
def wIndent {E : Type} : Parser (CObj E) := change 6 fun a => { a with dflt := .int 2 }
/-- `infile` is `in` without an argument. -/
def wInfile : CmdFn := cmdWith (change 1 fun a => { a with dflt := .str (cs "in") })
/-- `--compact` and `--json-lines` change places. -/
def wNames : CmdFn := cmdWith (change 5 fun a => { a with dest := cs "compact" })
/-- The options for the indent do not exclude each other. -/
def wFree : CmdFn := cmdWith fun {E} => { (toolParser : Parser (CObj E)) with mutex := [] }
/-- A second file is refused. -/
def wOne : CmdFn := cmdWith fun {E} => { (toolParser : Parser (CObj E)) with acts := toolParser.acts.filter fun a => decide (a.id ≠ 2) }
/-- The arguments are not read. -/
def wNoArgs : CmdFn := fun S W s => match mainP W {} s with
  | (.ok _, s) => (.ok (), s)
  | (.error e, s) => (.error (.user (.exn e)), s)

/-- A world for them: `argv` as given; the usage and help go into the log. -/
def shell (argv : List PStr) (ints : List (PStr × Int)) : Shell St (Ended V) where
  toInt s := ints.lookup s
  digit c := 48 ≤ c && c ≤ 57
  closest _ _ := none
  newParser s := (.ok (), s)
  argv s := (.ok argv, s)
  printError _ m s := (.ok (), { s with log := .cons (.glob "usage") (.chain [.str m]) :: s.log })
  printHelp _ s := (.ok (), { s with log := .cons (.glob "help") .nil :: s.log })

theorem wrong_of {f : CmdFn} (argv : List String) (tape : List Any.Act)
    (h : f (shell (argv.map cs) []) (toolTape 4300 fun _ => .none) { tape := tape } ≠ main (shell (argv.map cs) []) (toolTape 4300 fun _ => .none) { tape := tape }) : ¬MainCmdIs f :=
  fun hf => h (main_unique hf _ _ _)

/-- It is refused by the first line of `TableLaw`. -/
theorem wIndent_no : ¬∀ (σ E : Type) [DecidableEq E] (S : Shell σ E), Gives S wIndent optionsOf [] {} := fun h => by
  have h1 := congrArg (fun r => match r.1 with | .ok (o : Options) => (match o.opts.indent with | .num n => n | _ => 0) | .error _ => 0) (h St (Ended V) (shell [] []) { tape := [] })
  exact absurd h1 (by decide +kernel)
theorem wInfile_no : ¬MainCmdIs wInfile := wrong_of [] [.err 3] (by decide +kernel)
theorem wNames_no : ¬MainCmdIs wNames := wrong_of ["--json-lines"] [.err 3] (by decide +kernel)
theorem wFree_no : ¬MainCmdIs wFree := wrong_of ["--tab", "--no-indent"] [.err 3] (by decide +kernel)
theorem wOne_no : ¬MainCmdIs wOne := wrong_of ["in", "out"] [.err 3] (by decide +kernel)
theorem wNoArgs_no : ¬MainCmdIs wNoArgs := wrong_of ["--json-lines"] [.err 3] (by decide +kernel)

def ToolCmdWrong : Prop := (¬∀ (σ E : Type) [DecidableEq E] (S : Shell σ E), Gives S wIndent optionsOf [] {}) ∧ ¬MainCmdIs wInfile ∧ ¬MainCmdIs wNames ∧ ¬MainCmdIs wFree ∧ ¬MainCmdIs wOne ∧ ¬MainCmdIs wNoArgs
theorem toolCmdWrong_proven : ToolCmdWrong := ⟨wIndent_no, wInfile_no, wNames_no, wFree_no, wOne_no, wNoArgs_no⟩

end PyLean.JsonMod.ToolArgs
