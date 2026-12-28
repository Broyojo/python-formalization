import PyLean.CoreLibs.CalStat.CalArgs

/-! `calendar.main(args)`, the whole body: from the words of the command line to what is written, and the exit status. The wrong functions after it. -/

namespace PyLean.CoreLibs.CalStat.CalArgs

open PyLean PyLean.CoreLibs.CalStat PyLean.CoreLibs.ArgMod.Cmd
open PyLean.CoreLibs.ArgMod (Act Parser Exc Val)
open PyLean.CoreLibs.Cli (PStr cs)

/-- What the body reads outside of its arguments: the terminal, `sys.stdout`, the locales, the codecs and `date.today()`. -/
structure Env (F : Type) where
  cenv : ColorEnv F
  sys : SysFiles F
  out : StdoutOps
  locale : LocaleEnv
  locName : Str → Str → String
  lookup : Str → Py (Char → Option (List Nat))
  today : Date
def Env.body {F : Type} (W : Env F) (o : Options) : Logged MainOut Unit := mainBody W.cenv W.sys W.out W.locale W.locName W.lookup W.today o

/-- What goes to `sys.stdout`, how it ends, and what the outside is after it. -/
abbrev Ran (σ : Type) := List MainOut × Except (Exc (CObj PyExc)) Unit × σ
abbrev CmdFn := {σ F : Type} → Shell σ PyExc → Env F → Option (List PStr) → σ → Ran σ

def needsEncoding : PStr := cs "if --locale is specified --encoding is required"
def ended {σ : Type} (x : List MainOut × Py Unit) (s : σ) : Ran σ := (x.1, match x.2 with | .ok _ => .ok () | .error e => .error (.user (.exn e)), s)

/-- `main(args)`, :879-993, with any parser. -/
def cmdWith (P : Parser (CObj PyExc)) : CmdFn := fun S W args s =>
  match command S P args s with
  | (.error e, s) => ([], .error e, s)
  | (.ok ns, s) =>
    let o := optionsOf ns
    if strTruthy o.locale && !strTruthy o.encoding then ([], thenExit (S.printError P needsEncoding) 2 s)
    else ended (W.body o) s
def main : CmdFn := cmdWith calParser

/-- `f` is `main(args)`: the parser is made and reads `args`, or `sys.argv[1:]` for None; if it refuses them, or prints the help, that is the end and nothing goes to `sys.stdout`.
A locale without an encoding (or with an empty one) is refused by `parser.error`. Else the body follows with the options read (`MainExact` says what it writes); its exception goes out. -/
def MainCmdIs (f : CmdFn) : Prop :=
  ∀ (σ F : Type) (S : Shell σ PyExc) (W : Env F) (args : Option (List PStr)) (s : σ),
    (∀ e s', command S calParser args s = (.error e, s') → f S W args s = ([], .error e, s')) ∧
    ∀ ns s', command S calParser args s = (.ok ns, s') → let o := optionsOf ns
      (strTruthy o.locale = true ∧ strTruthy o.encoding = false → f S W args s = ([], thenExit (S.printError calParser needsEncoding) 2 s')) ∧
      (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) →
        (∀ w, W.body o = (w, .ok ()) → f S W args s = (w, .ok (), s')) ∧
        ∀ w e, W.body o = (w, .error e) → f S W args s = (w, .error (.user (.exn e)), s'))

theorem main_is : MainCmdIs main := by
  intro σ F S W args s
  refine ⟨fun e s' h => ?_, fun ns s' h => ⟨fun hl => ?_, fun hl => ⟨fun w hw => ?_, fun w e hw => ?_⟩⟩⟩
  · unfold main cmdWith; dsimp only; rw [h]
  · unfold main cmdWith; dsimp only; rw [h]; dsimp only; rw [if_pos (by rw [hl.1, hl.2]; rfl)]
  all_goals
    unfold main cmdWith; dsimp only; rw [h]; dsimp only
    rw [if_neg (by intro hh; apply hl; simpa using hh), hw]; rfl
theorem main_unique {f : CmdFn} (h : MainCmdIs f) {σ F : Type} (S : Shell σ PyExc) (W : Env F) (args : Option (List PStr)) (s : σ) : f S W args s = main S W args s := by
  obtain ⟨h1, h2⟩ := h σ F S W args s
  obtain ⟨k1, k2⟩ := main_is σ F S W args s
  rcases hc : command S calParser args s with ⟨e | ns, s'⟩
  · exact (h1 e s' hc).trans (k1 e s' hc).symm
  · obtain ⟨a1, a2⟩ := h2 ns s' hc
    obtain ⟨b1, b2⟩ := k2 ns s' hc
    by_cases hl : strTruthy (optionsOf ns).locale = true ∧ strTruthy (optionsOf ns).encoding = false
    · exact (a1 hl).trans (b1 hl).symm
    · rcases hw : W.body (optionsOf ns) with ⟨w, e | u⟩
      · exact ((a2 hl).2 w e hw).trans ((b2 hl).2 w e hw).symm
      · exact ((a2 hl).1 w hw).trans ((b2 hl).1 w hw).symm

/-- The entry: the whole of `main(args)`, no other function has these outcomes, and what a command line means. -/
def CalCmdLaw : Prop := MainCmdIs main ∧
  (∀ f : CmdFn, MainCmdIs f → ∀ (σ F : Type) (S : Shell σ PyExc) (W : Env F) (args : Option (List PStr)) (s : σ), f S W args s = main S W args s) ∧ TableLaw
theorem calCmdLaw_proven : CalCmdLaw := ⟨main_is, fun _ h _ _ S W a s => main_unique h S W a s, tableLaw_proven⟩

/-! ### Wrong functions -/

/-- The parser with one action changed. -/
def change (n : Nat) (g : Act (CObj PyExc) → Act (CObj PyExc)) : Parser (CObj PyExc) :=
  let P : Parser (CObj PyExc) := calParser
  let h (a : Act (CObj PyExc)) := if a.id = n then g a else a
  { P with acts := P.acts.map h, optMap := P.optMap.map fun p => (p.1, h p.2) }
/-- Four months in a row without `-m`. -/
def wMonths : Parser (CObj PyExc) := change 4 fun a => { a with dflt := .int 4 }
/-- The words are read as the month and the year. -/
def wOrder : Parser (CObj PyExc) := change 10 fun a => { a with dest := cs "month" }
/-- A locale without an encoding is not refused. -/
def wLocale : CmdFn := fun S W args s => match command S calParser args s with
  | (.error e, s) => ([], .error e, s)
  | (.ok ns, s) => ended (W.body (optionsOf ns)) s
/-- `args` is not used. -/
def wArgv : CmdFn := fun S W _ s => main S W none s
/-- `type` may be anything. -/
def wType : CmdFn := cmdWith (change 8 fun a => { a with choices := .none })
/-- The exception of the body is the exit status 1. -/
def wExit : CmdFn := fun S W args s => match main S W args s with
  | (w, .error (.user _), s) => (w, .error (.exit 1), s)
  | r => r

/-- The OverflowError of a year page that is too wide does not come out. -/
def wWide : CmdFn := fun S W args s => match main S W args s with
  | (w, .error (.user (.exn (.overflowError _))), s) => (w, .ok (), s)
  | r => r

/-- The words that `int()` takes in the small world. -/
def small (s : PStr) : Option Int := if s = cs "3" then some 3 else if s = cs "13" then some 13 else if s = cs "-99999999999999999999" then some (-99999999999999999999) else none
/-- A world for them: the log has the messages of `error`. -/
def shell (argv : List PStr) (toInt : PStr → Option Int) (hint : PStr → List PStr → Option PStr) : Shell (List PStr) PyExc where
  toInt := toInt
  digit c := 48 ≤ c && c ≤ 57
  closest := hint
  newParser s := (.ok (), s)
  argv s := (.ok argv, s)
  printError _ m s := (.ok (), m :: s)
  printHelp _ s := (.ok (), cs "help" :: s)

/-- How it ends: well, with an exception of Python, or with an exit status. -/
def code : Except (Exc (CObj PyExc)) Unit → Int
  | .ok _ => -1
  | .error (.exit n) => n
  | .error _ => -2
/-- The outcome on a command line, without what the body writes. -/
def seen (f : CmdFn) (W : Env Unit) (args : List String) : Int × List PStr :=
  let r := (f (shell [] small fun _ _ => none) W (some (args.map cs)) []).2
  (code r.1, r.2)
/-- A world whose `sys.stdout` has no `write` and no `buffer`, so that nothing is written. -/
def mute : Env Unit where
  cenv := ⟨fun _ => .error (.valueError "closed"), noColorAnsi⟩
  sys := ⟨(), ()⟩
  out := ⟨some (.valueError "buffer"), none, some (.valueError "write"), fun _ => none, fun _ => none⟩
  locale := ⟨"C", "C", fun _ => false, fun _ => default⟩
  locName _ _ := ""
  lookup _ := .error (.valueError "codec")
  today := (2000, 1, 1)
theorem wrong_of {f : CmdFn} (args : List String) (h : seen f mute args ≠ seen main mute args) : ¬MainCmdIs f :=
  fun hf => h (congrArg (fun r : Ran (List PStr) => (code r.2.1, r.2.2)) (main_unique hf _ _ _ _))
/-- Refused by the first line of `TableLaw`. -/
theorem wMonths_no : ¬∀ (σ : Type) (S : Shell σ PyExc), Gives S wMonths optionsOf [] {} := fun h => by
  have h1 := congrArg (fun r => match r.1 with | .ok (o : Options) => o.months | .error _ => 0) (h _ (shell [] small fun _ _ => none) [])
  exact absurd h1 (by decide +kernel)
/-- Refused by the second line. -/
theorem wOrder_no : ¬∀ (σ : Type) (S : Shell σ PyExc) (v : PStr) (n : Int), S.toInt v = some n → Dashless v → Gives S wOrder optionsOf [v] { year := some n } := fun h => by
  have h1 := congrArg (fun r => match r.1 with | .ok (o : Options) => o.year | .error _ => none) (h _ (shell [] small fun _ _ => none) (cs "3") 3 (by decide +kernel) (by unfold Dashless; decide +kernel) [])
  exact absurd h1 (by decide +kernel)
theorem wLocale_no : ¬MainCmdIs wLocale := wrong_of ["-L", "x"] (by decide +kernel)
theorem wArgv_no : ¬MainCmdIs wArgv := wrong_of ["x"] (by decide +kernel)
theorem wType_no : ¬MainCmdIs wType := wrong_of ["-t", "x"] (by decide +kernel)
theorem wExit_no : ¬MainCmdIs wExit := wrong_of ["3", "13"] (by decide +kernel)
/-- A world where nothing fails -/
def loud : Env Unit := { mute with cenv := ⟨fun _ => .ok false, noColorAnsi⟩, out := ⟨none, none, none, fun _ => none, fun _ => none⟩ }
theorem wWide_no : ¬MainCmdIs wWide := fun hf => by
  have h : seen wWide loud ["-m", "-99999999999999999999", "3"] = seen main loud ["-m", "-99999999999999999999", "3"] :=
    congrArg (fun r : Ran (List PStr) => (code r.2.1, r.2.2)) (main_unique hf _ _ _ _)
  exact absurd h (by decide +kernel)
def CalCmdWrong : Prop := (¬∀ (σ : Type) (S : Shell σ PyExc), Gives S wMonths optionsOf [] {}) ∧
  (¬∀ (σ : Type) (S : Shell σ PyExc) (v : PStr) (n : Int), S.toInt v = some n → Dashless v → Gives S wOrder optionsOf [v] { year := some n }) ∧ ¬MainCmdIs wLocale ∧ ¬MainCmdIs wArgv ∧ ¬MainCmdIs wType ∧ ¬MainCmdIs wExit ∧ ¬MainCmdIs wWide
theorem calCmdWrong_proven : CalCmdWrong := ⟨wMonths_no, wOrder_no, wLocale_no, wArgv_no, wType_no, wExit_no, wWide_no⟩
end PyLean.CoreLibs.CalStat.CalArgs
