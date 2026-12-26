import PyLean.CoreLibs.Cli.Argparse

/-!
A small world for the wrong functions: every operation writes a line to the state, an object is a text, and an exception is a
number, the exit code of a `SystemExit` or one of those below.
-/

namespace PyLean.CoreLibs.Cli

open PyLean PyLean.CoreLibs.Cli.Argparse

instance outDec {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- `int(s)` of a few ASCII digits. -/
def smallInt (s : PStr) : Option Int :=
  if s ≠ [] ∧ s.all (fun c => 48 ≤ c && c ≤ 57) then some (s.foldl (fun n c => n * 10 + (c - 48)) 0 : Nat) else none

def demoEnv : Env Nat where
  toInt := smallInt
  toFloat s := (smallInt s).map Int.toNat
  digit c := 48 ≤ c && c ≤ 57
  closest _ _ := none

namespace Demo

abbrev Log := List PStr

def logX {α : Type} (l : PStr) (a : α) : XM Int Log α := fun s => (.ok a, s ++ [l])

/-- `argv` is `sys.argv`; `fails` are the paths that cannot be opened, with the exception. -/
def sys (argv : List PStr) (fails : List (PStr × Int) := []) : Sys Int Log PStr where
  str := id
  argv := pure argv
  attr n := pure (cs n)
  setStdout o := logX (cs "stdout = " ++ o) ()
  get o n := pure (o ++ cs "." ++ cs n)
  meth o n := logX (o ++ cs "." ++ cs n ++ cs "()") (cs "0")
  call o t := logX (o ++ cs ": " ++ t) ()
  truth o := pure (o ≠ [] ∧ o ≠ cs "0")
  openRb p := match fails.lookup p with
    | some e => fun s => (.error e, s ++ [cs "open " ++ p])
    | none => logX (cs "open " ++ p) p
  enter o := logX (cs "enter " ++ o) ()
  exit o := logX (cs "exit " ++ o) ()
  print o := logX (cs "print " ++ o) ()
  text o := pure o
  decimal o := pure o
  excText e := pure (cs (toString e))
  excArg _ n := pure (cs (toString n))
  isA c e := c = "OSError" ∧ e = 101 ∨ c = "Exception" ∧ (e = 101 ∨ e = 102) ∨ c = "KeyboardInterrupt" ∧ e = 103
  sysExit n := n
  noArgv0 := 102
  out := -1
  out_isA c := by simp

def cli (argv : List PStr) (fails : List (PStr × Int) := []) : CliSys Int Log PStr Nat where
  toSys := sys argv fails
  toEnv := demoEnv
  newParser := if argv = [] then raise 102 else pure ()
  argv1 := pure (argv.drop 1)
  printHelp P := logX (cs ("help " ++ P.formatter)) ()
  printError _ m := logX (cs "error: " ++ m) ()
  formatHelp P := logX (cs ("format " ++ P.formatter)) (cs P.formatter)

end Demo
end PyLean.CoreLibs.Cli
