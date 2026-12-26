import PyLean.TextLibs.Base64Main
import PyLean.TextLibs.MainDemo

/-! Functions that are not `main` of Lib/base64.py: each differs from it on a small command line. -/

namespace PyLean.TextLibs.Base64Main

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.MainDemo
open PyLean.CoreLibs.Cli.Getopt (getopt Opts)
open PyLean.TextLibs.Base64 (Val BWorld)

/-- `main` with other parts: what a wrong command line does, how the options are read, and the two ways to go on. -/
def mainWith (bad : {σ : Type} → MSys σ → PStr → PStr → XM PyExc σ Unit) (pick : Bool → Opts → Option Bool)
    (file : {σ : Type} → MSys σ → Bool → PStr → XM PyExc σ Unit) (input : {σ : Type} → MSys σ → XM PyExc σ Val) : MainFn := fun W => do
  let argv ← W.argv
  match argv with
  | [] => raise W.noArgv0
  | a :: _ =>
    let argv ← W.argv
    match getopt (argv.drop 1) (cs "hdeu") with
    | .error msg => bad W a msg
    | .ok (opts, args) =>
      match pick false opts, args with
      | none, _ => W.print (W.str (usage a))
      | some dec, args =>
        if args ≠ [] ∧ args.head? ≠ some [45] then file W dec (args.headD [])
        else do
          let b ← input W
          let o ← outBuffer W
          func W dec b o

/-- The texts go to the `sys.stdout` that is there. -/
def usageOnStdout : MainFn := mainWith (fun W a msg => do
  W.print (W.str msg); W.print (W.str (usage a)); raise (W.sysExit 2)) pick onFile stdinBuffer
/-- Exit code 1. -/
def exitOne : MainFn := mainWith (fun W a msg => do
  let e ← W.attr "stderr"
  W.setStdout e; W.print (W.str msg); W.print (W.str (usage a)); raise (W.sysExit 1)) pick onFile stdinBuffer
/-- The first of `-e`, `-d` and `-u` decides. -/
def firstWins : MainFn := mainWith badArgs (fun d l => if l.any (·.1 = cs "-h") then none else
  some ((l.head?.map fun p => decide (p.1 ≠ cs "-e")).getD d)) onFile stdinBuffer
/-- `-u` is not known. -/
def noU : MainFn := mainWith badArgs (fun d l => pick d (l.filter (·.1 ≠ cs "-u"))) onFile stdinBuffer
/-- The file is closed only after a success. -/
def closeOnSuccess : MainFn := mainWith badArgs pick (fun W dec file => do
  let f ← W.openRb file
  W.enter f
  let o ← outBuffer W
  func W dec f o
  W.exit f) stdinBuffer
/-- A terminal is read line by line. -/
def ttyStream : MainFn := mainWith badArgs pick onFile fun W => do let i ← W.attr "stdin"; W.get i "buffer"

def world (argv : List String) (tty : Bool) (w : BWorld DS) : MSys DS where
  toSys := sysD argv [] tty
  B := w
  bytesIO d := logD "BytesIO" (.str (cs ("BytesIO(" ++ nm d ++ ")")))
  fuel := 3

def broken : BWorld DS := { bworldD with write := fun _ _ s => (.error (.named "OSError" "full"), s) }

theorem wrong_of {f : MainFn} (argv : List String) (tty : Bool) (w : BWorld DS)
    (h : f (world argv tty w) start ≠ main (world argv tty w) start) : ¬ MainIs f := fun hf => h (main_unique hf _ _)

theorem usageOnStdout_wrong : ¬ MainIs @usageOnStdout := wrong_of ["b", "-x"] false bworldD (by decide +kernel)
theorem exitOne_wrong : ¬ MainIs @exitOne := wrong_of ["b", "-x"] false bworldD (by decide +kernel)
theorem firstWins_wrong : ¬ MainIs @firstWins := wrong_of ["b", "-de"] false bworldD (by decide +kernel)
theorem noU_wrong : ¬ MainIs @noU := wrong_of ["b", "-u"] false bworldD (by decide +kernel)
theorem closeOnSuccess_wrong : ¬ MainIs @closeOnSuccess := wrong_of ["b", "f"] false broken (by decide +kernel)
theorem ttyStream_wrong : ¬ MainIs @ttyStream := wrong_of ["b"] true bworldD (by decide +kernel)

/-- The entry: the outcome for every world and state; no other function has it; and what `getopt` gives for each command line. -/
def MainLaw : Prop :=
  MainIs @main ∧ (∀ f : MainFn, MainIs f → ∀ (σ : Type) (W : MSys σ) (s : σ), f W s = main W s) ∧
  CoreLibs.Cli.Getopt.GetoptIs getopt ∧ ∀ args, CoreLibs.Cli.Getopt.Cases (cs "hdeu") args

theorem mainLaw_proven : MainLaw :=
  ⟨main_is, fun _ h _ W s => main_unique h W s, CoreLibs.Cli.Getopt.getopt_is, CoreLibs.Cli.Getopt.getopt_cases _⟩

def MainWrong : Prop :=
  ¬ MainIs @usageOnStdout ∧ ¬ MainIs @exitOne ∧ ¬ MainIs @firstWins ∧ ¬ MainIs @noU ∧ ¬ MainIs @closeOnSuccess ∧ ¬ MainIs @ttyStream

theorem mainWrong_proven : MainWrong :=
  ⟨usageOnStdout_wrong, exitOne_wrong, firstWins_wrong, noU_wrong, closeOnSuccess_wrong, ttyStream_wrong⟩

end PyLean.TextLibs.Base64Main
