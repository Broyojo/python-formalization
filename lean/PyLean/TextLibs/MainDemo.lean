import PyLean.CoreLibs.Cli.Demo
import PyLean.TextLibs.QuopriTape

/-!
A small world for the wrong `main` functions of base64 and quopri: an object is the text of how it was reached (`stdout.buffer`),
every operation writes a line to a log, and each file or stream holds one line of data.
-/

namespace PyLean.TextLibs.MainDemo

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Base64 (Val BWorld cps txt)
open PyLean.TextLibs.Base64.Tape (TS showVal)
open PyLean.TextLibs.Quopri.Any (QWorld QFiles)

abbrev DS := TS × List String
abbrev DX (α : Type) := XM PyExc DS α

def start : DS := (⟨[], []⟩, [])

def logD {α : Type} (l : String) (a : α) : DX α := fun s => (.ok a, (s.1, s.2 ++ [l]))

def nm : Val → String
  | .str l => txt l
  | v => showVal v

def isA (c : String) : PyExc → Bool
  | .modelFuel => false
  | e => c = e.className

/-- `fails` are the paths that cannot be opened, with the exception; `tty` is `sys.stdin.isatty()`. -/
def sysD (argv : List String) (fails : List (String × PyExc) := []) (tty : Bool := false) : Sys PyExc DS Val where
  str := .str
  argv := pure (argv.map cs)
  attr n := pure (.str (cs n))
  setStdout o := logD ("stdout = " ++ nm o) ()
  get o n := pure (.str (cs (nm o ++ "." ++ n)))
  meth o n := logD (nm o ++ "." ++ n ++ "()") (if n = "isatty" then .bool tty else .str (cs (nm o ++ "." ++ n ++ "()")))
  call o t := logD (nm o ++ ": " ++ txt t) ()
  truth v := pure v.truthV
  openRb p := match fails.lookup (txt p) with
    | some e => fun s => (.error e, (s.1, s.2 ++ ["open " ++ txt p]))
    | none => logD ("open " ++ txt p) (.str p)
  enter o := logD ("enter " ++ nm o) ()
  exit o := logD ("exit " ++ nm o) ()
  print o := logD ("print " ++ nm o) ()
  text o := pure (cs (nm o))
  decimal o := pure (cs (nm o))
  excText e := pure (cs e.message)
  excArg e _ := pure (.str (cs e.message))
  isA := isA
  sysExit n := .named "SystemExit" (toString n)
  noArgv0 := .indexError "list index out of range"
  out := .modelFuel
  out_isA _ := rfl

/-- The first read of an object gives `d`, the next ones nothing. -/
def readD (o : Val) (d : String) : DX Val := fun s =>
  let l := "read " ++ nm o
  (.ok (.bytes (if s.2.contains l then [] else cs d)), (s.1, s.2 ++ [l]))

def writeD (o v : Val) : DX Unit := logD (nm o ++ " << " ++ showVal v) ()

def worldD : QWorld DS := (Quopri.Any.Tape.tapeQ fun _ => "S").up (List String)

/-- `base64`: the data `a` for `read` and `YQ==` for `readline`. -/
def bworldD : BWorld DS := { worldD.toBWorld with
  read := fun f _ => readD f "a"
  readline := fun f => readD f "YQ==\n"
  write := writeD }

/-- `quopri`: the data is `a\t=3D`. -/
def filesD (i o : Val) : QFiles DS where
  read := readD i "a\t=3D"
  readline := readD i "a\t=3D"
  writer := pure 0
  write _ v := writeD o v

end PyLean.TextLibs.MainDemo
