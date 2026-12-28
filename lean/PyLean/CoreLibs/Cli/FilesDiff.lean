import PyLean.CoreLibs.Cli.Replay
import PyLean.CoreLibs.Cli.Files

/-! Difftest of Files.lean against recorded runs, `difftest/mend3_files_diff.py`. -/

namespace PyLean.CoreLibs.Cli.Files

open Lean PyLean PyLean.CoreLibs.Cli.Replay PyLean.CoreLibs.Cli.Argparse

def linesOf (j : Json) : List PStr := (j.getArr?.toOption.getD #[]).toList.map natsOf

def pycR (j : Json) : PycSys PyExc S PyLean.TextLibs.Base64.Val Nat where
  toCliSys := cliR j
  readlines := do return linesOf (← ask "readlines" [])
  cacheTag := askV "cache_tag" []
  compile n c := ask_ "compile" [strJ n, match c with | none => .null | some c => strJ c]
  msg e := askS "excmsg" [excJ e]
  printStderr t := ask_ "stderr" [strJ t]

def ptR (j : Json) : PtSys PyExc S PyLean.TextLibs.Base64.Val Nat where
  toCliSys := cliR j
  newDict := pure (.str (cs "memo"))
  openW p := askV "open_w" [strJ p]
  notStdout o := do
    match ← ask "is_stdout" [valJ o] with
    | .bool b => return !b
    | _ => stop "no bool"
  format t n := askS "format" [strJ t, strJ n]
  write o t := ask_ "write" [valJ o, strJ t]
  close o := ask_ "close" [valJ o]
  dis f o m i a := ask_ "dis" [valJ f, valJ o, (match m with | none => .null | some m => valJ m), toJson i, toJson a]

def runFiles (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "files_pyc" => some (result (fun _ => .null) j (pycMain (pycR j)))
  | "files_pt" => some (result (fun _ => .null) j (ptMain (ptR j) (argsOf j)))
  | _ => none

end PyLean.CoreLibs.Cli.Files
