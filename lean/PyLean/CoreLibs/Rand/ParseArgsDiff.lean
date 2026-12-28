import PyLean.CoreLibs.Cli.Replay
import PyLean.CoreLibs.Rand.MainCli
import PyLean.CoreLibs.Cli.FilesDiff

/-! Difftest of `_parse_args` and `main` of Lib/random.py: `rand.parse_args` and `rand.main` replay a run (Cli/Replay.lean), `rand.parser` gives the data of
the parser. -/

namespace PyLean.CoreLibs.Rand.Cli

open Lean PyLean PyLean.CoreLibs.Cli.Replay

/-- The world of `main`: its four functions ask the recording, `float(n)` and `split` are tables of the case. -/
def randR (j : Json) : RandSys PyExc S PyLean.TextLibs.Base64.Val Nat where
  toCliSys := cliR j
  choice l := askV "choice" [toJson l]
  randint a b := askV "randint" [toJson a, toJson b]
  uniform a x := askV "uniform" [toJson a, toJson x]
  test n := ask_ "test" [toJson n]
  floatOfInt n := match j.getObjVal? "intfloats" with
    | .ok (.arr a) => a.toList.findSome? fun p => match p with
      | .arr #[k, v] => if k == toJson n then v.getNat?.toOption else none
      | _ => none
    | _ => none
  tooLarge := .overflowError "int too large to convert to float"
  split s := ((table j "splits").lookup s).elim [] fun v => (v.getArr?.toOption.getD #[]).toList.map natsOf
  noSplit := .named "AttributeError" "'float' object has no attribute 'split'"

def runCli (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "parse_args" => some (result (fun p : _ × _ => Json.arr #[nsJ p.1, toJson p.2]) j (parseArgsR (cliR j) (argsOf j)))
  | "main" => some (result valJ j (mainR (randR j) (argsOf j)))
  | "parser" => some (.ok (parserJ randParser))
  | _ => PyLean.CoreLibs.Cli.Files.runFiles fn j

end PyLean.CoreLibs.Rand.Cli
