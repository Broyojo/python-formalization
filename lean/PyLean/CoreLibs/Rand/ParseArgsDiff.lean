import PyLean.CoreLibs.Cli.Replay
import PyLean.CoreLibs.Rand.ParseArgs

/-! Difftest of `_parse_args` of Lib/random.py: `rand.parse_args` replays a run (Cli/Replay.lean), `rand.parser` gives the data of
the parser. -/

namespace PyLean.CoreLibs.Rand.Cli

open Lean PyLean PyLean.CoreLibs.Cli.Replay

def runCli (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "parse_args" => some (result (fun p : _ × _ => Json.arr #[nsJ p.1, toJson p.2]) j (parseArgsR (cliR j) (argsOf j)))
  | "parser" => some (.ok (parserJ randParser))
  | _ => none

end PyLean.CoreLibs.Rand.Cli
