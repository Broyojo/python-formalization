import PyLean.CoreLibs.Cli.Replay
import PyLean.PyGrammar.AstLib.AstMain

/-! Difftest of `main` of Lib/ast.py: a recorded run is replayed (CoreLibs/Cli/Replay.lean). -/

namespace PyLean.PyGrammar.AstMain

open Lean PyLean PyLean.CoreLibs.Cli.Replay

def astR (j : Json) : ASys PyExc S TextLibs.Base64.Val Nat where
  toCliSys := cliR j
  parseA src name mode tc fv opt := askV "parse" [valJ src, strJ name, strJ mode, toJson tc,
    optJ (fun p : Int × Int => Json.arr #[toJson p.1, toJson p.2]) fv, toJson opt]
  canColorize o := askV "can_colorize" [valJ o]
  dump t a c i e := askV "dump" [valJ t, toJson a, valJ c, toJson i, toJson e]

def runMain (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "astmain.main" => some (result (fun _ => .null) j (main (astR j) (argsOf j)))
  | "astmain.parser" => some (.ok (parserJ astParser))
  | _ => none

end PyLean.PyGrammar.AstMain
