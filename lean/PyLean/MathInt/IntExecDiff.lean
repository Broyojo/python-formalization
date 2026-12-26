import PyLean.CoreLibs.Cli.Replay
import PyLean.MathInt.IntExec

/-! Difftest of `math_integer_exec`: a recorded run is replayed (CoreLibs/Cli/Replay.lean). Object 0 is the module. -/

namespace PyLean.MathInt.IntExec

open Lean PyLean PyLean.CoreLibs.Cli.Replay
open PyLean.TextLibs.Base64 (Val)

def attrsR : Attrs PyExc S Val where
  set o n v := ask_ "setattr" [valJ o, toJson n, toJson v]
  get o n := askV "getattr" [valJ o, toJson n]

def runExec (j : Json) : Except String Json := result (fun _ => .null) j (exec attrsR (.obj 0))

end PyLean.MathInt.IntExec
