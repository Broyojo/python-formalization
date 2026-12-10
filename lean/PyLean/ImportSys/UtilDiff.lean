import PyLean.ImportSys.LazyDiff
import PyLean.ImportSys.AbcDiff

/-!
Differential-testing dispatch for `difftest/importsys_util.py` (`ImportSys/Lazy*.lean`,
`UtilGen*.lean`, `Abc*.lean`).
-/

namespace PyLean.ImportSys

open Lean

def utilFns : List String := ["lazy", "lzldr", "agc", "pst", "areg", "inv", "iemr"]

def runUtil (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "lazy" => Lazy.runLazy j
  | "lzldr" => Lazy.runLzldr j
  | "agc" => AbcGen.runAgc j
  | "pst" => AbcGen.runPst j
  | "areg" => AbcGen.runAreg j
  | "inv" => AbcGen.runInv j
  | "iemr" => AbcGen.runIemr j
  | o => throw s!"unknown util fn {o}"

end PyLean.ImportSys
