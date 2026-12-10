import PyLean.ImportSys.LazyDiff

/-!
Differential-testing dispatch for `difftest/importsys_util.py` (`ImportSys/Lazy*.lean`,
`UtilGen*.lean`, `Abc*.lean`).
-/

namespace PyLean.ImportSys

open Lean

def utilFns : List String := ["lazy", "lzldr"]

def runUtil (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "lazy" => Lazy.runLazy j
  | "lzldr" => Lazy.runLzldr j
  | o => throw s!"unknown util fn {o}"

end PyLean.ImportSys
