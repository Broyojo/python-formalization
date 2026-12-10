import PyLean.ImportSys.LazyDiff
import PyLean.ImportSys.AbcDiff
import PyLean.ImportSys.UtilMisc
import PyLean.ImportSys.ReloadDiff

/-!
Differential-testing dispatch for `difftest/importsys_util.py` (`ImportSys/Lazy*.lean`,
`UtilGen*.lean`, `Abc*.lean`).
-/

namespace PyLean.ImportSys

open Lean

def utilFns : List String := ["lazy", "lzldr", "agc", "pst", "areg", "inv", "iemr", "allsfx",
  "reload", "srchash", "ispkg"]

def runUtil (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "lazy" => Lazy.runLazy j
  | "lzldr" => Lazy.runLzldr j
  | "agc" => AbcGen.runAgc j
  | "pst" => AbcGen.runPst j
  | "areg" => AbcGen.runAreg j
  | "inv" => AbcGen.runInv j
  | "iemr" => AbcGen.runIemr j
  | "allsfx" => do
    let l (k : String) : Except String (List String) := do
      (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
    let r := UtilMisc.allSuffixes ((← l "src").map CachePath.u) ((← l "bc").map CachePath.u)
      ((← l "ext").map CachePath.u)
    return Json.mkObj [("ok", toJson (r.map fun x => String.mk (x.map Char.ofNat)))]
  | "reload" => Reload.runReload j
  | "srchash" => Reload.runSrcHash j
  | "ispkg" => Reload.runIsPkg j
  | o => throw s!"unknown util fn {o}"

end PyLean.ImportSys
