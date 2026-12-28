import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RpRules

/-! Lib/urllib/robotparser.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rpRulesIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "RuleLine.__init__" => ruleInit W (x.v 0, x.v 1, x.v 2)
  | "RuleLine.applies_to" => ruleAppliesTo W (x.v 0, x.v 1)
  | "RuleLine.__str__" => ruleStr W (x.v 0)
  | "Entry.__init__" => entryInit W (x.v 0)
  | "Entry.__str__" => entryStr W fuel (x.v 0)
  | "Entry.applies_to" => entryAppliesTo W fuel (x.v 0, x.v 1)
  | "Entry.allowance" => entryAllowance W fuel (x.v 0, x.v 1)
  | "normalize" => rpNormalize W (x.v 0)
  | "normalize_uri" => rpNormalizeUri W (x.v 0)
  | "normalize_pattern" => rpNormalizePattern W (x.v 0)
  | "translate_pattern" => rpTranslate W fuel (x.v 0)
  | "merge_entries" => rpMerge W (x.v 0, x.v 1)
  | _ => none
end PyLean.CoreLibs.NetMod
