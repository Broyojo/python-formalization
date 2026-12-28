import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RpRulesSpec
import PyLean.CoreLibs.NetMod.RpRulesWrongDefs

/-! Lib/urllib/robotparser.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem ruleInit_wrong1 : Refuted (ruleInit_only nW) (ruleInit_w1 nW) :=
  bad (ruleInit_only nW), ((ob 3), (ob 3), (.at 0 [])), { tape := [yes, ok (tx "a"), ok (ob 4), ok (ob 5), ok (.int 0), ok (.at 0 []), ok (.int 1), no, ok (tx ""), no, ok (.int 0), ok (tx "")] }

theorem ruleInit_wrong2 : Refuted (ruleInit_only nW) (ruleInit_w2 nW) :=
  bad (ruleInit_only nW), ((tx ""), (tx "a"), (.int 0)), { tape := [yes, ok (ob 3), ok (ob 2), ok (tx "a"), ok (ob 2), ok (.at 0 []), ok (.at 0 []), no, ok (ob 3), yes, ok (ob 5), ok (.int 0), ok (tx "a"), err "OSError" 2] }

theorem ruleInit_wrong3 : Refuted (ruleInit_only nW) (ruleInit_w3 nW) :=
  bad (ruleInit_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [no, ok (ob 3), ok (ob 1), ok (tx ""), ok (.int 0), ok (ob 4), ok (tx ""), yes] }

theorem ruleInit_wrong4 : Refuted (ruleInit_only nW) (ruleInit_w4 nW) :=
  bad (ruleInit_only nW), ((.at 0 []), (ob 3), (ob 3)), { tape := [no, ok (.int 0), ok (ob 1), ok (.int 0), err "OSError" 0] }

theorem ruleAppliesTo_wrong1 : Refuted (ruleAppliesTo_only nW) (ruleAppliesTo_w1 nW) :=
  bad (ruleAppliesTo_only nW), ((ob 2), (tx "a")), { tape := [ok (ob 4), ok (ob 0), yes, ok (ob 4), ok (ob 4)] }

theorem ruleAppliesTo_wrong2 : Refuted (ruleAppliesTo_only nW) (ruleAppliesTo_w2 nW) :=
  bad (ruleAppliesTo_only nW), ((ob 3), (ob 0)), { tape := [ok (.at 0 []), ok (ob 2), yes, ok (.at 0 []), no] }

theorem ruleAppliesTo_wrong3 : Refuted (ruleAppliesTo_only nW) (ruleAppliesTo_w3 nW) :=
  bad (ruleAppliesTo_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), no] }

theorem ruleStr_wrong1 : Refuted (ruleStr_only nW) (ruleStr_w1 nW) :=
  bad (ruleStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem ruleStr_wrong2 : Refuted (ruleStr_only nW) (ruleStr_w2 nW) :=
  bad (ruleStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem ruleStr_wrong3 : Refuted (ruleStr_only nW) (ruleStr_w3 nW) :=
  bad (ruleStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem entryInit_wrong1 : Refuted (entryInit_only nW) (entryInit_w1 nW) :=
  bad (entryInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem entryInit_wrong2 : Refuted (entryInit_only nW) (entryInit_w2 nW) :=
  bad (entryInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem entryInit_wrong3 : Refuted (entryInit_only nW) (entryInit_w3 nW) :=
  bad (entryInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem entryStr_wrong1 : Refuted (entryStr_only nW 60) (entryStr_w1 nW 60) :=
  bad (entryStr_only nW 60), (ob 3), { tape := [ok (ob 0), yes, ok (ob 5), ok (ob 0), ok (ob 5), no, ok (.at 0 []), ok (.at 0 []), ok (ob 3), no, ok (tx "a"), ok (ob 0)] }

theorem entryStr_wrong2 : Refuted (entryStr_only nW 60) (entryStr_w2 nW 60) :=
  bad (entryStr_only nW 60), (tx ""), { tape := [ok (tx "a"), ok (ob 2), ok (.int 0), ok (ob 0), no, ok (tx ""), err "KeyboardInterrupt" 1] }

theorem entryStr_wrong3 : Refuted (entryStr_only nW 60) (entryStr_w3 nW 60) :=
  bad (entryStr_only nW 60), (.int 1), { tape := [ok (tx "")] }

theorem entryAppliesTo_wrong1 : Refuted (entryAppliesTo_only nW 60) (entryAppliesTo_w1 nW 60) :=
  bad (entryAppliesTo_only nW 60), ((tx ""), (ob 3)), { tape := [ok (tx "a"), ok (.int 0), ok (ob 1), ok (ob 1), ok (ob 4), item (ob 2), yes, ok (ob 5), yes] }

theorem entryAppliesTo_wrong2 : Refuted (entryAppliesTo_only nW 60) (entryAppliesTo_w2 nW 60) :=
  bad (entryAppliesTo_only nW 60), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem entryAppliesTo_wrong3 : Refuted (entryAppliesTo_only nW 60) (entryAppliesTo_w3 nW 60) :=
  bad (entryAppliesTo_only nW 60), ((ob 3), (ob 0)), { tape := [ok (ob 5), ok (.at 0 []), ok (tx ""), ok (ob 5), ok (.at 0 []), item (ob 0), err "OSError" 1] }

theorem entryAppliesTo_wrong4 : Refuted (entryAppliesTo_only nW 60) (entryAppliesTo_w4 nW 60) :=
  bad (entryAppliesTo_only nW 60), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem entryAllowance_wrong1 : Refuted (entryAllowance_only nW 60) (entryAllowance_w1 nW 60) :=
  bad (entryAllowance_only nW 60), ((ob 4), (tx "")), { tape := [ok (ob 2), ok (.at 0 []), item (.int 1), ok (.int 1), err "OSError" 0] }

theorem entryAllowance_wrong2 : Refuted (entryAllowance_only nW 60) (entryAllowance_w2 nW 60) :=
  bad (entryAllowance_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), item (ob 3), ok (ob 3), no, no] }

theorem entryAllowance_wrong3 : Refuted (entryAllowance_only nW 60) (entryAllowance_w3 nW 60) :=
  bad (entryAllowance_only nW 60), ((ob 0), (ob 1)), { tape := [ok (.int 0), ok (ob 2), item (ob 1), ok (.int 1), no, yes, no] }

theorem entryAllowance_wrong4 : Refuted (entryAllowance_only nW 60) (entryAllowance_w4 nW 60) :=
  bad (entryAllowance_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), item (ob 3), ok (ob 3), no, no] }

theorem rpNormalize_wrong1 : Refuted (rpNormalize_only nW) (rpNormalize_w1 nW) :=
  bad (rpNormalize_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rpNormalize_wrong2 : Refuted (rpNormalize_only nW) (rpNormalize_w2 nW) :=
  bad (rpNormalize_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rpNormalize_wrong3 : Refuted (rpNormalize_only nW) (rpNormalize_w3 nW) :=
  bad (rpNormalize_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rpNormalizeUri_wrong1 : Refuted (rpNormalizeUri_only nW) (rpNormalizeUri_w1 nW) :=
  bad (rpNormalizeUri_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3)]), ok (ob 3), no] }

theorem rpNormalizeUri_wrong2 : Refuted (rpNormalizeUri_only nW) (rpNormalizeUri_w2 nW) :=
  bad (rpNormalizeUri_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3)]), ok (ob 3), no] }

theorem rpNormalizeUri_wrong3 : Refuted (rpNormalizeUri_only nW) (rpNormalizeUri_w3 nW) :=
  bad (rpNormalizeUri_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3)]), ok (ob 3), no] }

theorem rpNormalizePattern_wrong1 : Refuted (rpNormalizePattern_only nW) (rpNormalizePattern_w1 nW) :=
  bad (rpNormalizePattern_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3)]), ok (ob 3), no] }

theorem rpNormalizePattern_wrong2 : Refuted (rpNormalizePattern_only nW) (rpNormalizePattern_w2 nW) :=
  bad (rpNormalizePattern_only nW), (ob 2), { tape := [ok (ob 4), ok (tupV [(.int 0), (tx "a"), (ob 4)]), ok (ob 1), ok (tx "a"), ok (tx "a"), ok (ob 3)] }

theorem rpNormalizePattern_wrong3 : Refuted (rpNormalizePattern_only nW) (rpNormalizePattern_w3 nW) :=
  bad (rpNormalizePattern_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3)]), ok (ob 3), no] }

theorem rpTranslate_wrong1 : Refuted (rpTranslate_only nW 60) (rpTranslate_w1 nW 60) :=
  bad (rpTranslate_only nW 60), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }

theorem rpTranslate_wrong2 : Refuted (rpTranslate_only nW 60) (rpTranslate_w2 nW 60) :=
  bad (rpTranslate_only nW 60), (.int 0), { tape := [ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 1), ok (.int 0), ok (ob 2), ok (ob 3), item (ob 1), ok (ob 3), err "KeyboardInterrupt" 2] }

theorem rpTranslate_wrong3 : Refuted (rpTranslate_only nW 60) (rpTranslate_w3 nW 60) :=
  bad (rpTranslate_only nW 60), (ob 5), { tape := [ok (ob 0), ok (.int 1), ok (ob 0), ok (.at 0 []), ok (ob 3), ok (ob 2), ok (ob 5), no, err "KeyboardInterrupt" 0] }

theorem rpMerge_wrong1 : Refuted (rpMerge_only nW) (rpMerge_w1 nW) :=
  bad (rpMerge_only nW), ((ob 5), (ob 2)), { tape := [ok (ob 2), ok (tx ""), ok (.at 0 []), ok (ob 0), ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 2), err "OSError" 1] }

theorem rpMerge_wrong2 : Refuted (rpMerge_only nW) (rpMerge_w2 nW) :=
  bad (rpMerge_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 4), ok (.int 1), err "KeyboardInterrupt" 0] }

theorem rpMerge_wrong3 : Refuted (rpMerge_only nW) (rpMerge_w3 nW) :=
  bad (rpMerge_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }
end PyLean.CoreLibs.NetMod
