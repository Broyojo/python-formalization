import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjJarSpec
import PyLean.CoreLibs.NetMod.CjJarWrongDefs

/-! Lib/http/cookiejar.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem deepvalues_wrong1 : Refuted (deepvalues_only nW 60) (deepvalues_w1 nW 60) :=
  bad (deepvalues_only nW 60), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), item (.int 0), ok (tx ""), ok (tx ""), ok (ob 4), no] }

theorem deepvalues_wrong2 : Refuted (deepvalues_only nW 60) (deepvalues_w2 nW 60) :=
  bad (deepvalues_only nW 60), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), no] }

theorem deepvalues_wrong3 : Refuted (deepvalues_only nW 60) (deepvalues_w3 nW 60) :=
  bad (deepvalues_only nW 60), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), ok (ob 3), item (tx "a"), err "ValueError" 1] }

theorem jarInit_wrong1 : Refuted (jarInit_only nW) (jarInit_w1 nW) :=
  bad (jarInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem jarInit_wrong2 : Refuted (jarInit_only nW) (jarInit_w2 nW) :=
  bad (jarInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem jarInit_wrong3 : Refuted (jarInit_only nW) (jarInit_w3 nW) :=
  bad (jarInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem jarSetPolicy_wrong1 : Refuted (jarSetPolicy_only nW) (jarSetPolicy_w1 nW) :=
  bad (jarSetPolicy_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem jarSetPolicy_wrong2 : Refuted (jarSetPolicy_only nW) (jarSetPolicy_w2 nW) :=
  bad (jarSetPolicy_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem jarSetPolicy_wrong3 : Refuted (jarSetPolicy_only nW) (jarSetPolicy_w3 nW) :=
  bad (jarSetPolicy_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem jarForDomain_wrong1 : Refuted (jarForDomain_only nW 60) (jarForDomain_w1 nW 60) :=
  bad (jarForDomain_only nW 60), ((ob 0), (tx "a"), (tx "")), { tape := [ok (tx ""), ok (ob 5), ok (.int 1), ok (ob 5), ok (.int 0), ok (ob 4), ok (ob 1), ok (.int 0), item (.int 0), ok (ob 1), ok (.at 0 []), no] }

theorem jarForDomain_wrong2 : Refuted (jarForDomain_only nW 60) (jarForDomain_w2 nW 60) :=
  bad (jarForDomain_only nW 60), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 3), item (ob 4), ok (ob 4), ok (.int 1), ok (tx ""), ok (ob 2), ok (.int 1), item (.int 1), ok (ob 0), ok (.at 0 []), ok (tx ""), no, no] }

theorem jarForDomain_wrong3 : Refuted (jarForDomain_only nW 60) (jarForDomain_w3 nW 60) :=
  bad (jarForDomain_only nW 60), ((ob 4), (tx "a"), (.at 0 [])), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), yes, err "ValueError" 0] }

theorem jarForRequest_wrong1 : Refuted (jarForRequest_only nW 60) (jarForRequest_w1 nW 60) :=
  bad (jarForRequest_only nW 60), ((ob 2), (tx "")), { tape := [ok (ob 2), ok (ob 3), ok (ob 3), ok (ob 0), item (ob 1), ok (.int 0), err "KeyboardInterrupt" 1] }

theorem jarForRequest_wrong2 : Refuted (jarForRequest_only nW 60) (jarForRequest_w2 nW 60) :=
  bad (jarForRequest_only nW 60), ((ob 5), (.int 1)), { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (tx ""), item (tx ""), err "ValueError" 2] }

theorem jarForRequest_wrong3 : Refuted (jarForRequest_only nW 60) (jarForRequest_w3 nW 60) :=
  bad (jarForRequest_only nW 60), ((ob 5), (.int 1)), { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (tx ""), item (tx ""), err "ValueError" 2] }

theorem jarCookieAttrs_wrong1 : Refuted (jarCookieAttrs_only nW 60) (jarCookieAttrs_w1 nW 60) :=
  bad (jarCookieAttrs_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), item (ob 3), err "KeyboardInterrupt" 0] }

theorem jarCookieAttrs_wrong2 : Refuted (jarCookieAttrs_only nW 60) (jarCookieAttrs_w2 nW 60) :=
  bad (jarCookieAttrs_only nW 60), ((.int 0), (ob 1)), { tape := [ok (tx "a"), ok (ob 1), ok (.int 0), item (ob 1), ok (ob 4), yes, ok (tx ""), ok (tx ""), ok (.int 1), ok (.at 0 []), ok (.at 0 []), ok (.int 0), ok (.at 0 []), ok (tx ""), ok (.int 0), ok (ob 5), ok (ob 4), yes, ok (.at 0 []), ok (.at 0 []), ok (ob 4), yes, ok (.int 0), err "ValueError" 0] }

theorem jarCookieAttrs_wrong3 : Refuted (jarCookieAttrs_only nW 60) (jarCookieAttrs_w3 nW 60) :=
  bad (jarCookieAttrs_only nW 60), ((ob 3), (.int 1)), { tape := [ok (ob 0), ok (.int 1), ok (.at 0 []), item (.int 0), ok (ob 5), no, ok (ob 1), ok (tx "a"), ok (ob 0), ok (.int 0), ok (.int 0), ok (tx ""), ok (.int 0), ok (.int 0), ok (ob 2), no, item (tx "a"), ok (ob 4), ok (ob 4), err "KeyboardInterrupt" 0] }

theorem jarCookieAttrs_wrong4 : Refuted (jarCookieAttrs_only nW 60) (jarCookieAttrs_w4 nW 60) :=
  bad (jarCookieAttrs_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), item (ob 3), err "KeyboardInterrupt" 0] }

theorem jarAddHeader_wrong1 : Refuted (jarAddHeader_only nW 60) (jarAddHeader_w1 nW 60) :=
  bad (jarAddHeader_only nW 60), ((ob 5), (ob 0)), { tape := [ok (.at 0 []), ok (.int 0), ok (tx "a"), ok (ob 3), ok (ob 4), ok (.at 0 []), ok (.at 0 []), ok (ob 5), ok (.int 1), ok (.int 1), ok (.int 1), err "OSError" 0, ok (.at 0 []), ok (.at 0 [])] }

theorem jarAddHeader_wrong2 : Refuted (jarAddHeader_only nW 60) (jarAddHeader_w2 nW 60) :=
  bad (jarAddHeader_only nW 60), ((tx "a"), (ob 4)), { tape := [ok (.at 0 []), ok (ob 2), ok (tx "a"), ok (ob 2), ok (.at 0 []), ok (.at 0 []), ok (tx "a"), ok (tx "a"), ok (tx ""), ok (ob 0), no, ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (.int 0), ok (.at 0 []), ok (.int 0), item (ob 5), ok (tx "a"), yes, err "KeyboardInterrupt" 1, ok (.int 0), ok (.at 0 [])] }

theorem jarAddHeader_wrong3 : Refuted (jarAddHeader_only nW 60) (jarAddHeader_w3 nW 60) :=
  bad (jarAddHeader_only nW 60), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), ok (.int 0), ok (ob 3), ok (.int 0), ok (ob 1), ok (tx ""), ok (.int 1), ok (ob 4), ok (tx ""), ok (tx ""), ok (.at 0 []), ok (.int 0), ok (tx ""), ok (tx "a")] }

theorem jarAddHeader_wrong4 : Refuted (jarAddHeader_only nW 60) (jarAddHeader_w4 nW 60) :=
  bad (jarAddHeader_only nW 60), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem jarNormalized_wrong1 : Refuted (jarNormalized_only nW 60) (jarNormalized_w1 nW 60) :=
  bad (jarNormalized_only nW 60), ((ob 0), (tx "")), { tape := [ok (ob 5), ok (.int 0), item (ob 2), ok (.int 1), ok (tupV [(ob 3), (.int 0)]), ok (.at 0 []), ok (ob 5), ok (.at 0 []), ok (.int 1), item (tx "a"), ok (tupV [(.at 0 []), (ob 3)]), ok (ob 0), yes, yes, no, yes, ok (ob 2), no, yes, ok (tx ""), ok (.at 0 []), ok (tx ""), yes, ok (tx "a"), item (ob 4), ok (tupV [(ob 5), (ob 4)]), ok (ob 1), no, yes, yes, no, no, yes, no, ok (ob 0), no] }

theorem jarNormalized_wrong2 : Refuted (jarNormalized_only nW 60) (jarNormalized_w2 nW 60) :=
  bad (jarNormalized_only nW 60), ((ob 3), (ob 0)), { tape := [ok (.at 0 []), ok (ob 2), item (ob 3), ok (ob 0), ok (tupV [(ob 2), (tx "")]), ok (ob 1), ok (ob 1), ok (ob 0), ok (tx ""), item (.int 0), ok (tupV [(.at 0 []), (.int 1)]), ok (tx "a"), no, yes, yes, no, no, yes, yes, ok (ob 4), ok (tx ""), ok (ob 3), yes, ok (.at 0 []), no, ok (ob 3), no] }

theorem jarNormalized_wrong3 : Refuted (jarNormalized_only nW 60) (jarNormalized_w3 nW 60) :=
  bad (jarNormalized_only nW 60), ((ob 3), (ob 1)), { tape := [ok (tx "a"), ok (.int 0), item (.int 1), ok (ob 3), ok (tupV [(ob 2), (tx "")]), ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 5), item (ob 4), ok (tupV [(ob 5), (.int 0)]), ok (.at 0 []), yes, yes, err "OSError" 0] }

theorem jarNormalized_wrong4 : Refuted (jarNormalized_only nW 60) (jarNormalized_w4 nW 60) :=
  bad (jarNormalized_only nW 60), ((.int 1), (tx "a")), { tape := [ok (ob 2), ok (.at 0 []), item (.int 1), ok (tx ""), ok (tupV [(ob 4), (ob 1)]), ok (ob 0), ok (ob 3), ok (ob 3), ok (ob 3), no, err "KeyboardInterrupt" 1] }

theorem jarFromTuple_wrong1 : Refuted (jarFromTuple_only nW) (jarFromTuple_w1 nW) :=
  bad (jarFromTuple_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (tupV [(ob 5), (ob 3), (.int 1), (ob 4)]), ok (tx "a"), ok (ob 2), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 3), yes] }

theorem jarFromTuple_wrong2 : Refuted (jarFromTuple_only nW) (jarFromTuple_w2 nW) :=
  bad (jarFromTuple_only nW), ((ob 4), (ob 3), (ob 1)), { tape := [ok (tupV [(ob 2), (ob 0), (ob 2), (.int 0)]), ok (ob 1), ok (.at 0 []), ok (.int 1), ok (.int 1), ok (.at 0 []), ok (tx ""), ok (ob 0), ok (.at 0 []), ok (.at 0 []), yes, ok (ob 0), ok (.int 1), ok (tx ""), ok (.int 0), ok (ob 0), ok (.int 1), no, ok (ob 4)] }

theorem jarFromTuple_wrong3 : Refuted (jarFromTuple_only nW) (jarFromTuple_w3 nW) :=
  bad (jarFromTuple_only nW), ((ob 1), (.int 1), (ob 1)), { tape := [ok (tupV [(ob 4), (ob 0), (tx "a"), (ob 4)]), ok (tx "a"), ok (ob 4), ok (.at 0 []), ok (ob 4), ok (ob 0), ok (.int 0), no, ok (.int 1), ok (.at 0 []), ok (.int 1), ok (ob 2), yes, ok (tx "a"), ok (ob 1), yes, ok (tx ""), err "ValueError" 2] }

theorem jarFromTuple_wrong4 : Refuted (jarFromTuple_only nW) (jarFromTuple_w4 nW) :=
  bad (jarFromTuple_only nW), ((tx "a"), (tx "a"), (ob 1)), { tape := [ok (tupV [(tx "a"), (ob 5), (.at 0 []), (tx "")]), ok (.int 1), ok (ob 2), ok (ob 4), ok (.at 0 []), ok (.int 0), err "KeyboardInterrupt" 0] }

theorem jarFromAttrs_wrong1 : Refuted (jarFromAttrs_only nW 60) (jarFromAttrs_w1 nW 60) :=
  bad (jarFromAttrs_only nW 60), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 4), item (tx "a"), ok (tx "a"), err "OSError" 1] }

theorem jarFromAttrs_wrong2 : Refuted (jarFromAttrs_only nW 60) (jarFromAttrs_w2 nW 60) :=
  bad (jarFromAttrs_only nW 60), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 4), item (tx "a"), ok (tx "a"), err "OSError" 1] }

theorem jarFromAttrs_wrong3 : Refuted (jarFromAttrs_only nW 60) (jarFromAttrs_w3 nW 60) :=
  bad (jarFromAttrs_only nW 60), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 4), item (tx "a"), ok (tx "a"), err "OSError" 1] }

theorem jarRfc2109_wrong1 : Refuted (jarRfc2109_only nW 60) (jarRfc2109_w1 nW 60) :=
  bad (jarRfc2109_only nW 60), ((tx ""), (tx "")), { tape := [ok (ob 4), ok (ob 5), ok (.at 0 []), item (.int 0), ok (ob 5), yes, err "KeyboardInterrupt" 2] }

theorem jarRfc2109_wrong2 : Refuted (jarRfc2109_only nW 60) (jarRfc2109_w2 nW 60) :=
  bad (jarRfc2109_only nW 60), ((ob 2), (tx "a")), { tape := [ok (ob 5), ok (.at 0 []), ok (ob 2), ok (ob 1), yes, err "ValueError" 0] }

theorem jarRfc2109_wrong3 : Refuted (jarRfc2109_only nW 60) (jarRfc2109_w3 nW 60) :=
  bad (jarRfc2109_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), item (ob 3), err "KeyboardInterrupt" 0] }

theorem jarMake_wrong1 : Refuted (jarMake_only nW 60) (jarMake_w1 nW 60) :=
  bad (jarMake_only nW 60), ((ob 3), (ob 0), (ob 2)), { tape := [ok (tx "a"), ok (tx ""), ok (tx "a"), ok (ob 3), ok (.at 0 []), ok (ob 3), ok (.int 0), ok (ob 3), ok (ob 0), ok (tx ""), ok (.at 0 []), ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (.at 0 [])] }

theorem jarMake_wrong2 : Refuted (jarMake_only nW 60) (jarMake_w2 nW 60) :=
  bad (jarMake_only nW 60), ((ob 1), (.int 0), (tx "a")), { tape := [ok (tx ""), ok (ob 0), ok (ob 5), ok (.int 0), ok (.int 1), ok (tx "a"), ok (.int 1), ok (ob 4), ok (ob 2), ok (.int 1), ok (tx ""), ok (.int 0), ok (tx "a"), ok (.int 1), yes, yes, ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (.int 1), ok (ob 2), ok (ob 5)] }

theorem jarMake_wrong3 : Refuted (jarMake_only nW 60) (jarMake_w3 nW 60) :=
  bad (jarMake_only nW 60), ((.at 0 []), (ob 0), (ob 5)), { tape := [ok (tx "a"), ok (ob 1), ok (.int 0), ok (ob 0), ok (.int 1), ok (ob 3), ok (ob 2), ok (ob 5), ok (tx ""), ok (tx "a"), ok (ob 3), ok (tx ""), ok (ob 5), ok (tx "a"), ok (tx "a"), ok (.int 1), ok (ob 3), ok (.at 0 []), ok (ob 0)] }

theorem jarMake_wrong4 : Refuted (jarMake_only nW 60) (jarMake_w4 nW 60) :=
  bad (jarMake_only nW 60), ((ob 3), (.int 1), (ob 4)), { tape := [ok (ob 4), ok (.int 1), ok (ob 4), ok (ob 4), ok (.at 0 []), err "KeyboardInterrupt" 1] }

theorem jarSetIfOk_wrong1 : Refuted (jarSetIfOk_only nW) (jarSetIfOk_w1 nW) :=
  bad (jarSetIfOk_only nW), ((.int 0), (ob 3), (ob 0)), { tape := [ok (tx ""), ok (.int 1), ok (.int 0), ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 3), err "KeyboardInterrupt" 2, err "ValueError" 2] }

theorem jarSetIfOk_wrong2 : Refuted (jarSetIfOk_only nW) (jarSetIfOk_w2 nW) :=
  bad (jarSetIfOk_only nW), ((.int 1), (tx ""), (ob 4)), { tape := [ok (ob 1), ok (ob 5), err "KeyboardInterrupt" 1, ok (ob 1), err "KeyboardInterrupt" 1] }

theorem jarSetIfOk_wrong3 : Refuted (jarSetIfOk_only nW) (jarSetIfOk_w3 nW) :=
  bad (jarSetIfOk_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), err "OSError" 2] }

theorem jarSet_wrong1 : Refuted (jarSet_only nW) (jarSet_w1 nW) :=
  bad (jarSet_only nW), ((tx ""), (ob 0)), { tape := [ok (.int 0), ok (ob 0), ok (ob 4), ok (tx ""), yes, ok (.at 0 []), ok (ob 0), ok (ob 4), yes, ok (.at 0 []), ok (ob 5), err "KeyboardInterrupt" 0, ok (ob 0), ok (.at 0 [])] }

theorem jarSet_wrong2 : Refuted (jarSet_only nW) (jarSet_w2 nW) :=
  bad (jarSet_only nW), ((.int 1), (tx "")), { tape := [ok (ob 4), ok (ob 0), ok (ob 5), err "KeyboardInterrupt" 1, ok (ob 1), err "KeyboardInterrupt" 1] }

theorem jarSet_wrong3 : Refuted (jarSet_only nW) (jarSet_w3 nW) :=
  bad (jarSet_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem jarExtract_wrong1 : Refuted (jarExtract_only nW 60) (jarExtract_w1 nW 60) :=
  bad (jarExtract_only nW 60), ((ob 0), (ob 1), (ob 5)), { tape := [ok (ob 2), ok (.int 1), ok (.int 1), ok (.int 1), ok (tx "a"), ok (.int 1), item (tx ""), ok (ob 4), ok (.int 0), no, ok (.int 1), ok (ob 0)] }

theorem jarExtract_wrong2 : Refuted (jarExtract_only nW 60) (jarExtract_w2 nW 60) :=
  bad (jarExtract_only nW 60), ((ob 5), (.int 0), (tx "a")), { tape := [ok (ob 5), ok (ob 0), ok (ob 1), ok (tx "a"), err "OSError" 1, ok (tx "a"), ok (.int 1)] }

theorem jarExtract_wrong3 : Refuted (jarExtract_only nW 60) (jarExtract_w3 nW 60) :=
  bad (jarExtract_only nW 60), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), err "OSError" 2] }

theorem jarClear_wrong1 : Refuted (jarClear_only nW) (jarClear_w1 nW) :=
  bad (jarClear_only nW), ((.int 1), (some (.int 1)), none, (some (ob 5))), { tape := [] }

theorem jarClear_wrong2 : Refuted (jarClear_only nW) (jarClear_w2 nW) :=
  bad (jarClear_only nW), ((tx "a"), (some (ob 0)), (some (.int 1)), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (.int 0)] }

theorem jarClear_wrong3 : Refuted (jarClear_only nW) (jarClear_w3 nW) :=
  bad (jarClear_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem jarClearSession_wrong1 : Refuted (jarClearSession_only nW 60) (jarClearSession_w1 nW 60) :=
  bad (jarClearSession_only nW 60), (ob 5), { tape := [ok (ob 5), ok (tx "a"), ok (ob 4), item (ob 5), ok (tx "a"), err "ValueError" 0, err "KeyboardInterrupt" 1] }

theorem jarClearSession_wrong2 : Refuted (jarClearSession_only nW 60) (jarClearSession_w2 nW 60) :=
  bad (jarClearSession_only nW 60), (.int 1), { tape := [ok (tx ""), ok (ob 5), ok (tx "a"), item (ob 2), ok (ob 5), yes, ok (ob 2), ok (ob 0), ok (ob 5), err "ValueError" 0, err "ValueError" 1] }

theorem jarClearSession_wrong3 : Refuted (jarClearSession_only nW 60) (jarClearSession_w3 nW 60) :=
  bad (jarClearSession_only nW 60), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), no, ok (.int 1), ok (.int 0)] }

theorem jarClearExpired_wrong1 : Refuted (jarClearExpired_only nW 60) (jarClearExpired_w1 nW 60) :=
  bad (jarClearExpired_only nW 60), (ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 2), ok (tx ""), item (tx ""), err "KeyboardInterrupt" 2, err "KeyboardInterrupt" 0] }

theorem jarClearExpired_wrong2 : Refuted (jarClearExpired_only nW 60) (jarClearExpired_w2 nW 60) :=
  bad (jarClearExpired_only nW 60), (ob 1), { tape := [ok (tx "a"), ok (ob 1), ok (ob 3), ok (ob 1), item (ob 2), ok (tx "a"), ok (.int 0), err "OSError" 0, err "ValueError" 0] }

theorem jarClearExpired_wrong3 : Refuted (jarClearExpired_only nW 60) (jarClearExpired_w3 nW 60) :=
  bad (jarClearExpired_only nW 60), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem jarIter_wrong1 : Refuted (jarIter_only nW) (jarIter_w1 nW) :=
  bad (jarIter_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }
end PyLean.CoreLibs.NetMod
