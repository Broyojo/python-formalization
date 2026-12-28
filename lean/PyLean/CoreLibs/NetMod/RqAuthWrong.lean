import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqAuthSpec
import PyLean.CoreLibs.NetMod.RqAuthWrongDefs

/-! Lib/urllib/request.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem pmInit_wrong1 : Refuted (pmInit_only nW) (pmInit_w1 nW) :=
  bad (pmInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pmInit_wrong2 : Refuted (pmInit_only nW) (pmInit_w2 nW) :=
  bad (pmInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pmInit_wrong3 : Refuted (pmInit_only nW) (pmInit_w3 nW) :=
  bad (pmInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pmAdd_wrong1 : Refuted (pmAdd_only nW 60) (pmAdd_w1 nW 60) :=
  bad (pmAdd_only nW 60), ((.int 1), (tx ""), (ob 4), (.at 0 []), (ob 1)), { tape := [no, ok (.int 0), yes, ok (tx "a"), no] }

theorem pmAdd_wrong2 : Refuted (pmAdd_only nW 60) (pmAdd_w2 nW 60) :=
  bad (pmAdd_only nW 60), ((tx ""), (ob 0), (.int 0), (ob 3), (.int 0)), { tape := [no, ok (tx ""), yes, ok (.at 0 []), item (ob 1), ok (ob 4), no, ok (.int 1), ok (ob 5), ok (ob 2), ok (tx ""), no] }

theorem pmAdd_wrong3 : Refuted (pmAdd_only nW 60) (pmAdd_w3 nW 60) :=
  bad (pmAdd_only nW 60), ((.int 0), (ob 2), (.int 1), (.int 0), (ob 3)), { tape := [yes, err "ValueError" 2] }

theorem pmAdd_wrong4 : Refuted (pmAdd_only nW 60) (pmAdd_w4 nW 60) :=
  bad (pmAdd_only nW 60), ((.int 1), (tx ""), (ob 4), (.at 0 []), (ob 1)), { tape := [no, ok (.int 0), yes, ok (tx "a"), no] }

theorem pmFind_wrong1 : Refuted (pmFind_only nW 60) (pmFind_w1 nW 60) :=
  bad (pmFind_only nW 60), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 4), ok (ob 4), item (tx "a"), ok (ob 3), ok (ob 2), ok (.int 1), item (ob 4), ok (tupV [(ob 4), (tx "a")]), ok (ob 0), item (.int 0), ok (tx "a")] }

theorem pmFind_wrong2 : Refuted (pmFind_only nW 60) (pmFind_w2 nW 60) :=
  bad (pmFind_only nW 60), ((.at 0 []), (ob 5), (.int 0)), { tape := [ok (tx ""), ok (ob 5), ok (.int 1), ok (.at 0 []), no] }

theorem pmFind_wrong3 : Refuted (pmFind_only nW 60) (pmFind_w3 nW 60) :=
  bad (pmFind_only nW 60), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 4), ok (ob 4), item (tx "a"), ok (ob 3), ok (ob 2), ok (.int 1), item (ob 4), ok (tupV [(ob 4), (tx "a")]), ok (ob 0), item (.int 0), ok (tx "a")] }

theorem pmReduce_wrong1 : Refuted (pmReduce_only nW) (pmReduce_w1 nW) :=
  bad (pmReduce_only nW), ((ob 0), (.int 0), (some (.int 0))), { tape := [ok (.int 1), ok (tx "a"), ok (ob 5), ok (.at 0 []), ok (ob 1), err "KeyboardInterrupt" 0] }

theorem pmReduce_wrong2 : Refuted (pmReduce_only nW) (pmReduce_w2 nW) :=
  bad (pmReduce_only nW), ((ob 5), (ob 4), none), { tape := [ok (tx "a"), ok (.int 1), ok (tx "a"), ok (ob 5), ok (tx ""), ok (.at 0 []), ok (tupV [(.int 0), (.at 0 [])]), ok (.at 0 []), ok (ob 1), ok (ob 5)] }

theorem pmReduce_wrong3 : Refuted (pmReduce_only nW) (pmReduce_w3 nW) :=
  bad (pmReduce_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), no, ok (.at 0 []), ok (tupV [(.at 0 []), (ob 5)])] }

theorem pmReduceScheme_wrong1 : Refuted (pmReduceScheme_only nW) (pmReduceScheme_w1 nW) :=
  bad (pmReduceScheme_only nW), ((ob 3), (ob 5), none), { tape := [ok (tx "a"), ok (tx "a"), ok (ob 4), no, ok (tx ""), ok (ob 4)] }

theorem pmReduceScheme_wrong2 : Refuted (pmReduceScheme_only nW) (pmReduceScheme_w2 nW) :=
  bad (pmReduceScheme_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), no, ok (.at 0 []), ok (.at 0 [])] }

theorem pmReduceScheme_wrong3 : Refuted (pmReduceScheme_only nW) (pmReduceScheme_w3 nW) :=
  bad (pmReduceScheme_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), no, ok (.at 0 []), ok (.at 0 [])] }

theorem pmIsSubScheme_wrong1 : Refuted (pmIsSubScheme_only nW) (pmIsSubScheme_w1 nW) :=
  bad (pmIsSubScheme_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), err "OSError" 2] }

theorem pmIsSubScheme_wrong2 : Refuted (pmIsSubScheme_only nW) (pmIsSubScheme_w2 nW) :=
  bad (pmIsSubScheme_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tx ""), ok (ob 0), ok (.int 1)] }

theorem pmIsSubScheme_wrong3 : Refuted (pmIsSubScheme_only nW) (pmIsSubScheme_w3 nW) :=
  bad (pmIsSubScheme_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), ok (ob 4), ok (.int 1), ok (ob 1), yes] }

theorem pmIsSub_wrong1 : Refuted (pmIsSub_only nW) (pmIsSub_w1 nW) :=
  bad (pmIsSub_only nW), ((.int 0), (ob 2), (.int 1)), { tape := [no, ok (ob 1), ok (ob 1), no, ok (.int 1), ok (ob 0), yes, err "ValueError" 2] }

theorem pmIsSub_wrong2 : Refuted (pmIsSub_only nW) (pmIsSub_w2 nW) :=
  bad (pmIsSub_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [no, ok (ob 3), ok (ob 1), yes] }

theorem pmIsSub_wrong3 : Refuted (pmIsSub_only nW) (pmIsSub_w3 nW) :=
  bad (pmIsSub_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [yes] }

theorem pdFind_wrong1 : Refuted (pdFind_only nW) (pdFind_w1 nW) :=
  bad (pdFind_only nW), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (tupV [(.at 0 []), (tx "")]), ok (tx "a")] }

theorem pdFind_wrong2 : Refuted (pdFind_only nW) (pdFind_w2 nW) :=
  bad (pdFind_only nW), ((ob 2), (tx ""), (ob 1)), { tape := [ok (ob 0), ok (tupV [(.at 0 []), (tx "")]), ok (tx "a")] }

theorem pdFind_wrong3 : Refuted (pdFind_only nW) (pdFind_w3 nW) :=
  bad (pdFind_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (tupV [(ob 3), (.int 1)])] }

theorem ppInit_wrong1 : Refuted (ppInit_only nW) (ppInit_w1 nW) :=
  bad (ppInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem ppInit_wrong2 : Refuted (ppInit_only nW) (ppInit_w2 nW) :=
  bad (ppInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem ppInit_wrong3 : Refuted (ppInit_only nW) (ppInit_w3 nW) :=
  bad (ppInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem ppAdd_wrong1 : Refuted (ppAdd_only nW) (ppAdd_w1 nW) :=
  bad (ppAdd_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (some (ob 2))), { tape := [ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem ppAdd_wrong2 : Refuted (ppAdd_only nW) (ppAdd_w2 nW) :=
  bad (ppAdd_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (some (ob 2))), { tape := [ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem ppAdd_wrong3 : Refuted (ppAdd_only nW) (ppAdd_w3 nW) :=
  bad (ppAdd_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (some (ob 2))), { tape := [ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem ppUpdate_wrong1 : Refuted (ppUpdate_only nW 60) (ppUpdate_w1 nW 60) :=
  bad (ppUpdate_only nW 60), ((ob 1), (.int 0), (some (ob 0))), { tape := [no, ok (.int 1), item (ob 2), ok (.int 0), item (tx "a"), ok (ob 2), ok (ob 4), err "OSError" 0] }

theorem ppUpdate_wrong2 : Refuted (ppUpdate_only nW 60) (ppUpdate_w2 nW 60) :=
  bad (ppUpdate_only nW 60), ((.int 1), (ob 3), (some (tx ""))), { tape := [no, ok (ob 5), no] }

theorem ppUpdate_wrong3 : Refuted (ppUpdate_only nW 60) (ppUpdate_w3 nW 60) :=
  bad (ppUpdate_only nW 60), ((.int 1), (ob 3), (some (tx ""))), { tape := [no, ok (ob 5), no] }

theorem ppIs_wrong1 : Refuted (ppIs_only nW 60) (ppIs_w1 nW 60) :=
  bad (ppIs_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), item (ob 0), ok (ob 3), ok (tx ""), ok (.at 0 []), item (ob 2), ok (.int 1), err "ValueError" 2] }

theorem ppIs_wrong2 : Refuted (ppIs_only nW 60) (ppIs_w2 nW 60) :=
  bad (ppIs_only nW 60), ((tx ""), (ob 4)), { tape := [ok (ob 3), item (ob 4), ok (.at 0 []), ok (ob 5), ok (ob 0), item (ob 0), err "KeyboardInterrupt" 1] }

theorem ppIs_wrong3 : Refuted (ppIs_only nW 60) (ppIs_w3 nW 60) :=
  bad (ppIs_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), item (ob 0), ok (ob 3), ok (tx ""), ok (.at 0 []), item (ob 2), ok (.int 1), err "ValueError" 2] }

theorem baInit_wrong1 : Refuted (baInit_only nW) (baInit_w1 nW) :=
  bad (baInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem baInit_wrong2 : Refuted (baInit_only nW) (baInit_w2 nW) :=
  bad (baInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem baInit_wrong3 : Refuted (baInit_only nW) (baInit_w3 nW) :=
  bad (baInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem baParseRealm_wrong1 : Refuted (baParseRealm_only nW 60) (baParseRealm_w1 nW 60) :=
  bad (baParseRealm_only nW 60), ((ob 2), (tx "a")), { tape := [ok (ob 4), ok (ob 0), no, ok (ob 4), err "ValueError" 0] }

theorem baParseRealm_wrong2 : Refuted (baParseRealm_only nW 60) (baParseRealm_w2 nW 60) :=
  bad (baParseRealm_only nW 60), ((ob 5), (ob 4)), { tape := [ok (ob 3), ok (.int 0), item (.int 1), ok (tx ""), ok (tupV [(ob 2), (tx ""), (ob 1)]), ok (.int 1), yes, ok (tx ""), no] }

theorem baParseRealm_wrong3 : Refuted (baParseRealm_only nW 60) (baParseRealm_w3 nW 60) :=
  bad (baParseRealm_only nW 60), ((ob 5), (ob 4)), { tape := [ok (ob 3), ok (.int 0), item (.int 1), ok (tx ""), ok (tupV [(ob 2), (tx ""), (ob 1)]), ok (.int 1), yes, err "OSError" 1] }

theorem baParseRealm_wrong4 : Refuted (baParseRealm_only nW 60) (baParseRealm_w4 nW 60) :=
  bad (baParseRealm_only nW 60), ((ob 5), (ob 4)), { tape := [ok (ob 3), ok (.int 0), item (.int 1), ok (tx ""), ok (tupV [(ob 2), (tx ""), (ob 1)]), ok (.int 1), yes, err "OSError" 1] }

theorem baReqed_wrong1 : Refuted (baReqed_only nW 60) (baReqed_w1 nW 60) :=
  bad (baReqed_only nW 60), ((ob 0), (.int 0), (.at 0 []), (tx ""), (.at 0 [])), { tape := [ok (.int 1), ok (ob 1), item (ob 5), ok (ob 0), ok (tx ""), item (.int 0), ok (tupV [(ob 2), (.int 0)]), ok (ob 5), err "KeyboardInterrupt" 1] }

theorem baReqed_wrong2 : Refuted (baReqed_only nW 60) (baReqed_w2 nW 60) :=
  bad (baReqed_only nW 60), ((ob 0), (ob 1), (ob 5), (ob 2), (tx "")), { tape := [ok (.int 1), ok (.int 1), item (tx ""), ok (.int 1), ok (.int 1), item (tx ""), ok (tupV [(ob 1), (ob 3)]), ok (.at 0 []), no, ok (ob 3)] }

theorem baReqed_wrong3 : Refuted (baReqed_only nW 60) (baReqed_w3 nW 60) :=
  bad (baReqed_only nW 60), ((.int 1), (ob 3), (.at 0 []), (tx "a"), (tx "")), { tape := [ok (.at 0 [])] }

theorem baRetry_wrong1 : Refuted (baRetry_only nW) (baRetry_w1 nW) :=
  bad (baRetry_only nW), ((.int 1), (ob 3), (.at 0 []), (tx "a")), { tape := [ok (tx ""), ok (.at 0 []), ok (tupV [(ob 1), (ob 3)]), ok (tx ""), ok (ob 1), ok (.int 1), ok (tx ""), ok (tx ""), ok (.at 0 []), ok (.int 0), yes] }

theorem baRetry_wrong2 : Refuted (baRetry_only nW) (baRetry_w2 nW) :=
  bad (baRetry_only nW), ((tx ""), (ob 3), (tx ""), (ob 1)), { tape := [ok (tx "a"), ok (ob 0), ok (tupV [(ob 2), (.at 0 [])])] }

theorem baRetry_wrong3 : Refuted (baRetry_only nW) (baRetry_w3 nW) :=
  bad (baRetry_only nW), ((ob 5), (ob 4), (.int 1), (ob 0)), { tape := [ok (.int 1), ok (tx "a"), ok (tupV [(ob 0), (ob 0)]), ok (.at 0 []), ok (ob 1), ok (ob 3), ok (tx ""), ok (ob 0), ok (ob 5), ok (.int 1), no, ok (ob 2), err "OSError" 1] }

theorem baRetry_wrong4 : Refuted (baRetry_only nW) (baRetry_w4 nW) :=
  bad (baRetry_only nW), ((tx ""), (ob 3), (tx ""), (ob 1)), { tape := [ok (tx "a"), ok (ob 0), ok (tupV [(ob 2), (.at 0 [])])] }

theorem baRequest_wrong1 : Refuted (baRequest_only nW) (baRequest_w1 nW) :=
  bad (baRequest_only nW), ((ob 0), (.at 0 [])), { tape := [ok (ob 3), yes, ok (.at 0 []), ok (ob 2), ok (tx "a"), ok (tx "a")] }

theorem baRequest_wrong2 : Refuted (baRequest_only nW) (baRequest_w2 nW) :=
  bad (baRequest_only nW), ((ob 1), (.int 0)), { tape := [ok (ob 1), yes, ok (.int 1), ok (ob 1), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 2), ok (ob 5), err "KeyboardInterrupt" 1] }

theorem baRequest_wrong3 : Refuted (baRequest_only nW) (baRequest_w3 nW) :=
  bad (baRequest_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem baResponse_wrong1 : Refuted (baResponse_only nW) (baResponse_w1 nW) :=
  bad (baResponse_only nW), ((ob 3), (ob 1), (.int 1)), { tape := [ok (.int 1), yes, ok (ob 1), yes, no, err "OSError" 1] }

theorem baResponse_wrong2 : Refuted (baResponse_only nW) (baResponse_w2 nW) :=
  bad (baResponse_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), yes, ok (.at 0 []), no, ok (ob 2), ok (ob 2), ok (tx "")] }

theorem baResponse_wrong3 : Refuted (baResponse_only nW) (baResponse_w3 nW) :=
  bad (baResponse_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem hbError_wrong1 : Refuted (hbError_only nW) (hbError_w1 nW) :=
  bad (hbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }

theorem hbError_wrong2 : Refuted (hbError_only nW) (hbError_w2 nW) :=
  bad (hbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }

theorem hbError_wrong3 : Refuted (hbError_only nW) (hbError_w3 nW) :=
  bad (hbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }
end PyLean.CoreLibs.NetMod
