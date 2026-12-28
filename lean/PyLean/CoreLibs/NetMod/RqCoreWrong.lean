import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqCoreSpec
import PyLean.CoreLibs.NetMod.RqCoreWrongDefs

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

theorem rqUrlopen_wrong1 : Refuted (rqUrlopen_only nW) (rqUrlopen_w1 nW) :=
  bad (rqUrlopen_only nW), ((tx "a"), (some (ob 0)), (some (.int 1)), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (.int 0), ok (.at 0 [])] }

theorem rqUrlopen_wrong2 : Refuted (rqUrlopen_only nW) (rqUrlopen_w2 nW) :=
  bad (rqUrlopen_only nW), ((.int 1), (some (tx "")), none, none), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqUrlopen_wrong3 : Refuted (rqUrlopen_only nW) (rqUrlopen_w3 nW) :=
  bad (rqUrlopen_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem rqInstall_wrong1 : Refuted (rqInstall_only nW) (rqInstall_w1 nW) :=
  bad (rqInstall_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqInstall_wrong2 : Refuted (rqInstall_only nW) (rqInstall_w2 nW) :=
  bad (rqInstall_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqInstall_wrong3 : Refuted (rqInstall_only nW) (rqInstall_w3 nW) :=
  bad (rqInstall_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqRetrieve_wrong1 : Refuted (rqRetrieve_only nW 60) (rqRetrieve_w1 nW 60) :=
  bad (rqRetrieve_only nW 60), ((.int 1), (some (.int 1)), none, (some (ob 5))), { tape := [ok (.at 0 []), ok (tupV [(.at 0 []), (ob 3)]), ok (.int 0), ok (ob 1), ok (ob 2), ok (ob 3), no, ok (ob 4), ok (ob 3), ok (ob 5), no, ok (.at 0 []), ok (ob 2), ok (ob 4), yes, no] }

theorem rqRetrieve_wrong2 : Refuted (rqRetrieve_only nW 60) (rqRetrieve_w2 nW 60) :=
  bad (rqRetrieve_only nW 60), ((ob 0), (some (.int 1)), none, none), { tape := [ok (.at 0 []), ok (tupV [(ob 2), (ob 5)]), ok (tx ""), ok (ob 2), ok (ob 0), ok (ob 5), yes, ok (tx ""), ok (ob 2), err "ValueError" 0, ok (ob 1), ok (ob 2)] }

theorem rqRetrieve_wrong3 : Refuted (rqRetrieve_only nW 60) (rqRetrieve_w3 nW 60) :=
  bad (rqRetrieve_only nW 60), ((tx "a"), none, (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (tx ""), ok (tupV [(ob 5), (ob 4)]), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4), no, ok (.int 1), ok (tx "a"), err "OSError" 1, ok (ob 4)] }

theorem rqRetrieve_wrong4 : Refuted (rqRetrieve_only nW 60) (rqRetrieve_w4 nW 60) :=
  bad (rqRetrieve_only nW 60), ((tx ""), (some (tx "a")), (some (.at 0 [])), none), { tape := [ok (.int 0), ok (tupV [(ob 5), (tx "a")]), ok (ob 4), ok (.at 0 []), ok (ob 0), ok (ob 5), no, ok (ob 1), ok (ob 3), ok (.at 0 []), no, ok (.at 0 []), ok (ob 2), ok (ob 5), no] }

theorem rqCleanup_wrong1 : Refuted (rqCleanup_only nW 60) (rqCleanup_w1 nW 60) :=
  bad (rqCleanup_only nW 60), (), { tape := [ok (.int 1), item (ob 3), err "KeyboardInterrupt" 1] }

theorem rqCleanup_wrong2 : Refuted (rqCleanup_only nW 60) (rqCleanup_w2 nW 60) :=
  bad (rqCleanup_only nW 60), (), { tape := [ok (ob 2), no, err "KeyboardInterrupt" 0] }

theorem rqCleanup_wrong3 : Refuted (rqCleanup_only nW 60) (rqCleanup_w3 nW 60) :=
  bad (rqCleanup_only nW 60), (), { tape := [ok (ob 1), item (tx ""), err "ValueError" 0] }

theorem rqCleanup_wrong4 : Refuted (rqCleanup_only nW 60) (rqCleanup_w4 nW 60) :=
  bad (rqCleanup_only nW 60), (), { tape := [ok (ob 2), no, ok (tx ""), ok (.at 0 [])] }

theorem rqHost_wrong1 : Refuted (rqHost_only nW) (rqHost_w1 nW) :=
  bad (rqHost_only nW), (ob 1), { tape := [ok (ob 0), ok (.int 0), ok (ob 4), yes, err "KeyboardInterrupt" 2] }

theorem rqHost_wrong2 : Refuted (rqHost_only nW) (rqHost_w2 nW) :=
  bad (rqHost_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), no, ok (.at 0 []), ok (ob 4)] }

theorem rqHost_wrong3 : Refuted (rqHost_only nW) (rqHost_w3 nW) :=
  bad (rqHost_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), no, ok (.at 0 []), ok (ob 4)] }

theorem rqInit_wrong1 : Refuted (rqInit_only nW 60) (rqInit_w1 nW 60) :=
  bad (rqInit_only nW 60), ((ob 2), (tx "a"), (some (ob 4)), (some (ob 0)), (some (tx "")), none, none), { tape := [ok (tx ""), ok (ob 4), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 3), ok (ob 2), ok (tx "a"), ok (ob 4), ok (ob 2), no, ok (ob 0), ok (.int 0)] }

theorem rqInit_wrong2 : Refuted (rqInit_only nW 60) (rqInit_w2 nW 60) :=
  bad (rqInit_only nW 60), ((ob 1), (ob 2), (some (ob 3)), (some (ob 3)), (some (ob 5)), (some (.int 1)), none), { tape := [ok (ob 4), ok (.at 0 []), ok (tx "a"), ok (ob 1), ok (tx ""), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 5), ok (.int 1), no, err "ValueError" 2] }

theorem rqInit_wrong3 : Refuted (rqInit_only nW 60) (rqInit_w3 nW 60) :=
  bad (rqInit_only nW 60), ((.at 0 []), (.int 0), (some (tx "a")), none, (some (ob 0)), (some (ob 0)), none), { tape := [ok (.at 0 []), ok (ob 3), ok (.int 1), ok (.int 1), ok (ob 2), ok (tx ""), ok (tx ""), ok (ob 4), ok (.int 0), ok (.int 0), no, ok (ob 1), ok (tx "a")] }

theorem rqInit_wrong4 : Refuted (rqInit_only nW 60) (rqInit_w4 nW 60) :=
  bad (rqInit_only nW 60), ((.int 1), (tx ""), (some (ob 4)), (some (ob 0)), (some (ob 5)), none, (some (ob 4))), { tape := [ok (tx "a"), ok (tx "a"), ok (.at 0 []), err "ValueError" 2] }

theorem rqFullUrl_wrong1 : Refuted (rqFullUrl_only nW) (rqFullUrl_w1 nW) :=
  bad (rqFullUrl_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), ok (.int 0)] }

theorem rqFullUrl_wrong2 : Refuted (rqFullUrl_only nW) (rqFullUrl_w2 nW) :=
  bad (rqFullUrl_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rqFullUrl_wrong3 : Refuted (rqFullUrl_only nW) (rqFullUrl_w3 nW) :=
  bad (rqFullUrl_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), ok (.int 0)] }

theorem rqSetFullUrl_wrong1 : Refuted (rqSetFullUrl_only nW) (rqSetFullUrl_w1 nW) :=
  bad (rqSetFullUrl_only nW), ((ob 4), (ob 0)), { tape := [ok (ob 3), ok (tx ""), ok (ob 4), ok (tx ""), ok (tupV [(ob 1), (ob 1)]), err "OSError" 1] }

theorem rqSetFullUrl_wrong2 : Refuted (rqSetFullUrl_only nW) (rqSetFullUrl_w2 nW) :=
  bad (rqSetFullUrl_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), ok (tupV [(.int 0), (.int 1)]), ok (ob 2), ok (.int 1), ok (tx "")] }

theorem rqSetFullUrl_wrong3 : Refuted (rqSetFullUrl_only nW) (rqSetFullUrl_w3 nW) :=
  bad (rqSetFullUrl_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem rqDelFullUrl_wrong1 : Refuted (rqDelFullUrl_only nW) (rqDelFullUrl_w1 nW) :=
  bad (rqDelFullUrl_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqDelFullUrl_wrong2 : Refuted (rqDelFullUrl_only nW) (rqDelFullUrl_w2 nW) :=
  bad (rqDelFullUrl_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqDelFullUrl_wrong3 : Refuted (rqDelFullUrl_only nW) (rqDelFullUrl_w3 nW) :=
  bad (rqDelFullUrl_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqData_wrong1 : Refuted (rqData_only nW) (rqData_w1 nW) :=
  bad (rqData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqData_wrong2 : Refuted (rqData_only nW) (rqData_w2 nW) :=
  bad (rqData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqData_wrong3 : Refuted (rqData_only nW) (rqData_w3 nW) :=
  bad (rqData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqSetData_wrong1 : Refuted (rqSetData_only nW) (rqSetData_w1 nW) :=
  bad (rqSetData_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem rqSetData_wrong2 : Refuted (rqSetData_only nW) (rqSetData_w2 nW) :=
  bad (rqSetData_only nW), ((ob 2), (tx "a")), { tape := [ok (ob 4), yes, ok (.int 0), ok (ob 4), err "ValueError" 0] }

theorem rqSetData_wrong3 : Refuted (rqSetData_only nW) (rqSetData_w3 nW) :=
  bad (rqSetData_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem rqDelData_wrong1 : Refuted (rqDelData_only nW) (rqDelData_w1 nW) :=
  bad (rqDelData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqDelData_wrong2 : Refuted (rqDelData_only nW) (rqDelData_w2 nW) :=
  bad (rqDelData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqDelData_wrong3 : Refuted (rqDelData_only nW) (rqDelData_w3 nW) :=
  bad (rqDelData_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqParse_wrong1 : Refuted (rqParse_only nW) (rqParse_w1 nW) :=
  bad (rqParse_only nW), (.int 0), { tape := [ok (.int 0), ok (ob 1), ok (tupV [(tx ""), (ob 3)]), ok (ob 3), ok (tx ""), ok (tx ""), ok (tupV [(tx "a"), (ob 4)]), ok (ob 2), ok (ob 3), ok (tx "a"), err "KeyboardInterrupt" 2] }

theorem rqParse_wrong2 : Refuted (rqParse_only nW) (rqParse_w2 nW) :=
  bad (rqParse_only nW), (tx ""), { tape := [ok (ob 0), ok (tx "a"), ok (tupV [(ob 4), (ob 5)]), ok (ob 3), ok (.at 0 []), err "OSError" 2] }

theorem rqParse_wrong3 : Refuted (rqParse_only nW) (rqParse_w3 nW) :=
  bad (rqParse_only nW), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), ok (tupV [(ob 5), (.at 0 [])]), ok (.int 1), ok (.int 1), err "OSError" 1] }

theorem rqMethod_wrong1 : Refuted (rqMethod_only nW) (rqMethod_w1 nW) :=
  bad (rqMethod_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rqMethod_wrong2 : Refuted (rqMethod_only nW) (rqMethod_w2 nW) :=
  bad (rqMethod_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rqMethod_wrong3 : Refuted (rqMethod_only nW) (rqMethod_w3 nW) :=
  bad (rqMethod_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem rqGetFullUrl_wrong1 : Refuted (rqGetFullUrl_only nW) (rqGetFullUrl_w1 nW) :=
  bad (rqGetFullUrl_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqGetFullUrl_wrong2 : Refuted (rqGetFullUrl_only nW) (rqGetFullUrl_w2 nW) :=
  bad (rqGetFullUrl_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqGetFullUrl_wrong3 : Refuted (rqGetFullUrl_only nW) (rqGetFullUrl_w3 nW) :=
  bad (rqGetFullUrl_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rqSetProxy_wrong1 : Refuted (rqSetProxy_only nW) (rqSetProxy_w1 nW) :=
  bad (rqSetProxy_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no, ok (ob 3), ok (ob 3), err "KeyboardInterrupt" 0] }

theorem rqSetProxy_wrong2 : Refuted (rqSetProxy_only nW) (rqSetProxy_w2 nW) :=
  bad (rqSetProxy_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), yes, ok (.at 0 []), ok (ob 4), ok (ob 3), ok (tx "")] }

theorem rqSetProxy_wrong3 : Refuted (rqSetProxy_only nW) (rqSetProxy_w3 nW) :=
  bad (rqSetProxy_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no, ok (ob 3), ok (ob 3), ok (.at 0 []), ok (ob 2)] }

theorem rqHasProxy_wrong1 : Refuted (rqHasProxy_only nW) (rqHasProxy_w1 nW) :=
  bad (rqHasProxy_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqHasProxy_wrong2 : Refuted (rqHasProxy_only nW) (rqHasProxy_w2 nW) :=
  bad (rqHasProxy_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqHasProxy_wrong3 : Refuted (rqHasProxy_only nW) (rqHasProxy_w3 nW) :=
  bad (rqHasProxy_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rqAddHeader_wrong1 : Refuted (rqAddHeader_only nW) (rqAddHeader_w1 nW) :=
  bad (rqAddHeader_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqAddHeader_wrong2 : Refuted (rqAddHeader_only nW) (rqAddHeader_w2 nW) :=
  bad (rqAddHeader_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqAddHeader_wrong3 : Refuted (rqAddHeader_only nW) (rqAddHeader_w3 nW) :=
  bad (rqAddHeader_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqAddUnredirected_wrong1 : Refuted (rqAddUnredirected_only nW) (rqAddUnredirected_w1 nW) :=
  bad (rqAddUnredirected_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqAddUnredirected_wrong2 : Refuted (rqAddUnredirected_only nW) (rqAddUnredirected_w2 nW) :=
  bad (rqAddUnredirected_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqAddUnredirected_wrong3 : Refuted (rqAddUnredirected_only nW) (rqAddUnredirected_w3 nW) :=
  bad (rqAddUnredirected_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }
end PyLean.CoreLibs.NetMod
