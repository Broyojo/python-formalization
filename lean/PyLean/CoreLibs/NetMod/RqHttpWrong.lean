import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqHttpSpec
import PyLean.CoreLibs.NetMod.RqHttpWrongDefs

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

theorem hhInit_wrong1 : Refuted (hhInit_only nW) (hhInit_w1 nW) :=
  bad (hhInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a")] }

theorem hhInit_wrong2 : Refuted (hhInit_only nW) (hhInit_w2 nW) :=
  bad (hhInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a")] }

theorem hhInit_wrong3 : Refuted (hhInit_only nW) (hhInit_w3 nW) :=
  bad (hhInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a")] }

theorem hhSetDebug_wrong1 : Refuted (hhSetDebug_only nW) (hhSetDebug_w1 nW) :=
  bad (hhSetDebug_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhSetDebug_wrong2 : Refuted (hhSetDebug_only nW) (hhSetDebug_w2 nW) :=
  bad (hhSetDebug_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhSetDebug_wrong3 : Refuted (hhSetDebug_only nW) (hhSetDebug_w3 nW) :=
  bad (hhSetDebug_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhLength_wrong1 : Refuted (hhLength_only nW) (hhLength_w1 nW) :=
  bad (hhLength_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem hhLength_wrong2 : Refuted (hhLength_only nW) (hhLength_w2 nW) :=
  bad (hhLength_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem hhLength_wrong3 : Refuted (hhLength_only nW) (hhLength_w3 nW) :=
  bad (hhLength_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem hhRequest_wrong1 : Refuted (hhRequest_only nW 60) (hhRequest_w1 nW 60) :=
  bad (hhRequest_only nW 60), ((ob 0), (tx "a")), { tape := [ok (ob 4), yes, ok (.at 0 []), ok (.at 0 []), ok (ob 5), yes, ok (ob 3), ok (tx ""), ok (ob 5), item (ob 3), ok (tupV [(ob 2), (tx "a")]), ok (ob 0), ok (ob 4), no, ok (.int 0), no] }

theorem hhRequest_wrong2 : Refuted (hhRequest_only nW 60) (hhRequest_w2 nW 60) :=
  bad (hhRequest_only nW 60), ((ob 1), (ob 1)), { tape := [ok (.int 1), ok (ob 4), ok (ob 2), no, ok (tx ""), ok (ob 1), ok (ob 4), no, ok (.int 0), ok (.at 0 []), ok (.int 1), ok (.at 0 []), ok (.int 1), err "OSError" 2] }

theorem hhRequest_wrong3 : Refuted (hhRequest_only nW 60) (hhRequest_w3 nW 60) :=
  bad (hhRequest_only nW 60), ((ob 0), (.at 0 [])), { tape := [ok (ob 3), yes, ok (.at 0 []), ok (ob 2), no, ok (tx "a"), err "ValueError" 2] }

theorem hhRequest_wrong4 : Refuted (hhRequest_only nW 60) (hhRequest_w4 nW 60) :=
  bad (hhRequest_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhOpen_wrong1 : Refuted (hhOpen_only nW 60) (hhOpen_w1 nW 60) :=
  bad (hhOpen_only nW 60), ((tx "a"), (tx "a"), (.at 0 []), (ob 0)), { tape := [ok (.int 1), ok (ob 5), ok (.at 0 []), ok (tx ""), ok (ob 1), ok (ob 2), ok (tx "a"), err "ValueError" 2] }

theorem hhOpen_wrong2 : Refuted (hhOpen_only nW 60) (hhOpen_w2 nW 60) :=
  bad (hhOpen_only nW 60), ((ob 0), (.int 0), (.at 0 []), (ob 1)), { tape := [ok (.int 1), ok (ob 3), ok (ob 4), ok (tx "a"), ok (tx ""), ok (.at 0 []), ok (.at 0 []), ok (.int 1), ok (.int 0), ok (.int 0), ok (ob 0), ok (ob 0), no, ok (.int 0), err "OSError" 0, ok (.int 0)] }

theorem hhOpen_wrong3 : Refuted (hhOpen_only nW 60) (hhOpen_w3 nW 60) :=
  bad (hhOpen_only nW 60), ((ob 2), (.int 1), (.at 0 []), (tx "a")), { tape := [ok (.int 1), ok (.int 0), ok (ob 5), ok (.int 1), ok (.int 0), ok (ob 4), ok (.int 0), ok (tx "a"), ok (.at 0 []), err "KeyboardInterrupt" 2] }

theorem hhOpen_wrong4 : Refuted (hhOpen_only nW 60) (hhOpen_w4 nW 60) :=
  bad (hhOpen_only nW 60), ((ob 2), (tx ""), (ob 1), (tx "a")), { tape := [ok (tx "a"), ok (ob 4), ok (ob 0), err "KeyboardInterrupt" 2] }

theorem hhHttpOpen_wrong1 : Refuted (hhHttpOpen_only nW) (hhHttpOpen_w1 nW) :=
  bad (hhHttpOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhHttpOpen_wrong2 : Refuted (hhHttpOpen_only nW) (hhHttpOpen_w2 nW) :=
  bad (hhHttpOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hhHttpOpen_wrong3 : Refuted (hhHttpOpen_only nW) (hhHttpOpen_w3 nW) :=
  bad (hhHttpOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem hsInit_wrong1 : Refuted (hsInit_only nW) (hsInit_w1 nW) :=
  bad (hsInit_only nW), ((.int 1), (some (.int 1)), none, (some (ob 5))), { tape := [ok (.at 0 []), ok (.int 0), ok (ob 3), ok (.int 0)] }

theorem hsInit_wrong2 : Refuted (hsInit_only nW) (hsInit_w2 nW) :=
  bad (hsInit_only nW), ((.int 1), (some (tx "")), none, none), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem hsInit_wrong3 : Refuted (hsInit_only nW) (hsInit_w3 nW) :=
  bad (hsInit_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem hsOpen_wrong1 : Refuted (hsOpen_only nW) (hsOpen_w1 nW) :=
  bad (hsOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem hsOpen_wrong2 : Refuted (hsOpen_only nW) (hsOpen_w2 nW) :=
  bad (hsOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem hsOpen_wrong3 : Refuted (hsOpen_only nW) (hsOpen_w3 nW) :=
  bad (hsOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem cpInit_wrong1 : Refuted (cpInit_only nW) (cpInit_w1 nW) :=
  bad (cpInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5)] }

theorem cpInit_wrong2 : Refuted (cpInit_only nW) (cpInit_w2 nW) :=
  bad (cpInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5)] }

theorem cpInit_wrong3 : Refuted (cpInit_only nW) (cpInit_w3 nW) :=
  bad (cpInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5)] }

theorem cpRequest_wrong1 : Refuted (cpRequest_only nW) (cpRequest_w1 nW) :=
  bad (cpRequest_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem cpRequest_wrong2 : Refuted (cpRequest_only nW) (cpRequest_w2 nW) :=
  bad (cpRequest_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem cpRequest_wrong3 : Refuted (cpRequest_only nW) (cpRequest_w3 nW) :=
  bad (cpRequest_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem cpResponse_wrong1 : Refuted (cpResponse_only nW) (cpResponse_w1 nW) :=
  bad (cpResponse_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem cpResponse_wrong2 : Refuted (cpResponse_only nW) (cpResponse_w2 nW) :=
  bad (cpResponse_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem cpResponse_wrong3 : Refuted (cpResponse_only nW) (cpResponse_w3 nW) :=
  bad (cpResponse_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem uhOpen_wrong1 : Refuted (uhOpen_only nW) (uhOpen_w1 nW) :=
  bad (uhOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem uhOpen_wrong2 : Refuted (uhOpen_only nW) (uhOpen_w2 nW) :=
  bad (uhOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem uhOpen_wrong3 : Refuted (uhOpen_only nW) (uhOpen_w3 nW) :=
  bad (uhOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem rqKeqv_wrong1 : Refuted (rqKeqv_only nW 60) (rqKeqv_w1 nW 60) :=
  bad (rqKeqv_only nW 60), (ob 1), { tape := [ok (ob 4), ok (.at 0 []), item (ob 5), ok (.at 0 []), ok (tupV [(.at 0 []), (.int 1)]), ok (tx "a"), yes, err "ValueError" 0] }

theorem rqKeqv_wrong2 : Refuted (rqKeqv_only nW 60) (rqKeqv_w2 nW 60) :=
  bad (rqKeqv_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), item (.int 0), ok (ob 4), err "ValueError" 0] }

theorem rqKeqv_wrong3 : Refuted (rqKeqv_only nW 60) (rqKeqv_w3 nW 60) :=
  bad (rqKeqv_only nW 60), (.at 0 []), { tape := [ok (.int 1), ok (ob 1), item (.int 1), ok (.int 0), ok (tupV [(.int 1), (tx "a")]), ok (tx ""), no, err "ValueError" 1] }

theorem rqHttpList_wrong1 : Refuted (rqHttpList_only nW 60) (rqHttpList_w1 nW 60) :=
  bad (rqHttpList_only nW 60), (ob 3), { tape := [ok (.at 0 []), ok (.int 0), item (tx ""), no, yes, ok (.int 1), item (.int 0), yes, item (ob 4), err "OSError" 0] }

theorem rqHttpList_wrong2 : Refuted (rqHttpList_only nW 60) (rqHttpList_w2 nW 60) :=
  bad (rqHttpList_only nW 60), (.int 1), { tape := [ok (tx ""), ok (tx "a"), no, ok (ob 0), item (ob 3), err "KeyboardInterrupt" 0] }

theorem rqHttpList_wrong3 : Refuted (rqHttpList_only nW 60) (rqHttpList_w3 nW 60) :=
  bad (rqHttpList_only nW 60), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), item (ob 5), no, err "OSError" 0] }

theorem rqHttpList_wrong4 : Refuted (rqHttpList_only nW 60) (rqHttpList_w4 nW 60) :=
  bad (rqHttpList_only nW 60), (.at 0 []), { tape := [ok (ob 1), ok (.int 1), item (.int 0), no, no, err "OSError" 2] }
end PyLean.CoreLibs.NetMod
