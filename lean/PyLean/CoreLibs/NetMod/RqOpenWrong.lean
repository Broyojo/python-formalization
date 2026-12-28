import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqOpenSpec
import PyLean.CoreLibs.NetMod.RqOpenWrongDefs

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

theorem odInit_wrong1 : Refuted (odInit_only nW) (odInit_w1 nW) :=
  bad (odInit_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem odInit_wrong2 : Refuted (odInit_only nW) (odInit_w2 nW) :=
  bad (odInit_only nW), (ob 5), { tape := [ok (ob 3), ok (.int 0), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 2), ok (.int 0), ok (.int 0), ok (ob 1), ok (.at 0 []), ok (.int 0), err "OSError" 2] }

theorem odInit_wrong3 : Refuted (odInit_only nW) (odInit_w3 nW) :=
  bad (odInit_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem odAddHandler_wrong1 : Refuted (odAddHandler_only nW 60) (odAddHandler_w1 nW 60) :=
  bad (odAddHandler_only nW 60), ((tx ""), (tx "")), { tape := [yes, ok (ob 3), ok (.at 0 []), item (ob 4), ok (ob 5), no, ok (.int 1), err "KeyboardInterrupt" 2] }

theorem odAddHandler_wrong2 : Refuted (odAddHandler_only nW 60) (odAddHandler_w2 nW 60) :=
  bad (odAddHandler_only nW 60), ((ob 4), (ob 2)), { tape := [yes, ok (ob 0), ok (ob 1), item (ob 3), ok (ob 5), no, ok (ob 4), no, ok (tx "a"), ok (.at 0 []), ok (.at 0 []), ok (.int 0), no, yes, ok (ob 5), ok (tx ""), ok (ob 2), yes, ok (.at 0 []), no, ok (.int 0), ok (ob 4), ok (.int 1)] }

theorem odAddHandler_wrong3 : Refuted (odAddHandler_only nW 60) (odAddHandler_w3 nW 60) :=
  bad (odAddHandler_only nW 60), ((ob 1), (ob 2)), { tape := [yes, ok (.int 0), ok (.int 1), item (ob 1), ok (tx ""), no, ok (.at 0 []), no, ok (ob 5), ok (tx ""), ok (tx ""), ok (ob 1), yes, ok (ob 5), ok (.int 0), ok (.int 1), ok (.at 0 []), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 5), ok (tx ""), ok (.int 1), ok (.int 0), ok (tx ""), ok (.int 1), no, ok (ob 1), ok (.int 0), ok (ob 5)] }

theorem odAddHandler_wrong4 : Refuted (odAddHandler_only nW 60) (odAddHandler_w4 nW 60) :=
  bad (odAddHandler_only nW 60), ((.int 1), (ob 3)), { tape := [yes, ok (ob 2), ok (tx ""), err "ValueError" 1] }

theorem odClose_wrong1 : Refuted (odClose_only nW) (odClose_w1 nW) :=
  bad (odClose_only nW), (.int 1), { tape := [] }

theorem odCallChain_wrong1 : Refuted (odCallChain_only nW 60) (odCallChain_w1 nW 60) :=
  bad (odCallChain_only nW 60), ((.int 1), (ob 3), (.at 0 []), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (ob 4), item (ob 2), ok (tx ""), ok (ob 1)] }

theorem odCallChain_wrong2 : Refuted (odCallChain_only nW 60) (odCallChain_w2 nW 60) :=
  bad (odCallChain_only nW 60), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1)), { tape := [ok (ob 2), ok (tx ""), no] }

theorem odCallChain_wrong3 : Refuted (odCallChain_only nW 60) (odCallChain_w3 nW 60) :=
  bad (odCallChain_only nW 60), ((.int 1), (ob 3), (.at 0 []), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (ob 4), item (ob 2), ok (tx ""), ok (ob 1)] }

theorem odOpen_wrong1 : Refuted (odOpen_only nW 60) (odOpen_w1 nW 60) :=
  bad (odOpen_only nW 60), ((tx ""), (ob 4), none, (some (ob 3))), { tape := [no, ok (ob 3), ok (tx ""), ok (ob 0), ok (ob 1), ok (.at 0 []), ok (ob 2), ok (ob 4), no, ok (tx "a"), ok (ob 3), ok (ob 3), ok (ob 1), ok (tx "a"), ok (.at 0 []), ok (.at 0 []), ok (ob 0), ok (.int 1), ok (tx "a"), ok (.int 0), item (ob 5), ok (ob 3), ok (ob 4), no] }

theorem odOpen_wrong2 : Refuted (odOpen_only nW 60) (odOpen_w2 nW 60) :=
  bad (odOpen_only nW 60), ((.at 0 []), (ob 3), none, (some (.int 0))), { tape := [no, ok (ob 3), ok (.int 0), err "OSError" 0] }

theorem odOpen_wrong3 : Refuted (odOpen_only nW 60) (odOpen_w3 nW 60) :=
  bad (odOpen_only nW 60), ((tx ""), (.int 1), (some (.at 0 [])), none), { tape := [no, ok (tx "a"), ok (ob 3), ok (ob 4), ok (ob 2), ok (.int 1), ok (.int 0), ok (.int 1), item (ob 5), ok (ob 5), ok (.at 0 []), no, err "OSError" 1] }

theorem odOpen_wrong4 : Refuted (odOpen_only nW 60) (odOpen_w4 nW 60) :=
  bad (odOpen_only nW 60), ((ob 2), (tx "a"), (some (ob 4)), (some (ob 0))), { tape := [yes, ok (ob 4), err "ValueError" 0] }

theorem odOpenInner_wrong1 : Refuted (odOpenInner_only nW) (odOpenInner_w1 nW) :=
  bad (odOpenInner_only nW), ((.int 1), (ob 3), (some (.int 1))), { tape := [ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem odOpenInner_wrong2 : Refuted (odOpenInner_only nW) (odOpenInner_w2 nW) :=
  bad (odOpenInner_only nW), ((ob 2), (tx "a"), (some (ob 4))), { tape := [ok (ob 0), ok (tx ""), ok (ob 0), ok (.int 1), ok (ob 2), ok (.int 1)] }

theorem odOpenInner_wrong3 : Refuted (odOpenInner_only nW) (odOpenInner_w3 nW) :=
  bad (odOpenInner_only nW), ((ob 2), (tx "a"), (some (ob 4))), { tape := [ok (ob 0), ok (tx ""), ok (ob 0), ok (.int 1), ok (ob 2), ok (.int 1)] }

theorem odError_wrong1 : Refuted (odError_only nW) (odError_w1 nW) :=
  bad (odError_only nW), ((.at 0 []), (.int 0), (.int 0)), { tape := [yes, ok (ob 0), ok (ob 0), err "OSError" 1] }

theorem odError_wrong2 : Refuted (odError_only nW) (odError_w2 nW) :=
  bad (odError_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [no, ok (ob 5), ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem odError_wrong3 : Refuted (odError_only nW) (odError_w3 nW) :=
  bad (odError_only nW), ((ob 5), (ob 5), (tx "a")), { tape := [yes, ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 2), ok (.int 0), ok (.int 0), ok (ob 1), ok (.at 0 [])] }

theorem odError_wrong4 : Refuted (odError_only nW) (odError_w4 nW) :=
  bad (odError_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [no, ok (ob 5), ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem odBuild_wrong1 : Refuted (odBuild_only nW 60) (odBuild_w1 nW 60) :=
  bad (odBuild_only nW 60), (.at 0 []), { tape := [ok (.int 0), ok (tx "a"), no, ok (.int 0), ok (ob 5), no, ok (.int 1), no, ok (.int 1), no, ok (.int 1), item (ob 3), yes, ok (ob 2), ok (ob 1), no] }

theorem odBuild_wrong2 : Refuted (odBuild_only nW 60) (odBuild_w2 nW 60) :=
  bad (odBuild_only nW 60), (ob 0), { tape := [ok (tx ""), ok (.int 0), yes, ok (tx "a"), ok (ob 5), ok (.at 0 []), item (ob 4), ok (ob 5), item (ob 1), yes, yes, err "KeyboardInterrupt" 0] }

theorem odBuild_wrong3 : Refuted (odBuild_only nW 60) (odBuild_w3 nW 60) :=
  bad (odBuild_only nW 60), (.at 0 []), { tape := [ok (ob 2), ok (tx ""), yes, ok (tx "a"), ok (ob 5), ok (ob 3), no, ok (.int 0), no, err "OSError" 1] }

theorem odBuild_wrong4 : Refuted (odBuild_only nW 60) (odBuild_w4 nW 60) :=
  bad (odBuild_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), no, ok (.int 0), ok (ob 4), err "ValueError" 0] }

theorem bhAddParent_wrong1 : Refuted (bhAddParent_only nW) (bhAddParent_w1 nW) :=
  bad (bhAddParent_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem bhAddParent_wrong2 : Refuted (bhAddParent_only nW) (bhAddParent_w2 nW) :=
  bad (bhAddParent_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem bhAddParent_wrong3 : Refuted (bhAddParent_only nW) (bhAddParent_w3 nW) :=
  bad (bhAddParent_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem bhClose_wrong1 : Refuted (bhClose_only nW) (bhClose_w1 nW) :=
  bad (bhClose_only nW), (.int 1), { tape := [] }

theorem bhLt_wrong1 : Refuted (bhLt_only nW) (bhLt_w1 nW) :=
  bad (bhLt_only nW), ((.int 1), (ob 3)), { tape := [yes, ok (ob 2), ok (tx ""), ok (tx "")] }

theorem bhLt_wrong2 : Refuted (bhLt_only nW) (bhLt_w2 nW) :=
  bad (bhLt_only nW), ((.int 1), (ob 3)), { tape := [no] }

theorem bhLt_wrong3 : Refuted (bhLt_only nW) (bhLt_w3 nW) :=
  bad (bhLt_only nW), ((.int 1), (ob 3)), { tape := [yes, ok (ob 2), ok (tx ""), ok (tx "")] }

theorem epResponse_wrong1 : Refuted (epResponse_only nW) (epResponse_w1 nW) :=
  bad (epResponse_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tx ""), ok (ob 0), ok (tupV [(.int 0), (ob 2), (.int 1)]), yes, yes] }

theorem epResponse_wrong2 : Refuted (epResponse_only nW) (epResponse_w2 nW) :=
  bad (epResponse_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (tupV [(.int 0), (.int 1), (ob 2)]), no, ok (ob 0), ok (ob 3)] }

theorem epResponse_wrong3 : Refuted (epResponse_only nW) (epResponse_w3 nW) :=
  bad (epResponse_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tx ""), ok (ob 0), ok (tupV [(.int 0), (ob 2), (.int 1)]), yes, yes] }

theorem dhDefault_wrong1 : Refuted (dhDefault_only nW) (dhDefault_w1 nW) :=
  bad (dhDefault_only nW), ((ob 2), (tx "a"), (tx ""), (.at 0 []), (.int 0), (ob 4)), { tape := [ok (ob 4)] }

theorem dhDefault_wrong2 : Refuted (dhDefault_only nW) (dhDefault_w2 nW) :=
  bad (dhDefault_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3)] }

theorem dhDefault_wrong3 : Refuted (dhDefault_only nW) (dhDefault_w3 nW) :=
  bad (dhDefault_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3)] }

theorem rhRequest_wrong1 : Refuted (rhRequest_only nW 60) (rhRequest_w1 nW 60) :=
  bad (rhRequest_only nW 60), ((.int 1), (ob 3), (ob 5), (ob 3), (ob 1), (.int 0), (ob 0)), { tape := [ok (ob 5), yes, yes, ok (tx "a"), ok (tx "a"), ok (.int 0), ok (.int 0), no, no, err "OSError" 2] }

theorem rhRequest_wrong2 : Refuted (rhRequest_only nW 60) (rhRequest_w2 nW 60) :=
  bad (rhRequest_only nW 60), ((tx "a"), (tx "a"), (ob 1), (.int 0), (ob 5), (.at 0 []), (ob 3)), { tape := [ok (.int 1), yes, yes, ok (tx ""), ok (ob 3), ok (.at 0 []), ok (ob 3), no, yes, ok (.at 0 []), ok (.int 1)] }

theorem rhRequest_wrong3 : Refuted (rhRequest_only nW 60) (rhRequest_w3 nW 60) :=
  bad (rhRequest_only nW 60), ((ob 2), (.int 0), (ob 2), (.int 1), (ob 1), (.at 0 []), (ob 0)), { tape := [ok (tx "a"), yes, yes, ok (tx "a"), ok (ob 5), ok (ob 1), ok (ob 2), item (ob 3), ok (tupV [(tx ""), (.at 0 [])]), err "ValueError" 1] }

theorem rhRequest_wrong4 : Refuted (rhRequest_only nW 60) (rhRequest_w4 nW 60) :=
  bad (rhRequest_only nW 60), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 []), no, no, ok (ob 1)] }

theorem rhError302_wrong1 : Refuted (rhError302_only nW) (rhError302_w1 nW) :=
  bad (rhError302_only nW), ((ob 0), (.at 0 []), (ob 3), (tx ""), (ob 0), (ob 2)), { tape := [no, yes, ok (tx "a"), ok (tx ""), ok (ob 3), yes, ok (tx ""), ok (tx ""), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 3), no, ok (ob 2), ok (ob 0), ok (.int 0), ok (.at 0 []), ok (.int 0), ok (ob 4), err "OSError" 0] }

theorem rhError302_wrong2 : Refuted (rhError302_only nW) (rhError302_w2 nW) :=
  bad (rhError302_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [yes, ok (.at 0 []), ok (tx "a"), ok (ob 2), no, ok (ob 0)] }

theorem rhError302_wrong3 : Refuted (rhError302_only nW) (rhError302_w3 nW) :=
  bad (rhError302_only nW), ((ob 0), (.at 0 []), (ob 3), (tx ""), (ob 0), (ob 2)), { tape := [no, yes, ok (tx "a"), ok (tx ""), ok (ob 3), yes, ok (tx ""), ok (tx ""), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 3), no, ok (ob 2), ok (ob 0), ok (.int 0), ok (.at 0 []), ok (.int 0), ok (ob 4), err "OSError" 0] }

theorem rhError302_wrong4 : Refuted (rhError302_only nW) (rhError302_w4 nW) :=
  bad (rhError302_only nW), ((ob 0), (.at 0 []), (ob 3), (tx ""), (ob 0), (ob 2)), { tape := [no, yes, ok (tx "a"), ok (tx ""), ok (ob 3), yes, ok (tx ""), ok (tx ""), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 3), no, ok (ob 2), ok (ob 0), ok (.int 0), ok (.at 0 []), ok (.int 0), ok (ob 4), err "OSError" 0] }

theorem rqParseProxy_wrong1 : Refuted (rqParseProxy_only nW) (rqParseProxy_w1 nW) :=
  bad (rqParseProxy_only nW), (ob 3), { tape := [ok (ob 4), ok (tupV [(.at 0 []), (ob 5)]), ok (.int 1), ok (.int 1), yes, ok (ob 1), ok (ob 1), err "ValueError" 0] }

theorem rqParseProxy_wrong2 : Refuted (rqParseProxy_only nW) (rqParseProxy_w2 nW) :=
  bad (rqParseProxy_only nW), (.int 1), { tape := [ok (.at 0 []), ok (tupV [(.at 0 []), (ob 1)]), ok (.int 0), ok (tx ""), ok (tupV [(ob 5), (.int 1)]), ok (.int 1), ok (tupV [(ob 5), (ob 1)])] }

theorem rqParseProxy_wrong3 : Refuted (rqParseProxy_only nW) (rqParseProxy_w3 nW) :=
  bad (rqParseProxy_only nW), (ob 4), { tape := [ok (ob 2), ok (tupV [(ob 5), (ob 2)]), ok (ob 4), yes, ok (ob 1), yes, no, ok (ob 4), yes, err "KeyboardInterrupt" 2] }

theorem rqParseProxy_wrong4 : Refuted (rqParseProxy_only nW) (rqParseProxy_w4 nW) :=
  bad (rqParseProxy_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0)]), ok (ob 3), yes, ok (.int 0), ok (ob 3)] }

theorem phInit_wrong1 : Refuted (phInit_only nW 60) (phInit_w1 nW 60) :=
  bad (phInit_only nW 60), ((ob 2), (some (ob 5))), { tape := [yes, ok (tx ""), ok (.at 0 []), ok (tx "a"), item (ob 5), ok (tupV [(ob 2), (.at 0 [])]), err "ValueError" 0] }

theorem phInit_wrong2 : Refuted (phInit_only nW 60) (phInit_w2 nW 60) :=
  bad (phInit_only nW 60), ((.int 1), (some (tx ""))), { tape := [yes, err "ValueError" 2] }

theorem phInit_wrong3 : Refuted (phInit_only nW 60) (phInit_w3 nW 60) :=
  bad (phInit_only nW 60), ((.int 1), (some (tx ""))), { tape := [yes, err "ValueError" 2] }

theorem phOpen_wrong1 : Refuted (phOpen_only nW) (phOpen_w1 nW) :=
  bad (phOpen_only nW), ((ob 4), (tx "a"), (.at 0 []), (.int 0)), { tape := [ok (tx "a"), ok (ob 5), ok (tupV [(ob 2), (.at 0 []), (.int 0), (tx "a")]), ok (tx ""), ok (ob 4), ok (tx "a"), no, yes] }

theorem phOpen_wrong2 : Refuted (phOpen_only nW) (phOpen_w2 nW) :=
  bad (phOpen_only nW), ((.at 0 []), (tx "a"), (ob 3), (tx "")), { tape := [ok (.at 0 []), ok (ob 1), ok (tupV [(.at 0 []), (.int 1), (tx ""), (ob 5)]), ok (.int 0), err "ValueError" 0] }

theorem phOpen_wrong3 : Refuted (phOpen_only nW) (phOpen_w3 nW) :=
  bad (phOpen_only nW), ((ob 3), (.int 0), (tx ""), (tx "")), { tape := [ok (ob 2), ok (ob 3), ok (tupV [(ob 3), (ob 1), (tx "a"), (.int 0)]), ok (tx ""), yes, ok (.int 0), err "OSError" 1] }

theorem phOpen_wrong4 : Refuted (phOpen_only nW) (phOpen_w4 nW) :=
  bad (phOpen_only nW), ((.at 0 []), (.int 0), (.int 0), (.int 1)), { tape := [ok (.int 1), ok (ob 3), ok (tupV [(.at 0 []), (tx ""), (tx ""), (tx "a")]), ok (.int 0), ok (ob 2), ok (ob 4), yes] }
end PyLean.CoreLibs.NetMod
