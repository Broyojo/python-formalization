import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqDigestSpec
import PyLean.CoreLibs.NetMod.RqDigestWrongDefs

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

theorem daInit_wrong1 : Refuted (daInit_only nW) (daInit_w1 nW) :=
  bad (daInit_only nW), ((.int 1), none), { tape := [ok (ob 2), ok (tx ""), ok (tx ""), ok (tx "a"), ok (.int 1), err "ValueError" 2] }

theorem daInit_wrong2 : Refuted (daInit_only nW) (daInit_w2 nW) :=
  bad (daInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 []), ok (ob 2), ok (.int 1)] }

theorem daInit_wrong3 : Refuted (daInit_only nW) (daInit_w3 nW) :=
  bad (daInit_only nW), ((.int 1), (some (.int 1))), { tape := [err "ValueError" 1] }

theorem daReset_wrong1 : Refuted (daReset_only nW) (daReset_w1 nW) :=
  bad (daReset_only nW), (.int 1), { tape := [ok (tx "")] }

theorem daReset_wrong2 : Refuted (daReset_only nW) (daReset_w2 nW) :=
  bad (daReset_only nW), (.int 1), { tape := [ok (tx "")] }

theorem daReset_wrong3 : Refuted (daReset_only nW) (daReset_w3 nW) :=
  bad (daReset_only nW), (.int 1), { tape := [ok (tx "")] }

theorem daReqed_wrong1 : Refuted (daReqed_only nW) (daReqed_w1 nW) :=
  bad (daReqed_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1)), { tape := [ok (ob 2), ok (tx ""), yes, ok (.int 1)] }

theorem daReqed_wrong2 : Refuted (daReqed_only nW) (daReqed_w2 nW) :=
  bad (daReqed_only nW), ((ob 0), (.int 0), (.at 0 []), (tx ""), (.at 0 [])), { tape := [ok (.int 1), ok (ob 1), no, ok (tx "a"), ok (ob 5), ok (ob 3), ok (.int 0), ok (.int 0), ok (tx ""), no, ok (ob 5), no] }

theorem daReqed_wrong3 : Refuted (daReqed_only nW) (daReqed_w3 nW) :=
  bad (daReqed_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1)), { tape := [ok (ob 2), ok (tx ""), yes, ok (.int 1)] }

theorem daRetry_wrong1 : Refuted (daRetry_only nW) (daRetry_w1 nW) :=
  bad (daRetry_only nW), ((tx "a"), (.at 0 []), (.int 1)), { tape := [ok (ob 3), ok (tupV [(tx "a"), (tx "a")]), ok (tx "a"), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 4), ok (.int 1), ok (ob 0), yes] }

theorem daRetry_wrong2 : Refuted (daRetry_only nW) (daRetry_w2 nW) :=
  bad (daRetry_only nW), ((ob 2), (tx ""), (ob 2)), { tape := [ok (ob 3), ok (tupV [(ob 1), (ob 0)]), ok (ob 2), ok (ob 3), ok (tx ""), ok (.int 1), err "ValueError" 1] }

theorem daRetry_wrong3 : Refuted (daRetry_only nW) (daRetry_w3 nW) :=
  bad (daRetry_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tupV [(ob 3), (ob 1)]), ok (ob 2), ok (tx "a"), ok (.int 1), ok (tx "")] }

theorem daCnonce_wrong1 : Refuted (daCnonce_only nW) (daCnonce_w1 nW) :=
  bad (daCnonce_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 3)] }

theorem daCnonce_wrong2 : Refuted (daCnonce_only nW) (daCnonce_w2 nW) :=
  bad (daCnonce_only nW), ((ob 5), (.int 0)), { tape := [ok (.int 1), ok (ob 2), ok (ob 3), ok (ob 0), ok (tx "a"), err "OSError" 1] }

theorem daCnonce_wrong3 : Refuted (daCnonce_only nW) (daCnonce_w3 nW) :=
  bad (daCnonce_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 3)] }

theorem daAuthorization_wrong1 : Refuted (daAuthorization_only nW) (daAuthorization_w1 nW) :=
  bad (daAuthorization_only nW), ((.int 1), (ob 0), (ob 0)), { tape := [ok (ob 5), ok (ob 0), ok (.int 1), ok (.at 0 []), ok (tx ""), ok (ob 0), ok (tupV [(.int 0), (.int 1)]), ok (.int 0), ok (ob 2), ok (ob 4), ok (tupV [(tx "a"), (ob 2)]), ok (.at 0 []), ok (ob 5), ok (ob 2), ok (.int 0), ok (ob 5), ok (.int 0), yes, ok (tx ""), yes, ok (ob 3), err "OSError" 2] }

theorem daAuthorization_wrong2 : Refuted (daAuthorization_only nW) (daAuthorization_w2 nW) :=
  bad (daAuthorization_only nW), ((ob 1), (ob 0), (.int 1)), { tape := [ok (.int 1), ok (ob 0), ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (ob 2), ok (tupV [(ob 5), (ob 3)]), ok (ob 0), ok (.at 0 []), ok (.int 1), ok (tupV [(ob 4), (ob 5)]), ok (ob 2), ok (.at 0 []), ok (.int 0), ok (ob 2), ok (ob 5), ok (ob 3), ok (tx ""), ok (ob 0), ok (.int 1), ok (tx ""), ok (ob 5), ok (ob 5), ok (.at 0 []), ok (ob 4), ok (.at 0 []), ok (ob 0), ok (ob 0)] }

theorem daAuthorization_wrong3 : Refuted (daAuthorization_only nW) (daAuthorization_w3 nW) :=
  bad (daAuthorization_only nW), ((ob 3), (ob 1), (.int 1)), { tape := [ok (.int 1), ok (ob 3), ok (tx ""), ok (ob 5), ok (ob 1), ok (.int 1), ok (tupV [(ob 3), (tx "")]), ok (tx ""), ok (.int 1), ok (.int 0), ok (tupV [(ob 5), (ob 0)]), ok (.int 0), ok (ob 2), ok (tx ""), err "KeyboardInterrupt" 1] }

theorem daAuthorization_wrong4 : Refuted (daAuthorization_only nW) (daAuthorization_w4 nW) :=
  bad (daAuthorization_only nW), ((ob 1), (ob 0), (.int 1)), { tape := [ok (.int 1), ok (ob 0), ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (ob 2), ok (tupV [(ob 5), (ob 3)]), ok (ob 0), ok (.at 0 []), ok (.int 1), ok (tupV [(ob 4), (ob 5)]), ok (ob 2), ok (.at 0 []), ok (.int 0), ok (ob 2), ok (ob 5), ok (ob 3), ok (tx ""), ok (ob 0), ok (.int 1), ok (tx ""), ok (ob 5), ok (ob 5), ok (.at 0 []), ok (ob 4), ok (.at 0 []), ok (ob 0), ok (ob 0)] }

theorem daImpls_wrong1 : Refuted (daImpls_only nW) (daImpls_w1 nW) :=
  bad (daImpls_only nW), ((.int 1), (ob 3)), { tape := [no, no, no, ok (.at 0 [])] }

theorem daImpls_wrong2 : Refuted (daImpls_only nW) (daImpls_w2 nW) :=
  bad (daImpls_only nW), ((.int 1), (ob 3)), { tape := [yes] }

theorem daImpls_wrong3 : Refuted (daImpls_only nW) (daImpls_w3 nW) :=
  bad (daImpls_only nW), ((.int 1), (ob 3)), { tape := [yes] }

theorem daEntity_wrong1 : Refuted (daEntity_only nW) (daEntity_w1 nW) :=
  bad (daEntity_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [] }

theorem hdError_wrong1 : Refuted (hdError_only nW) (hdError_w1 nW) :=
  bad (hdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx "")] }

theorem hdError_wrong2 : Refuted (hdError_only nW) (hdError_w2 nW) :=
  bad (hdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx "")] }

theorem hdError_wrong3 : Refuted (hdError_only nW) (hdError_w3 nW) :=
  bad (hdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx "")] }

theorem pdError_wrong1 : Refuted (pdError_only nW) (pdError_w1 nW) :=
  bad (pdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2)] }

theorem pdError_wrong2 : Refuted (pdError_only nW) (pdError_w2 nW) :=
  bad (pdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), err "KeyboardInterrupt" 0] }

theorem pdError_wrong3 : Refuted (pdError_only nW) (pdError_w3 nW) :=
  bad (pdError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2)] }
end PyLean.CoreLibs.NetMod
