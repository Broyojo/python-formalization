import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.UrlRespSpec
import PyLean.CoreLibs.NetMod.UrlRespWrongDefs

/-! Lib/urllib/response.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem addbaseInit_wrong1 : Refuted (addbaseInit_only nW) (addbaseInit_w1 nW) :=
  bad (addbaseInit_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem addbaseInit_wrong2 : Refuted (addbaseInit_only nW) (addbaseInit_w2 nW) :=
  bad (addbaseInit_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem addbaseInit_wrong3 : Refuted (addbaseInit_only nW) (addbaseInit_w3 nW) :=
  bad (addbaseInit_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem addbaseRepr_wrong1 : Refuted (addbaseRepr_only nW) (addbaseRepr_w1 nW) :=
  bad (addbaseRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem addbaseRepr_wrong2 : Refuted (addbaseRepr_only nW) (addbaseRepr_w2 nW) :=
  bad (addbaseRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem addbaseRepr_wrong3 : Refuted (addbaseRepr_only nW) (addbaseRepr_w3 nW) :=
  bad (addbaseRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem addbaseEnter_wrong1 : Refuted (addbaseEnter_only nW) (addbaseEnter_w1 nW) :=
  bad (addbaseEnter_only nW), (ob 2), { tape := [ok (ob 4), ok (tx "")] }

theorem addbaseEnter_wrong2 : Refuted (addbaseEnter_only nW) (addbaseEnter_w2 nW) :=
  bad (addbaseEnter_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem addbaseEnter_wrong3 : Refuted (addbaseEnter_only nW) (addbaseEnter_w3 nW) :=
  bad (addbaseEnter_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem addbaseExit_wrong1 : Refuted (addbaseExit_only nW) (addbaseExit_w1 nW) :=
  bad (addbaseExit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [ok (ob 0)] }

theorem addbaseExit_wrong2 : Refuted (addbaseExit_only nW) (addbaseExit_w2 nW) :=
  bad (addbaseExit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [ok (ob 0)] }

theorem addbaseExit_wrong3 : Refuted (addbaseExit_only nW) (addbaseExit_w3 nW) :=
  bad (addbaseExit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [ok (ob 0)] }

theorem addclosehookInit_wrong1 : Refuted (addclosehookInit_only nW) (addclosehookInit_w1 nW) :=
  bad (addclosehookInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [ok (ob 0), ok (.int 1), ok (ob 4), ok (tx "a")] }

theorem addclosehookInit_wrong2 : Refuted (addclosehookInit_only nW) (addclosehookInit_w2 nW) :=
  bad (addclosehookInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [ok (ob 0), ok (.int 1), ok (ob 4), ok (tx "a")] }

theorem addclosehookInit_wrong3 : Refuted (addclosehookInit_only nW) (addclosehookInit_w3 nW) :=
  bad (addclosehookInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4)), { tape := [err "OSError" 2] }

theorem addclosehookClose_wrong1 : Refuted (addclosehookClose_only nW) (addclosehookClose_w1 nW) :=
  bad (addclosehookClose_only nW), (ob 5), { tape := [ok (.int 1), ok (tx "a"), ok (.at 0 []), ok (.int 0), ok (ob 0), err "ValueError" 1] }

theorem addclosehookClose_wrong2 : Refuted (addclosehookClose_only nW) (addclosehookClose_w2 nW) :=
  bad (addclosehookClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3)] }

theorem addclosehookClose_wrong3 : Refuted (addclosehookClose_only nW) (addclosehookClose_w3 nW) :=
  bad (addclosehookClose_only nW), (ob 5), { tape := [ok (.int 1), ok (tx "a"), ok (.at 0 []), ok (.int 0), ok (ob 0), err "ValueError" 1] }

theorem addclosehookClose_wrong4 : Refuted (addclosehookClose_only nW) (addclosehookClose_w4 nW) :=
  bad (addclosehookClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3)] }

theorem addinfoInit_wrong1 : Refuted (addinfoInit_only nW) (addinfoInit_w1 nW) :=
  bad (addinfoInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem addinfoInit_wrong2 : Refuted (addinfoInit_only nW) (addinfoInit_w2 nW) :=
  bad (addinfoInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem addinfoInit_wrong3 : Refuted (addinfoInit_only nW) (addinfoInit_w3 nW) :=
  bad (addinfoInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem addinfoInfo_wrong1 : Refuted (addinfoInfo_only nW) (addinfoInfo_w1 nW) :=
  bad (addinfoInfo_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfoInfo_wrong2 : Refuted (addinfoInfo_only nW) (addinfoInfo_w2 nW) :=
  bad (addinfoInfo_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfoInfo_wrong3 : Refuted (addinfoInfo_only nW) (addinfoInfo_w3 nW) :=
  bad (addinfoInfo_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlInit_wrong1 : Refuted (addinfourlInit_only nW) (addinfourlInit_w1 nW) :=
  bad (addinfourlInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), none), { tape := [ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3)] }

theorem addinfourlInit_wrong2 : Refuted (addinfourlInit_only nW) (addinfourlInit_w2 nW) :=
  bad (addinfourlInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), none), { tape := [ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3)] }

theorem addinfourlInit_wrong3 : Refuted (addinfourlInit_only nW) (addinfourlInit_w3 nW) :=
  bad (addinfourlInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), none), { tape := [err "KeyboardInterrupt" 1] }

theorem addinfourlStatus_wrong1 : Refuted (addinfourlStatus_only nW) (addinfourlStatus_w1 nW) :=
  bad (addinfourlStatus_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlStatus_wrong2 : Refuted (addinfourlStatus_only nW) (addinfourlStatus_w2 nW) :=
  bad (addinfourlStatus_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlStatus_wrong3 : Refuted (addinfourlStatus_only nW) (addinfourlStatus_w3 nW) :=
  bad (addinfourlStatus_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGetcode_wrong1 : Refuted (addinfourlGetcode_only nW) (addinfourlGetcode_w1 nW) :=
  bad (addinfourlGetcode_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGetcode_wrong2 : Refuted (addinfourlGetcode_only nW) (addinfourlGetcode_w2 nW) :=
  bad (addinfourlGetcode_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGetcode_wrong3 : Refuted (addinfourlGetcode_only nW) (addinfourlGetcode_w3 nW) :=
  bad (addinfourlGetcode_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGeturl_wrong1 : Refuted (addinfourlGeturl_only nW) (addinfourlGeturl_w1 nW) :=
  bad (addinfourlGeturl_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGeturl_wrong2 : Refuted (addinfourlGeturl_only nW) (addinfourlGeturl_w2 nW) :=
  bad (addinfourlGeturl_only nW), (.int 1), { tape := [ok (tx "")] }

theorem addinfourlGeturl_wrong3 : Refuted (addinfourlGeturl_only nW) (addinfourlGeturl_w3 nW) :=
  bad (addinfourlGeturl_only nW), (.int 1), { tape := [ok (tx "")] }
end PyLean.CoreLibs.NetMod
