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

theorem rqHasHeader_wrong1 : Refuted (rqHasHeader_only nW) (rqHasHeader_w1 nW) :=
  bad (rqHasHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no, ok (ob 5), yes] }

theorem rqHasHeader_wrong2 : Refuted (rqHasHeader_only nW) (rqHasHeader_w2 nW) :=
  bad (rqHasHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no, ok (ob 5), yes] }

theorem rqHasHeader_wrong3 : Refuted (rqHasHeader_only nW) (rqHasHeader_w3 nW) :=
  bad (rqHasHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no, ok (ob 5), yes] }

theorem rqGetHeader_wrong1 : Refuted (rqGetHeader_only nW) (rqGetHeader_w1 nW) :=
  bad (rqGetHeader_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem rqGetHeader_wrong2 : Refuted (rqGetHeader_only nW) (rqGetHeader_w2 nW) :=
  bad (rqGetHeader_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem rqGetHeader_wrong3 : Refuted (rqGetHeader_only nW) (rqGetHeader_w3 nW) :=
  bad (rqGetHeader_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem rqRemoveHeader_wrong1 : Refuted (rqRemoveHeader_only nW) (rqRemoveHeader_w1 nW) :=
  bad (rqRemoveHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqRemoveHeader_wrong2 : Refuted (rqRemoveHeader_only nW) (rqRemoveHeader_w2 nW) :=
  bad (rqRemoveHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqRemoveHeader_wrong3 : Refuted (rqRemoveHeader_only nW) (rqRemoveHeader_w3 nW) :=
  bad (rqRemoveHeader_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem rqHeaderItems_wrong1 : Refuted (rqHeaderItems_only nW) (rqHeaderItems_w1 nW) :=
  bad (rqHeaderItems_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem rqHeaderItems_wrong2 : Refuted (rqHeaderItems_only nW) (rqHeaderItems_w2 nW) :=
  bad (rqHeaderItems_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }

theorem rqHeaderItems_wrong3 : Refuted (rqHeaderItems_only nW) (rqHeaderItems_w3 nW) :=
  bad (rqHeaderItems_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx "")] }
end PyLean.CoreLibs.NetMod
