import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.UrlErrSpec
import PyLean.CoreLibs.NetMod.UrlErrWrongDefs

/-! Lib/urllib/error.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem urlErrorInit_wrong1 : Refuted (urlErrorInit_only nW) (urlErrorInit_w1 nW) :=
  bad (urlErrorInit_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem urlErrorInit_wrong2 : Refuted (urlErrorInit_only nW) (urlErrorInit_w2 nW) :=
  bad (urlErrorInit_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem urlErrorInit_wrong3 : Refuted (urlErrorInit_only nW) (urlErrorInit_w3 nW) :=
  bad (urlErrorInit_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0), ok (.int 1)] }

theorem urlErrorStr_wrong1 : Refuted (urlErrorStr_only nW) (urlErrorStr_w1 nW) :=
  bad (urlErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem urlErrorStr_wrong2 : Refuted (urlErrorStr_only nW) (urlErrorStr_w2 nW) :=
  bad (urlErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem urlErrorStr_wrong3 : Refuted (urlErrorStr_only nW) (urlErrorStr_w3 nW) :=
  bad (urlErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem httpErrorInit_wrong1 : Refuted (httpErrorInit_only nW) (httpErrorInit_w1 nW) :=
  bad (httpErrorInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx ""), ok (tx "a")] }

theorem httpErrorInit_wrong2 : Refuted (httpErrorInit_only nW) (httpErrorInit_w2 nW) :=
  bad (httpErrorInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx ""), ok (tx "a")] }

theorem httpErrorInit_wrong3 : Refuted (httpErrorInit_only nW) (httpErrorInit_w3 nW) :=
  bad (httpErrorInit_only nW), ((ob 2), (tx "a"), (tx ""), (.at 0 []), (.int 0), (ob 4)), { tape := [ok (ob 4), ok (tx ""), ok (ob 4), ok (tx ""), ok (.int 1), ok (.int 1)] }

theorem httpErrorInit_wrong4 : Refuted (httpErrorInit_only nW) (httpErrorInit_w4 nW) :=
  bad (httpErrorInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), err "KeyboardInterrupt" 0] }

theorem httpErrorStr_wrong1 : Refuted (httpErrorStr_only nW) (httpErrorStr_w1 nW) :=
  bad (httpErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorStr_wrong2 : Refuted (httpErrorStr_only nW) (httpErrorStr_w2 nW) :=
  bad (httpErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorStr_wrong3 : Refuted (httpErrorStr_only nW) (httpErrorStr_w3 nW) :=
  bad (httpErrorStr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorRepr_wrong1 : Refuted (httpErrorRepr_only nW) (httpErrorRepr_w1 nW) :=
  bad (httpErrorRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorRepr_wrong2 : Refuted (httpErrorRepr_only nW) (httpErrorRepr_w2 nW) :=
  bad (httpErrorRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorRepr_wrong3 : Refuted (httpErrorRepr_only nW) (httpErrorRepr_w3 nW) :=
  bad (httpErrorRepr_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem httpErrorReason_wrong1 : Refuted (httpErrorReason_only nW) (httpErrorReason_w1 nW) :=
  bad (httpErrorReason_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorReason_wrong2 : Refuted (httpErrorReason_only nW) (httpErrorReason_w2 nW) :=
  bad (httpErrorReason_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorReason_wrong3 : Refuted (httpErrorReason_only nW) (httpErrorReason_w3 nW) :=
  bad (httpErrorReason_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorHeaders_wrong1 : Refuted (httpErrorHeaders_only nW) (httpErrorHeaders_w1 nW) :=
  bad (httpErrorHeaders_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorHeaders_wrong2 : Refuted (httpErrorHeaders_only nW) (httpErrorHeaders_w2 nW) :=
  bad (httpErrorHeaders_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorHeaders_wrong3 : Refuted (httpErrorHeaders_only nW) (httpErrorHeaders_w3 nW) :=
  bad (httpErrorHeaders_only nW), (.int 1), { tape := [ok (tx "")] }

theorem httpErrorSetHeaders_wrong1 : Refuted (httpErrorSetHeaders_only nW) (httpErrorSetHeaders_w1 nW) :=
  bad (httpErrorSetHeaders_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem httpErrorSetHeaders_wrong2 : Refuted (httpErrorSetHeaders_only nW) (httpErrorSetHeaders_w2 nW) :=
  bad (httpErrorSetHeaders_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem httpErrorSetHeaders_wrong3 : Refuted (httpErrorSetHeaders_only nW) (httpErrorSetHeaders_w3 nW) :=
  bad (httpErrorSetHeaders_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem tooShortInit_wrong1 : Refuted (tooShortInit_only nW) (tooShortInit_w1 nW) :=
  bad (tooShortInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem tooShortInit_wrong2 : Refuted (tooShortInit_only nW) (tooShortInit_w2 nW) :=
  bad (tooShortInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem tooShortInit_wrong3 : Refuted (tooShortInit_only nW) (tooShortInit_w3 nW) :=
  bad (tooShortInit_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }
end PyLean.CoreLibs.NetMod
