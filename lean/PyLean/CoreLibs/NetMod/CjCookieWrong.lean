import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjCookieSpec
import PyLean.CoreLibs.NetMod.CjCookieWrongDefs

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

theorem cookieInit_wrong1 : Refuted (cookieInit_only nW) (cookieInit_w1 nW) :=
  bad (cookieInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx ""), (.int 0), (.int 1), (ob 2), (tx ""), (.int 1), (ob 0), (tx ""), (.int 0), (ob 1), (.int 1), none), { tape := [ok (tx ""), ok (ob 2), ok (.int 1), ok (ob 5), ok (ob 1), err "OSError" 1] }

theorem cookieInit_wrong2 : Refuted (cookieInit_only nW) (cookieInit_w2 nW) :=
  bad (cookieInit_only nW), ((ob 4), (ob 3), (ob 1), (ob 3), (ob 0), (ob 4), (ob 0), (ob 3), (.at 0 []), (ob 0), (tx ""), (ob 5), (.at 0 []), (tx ""), (.int 0), (tx "a"), (tx "a"), (some (tx "a"))), { tape := [ok (.int 0), ok (.at 0 []), ok (tx ""), ok (.int 0), ok (ob 0), ok (.int 1), err "KeyboardInterrupt" 0] }

theorem cookieInit_wrong3 : Refuted (cookieInit_only nW) (cookieInit_w3 nW) :=
  bad (cookieInit_only nW), ((ob 0), (.at 0 []), (.int 1), (ob 0), (ob 5), (ob 0), (tx ""), (ob 1), (.int 0), (ob 2), (.int 0), (tx ""), (.at 0 []), (.at 0 []), (.int 0), (.int 1), (.at 0 []), (some (ob 3))), { tape := [ok (.int 0), ok (tx ""), ok (tx "a"), ok (tx ""), ok (.int 1), ok (.int 0), ok (ob 5), ok (ob 0), ok (tx "a"), ok (ob 1), ok (.at 0 []), ok (tx "a"), ok (.at 0 []), ok (ob 5), ok (.int 1), ok (tx ""), ok (.int 0), ok (tx ""), ok (.int 1)] }

theorem cookieInit_wrong4 : Refuted (cookieInit_only nW) (cookieInit_w4 nW) :=
  bad (cookieInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx ""), (.int 0), (.int 1), (ob 2), (tx ""), (.int 1), (ob 0), (tx ""), (.int 0), (ob 1), (.int 1), none), { tape := [ok (tx ""), ok (ob 2), ok (.int 1), ok (ob 5), ok (ob 1), err "OSError" 1] }

theorem cookieHas_wrong1 : Refuted (cookieHas_only nW) (cookieHas_w1 nW) :=
  bad (cookieHas_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem cookieHas_wrong2 : Refuted (cookieHas_only nW) (cookieHas_w2 nW) :=
  bad (cookieHas_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem cookieHas_wrong3 : Refuted (cookieHas_only nW) (cookieHas_w3 nW) :=
  bad (cookieHas_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), no] }

theorem cookieGet_wrong1 : Refuted (cookieGet_only nW) (cookieGet_w1 nW) :=
  bad (cookieGet_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieGet_wrong2 : Refuted (cookieGet_only nW) (cookieGet_w2 nW) :=
  bad (cookieGet_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieGet_wrong3 : Refuted (cookieGet_only nW) (cookieGet_w3 nW) :=
  bad (cookieGet_only nW), ((.int 1), (ob 3), (some (tx ""))), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieSet_wrong1 : Refuted (cookieSet_only nW) (cookieSet_w1 nW) :=
  bad (cookieSet_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieSet_wrong2 : Refuted (cookieSet_only nW) (cookieSet_w2 nW) :=
  bad (cookieSet_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieSet_wrong3 : Refuted (cookieSet_only nW) (cookieSet_w3 nW) :=
  bad (cookieSet_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0)] }

theorem cookieIsExpired_wrong1 : Refuted (cookieIsExpired_only nW) (cookieIsExpired_w1 nW) :=
  bad (cookieIsExpired_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), yes] }

theorem cookieIsExpired_wrong2 : Refuted (cookieIsExpired_only nW) (cookieIsExpired_w2 nW) :=
  bad (cookieIsExpired_only nW), ((ob 2), none), { tape := [ok (.int 0), ok (ob 3), ok (.int 0), no] }

theorem cookieIsExpired_wrong3 : Refuted (cookieIsExpired_only nW) (cookieIsExpired_w3 nW) :=
  bad (cookieIsExpired_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), yes] }

theorem cookieStr_wrong1 : Refuted (cookieStr_only nW) (cookieStr_w1 nW) :=
  bad (cookieStr_only nW), (tx "a"), { tape := [ok (tx "a"), ok (ob 1), ok (ob 1), ok (.at 0 []), ok (.at 0 []), ok (ob 2), ok (ob 1), ok (ob 3), err "OSError" 0] }

theorem cookieStr_wrong2 : Refuted (cookieStr_only nW) (cookieStr_w2 nW) :=
  bad (cookieStr_only nW), (ob 4), { tape := [ok (ob 0), ok (ob 5), ok (ob 3), err "OSError" 2] }

theorem cookieStr_wrong3 : Refuted (cookieStr_only nW) (cookieStr_w3 nW) :=
  bad (cookieStr_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem cookieRepr_wrong1 : Refuted (cookieRepr_only nW 60) (cookieRepr_w1 nW 60) :=
  bad (cookieRepr_only nW 60), (.int 1), { tape := [ok (tx ""), ok (tx "a"), no, ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 4), ok (.int 1), err "KeyboardInterrupt" 0] }

theorem cookieRepr_wrong2 : Refuted (cookieRepr_only nW 60) (cookieRepr_w2 nW 60) :=
  bad (cookieRepr_only nW 60), (ob 4), { tape := [ok (.at 0 []), ok (.int 1), no, ok (tx "a"), ok (.at 0 []), ok (ob 4), ok (.at 0 []), err "OSError" 0] }

theorem cookieRepr_wrong3 : Refuted (cookieRepr_only nW 60) (cookieRepr_w3 nW 60) :=
  bad (cookieRepr_only nW 60), (ob 4), { tape := [ok (ob 0), ok (ob 5), no, err "KeyboardInterrupt" 2] }

theorem policySetOk_wrong1 : Refuted (policySetOk_only nW) (policySetOk_w1 nW) :=
  bad (policySetOk_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [] }

theorem policyReturnOk_wrong1 : Refuted (policyReturnOk_only nW) (policyReturnOk_w1 nW) :=
  bad (policyReturnOk_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [] }

theorem policyDomainReturnOk_wrong1 : Refuted (policyDomainReturnOk_only nW) (policyDomainReturnOk_w1 nW) :=
  bad (policyDomainReturnOk_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [] }

theorem policyPathReturnOk_wrong1 : Refuted (policyPathReturnOk_only nW) (policyPathReturnOk_w1 nW) :=
  bad (policyPathReturnOk_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [] }
end PyLean.CoreLibs.NetMod
