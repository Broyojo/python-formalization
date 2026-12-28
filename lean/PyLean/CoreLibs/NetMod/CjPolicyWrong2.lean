import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjPolicySpec
import PyLean.CoreLibs.NetMod.CjPolicyWrongDefs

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

theorem dpReturnOkPort_wrong3 : Refuted (dpReturnOkPort_only nW 60) (dpReturnOkPort_w3 nW 60) :=
  bad (dpReturnOkPort_only nW 60), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOkDomain_wrong1 : Refuted (dpReturnOkDomain_only nW) (dpReturnOkDomain_w1 nW) :=
  bad (dpReturnOkDomain_only nW), ((ob 4), (ob 2), (.int 1)), { tape := [ok (ob 0), ok (tupV [(tx "a"), (.int 1)]), ok (tx "a"), ok (.at 0 []), ok (tx ""), ok (.int 0), no, ok (ob 2), no, ok (ob 0), yes, ok (ob 1), ok (ob 0), yes] }

theorem dpReturnOkDomain_wrong2 : Refuted (dpReturnOkDomain_only nW) (dpReturnOkDomain_w2 nW) :=
  bad (dpReturnOkDomain_only nW), ((tx "a"), (.int 0), (ob 3)), { tape := [ok (tx "a"), ok (tupV [(tx ""), (.at 0 [])]), ok (tx ""), ok (ob 4), yes, ok (.at 0 []), ok (ob 5), ok (.int 1), ok (tx ""), yes, ok (tx "a")] }

theorem dpReturnOkDomain_wrong3 : Refuted (dpReturnOkDomain_only nW) (dpReturnOkDomain_w3 nW) :=
  bad (dpReturnOkDomain_only nW), ((ob 3), (tx ""), (tx "a")), { tape := [ok (.int 0), ok (tupV [(.int 1), (ob 0)]), ok (tx ""), ok (.at 0 []), no, err "OSError" 0] }

theorem dpDomainReturnOk_wrong1 : Refuted (dpDomainReturnOk_only nW) (dpDomainReturnOk_w1 nW) :=
  bad (dpDomainReturnOk_only nW), ((.at 0 []), (ob 5), (.int 0)), { tape := [ok (tx ""), ok (tupV [(ob 3), (ob 0)]), ok (tx "a"), ok (tx "a"), no, ok (.int 0), ok (tx "")] }

theorem dpDomainReturnOk_wrong2 : Refuted (dpDomainReturnOk_only nW) (dpDomainReturnOk_w2 nW) :=
  bad (dpDomainReturnOk_only nW), ((ob 4), (.int 1), (ob 2)), { tape := [ok (.at 0 []), ok (tupV [(ob 5), (.int 1)]), ok (.at 0 []), ok (ob 5), ok (ob 4), yes, ok (tx ""), ok (tx "a"), err "OSError" 2] }

theorem dpDomainReturnOk_wrong3 : Refuted (dpDomainReturnOk_only nW) (dpDomainReturnOk_w3 nW) :=
  bad (dpDomainReturnOk_only nW), ((ob 4), (tx "a"), (.at 0 [])), { tape := [ok (ob 5), ok (tupV [(.int 0), (ob 2)]), ok (ob 1), yes, ok (ob 3), err "ValueError" 2] }

theorem dpPathReturnOk_wrong1 : Refuted (dpPathReturnOk_only nW) (dpPathReturnOk_w1 nW) :=
  bad (dpPathReturnOk_only nW), ((tx ""), (ob 3), (tx "")), { tape := [ok (.at 0 []), ok (ob 5), ok (ob 3), no, ok (tx "a"), ok (ob 5), no, err "ValueError" 1] }

theorem dpPathReturnOk_wrong2 : Refuted (dpPathReturnOk_only nW) (dpPathReturnOk_w2 nW) :=
  bad (dpPathReturnOk_only nW), ((ob 5), (ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 3), ok (ob 3), no, ok (.int 1), ok (.int 1)] }

theorem dpPathReturnOk_wrong3 : Refuted (dpPathReturnOk_only nW) (dpPathReturnOk_w3 nW) :=
  bad (dpPathReturnOk_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), yes] }
end PyLean.CoreLibs.NetMod
