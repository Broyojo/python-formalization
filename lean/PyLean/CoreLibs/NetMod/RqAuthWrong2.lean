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

theorem pbError_wrong1 : Refuted (pbError_only nW) (pbError_w1 nW) :=
  bad (pbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }

theorem pbError_wrong2 : Refuted (pbError_only nW) (pbError_w2 nW) :=
  bad (pbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }

theorem pbError_wrong3 : Refuted (pbError_only nW) (pbError_w3 nW) :=
  bad (pbError_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a")), { tape := [ok (ob 3), ok (.at 0 [])] }
end PyLean.CoreLibs.NetMod
