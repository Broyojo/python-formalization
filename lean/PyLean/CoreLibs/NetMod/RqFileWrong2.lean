import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqFileSpec
import PyLean.CoreLibs.NetMod.RqFileWrongDefs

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

theorem fwInitConn_wrong1 : Refuted (fwInitConn_only nW) (fwInitConn_w1 nW) :=
  bad (fwInitConn_only nW), (tx ""), { tape := [ok (ob 0), ok (.int 0), ok (ob 5), ok (.int 1), ok (.int 0), ok (.at 0 []), ok (.int 1), ok (ob 1), ok (ob 1), ok (.at 0 []), ok (tx ""), ok (ob 3), ok (ob 5), ok (tx "a"), err "KeyboardInterrupt" 2] }

theorem fwInitConn_wrong2 : Refuted (fwInitConn_only nW) (fwInitConn_w2 nW) :=
  bad (fwInitConn_only nW), (ob 3), { tape := [ok (tx ""), ok (ob 0), ok (.int 0), ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 5), err "OSError" 0] }

theorem fwInitConn_wrong3 : Refuted (fwInitConn_only nW) (fwInitConn_w3 nW) :=
  bad (fwInitConn_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem fwClose_wrong1 : Refuted (fwClose_only nW) (fwClose_w1 nW) :=
  bad (fwClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), yes, ok (ob 0)] }

theorem fwClose_wrong2 : Refuted (fwClose_only nW) (fwClose_w2 nW) :=
  bad (fwClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), yes, ok (ob 0)] }

theorem fwClose_wrong3 : Refuted (fwClose_only nW) (fwClose_w3 nW) :=
  bad (fwClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), yes, ok (ob 0)] }

theorem fwFileClose_wrong1 : Refuted (fwFileClose_only nW) (fwFileClose_w1 nW) :=
  bad (fwFileClose_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), ok (.int 0), ok (ob 3), no] }

theorem fwFileClose_wrong2 : Refuted (fwFileClose_only nW) (fwFileClose_w2 nW) :=
  bad (fwFileClose_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), yes, ok (.int 1)] }

theorem fwFileClose_wrong3 : Refuted (fwFileClose_only nW) (fwFileClose_w3 nW) :=
  bad (fwFileClose_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }
end PyLean.CoreLibs.NetMod
