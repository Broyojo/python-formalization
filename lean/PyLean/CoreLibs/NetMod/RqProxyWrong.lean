import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqProxySpec
import PyLean.CoreLibs.NetMod.RqProxyWrongDefs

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

theorem pxEnv_wrong1 : Refuted (pxEnv_only nW 60) (pxEnv_w1 nW 60) :=
  bad (pxEnv_only nW 60), (), { tape := [ok (tx ""), ok (.int 0), ok (ob 4), no, yes, err "ValueError" 1] }

theorem pxEnv_wrong2 : Refuted (pxEnv_only nW 60) (pxEnv_w2 nW 60) :=
  bad (pxEnv_only nW 60), (), { tape := [ok (.at 0 []), ok (.int 1), ok (ob 2), no, no, ok (ob 3), item (.int 1), ok (tupV [(ob 5), (tx "a"), (tx "")]), ok (tx "a"), err "KeyboardInterrupt" 0] }

theorem pxEnv_wrong3 : Refuted (pxEnv_only nW 60) (pxEnv_w3 nW 60) :=
  bad (pxEnv_only nW 60), (), { tape := [ok (.at 0 []), ok (ob 2), ok (tx ""), item (.int 1), ok (ob 4), yes, ok (ob 3), yes, ok (ob 1), ok (tx ""), yes, ok (.int 0), ok (tx "a"), ok (ob 1), ok (ob 1), item (ob 2), ok (.int 0), no, err "ValueError" 1] }

theorem pxEnv_wrong4 : Refuted (pxEnv_only nW 60) (pxEnv_w4 nW 60) :=
  bad (pxEnv_only nW 60), (), { tape := [ok (tx ""), ok (.int 0), ok (ob 4), no, yes, err "ValueError" 1] }

theorem pxBypassEnv_wrong1 : Refuted (pxBypassEnv_only nW 60) (pxBypassEnv_w1 nW 60) :=
  bad (pxBypassEnv_only nW 60), ((.int 0), (some (tx ""))), { tape := [ok (ob 3), no, ok (ob 0), ok (ob 3), ok (tupV [(.at 0 []), (ob 5)]), ok (tx "a"), ok (tx ""), item (ob 5), ok (tx "a"), ok (ob 4), ok (.at 0 []), no, no, err "ValueError" 1] }

theorem pxBypassEnv_wrong2 : Refuted (pxBypassEnv_only nW 60) (pxBypassEnv_w2 nW 60) :=
  bad (pxBypassEnv_only nW 60), ((ob 4), (some (ob 2))), { tape := [ok (ob 1), no, ok (.at 0 []), ok (ob 1), ok (tupV [(ob 1), (ob 1)]), ok (ob 3), ok (.int 0), item (ob 5), ok (tx "a"), ok (ob 0), ok (.int 0), yes] }

theorem pxBypassEnv_wrong3 : Refuted (pxBypassEnv_only nW 60) (pxBypassEnv_w3 nW 60) :=
  bad (pxBypassEnv_only nW 60), ((ob 4), none), { tape := [ok (.int 1), ok (tx ""), no, ok (tx "a"), ok (tx ""), ok (tupV [(tx "a"), (ob 5)]), ok (ob 5), ok (.int 0), item (ob 2), ok (ob 0), yes, err "OSError" 2] }

theorem pxBypassEnv_wrong4 : Refuted (pxBypassEnv_only nW 60) (pxBypassEnv_w4 nW 60) :=
  bad (pxBypassEnv_only nW 60), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), yes] }

theorem pxWinreg_wrong1 : Refuted (pxWinreg_only nW 60) (pxWinreg_w1 nW 60) :=
  bad (pxWinreg_only nW 60), ((ob 2), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (tupV [(ob 3), (ob 1)]), ok (ob 2), ok (tx "a"), item (.int 1), ok (tx ""), yes, no] }

theorem pxWinreg_wrong2 : Refuted (pxWinreg_only nW 60) (pxWinreg_w2 nW 60) :=
  bad (pxWinreg_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (tupV [(ob 3), (.int 1)]), ok (.int 0), ok (ob 3), no] }

theorem pxWinreg_wrong3 : Refuted (pxWinreg_only nW 60) (pxWinreg_w3 nW 60) :=
  bad (pxWinreg_only nW 60), ((ob 2), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (tupV [(ob 3), (ob 1)]), ok (ob 2), ok (tx "a"), item (.int 1), ok (tx ""), yes, no] }

theorem pxBypassMac_wrong1 : Refuted (pxBypassMac_only nW) (pxBypassMac_w1 nW) :=
  bad (pxBypassMac_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pxBypassMac_wrong2 : Refuted (pxBypassMac_only nW) (pxBypassMac_w2 nW) :=
  bad (pxBypassMac_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pxBypassMac_wrong3 : Refuted (pxBypassMac_only nW) (pxBypassMac_w3 nW) :=
  bad (pxBypassMac_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pxMac_wrong1 : Refuted (pxMac_only nW) (pxMac_w1 nW) :=
  bad (pxMac_only nW), (), { tape := [ok (.int 0)] }

theorem pxMac_wrong2 : Refuted (pxMac_only nW) (pxMac_w2 nW) :=
  bad (pxMac_only nW), (), { tape := [ok (.int 0)] }

theorem pxMac_wrong3 : Refuted (pxMac_only nW) (pxMac_w3 nW) :=
  bad (pxMac_only nW), (), { tape := [ok (.int 0)] }

theorem pxBypass_wrong1 : Refuted (pxBypass_only nW) (pxBypass_w1 nW) :=
  bad (pxBypass_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem pxBypass_wrong2 : Refuted (pxBypass_only nW) (pxBypass_w2 nW) :=
  bad (pxBypass_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1)] }

theorem pxBypass_wrong3 : Refuted (pxBypass_only nW) (pxBypass_w3 nW) :=
  bad (pxBypass_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1)] }

theorem pxGet_wrong1 : Refuted (pxGet_only nW) (pxGet_w1 nW) :=
  bad (pxGet_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem pxGet_wrong2 : Refuted (pxGet_only nW) (pxGet_w2 nW) :=
  bad (pxGet_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem pxGet_wrong3 : Refuted (pxGet_only nW) (pxGet_w3 nW) :=
  bad (pxGet_only nW), (), { tape := [ok (.int 0), ok (tx "")] }
end PyLean.CoreLibs.NetMod
