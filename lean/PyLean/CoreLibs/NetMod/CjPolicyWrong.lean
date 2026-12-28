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

theorem dpInit_wrong1 : Refuted (dpInit_only nW) (dpInit_w1 nW) :=
  bad (dpInit_only nW), ((ob 2), none, none, none, (some (ob 4)), (some (ob 0)), (some (tx "")), none, none, none, none, (some (.int 1)), (some (ob 2)), (some (.int 1))), { tape := [ok (tx ""), ok (tx "a"), ok (ob 3), ok (ob 2), ok (tx "a"), ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 1), err "KeyboardInterrupt" 0] }

theorem dpInit_wrong2 : Refuted (dpInit_only nW) (dpInit_w2 nW) :=
  bad (dpInit_only nW), ((ob 5), none, none, (some (.int 0)), none, (some (ob 2)), (some (ob 1)), none, (some (ob 0)), none, (some (ob 3)), (some (.int 1)), (some (.int 1)), (some (ob 0))), { tape := [ok (tx ""), ok (.int 0), ok (ob 3), ok (ob 3), ok (.at 0 []), ok (tx "a"), ok (ob 2), err "KeyboardInterrupt" 1] }

theorem dpInit_wrong3 : Refuted (dpInit_only nW) (dpInit_w3 nW) :=
  bad (dpInit_only nW), ((.int 1), (some (tx "")), none, none, none, (some (ob 4)), (some (ob 0)), (some (.int 1)), (some (.int 0)), (some (ob 3)), none, none, (some (tx "")), (some (ob 3))), { tape := [ok (ob 4), ok (ob 4), ok (ob 2), ok (.int 1), err "KeyboardInterrupt" 0] }

theorem dpBlocked_wrong1 : Refuted (dpBlocked_only nW) (dpBlocked_w1 nW) :=
  bad (dpBlocked_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpBlocked_wrong2 : Refuted (dpBlocked_only nW) (dpBlocked_w2 nW) :=
  bad (dpBlocked_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpBlocked_wrong3 : Refuted (dpBlocked_only nW) (dpBlocked_w3 nW) :=
  bad (dpBlocked_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpSetBlocked_wrong1 : Refuted (dpSetBlocked_only nW) (dpSetBlocked_w1 nW) :=
  bad (dpSetBlocked_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem dpSetBlocked_wrong2 : Refuted (dpSetBlocked_only nW) (dpSetBlocked_w2 nW) :=
  bad (dpSetBlocked_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem dpSetBlocked_wrong3 : Refuted (dpSetBlocked_only nW) (dpSetBlocked_w3 nW) :=
  bad (dpSetBlocked_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem dpIsBlocked_wrong1 : Refuted (dpIsBlocked_only nW 60) (dpIsBlocked_w1 nW 60) :=
  bad (dpIsBlocked_only nW 60), ((tx "a"), (.at 0 [])), { tape := [ok (.int 1), ok (ob 3), item (ob 4), ok (.int 1)] }

theorem dpIsBlocked_wrong2 : Refuted (dpIsBlocked_only nW 60) (dpIsBlocked_w2 nW 60) :=
  bad (dpIsBlocked_only nW 60), ((tx "a"), (.at 0 [])), { tape := [ok (.int 1), ok (ob 3), item (ob 4), ok (.int 1)] }

theorem dpIsBlocked_wrong3 : Refuted (dpIsBlocked_only nW 60) (dpIsBlocked_w3 nW 60) :=
  bad (dpIsBlocked_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), item (ob 3), ok (ob 3), no, no] }

theorem dpAllowed_wrong1 : Refuted (dpAllowed_only nW) (dpAllowed_w1 nW) :=
  bad (dpAllowed_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpAllowed_wrong2 : Refuted (dpAllowed_only nW) (dpAllowed_w2 nW) :=
  bad (dpAllowed_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpAllowed_wrong3 : Refuted (dpAllowed_only nW) (dpAllowed_w3 nW) :=
  bad (dpAllowed_only nW), (.int 1), { tape := [ok (tx "")] }

theorem dpSetAllowed_wrong1 : Refuted (dpSetAllowed_only nW) (dpSetAllowed_w1 nW) :=
  bad (dpSetAllowed_only nW), ((tx "a"), (.at 0 [])), { tape := [ok (.int 1)] }

theorem dpSetAllowed_wrong2 : Refuted (dpSetAllowed_only nW) (dpSetAllowed_w2 nW) :=
  bad (dpSetAllowed_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem dpSetAllowed_wrong3 : Refuted (dpSetAllowed_only nW) (dpSetAllowed_w3 nW) :=
  bad (dpSetAllowed_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4)] }

theorem dpIsNotAllowed_wrong1 : Refuted (dpIsNotAllowed_only nW 60) (dpIsNotAllowed_w1 nW 60) :=
  bad (dpIsNotAllowed_only nW 60), ((ob 5), (ob 2)), { tape := [ok (.at 0 [])] }

theorem dpIsNotAllowed_wrong2 : Refuted (dpIsNotAllowed_only nW 60) (dpIsNotAllowed_w2 nW 60) :=
  bad (dpIsNotAllowed_only nW 60), ((tx "a"), (.at 0 [])), { tape := [ok (.int 1), ok (ob 3), ok (ob 4), item (tx "a"), ok (tx "a")] }

theorem dpIsNotAllowed_wrong3 : Refuted (dpIsNotAllowed_only nW 60) (dpIsNotAllowed_w3 nW 60) :=
  bad (dpIsNotAllowed_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), item (ob 3), err "KeyboardInterrupt" 0] }

theorem dpSetOk_wrong1 : Refuted (dpSetOk_only nW 60) (dpSetOk_w1 nW 60) :=
  bad (dpSetOk_only nW 60), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), no] }

theorem dpSetOk_wrong2 : Refuted (dpSetOk_only nW 60) (dpSetOk_w2 nW 60) :=
  bad (dpSetOk_only nW 60), ((tx ""), (ob 3), (tx "")), { tape := [ok (ob 1), ok (tx "a"), ok (ob 0), ok (ob 1), ok (ob 0), item (tx "a"), ok (ob 2), ok (.int 1), ok (.int 0)] }

theorem dpSetOk_wrong3 : Refuted (dpSetOk_only nW 60) (dpSetOk_w3 nW 60) :=
  bad (dpSetOk_only nW 60), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 3), no] }

theorem dpSetOkVersion_wrong1 : Refuted (dpSetOkVersion_only nW) (dpSetOkVersion_w1 nW) :=
  bad (dpSetOkVersion_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), no, ok (.at 0 []), no, err "KeyboardInterrupt" 1] }

theorem dpSetOkVersion_wrong2 : Refuted (dpSetOkVersion_only nW) (dpSetOkVersion_w2 nW) :=
  bad (dpSetOkVersion_only nW), ((ob 5), (ob 4), (.int 1)), { tape := [ok (tx "a"), ok (ob 3), no, ok (ob 4), no, ok (tx ""), yes, ok (.int 1)] }

theorem dpSetOkVersion_wrong3 : Refuted (dpSetOkVersion_only nW) (dpSetOkVersion_w3 nW) :=
  bad (dpSetOkVersion_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), no, ok (.at 0 []), no, err "KeyboardInterrupt" 1] }

theorem dpSetOkVerif_wrong1 : Refuted (dpSetOkVerif_only nW) (dpSetOkVerif_w1 nW) :=
  bad (dpSetOkVerif_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpSetOkVerif_wrong2 : Refuted (dpSetOkVerif_only nW) (dpSetOkVerif_w2 nW) :=
  bad (dpSetOkVerif_only nW), ((.at 0 []), (.int 1), (ob 1)), { tape := [ok (tx "a"), ok (.int 1), ok (ob 3), no, ok (tx ""), yes, ok (.int 0)] }

theorem dpSetOkVerif_wrong3 : Refuted (dpSetOkVerif_only nW) (dpSetOkVerif_w3 nW) :=
  bad (dpSetOkVerif_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpSetOkName_wrong1 : Refuted (dpSetOkName_only nW) (dpSetOkName_w1 nW) :=
  bad (dpSetOkName_only nW), ((ob 4), (tx "a"), (.at 0 [])), { tape := [ok (ob 5), yes, ok (ob 4), yes, ok (ob 1), ok (.at 0 [])] }

theorem dpSetOkName_wrong2 : Refuted (dpSetOkName_only nW) (dpSetOkName_w2 nW) :=
  bad (dpSetOkName_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpSetOkName_wrong3 : Refuted (dpSetOkName_only nW) (dpSetOkName_w3 nW) :=
  bad (dpSetOkName_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpSetOkPath_wrong1 : Refuted (dpSetOkPath_only nW) (dpSetOkPath_w1 nW) :=
  bad (dpSetOkPath_only nW), ((.int 1), (tx ""), (ob 4)), { tape := [ok (ob 1), yes, ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }

theorem dpSetOkPath_wrong2 : Refuted (dpSetOkPath_only nW) (dpSetOkPath_w2 nW) :=
  bad (dpSetOkPath_only nW), ((.at 0 []), (ob 3), (ob 3)), { tape := [ok (tx "a"), ok (ob 2), ok (.int 1), yes, err "OSError" 0] }

theorem dpSetOkPath_wrong3 : Refuted (dpSetOkPath_only nW) (dpSetOkPath_w3 nW) :=
  bad (dpSetOkPath_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpSetOkDomain_wrong1 : Refuted (dpSetOkDomain_only nW) (dpSetOkDomain_w1 nW) :=
  bad (dpSetOkDomain_only nW), ((ob 2), (.int 1), (ob 5)), { tape := [ok (ob 5), ok (ob 1), no, ok (tx ""), ok (tx ""), ok (ob 1), yes, ok (.int 1), ok (tupV [(ob 0), (.int 0)]), ok (ob 3), ok (ob 5), yes, ok (ob 1), err "ValueError" 2] }

theorem dpSetOkDomain_wrong2 : Refuted (dpSetOkDomain_only nW) (dpSetOkDomain_w2 nW) :=
  bad (dpSetOkDomain_only nW), ((.at 0 []), (.int 1), (ob 1)), { tape := [ok (.int 1), ok (.int 0), ok (.int 1), ok (ob 4), no, ok (ob 0), yes, ok (ob 2), ok (tupV [(.int 1), (tx "a")]), ok (ob 0), ok (.at 0 []), ok (.at 0 []), ok (.int 1), ok (ob 5), yes, ok (ob 2), yes, ok (tx ""), ok (.int 1), ok (.int 0), ok (ob 4), err "ValueError" 0] }

theorem dpSetOkDomain_wrong3 : Refuted (dpSetOkDomain_only nW) (dpSetOkDomain_w3 nW) :=
  bad (dpSetOkDomain_only nW), ((ob 3), (ob 3), (.at 0 [])), { tape := [ok (ob 0), ok (tx ""), ok (tx ""), ok (.int 0), ok (tx "a"), ok (.at 0 []), ok (tupV [(.at 0 []), (ob 3)]), ok (ob 5), ok (.int 0), ok (.int 1), ok (tx ""), ok (ob 5), ok (ob 0), yes, ok (tx "a"), no, ok (ob 2), no, ok (ob 5), ok (.at 0 []), ok (ob 1), no, ok (tx "a"), yes, ok (tx ""), ok (ob 5), ok (ob 0), ok (tx ""), yes, ok (ob 3), yes] }

theorem dpSetOkDomain_wrong4 : Refuted (dpSetOkDomain_only nW) (dpSetOkDomain_w4 nW) :=
  bad (dpSetOkDomain_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tx ""), ok (ob 0), ok (.int 1), ok (ob 2), ok (.int 1)] }

theorem dpSetOkPort_wrong1 : Refuted (dpSetOkPort_only nW 60) (dpSetOkPort_w1 nW 60) :=
  bad (dpSetOkPort_only nW 60), ((.int 1), (.int 1), (.at 0 [])), { tape := [ok (.int 1), ok (.at 0 []), ok (ob 2), ok (ob 5), ok (tx "a"), item (tx "a"), ok (.int 1), yes] }

theorem dpSetOkPort_wrong2 : Refuted (dpSetOkPort_only nW 60) (dpSetOkPort_w2 nW 60) :=
  bad (dpSetOkPort_only nW 60), ((ob 3), (ob 0), (tx "")), { tape := [ok (.int 1), ok (.at 0 []), ok (ob 5), ok (ob 3), ok (.int 0), no, ok (ob 4), ok (ob 1)] }

theorem dpSetOkPort_wrong3 : Refuted (dpSetOkPort_only nW 60) (dpSetOkPort_w3 nW 60) :=
  bad (dpSetOkPort_only nW 60), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOk_wrong1 : Refuted (dpReturnOk_only nW 60) (dpReturnOk_w1 nW 60) :=
  bad (dpReturnOk_only nW 60), ((.at 0 []), (ob 5), (.int 0)), { tape := [ok (tx ""), ok (ob 5), ok (.int 1), ok (.at 0 []), no] }

theorem dpReturnOk_wrong2 : Refuted (dpReturnOk_only nW 60) (dpReturnOk_w2 nW 60) :=
  bad (dpReturnOk_only nW 60), ((.at 0 []), (.int 0), (.int 0)), { tape := [ok (.at 0 []), ok (ob 4), ok (ob 0), ok (tx ""), item (.int 1), ok (.int 1), ok (ob 2), ok (tx "")] }

theorem dpReturnOk_wrong3 : Refuted (dpReturnOk_only nW 60) (dpReturnOk_w3 nW 60) :=
  bad (dpReturnOk_only nW 60), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), err "OSError" 2] }

theorem dpReturnOkVersion_wrong1 : Refuted (dpReturnOkVersion_only nW) (dpReturnOkVersion_w1 nW) :=
  bad (dpReturnOkVersion_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), err "OSError" 2] }

theorem dpReturnOkVersion_wrong2 : Refuted (dpReturnOkVersion_only nW) (dpReturnOkVersion_w2 nW) :=
  bad (dpReturnOkVersion_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), no, ok (ob 1), yes, ok (tx ""), ok (tx "a")] }

theorem dpReturnOkVersion_wrong3 : Refuted (dpReturnOkVersion_only nW) (dpReturnOkVersion_w3 nW) :=
  bad (dpReturnOkVersion_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), yes, ok (.at 0 [])] }

theorem dpReturnOkVerif_wrong1 : Refuted (dpReturnOkVerif_only nW) (dpReturnOkVerif_w1 nW) :=
  bad (dpReturnOkVerif_only nW), ((ob 3), (.int 1), (ob 2)), { tape := [ok (tx "a"), ok (tx "a"), ok (ob 2), yes, ok (tx "a"), ok (ob 3)] }

theorem dpReturnOkVerif_wrong2 : Refuted (dpReturnOkVerif_only nW) (dpReturnOkVerif_w2 nW) :=
  bad (dpReturnOkVerif_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOkVerif_wrong3 : Refuted (dpReturnOkVerif_only nW) (dpReturnOkVerif_w3 nW) :=
  bad (dpReturnOkVerif_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOkSecure_wrong1 : Refuted (dpReturnOkSecure_only nW) (dpReturnOkSecure_w1 nW) :=
  bad (dpReturnOkSecure_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOkSecure_wrong2 : Refuted (dpReturnOkSecure_only nW) (dpReturnOkSecure_w2 nW) :=
  bad (dpReturnOkSecure_only nW), ((.int 1), (ob 3), (.at 0 [])), { tape := [ok (ob 0), yes, ok (.at 0 []), ok (ob 4), no, ok (ob 3)] }

theorem dpReturnOkSecure_wrong3 : Refuted (dpReturnOkSecure_only nW) (dpReturnOkSecure_w3 nW) :=
  bad (dpReturnOkSecure_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no] }

theorem dpReturnOkExpires_wrong1 : Refuted (dpReturnOkExpires_only nW) (dpReturnOkExpires_w1 nW) :=
  bad (dpReturnOkExpires_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), no] }

theorem dpReturnOkExpires_wrong2 : Refuted (dpReturnOkExpires_only nW) (dpReturnOkExpires_w2 nW) :=
  bad (dpReturnOkExpires_only nW), ((tx ""), (ob 3), (tx "")), { tape := [ok (ob 1), ok (tx "a"), ok (ob 0)] }

theorem dpReturnOkExpires_wrong3 : Refuted (dpReturnOkExpires_only nW) (dpReturnOkExpires_w3 nW) :=
  bad (dpReturnOkExpires_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), ok (ob 0), no] }

theorem dpReturnOkPort_wrong1 : Refuted (dpReturnOkPort_only nW 60) (dpReturnOkPort_w1 nW 60) :=
  bad (dpReturnOkPort_only nW 60), ((.int 0), (.int 0), (tx "a")), { tape := [ok (tx "a"), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (ob 2), item (.int 1), yes] }

theorem dpReturnOkPort_wrong2 : Refuted (dpReturnOkPort_only nW 60) (dpReturnOkPort_w2 nW 60) :=
  bad (dpReturnOkPort_only nW 60), ((.int 1), (tx ""), (ob 4)), { tape := [ok (ob 1), yes, ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }
end PyLean.CoreLibs.NetMod
