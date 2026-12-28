import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjFilesSpec
import PyLean.CoreLibs.NetMod.CjFilesWrongDefs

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

theorem fjInit_wrong1 : Refuted (fjInit_only nW) (fjInit_w1 nW) :=
  bad (fjInit_only nW), ((.int 1), (some (tx "")), none, none), { tape := [ok (ob 4), ok (ob 0), ok (.int 1), ok (ob 4)] }

theorem fjInit_wrong2 : Refuted (fjInit_only nW) (fjInit_w2 nW) :=
  bad (fjInit_only nW), ((tx "a"), (some (ob 0)), (some (.int 1)), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (.int 0), ok (.at 0 [])] }

theorem fjInit_wrong3 : Refuted (fjInit_only nW) (fjInit_w3 nW) :=
  bad (fjInit_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem fjSave_wrong1 : Refuted (fjSave_only nW) (fjSave_w1 nW) :=
  bad (fjSave_only nW), ((.int 1), (some (tx "")), none, none), { tape := [] }

theorem fjLoad_wrong1 : Refuted (fjLoad_only nW) (fjLoad_w1 nW) :=
  bad (fjLoad_only nW), ((.int 1), (some (.int 1)), none, (some (ob 5))), { tape := [ok (.at 0 []), ok (ob 4), ok (.at 0 []), ok (ob 3)] }

theorem fjLoad_wrong2 : Refuted (fjLoad_only nW) (fjLoad_w2 nW) :=
  bad (fjLoad_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem fjLoad_wrong3 : Refuted (fjLoad_only nW) (fjLoad_w3 nW) :=
  bad (fjLoad_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem fjRevert_wrong1 : Refuted (fjRevert_only nW) (fjRevert_w1 nW) :=
  bad (fjRevert_only nW), ((ob 1), (some (tx "")), (some (ob 4)), (some (ob 2))), { tape := [ok (ob 1), ok (.int 0), ok (ob 5), ok (ob 4), ok (tx "a"), ok (.int 1), err "OSError" 1, ok (ob 3), ok (.at 0 []), ok (.int 1)] }

theorem fjRevert_wrong2 : Refuted (fjRevert_only nW) (fjRevert_w2 nW) :=
  bad (fjRevert_only nW), ((ob 5), (some (tx "a")), none, (some (.at 0 []))), { tape := [ok (ob 1), ok (tx ""), ok (ob 1), ok (ob 5), ok (.at 0 []), ok (tx ""), err "ValueError" 1, ok (tx ""), ok (.int 1)] }

theorem fjRevert_wrong3 : Refuted (fjRevert_only nW) (fjRevert_w3 nW) :=
  bad (fjRevert_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem lwpCookieStr_wrong1 : Refuted (lwpCookieStr_only nW 60) (lwpCookieStr_w1 nW 60) :=
  bad (lwpCookieStr_only nW 60), (ob 5), { tape := [ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 0), ok (ob 5), ok (.int 0), ok (ob 5), ok (.int 0), ok (ob 2), no, ok (.int 0), ok (.int 0), ok (.int 1), ok (.int 0), ok (.at 0 []), ok (ob 2), yes, err "KeyboardInterrupt" 0] }

theorem lwpCookieStr_wrong2 : Refuted (lwpCookieStr_only nW 60) (lwpCookieStr_w2 nW 60) :=
  bad (lwpCookieStr_only nW 60), (tx "a"), { tape := [ok (.int 0), ok (.at 0 []), ok (ob 2), ok (ob 5), ok (ob 5), ok (.int 0), ok (.at 0 []), ok (tx "a"), ok (tx "a"), ok (tx ""), ok (ob 0), no, ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (.int 0), ok (.at 0 []), ok (.int 0), ok (ob 2), no, ok (tx "a"), ok (ob 0), ok (ob 3), ok (.int 1), err "OSError" 1] }

theorem lwpCookieStr_wrong3 : Refuted (lwpCookieStr_only nW 60) (lwpCookieStr_w3 nW 60) :=
  bad (lwpCookieStr_only nW 60), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 []), ok (ob 2), no, ok (ob 0), no, ok (tx ""), ok (ob 4), no, ok (ob 1), err "KeyboardInterrupt" 1] }

theorem lwpCookieStr_wrong4 : Refuted (lwpCookieStr_only nW 60) (lwpCookieStr_w4 nW 60) :=
  bad (lwpCookieStr_only nW 60), (ob 1), { tape := [ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 2), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (tx ""), ok (.int 0), ok (ob 2), no, ok (tx "a"), ok (.at 0 []), ok (tx ""), ok (.at 0 []), ok (.int 1), ok (tx "a"), ok (ob 2), ok (.at 0 []), no, ok (ob 4), ok (tx ""), ok (ob 1), ok (ob 3), ok (.at 0 [])] }

theorem lwpAsStr_wrong1 : Refuted (lwpAsStr_only nW 60) (lwpAsStr_w1 nW 60) :=
  bad (lwpAsStr_only nW 60), ((ob 0), (some (ob 1)), none), { tape := [ok (ob 2), ok (tx ""), ok (.int 1), item (.int 0), no, err "OSError" 0] }

theorem lwpAsStr_wrong2 : Refuted (lwpAsStr_only nW 60) (lwpAsStr_w2 nW 60) :=
  bad (lwpAsStr_only nW 60), ((ob 2), (some (ob 4)), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 0), no, err "ValueError" 2] }

theorem lwpAsStr_wrong3 : Refuted (lwpAsStr_only nW 60) (lwpAsStr_w3 nW 60) :=
  bad (lwpAsStr_only nW 60), ((ob 0), (some (.int 1)), none), { tape := [ok (ob 4), ok (.at 0 []), ok (ob 2), item (tx "a"), err "ValueError" 2] }

theorem lwpSave_wrong1 : Refuted (lwpSave_only nW) (lwpSave_w1 nW) :=
  bad (lwpSave_only nW), ((ob 5), (some (ob 4)), none, none), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (tx "a"), err "OSError" 1] }

theorem lwpSave_wrong2 : Refuted (lwpSave_only nW) (lwpSave_w2 nW) :=
  bad (lwpSave_only nW), ((.int 1), (some (.int 1)), none, (some (ob 5))), { tape := [ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem lwpSave_wrong3 : Refuted (lwpSave_only nW) (lwpSave_w3 nW) :=
  bad (lwpSave_only nW), ((ob 0), (some (.int 1)), none, (some (ob 4))), { tape := [ok (.at 0 []), ok (ob 2), ok (tx "a"), ok (tx "a"), ok (ob 3), err "OSError" 1, ok (ob 4)] }

theorem lwpSave_wrong4 : Refuted (lwpSave_only nW) (lwpSave_w4 nW) :=
  bad (lwpSave_only nW), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }

theorem lwpReallyLoad_wrong1 : Refuted (lwpReallyLoad_only nW 60) (lwpReallyLoad_w1 nW 60) :=
  bad (lwpReallyLoad_only nW 60), ((tx "a"), (ob 0), (ob 4), (.at 0 []), (ob 0)), { tape := [ok (ob 1), ok (tx "a"), ok (ob 3), yes, ok (ob 5), ok (tx "a"), yes, ok (tx ""), ok (.int 1), yes, ok (ob 0), no, ok (.int 0), yes, ok (.int 1), ok (.at 0 []), ok (ob 3), ok (ob 5), ok (.int 0), ok (ob 4), ok (tx "a"), item (tx "a"), ok (ob 2), ok (tupV [(.int 0), (ob 2)]), ok (ob 0), ok (.int 0), ok (ob 2), item (ob 2), ok (ob 4), item (ob 2), ok (ob 2), no, ok (tx "a"), ok (tx "a"), no, ok (ob 2), ok (ob 2), ok (ob 5), ok (.at 0 []), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 3), ok (ob 3), ok (ob 4), ok (tx "a"), ok (ob 0), ok (.at 0 []), ok (tx "a"), ok (ob 4), ok (tx "a"), ok (ob 0), yes, no, ok (ob 2), yes, ok (ob 2), no, ok (.at 0 []), no] }

theorem lwpReallyLoad_wrong2 : Refuted (lwpReallyLoad_only nW 60) (lwpReallyLoad_w2 nW 60) :=
  bad (lwpReallyLoad_only nW 60), ((ob 4), (.at 0 []), (ob 1), (.int 0), (.int 0)), { tape := [ok (tx ""), ok (.int 1), ok (.int 1), ok (ob 2), ok (.int 0), yes, ok (ob 1), yes, ok (ob 3), ok (ob 0), ok (.at 0 []), ok (.at 0 []), ok (ob 2), ok (ob 3), item (ob 1), ok (.int 0), ok (tupV [(ob 4), (.int 0)]), ok (ob 5), ok (ob 4), ok (ob 3), item (ob 4), err "KeyboardInterrupt" 1] }

theorem lwpReallyLoad_wrong3 : Refuted (lwpReallyLoad_only nW 60) (lwpReallyLoad_w3 nW 60) :=
  bad (lwpReallyLoad_only nW 60), ((.at 0 []), (tx ""), (.int 1), (ob 1), (.int 1)), { tape := [ok (ob 5), ok (.int 0), ok (ob 0), yes, ok (ob 4), ok (tx "a"), yes, ok (tx "a"), ok (ob 2), ok (.int 0), ok (.int 1), ok (ob 4), ok (.int 0), ok (ob 4), item (tx ""), ok (tx ""), ok (tupV [(.int 0), (tx "a")]), ok (ob 1), ok (ob 1), ok (tx "a"), item (ob 4), ok (ob 2), item (ob 4), ok (tx "a"), item (ob 2), ok (ob 2), item (ob 0), ok (ob 2), item (ob 0), ok (.at 0 []), no, ok (ob 4), ok (.int 1), no, ok (ob 2), ok (ob 4), ok (.at 0 []), ok (ob 5), ok (ob 0), err "OSError" 2] }

theorem lwpReallyLoad_wrong4 : Refuted (lwpReallyLoad_only nW 60) (lwpReallyLoad_w4 nW 60) :=
  bad (lwpReallyLoad_only nW 60), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1)), { tape := [ok (ob 2), ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem mozReallyLoad_wrong1 : Refuted (mozReallyLoad_only nW 60) (mozReallyLoad_w1 nW 60) :=
  bad (mozReallyLoad_only nW 60), ((.at 0 []), (ob 1), (ob 1), (ob 3), (.int 1)), { tape := [ok (.int 1), ok (.int 0), ok (ob 0), yes, ok (tx ""), yes, ok (ob 2), ok (.int 1), ok (tx "a"), ok (ob 4), ok (.int 0), ok (.int 1), ok (tx ""), ok (tx "a"), ok (.int 0), ok (tx ""), no, ok (.at 0 []), ok (tupV [(ob 4), (ob 4), (.int 0), (ob 0), (ob 4), (ob 4), (ob 3)]), ok (tx ""), ok (ob 3), yes, ok (ob 2), yes, err "KeyboardInterrupt" 0] }

theorem mozReallyLoad_wrong2 : Refuted (mozReallyLoad_only nW 60) (mozReallyLoad_w2 nW 60) :=
  bad (mozReallyLoad_only nW 60), ((ob 1), (ob 2), (.at 0 []), (tx "a"), (ob 5)), { tape := [ok (ob 4), ok (tx "a"), ok (tx "a"), ok (ob 4), yes, ok (ob 2), ok (.int 0), ok (.at 0 []), ok (tx ""), ok (ob 3), no, ok (ob 3), no, ok (ob 3), ok (tupV [(ob 3), (ob 1), (.at 0 []), (ob 1), (.int 0), (tx ""), (ob 3)]), ok (ob 5), err "OSError" 1] }

theorem mozReallyLoad_wrong3 : Refuted (mozReallyLoad_only nW 60) (mozReallyLoad_w3 nW 60) :=
  bad (mozReallyLoad_only nW 60), ((.int 1), (ob 1), (ob 1), (.int 0), (ob 1)), { tape := [ok (ob 2), ok (.at 0 []), ok (.int 1), ok (ob 1), yes, ok (.int 1), ok (.int 1), err "OSError" 0] }

theorem mozReallyLoad_wrong4 : Refuted (mozReallyLoad_only nW 60) (mozReallyLoad_w4 nW 60) :=
  bad (mozReallyLoad_only nW 60), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1)), { tape := [ok (ob 2), ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem mozSave_wrong1 : Refuted (mozSave_only nW 60) (mozSave_w1 nW 60) :=
  bad (mozSave_only nW 60), ((tx "a"), (some (ob 5)), (some (tx "a")), none), { tape := [ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 1), ok (ob 4), ok (.at 0 []), ok (ob 5), ok (.int 1), item (ob 5), ok (ob 1), ok (ob 4), no, ok (ob 1), yes, ok (.int 1), ok (tx ""), ok (tx ""), ok (ob 0), ok (tx ""), ok (ob 2), ok (ob 3), ok (tx ""), ok (tx "a"), err "KeyboardInterrupt" 0, err "KeyboardInterrupt" 1] }

theorem mozSave_wrong2 : Refuted (mozSave_only nW 60) (mozSave_w2 nW 60) :=
  bad (mozSave_only nW 60), ((tx "a"), (some (ob 5)), (some (tx "a")), none), { tape := [ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 1), ok (ob 4), ok (.at 0 []), ok (ob 5), ok (.int 1), item (ob 5), ok (ob 1), ok (ob 4), no, ok (ob 1), yes, ok (.int 1), ok (tx ""), ok (tx ""), ok (ob 0), ok (tx ""), ok (ob 2), ok (ob 3), ok (tx ""), ok (tx "a"), err "KeyboardInterrupt" 0, err "KeyboardInterrupt" 1] }

theorem mozSave_wrong3 : Refuted (mozSave_only nW 60) (mozSave_w3 nW 60) :=
  bad (mozSave_only nW 60), ((ob 5), (some (ob 4)), none, none), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (tx "a"), err "OSError" 1] }

theorem mozSave_wrong4 : Refuted (mozSave_only nW 60) (mozSave_w4 nW 60) :=
  bad (mozSave_only nW 60), ((.int 1), (some (tx "")), none, none), { tape := [err "ValueError" 2] }
end PyLean.CoreLibs.NetMod
