import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjDatesSpec
import PyLean.CoreLibs.NetMod.CjDatesWrongDefs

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

theorem cjDebug_wrong1 : Refuted (cjDebug_only nW) (cjDebug_w1 nW) :=
  bad (cjDebug_only nW), (.int 1), { tape := [ok (tx "")] }

theorem cjDebug_wrong2 : Refuted (cjDebug_only nW) (cjDebug_w2 nW) :=
  bad (cjDebug_only nW), (ob 4), { tape := [ok (ob 2), yes, ok (ob 1), no, ok (tx "a"), err "ValueError" 0] }

theorem cjDebug_wrong3 : Refuted (cjDebug_only nW) (cjDebug_w3 nW) :=
  bad (cjDebug_only nW), (.int 1), { tape := [ok (tx "")] }

theorem cjWarn_wrong1 : Refuted (cjWarn_only nW) (cjWarn_w1 nW) :=
  bad (cjWarn_only nW), (), { tape := [ok (.int 0), ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem cjWarn_wrong2 : Refuted (cjWarn_only nW) (cjWarn_w2 nW) :=
  bad (cjWarn_only nW), (), { tape := [ok (.int 1), ok (.int 0), ok (ob 3), ok (tx ""), err "ValueError" 2] }

theorem cjWarn_wrong3 : Refuted (cjWarn_only nW) (cjWarn_w3 nW) :=
  bad (cjWarn_only nW), (), { tape := [ok (.int 1), ok (.int 0), ok (ob 3), ok (tx ""), err "ValueError" 2] }

theorem cjTimegm_wrong1 : Refuted (cjTimegm_only nW) (cjTimegm_w1 nW) :=
  bad (cjTimegm_only nW), (ob 1), { tape := [ok (ob 0), ok (tupV [(.int 0), (ob 0), (tx "a"), (ob 5), (ob 1), (ob 4)]), yes, yes, yes, yes, yes, yes, no] }

theorem cjTimegm_wrong2 : Refuted (cjTimegm_only nW) (cjTimegm_w2 nW) :=
  bad (cjTimegm_only nW), (ob 1), { tape := [ok (ob 2), ok (tupV [(ob 4), (ob 4), (.int 1), (ob 0), (ob 3), (.int 0)]), yes, yes, yes, yes, yes, yes, yes, yes, yes, yes, yes, ok (tx "a")] }

theorem cjTimegm_wrong3 : Refuted (cjTimegm_only nW) (cjTimegm_w3 nW) :=
  bad (cjTimegm_only nW), (.int 1), { tape := [ok (tx ""), ok (tupV [(tx "a"), (ob 0), (ob 3), (.int 1), (ob 4), (.at 0 [])]), no] }

theorem time2isoz_wrong1 : Refuted (time2isoz_only nW) (time2isoz_w1 nW) :=
  bad (time2isoz_only nW), none, { tape := [ok (.int 1), ok (.int 0), ok (ob 3), ok (tx ""), err "ValueError" 2] }

theorem time2isoz_wrong2 : Refuted (time2isoz_only nW) (time2isoz_w2 nW) :=
  bad (time2isoz_only nW), (some (tx "")), { tape := [err "ValueError" 0] }

theorem time2isoz_wrong3 : Refuted (time2isoz_only nW) (time2isoz_w3 nW) :=
  bad (time2isoz_only nW), none, { tape := [ok (.int 1), ok (.int 0), ok (ob 3), ok (tx ""), err "ValueError" 2] }

theorem time2netscape_wrong1 : Refuted (time2netscape_only nW) (time2netscape_w1 nW) :=
  bad (time2netscape_only nW), (some (ob 5)), { tape := [ok (ob 2), ok (tx "a"), ok (.int 1), ok (tx "a"), ok (ob 5), err "ValueError" 1] }

theorem time2netscape_wrong2 : Refuted (time2netscape_only nW) (time2netscape_w2 nW) :=
  bad (time2netscape_only nW), (some (tx "")), { tape := [err "ValueError" 0] }

theorem time2netscape_wrong3 : Refuted (time2netscape_only nW) (time2netscape_w3 nW) :=
  bad (time2netscape_only nW), none, { tape := [ok (.int 1), ok (.int 0), ok (ob 3), ok (tx ""), err "ValueError" 2] }

theorem offsetFromTz_wrong1 : Refuted (offsetFromTz_only nW) (offsetFromTz_w1 nW) :=
  bad (offsetFromTz_only nW), (ob 1), { tape := [no, ok (tx "a"), ok (tx ""), ok (.int 1), ok (ob 1), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 2), ok (ob 5), err "KeyboardInterrupt" 1] }

theorem offsetFromTz_wrong2 : Refuted (offsetFromTz_only nW) (offsetFromTz_w2 nW) :=
  bad (offsetFromTz_only nW), (ob 5), { tape := [no, ok (.int 1), ok (ob 1), ok (ob 1), ok (ob 1), ok (tx ""), ok (tx ""), err "ValueError" 2] }

theorem offsetFromTz_wrong3 : Refuted (offsetFromTz_only nW) (offsetFromTz_w3 nW) :=
  bad (offsetFromTz_only nW), (.int 1), { tape := [no, ok (ob 2), no] }

theorem str2time_wrong1 : Refuted (str2time_only nW) (str2time_w1 nW) :=
  bad (str2time_only nW), ((tx "a"), (tx "a"), (.int 0), (ob 5), (.int 0), (ob 0), (.at 0 [])), { tape := [ok (.int 0), no, ok (tx "a"), ok (tx ""), ok (tx "a"), ok (.at 0 []), ok (ob 0), ok (ob 2), ok (tx ""), yes, ok (ob 0), ok (ob 5), ok (ob 3), ok (ob 1), ok (.at 0 []), ok (tx ""), ok (ob 0), ok (tx "a"), no, ok (.at 0 [])] }

theorem str2time_wrong2 : Refuted (str2time_only nW) (str2time_w2 nW) :=
  bad (str2time_only nW), ((ob 5), (.int 0), (tx "a"), (ob 2), (.int 1), (.at 0 []), (ob 1)), { tape := [ok (ob 0), no, ok (ob 5), ok (.int 1), ok (ob 2), ok (.int 0), ok (.int 0), ok (ob 0), ok (ob 3), err "ValueError" 2] }

theorem str2time_wrong3 : Refuted (str2time_only nW) (str2time_w3 nW) :=
  bad (str2time_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 []), no, ok (tx "a"), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 4), ok (.int 1), ok (tx ""), no, ok (.int 0), ok (ob 5), ok (ob 5), ok (ob 5)] }

theorem str2time_wrong4 : Refuted (str2time_only nW) (str2time_w4 nW) :=
  bad (str2time_only nW), ((tx "a"), (.at 0 []), (.int 1), (ob 4), (.at 0 []), (ob 4), (.int 0)), { tape := [ok (ob 3), yes] }

theorem http2time_wrong1 : Refuted (http2time_only nW) (http2time_w1 nW) :=
  bad (http2time_only nW), (ob 2), { tape := [ok (ob 4), no, ok (ob 3), ok (.int 0), ok (ob 4), err "ValueError" 0] }

theorem http2time_wrong2 : Refuted (http2time_only nW) (http2time_w2 nW) :=
  bad (http2time_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (tupV [(.at 0 []), (ob 5), (ob 1), (ob 0), (ob 2), (ob 4), (ob 4)]), ok (ob 2), ok (.int 1), ok (tupV [(.int 0), (ob 2), (.int 1), (ob 3), (ob 4), (ob 1), (.int 0)]), ok (tx "a")] }

theorem http2time_wrong3 : Refuted (http2time_only nW) (http2time_w3 nW) :=
  bad (http2time_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem iso2time_wrong1 : Refuted (iso2time_only nW) (iso2time_w1 nW) :=
  bad (iso2time_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (tupV [(ob 2), (.at 0 []), (.at 0 []), (ob 5), (ob 1), (ob 0), (ob 2)]), ok (tx ""), ok (tx "a"), ok (tupV [(ob 4), (ob 0), (.int 0), (ob 2), (.int 1), (ob 3), (ob 4), (ob 1)]), ok (ob 2)] }

theorem iso2time_wrong2 : Refuted (iso2time_only nW) (iso2time_w2 nW) :=
  bad (iso2time_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (tupV [(ob 2), (.at 0 []), (.at 0 []), (ob 5), (ob 1), (ob 0), (ob 2)]), ok (tx ""), ok (tx "a"), ok (tupV [(ob 4), (ob 0), (.int 0), (ob 2), (.int 1), (ob 3), (ob 4), (ob 1)]), ok (ob 2)] }

theorem iso2time_wrong3 : Refuted (iso2time_only nW) (iso2time_w3 nW) :=
  bad (iso2time_only nW), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), ok (ob 3), ok (tupV [(.at 0 []), (tx ""), (ob 1), (ob 3), (ob 1), (ob 0), (.at 0 [])]), ok (.int 0), err "KeyboardInterrupt" 0] }
end PyLean.CoreLibs.NetMod
