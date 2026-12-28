import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjWordsSpec
import PyLean.CoreLibs.NetMod.CjWordsWrongDefs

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

theorem unmatched_wrong1 : Refuted (unmatched_only nW) (unmatched_w1 nW) :=
  bad (unmatched_only nW), (.at 0 []), { tape := [ok (tx ""), ok (tupV [(ob 5), (ob 3)]), ok (.int 1), ok (tx "a"), err "OSError" 0] }

theorem unmatched_wrong2 : Refuted (unmatched_only nW) (unmatched_w2 nW) :=
  bad (unmatched_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem unmatched_wrong3 : Refuted (unmatched_only nW) (unmatched_w3 nW) :=
  bad (unmatched_only nW), (.at 0 []), { tape := [ok (tx ""), ok (tupV [(ob 5), (ob 3)]), ok (.int 1), ok (tx "a"), err "OSError" 0] }

theorem splitHeaderWords_wrong1 : Refuted (splitHeaderWords_only nW 60) (splitHeaderWords_w1 nW 60) :=
  bad (splitHeaderWords_only nW 60), (ob 5), { tape := [no, ok (tx ""), ok (tx "a"), item (tx "a"), ok (ob 3), ok (ob 3), yes, ok (ob 5), ok (.int 0), ok (ob 1), no, ok (ob 3), yes, ok (ob 5), ok (.int 1), ok (tx "a"), ok (.int 0), no, no, no] }

theorem splitHeaderWords_wrong2 : Refuted (splitHeaderWords_only nW 60) (splitHeaderWords_w2 nW 60) :=
  bad (splitHeaderWords_only nW 60), (tx ""), { tape := [no, ok (ob 0), ok (ob 5), item (.int 1), ok (.int 1), ok (.at 0 []), ok (.int 0), ok (.int 1), ok (.at 0 []), ok (tx ""), ok (tx ""), ok (.int 1), ok (.int 1), no] }

theorem splitHeaderWords_wrong3 : Refuted (splitHeaderWords_only nW 60) (splitHeaderWords_w3 nW 60) :=
  bad (splitHeaderWords_only nW 60), (ob 5), { tape := [no, ok (ob 1), ok (ob 1), item (ob 4), ok (ob 1), yes, ok (ob 5), yes, ok (.int 0), ok (ob 1), ok (.at 0 []), ok (.int 0), err "OSError" 2] }

theorem splitHeaderWords_wrong4 : Refuted (splitHeaderWords_only nW 60) (splitHeaderWords_w4 nW 60) :=
  bad (splitHeaderWords_only nW 60), (.at 0 []), { tape := [no, ok (ob 1), ok (.int 1), item (.int 0), ok (tx ""), err "ValueError" 2] }

theorem joinHeaderWords_wrong1 : Refuted (joinHeaderWords_only nW 60) (joinHeaderWords_w1 nW 60) :=
  bad (joinHeaderWords_only nW 60), (ob 2), { tape := [ok (ob 5), ok (ob 3), item (.int 1), ok (.int 1), ok (ob 1), no, err "ValueError" 0] }

theorem joinHeaderWords_wrong2 : Refuted (joinHeaderWords_only nW 60) (joinHeaderWords_w2 nW 60) :=
  bad (joinHeaderWords_only nW 60), (tx ""), { tape := [ok (ob 5), ok (tx "a"), item (.int 0), ok (tx "a"), ok (ob 5), item (ob 4), ok (tupV [(.int 1), (tx "")]), err "OSError" 0] }

theorem joinHeaderWords_wrong3 : Refuted (joinHeaderWords_only nW 60) (joinHeaderWords_w3 nW 60) :=
  bad (joinHeaderWords_only nW 60), (ob 2), { tape := [ok (ob 2), ok (ob 3), item (ob 1), ok (.int 1), ok (ob 5), item (ob 5), ok (tupV [(ob 1), (.int 0)]), ok (.int 0), err "ValueError" 0] }

theorem joinHeaderWords_wrong4 : Refuted (joinHeaderWords_only nW 60) (joinHeaderWords_w4 nW 60) :=
  bad (joinHeaderWords_only nW 60), (ob 1), { tape := [ok (ob 4), ok (ob 5), item (.int 0), ok (tx ""), ok (tx "a"), item (.int 0), ok (tupV [(ob 3), (.at 0 [])]), ok (.int 0), item (ob 5), ok (tupV [(.int 0), (ob 2)]), err "OSError" 1] }

theorem stripQuotes_wrong1 : Refuted (stripQuotes_only nW) (stripQuotes_w1 nW) :=
  bad (stripQuotes_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem stripQuotes_wrong2 : Refuted (stripQuotes_only nW) (stripQuotes_w2 nW) :=
  bad (stripQuotes_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem stripQuotes_wrong3 : Refuted (stripQuotes_only nW) (stripQuotes_w3 nW) :=
  bad (stripQuotes_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem parseNsHeaders_wrong1 : Refuted (parseNsHeaders_only nW 60) (parseNsHeaders_w1 nW 60) :=
  bad (parseNsHeaders_only nW 60), (ob 3), { tape := [ok (.at 0 []), ok (.int 0), item (tx ""), ok (tx "a"), ok (.at 0 []), ok (ob 2), ok (ob 4), item (.int 1), ok (tupV [(ob 0), (ob 5)]), ok (.int 1), ok (ob 4), ok (tupV [(.int 0), (ob 3), (ob 0)]), ok (.int 0), err "OSError" 0] }

theorem parseNsHeaders_wrong2 : Refuted (parseNsHeaders_only nW 60) (parseNsHeaders_w2 nW 60) :=
  bad (parseNsHeaders_only nW 60), (.int 1), { tape := [ok (.int 1), ok (.int 1), item (.int 1), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 5), no, yes, err "OSError" 0] }

theorem parseNsHeaders_wrong3 : Refuted (parseNsHeaders_only nW 60) (parseNsHeaders_w3 nW 60) :=
  bad (parseNsHeaders_only nW 60), (tx ""), { tape := [ok (ob 0), ok (.int 0), item (ob 5), ok (.int 1), ok (.int 0), ok (.at 0 []), ok (.int 1), item (ob 4), ok (tupV [(.at 0 []), (tx "a")]), ok (tx ""), ok (ob 3), ok (tupV [(ob 2), (ob 1), (ob 5)]), ok (ob 4), yes, yes, ok (ob 5), yes, ok (.at 0 []), no, yes, ok (ob 0), ok (ob 4), no, ok (tx "a"), no] }

theorem parseNsHeaders_wrong4 : Refuted (parseNsHeaders_only nW 60) (parseNsHeaders_w4 nW 60) :=
  bad (parseNsHeaders_only nW 60), (ob 0), { tape := [ok (.int 1), ok (.int 0), item (tx ""), ok (ob 1), ok (ob 3), ok (ob 0), ok (ob 1), item (.int 0), ok (tupV [(ob 2), (tx "a")]), ok (ob 0), ok (.int 0), ok (tupV [(ob 5), (.at 0 []), (.int 1)]), ok (.int 1), no, ok (.int 1), item (tx ""), ok (tupV [(.int 0)])] }

theorem isHDN_wrong1 : Refuted (isHDN_only nW) (isHDN_w1 nW) :=
  bad (isHDN_only nW), (.at 0 []), { tape := [ok (.at 0 []), no, ok (ob 4), no, ok (ob 3), yes] }

theorem isHDN_wrong2 : Refuted (isHDN_only nW) (isHDN_w2 nW) :=
  bad (isHDN_only nW), (.int 1), { tape := [ok (tx ""), yes] }

theorem isHDN_wrong3 : Refuted (isHDN_only nW) (isHDN_w3 nW) :=
  bad (isHDN_only nW), (.int 1), { tape := [ok (tx ""), yes] }

theorem domainMatch_wrong1 : Refuted (domainMatch_only nW) (domainMatch_w1 nW) :=
  bad (domainMatch_only nW), ((ob 0), (ob 1)), { tape := [ok (.int 0), ok (ob 2), no, ok (tx "a"), ok (.int 1), no, yes] }

theorem domainMatch_wrong2 : Refuted (domainMatch_only nW) (domainMatch_w2 nW) :=
  bad (domainMatch_only nW), ((tx "a"), (.at 0 [])), { tape := [ok (.int 1), ok (ob 3), no, ok (tx "a"), err "OSError" 1] }

theorem domainMatch_wrong3 : Refuted (domainMatch_only nW) (domainMatch_w3 nW) :=
  bad (domainMatch_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem domainMatch_wrong4 : Refuted (domainMatch_only nW) (domainMatch_w4 nW) :=
  bad (domainMatch_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), no, ok (.at 0 [])] }

theorem liberalIsHDN_wrong1 : Refuted (liberalIsHDN_only nW) (liberalIsHDN_w1 nW) :=
  bad (liberalIsHDN_only nW), (.int 1), { tape := [ok (.int 1)] }

theorem liberalIsHDN_wrong2 : Refuted (liberalIsHDN_only nW) (liberalIsHDN_w2 nW) :=
  bad (liberalIsHDN_only nW), (.int 1), { tape := [ok (tx "")] }

theorem liberalIsHDN_wrong3 : Refuted (liberalIsHDN_only nW) (liberalIsHDN_w3 nW) :=
  bad (liberalIsHDN_only nW), (.int 1), { tape := [ok (tx "")] }

theorem userDomainMatch_wrong1 : Refuted (userDomainMatch_only nW) (userDomainMatch_w1 nW) :=
  bad (userDomainMatch_only nW), ((.at 0 []), (tx "a")), { tape := [ok (.int 0), ok (ob 4), ok (tx "a"), ok (.int 1), ok (.at 0 []), yes] }

theorem userDomainMatch_wrong2 : Refuted (userDomainMatch_only nW) (userDomainMatch_w2 nW) :=
  bad (userDomainMatch_only nW), ((.at 0 []), (ob 5)), { tape := [ok (.int 0), ok (tx ""), ok (ob 5), yes, err "ValueError" 1] }

theorem userDomainMatch_wrong3 : Refuted (userDomainMatch_only nW) (userDomainMatch_w3 nW) :=
  bad (userDomainMatch_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), no, no] }

theorem requestHost_wrong1 : Refuted (requestHost_only nW) (requestHost_w1 nW) :=
  bad (requestHost_only nW), (ob 1), { tape := [ok (ob 0), ok (.int 0), ok (ob 4), yes, err "KeyboardInterrupt" 2] }

theorem requestHost_wrong2 : Refuted (requestHost_only nW) (requestHost_w2 nW) :=
  bad (requestHost_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), no, ok (.at 0 []), ok (ob 4)] }

theorem requestHost_wrong3 : Refuted (requestHost_only nW) (requestHost_w3 nW) :=
  bad (requestHost_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1), ok (.at 0 []), no, ok (.at 0 []), ok (ob 4)] }

theorem effRequestHost_wrong1 : Refuted (effRequestHost_only nW) (effRequestHost_w1 nW) :=
  bad (effRequestHost_only nW), (.int 1), { tape := [ok (.int 1), no, ok (ob 3)] }

theorem effRequestHost_wrong2 : Refuted (effRequestHost_only nW) (effRequestHost_w2 nW) :=
  bad (effRequestHost_only nW), (.int 1), { tape := [ok (.int 1), no, ok (ob 3)] }

theorem effRequestHost_wrong3 : Refuted (effRequestHost_only nW) (effRequestHost_w3 nW) :=
  bad (effRequestHost_only nW), (.int 1), { tape := [ok (tx ""), yes] }

theorem requestPath_wrong1 : Refuted (requestPath_only nW) (requestPath_w1 nW) :=
  bad (requestPath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem requestPath_wrong2 : Refuted (requestPath_only nW) (requestPath_w2 nW) :=
  bad (requestPath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem requestPath_wrong3 : Refuted (requestPath_only nW) (requestPath_w3 nW) :=
  bad (requestPath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem requestPort_wrong1 : Refuted (requestPort_only nW) (requestPort_w1 nW) :=
  bad (requestPort_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), yes, ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem requestPort_wrong2 : Refuted (requestPort_only nW) (requestPort_w2 nW) :=
  bad (requestPort_only nW), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), yes, ok (.at 0 []), ok (tx "a"), err "ValueError" 1, ok (.int 1)] }

theorem requestPort_wrong3 : Refuted (requestPort_only nW) (requestPort_w3 nW) :=
  bad (requestPort_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), yes, ok (ob 0), ok (.int 1), ok (.int 0)] }

theorem uppercaseEscapedChar_wrong1 : Refuted (uppercaseEscapedChar_only nW) (uppercaseEscapedChar_w1 nW) :=
  bad (uppercaseEscapedChar_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem uppercaseEscapedChar_wrong2 : Refuted (uppercaseEscapedChar_only nW) (uppercaseEscapedChar_w2 nW) :=
  bad (uppercaseEscapedChar_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem uppercaseEscapedChar_wrong3 : Refuted (uppercaseEscapedChar_only nW) (uppercaseEscapedChar_w3 nW) :=
  bad (uppercaseEscapedChar_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem escapePath_wrong1 : Refuted (escapePath_only nW) (escapePath_w1 nW) :=
  bad (escapePath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem escapePath_wrong2 : Refuted (escapePath_only nW) (escapePath_w2 nW) :=
  bad (escapePath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem escapePath_wrong3 : Refuted (escapePath_only nW) (escapePath_w3 nW) :=
  bad (escapePath_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem reach_wrong1 : Refuted (reach_only nW) (reach_w1 nW) :=
  bad (reach_only nW), (ob 4), { tape := [ok (tx ""), yes, ok (ob 3), ok (ob 1), ok (.int 1), ok (tx "a"), no, no] }

theorem reach_wrong2 : Refuted (reach_only nW) (reach_w2 nW) :=
  bad (reach_only nW), (ob 5), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 0), ok (ob 1), ok (tx "a"), yes, ok (tx "a")] }

theorem reach_wrong3 : Refuted (reach_only nW) (reach_w3 nW) :=
  bad (reach_only nW), (.int 1), { tape := [ok (tx ""), yes, err "ValueError" 2] }

theorem isThirdParty_wrong1 : Refuted (isThirdParty_only nW) (isThirdParty_w1 nW) :=
  bad (isThirdParty_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), yes] }

theorem isThirdParty_wrong2 : Refuted (isThirdParty_only nW) (isThirdParty_w2 nW) :=
  bad (isThirdParty_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), yes] }

theorem isThirdParty_wrong3 : Refuted (isThirdParty_only nW) (isThirdParty_w3 nW) :=
  bad (isThirdParty_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), yes] }
end PyLean.CoreLibs.NetMod
