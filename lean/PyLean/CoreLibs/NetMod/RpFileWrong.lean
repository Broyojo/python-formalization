import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RpFileSpec
import PyLean.CoreLibs.NetMod.RpFileWrongDefs

/-! Lib/urllib/robotparser.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem rpInit_wrong1 : Refuted (rpInit_only nW) (rpInit_w1 nW) :=
  bad (rpInit_only nW), ((.int 1), (some (tx ""))), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 []), ok (ob 2), ok (.int 1), ok (tx ""), ok (tx "a"), ok (ob 3), ok (tx "a")] }

theorem rpInit_wrong2 : Refuted (rpInit_only nW) (rpInit_w2 nW) :=
  bad (rpInit_only nW), ((ob 4), (some (.at 0 []))), { tape := [ok (.int 0), ok (tx ""), ok (ob 4), ok (tx "a"), ok (ob 1), ok (.int 1), ok (tx ""), ok (ob 4), err "ValueError" 1] }

theorem rpInit_wrong3 : Refuted (rpInit_only nW) (rpInit_w3 nW) :=
  bad (rpInit_only nW), ((.int 1), (some (.int 1))), { tape := [err "ValueError" 1] }

theorem rpMtime_wrong1 : Refuted (rpMtime_only nW) (rpMtime_w1 nW) :=
  bad (rpMtime_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rpMtime_wrong2 : Refuted (rpMtime_only nW) (rpMtime_w2 nW) :=
  bad (rpMtime_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rpMtime_wrong3 : Refuted (rpMtime_only nW) (rpMtime_w3 nW) :=
  bad (rpMtime_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rpModified_wrong1 : Refuted (rpModified_only nW) (rpModified_w1 nW) :=
  bad (rpModified_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rpModified_wrong2 : Refuted (rpModified_only nW) (rpModified_w2 nW) :=
  bad (rpModified_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rpModified_wrong3 : Refuted (rpModified_only nW) (rpModified_w3 nW) :=
  bad (rpModified_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5)] }

theorem rpSetUrl_wrong1 : Refuted (rpSetUrl_only nW) (rpSetUrl_w1 nW) :=
  bad (rpSetUrl_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (tupV [(.at 0 []), (.at 0 [])]), ok (ob 2), ok (.int 1)] }

theorem rpSetUrl_wrong2 : Refuted (rpSetUrl_only nW) (rpSetUrl_w2 nW) :=
  bad (rpSetUrl_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (tupV [(.at 0 []), (.at 0 [])]), ok (ob 2), ok (.int 1)] }

theorem rpSetUrl_wrong3 : Refuted (rpSetUrl_only nW) (rpSetUrl_w3 nW) :=
  bad (rpSetUrl_only nW), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (tupV [(.at 0 []), (.at 0 [])]), ok (ob 2), ok (.int 1)] }

theorem rpRead_wrong1 : Refuted (rpRead_only nW) (rpRead_w1 nW) :=
  bad (rpRead_only nW), (.int 1), { tape := [ok (tx ""), err "urllib.error.HTTPError" 0, ok (ob 4), err "urllib.error.HTTPError" 2] }

theorem rpRead_wrong2 : Refuted (rpRead_only nW) (rpRead_w2 nW) :=
  bad (rpRead_only nW), (.int 1), { tape := [err "urllib.error.HTTPError" 0, ok (ob 4), no, ok (tx ""), err "OSError" 2] }

theorem rpRead_wrong3 : Refuted (rpRead_only nW) (rpRead_w3 nW) :=
  bad (rpRead_only nW), (.int 1), { tape := [ok (.int 1), err "urllib.error.HTTPError" 1, ok (ob 3), yes, ok (.int 0), ok (.int 1)] }

theorem rpRead_wrong4 : Refuted (rpRead_only nW) (rpRead_w4 nW) :=
  bad (rpRead_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 [])] }

theorem rpAddEntry_wrong1 : Refuted (rpAddEntry_only nW 60) (rpAddEntry_w1 nW 60) :=
  bad (rpAddEntry_only nW 60), ((tx ""), (ob 2)), { tape := [ok (.at 0 []), ok (.at 0 []), ok (tx "a"), ok (ob 1), item (ob 4), ok (.at 0 []), ok (ob 0), yes, ok (.at 0 []), err "KeyboardInterrupt" 2] }

theorem rpAddEntry_wrong2 : Refuted (rpAddEntry_only nW 60) (rpAddEntry_w2 nW 60) :=
  bad (rpAddEntry_only nW 60), ((ob 5), (.int 1)), { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (tx ""), item (tx ""), err "ValueError" 2] }

theorem rpAddEntry_wrong3 : Refuted (rpAddEntry_only nW 60) (rpAddEntry_w3 nW 60) :=
  bad (rpAddEntry_only nW 60), ((ob 2), (tx "")), { tape := [ok (ob 0), ok (tx "a"), ok (.at 0 []), ok (ob 1), item (ob 0), ok (tx "a"), ok (tx "a"), yes, ok (ob 0), ok (ob 2), err "ValueError" 0] }

theorem rpAddEntry_wrong4 : Refuted (rpAddEntry_only nW 60) (rpAddEntry_w4 nW 60) :=
  bad (rpAddEntry_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), no] }

theorem rpParse_wrong1 : Refuted (rpParse_only nW 60) (rpParse_w1 nW 60) :=
  bad (rpParse_only nW 60), ((ob 5), (ob 2)), { tape := [ok (.at 0 []), ok (ob 2), ok (.int 0), ok (ob 0), item (tx ""), ok (tx ""), no, ok (tx "a"), ok (ob 0), ok (ob 2), yes, ok (.int 0), ok (.int 0), ok (ob 4), ok (tx "a"), ok (ob 1), ok (.int 1), ok (tx "a"), ok (tx ""), no, ok (ob 0), yes, yes, ok (.int 1), ok (.int 1), ok (.at 0 []), ok (.int 0), no, yes, ok (tx "a")] }

theorem rpParse_wrong2 : Refuted (rpParse_only nW 60) (rpParse_w2 nW 60) :=
  bad (rpParse_only nW 60), ((ob 5), (ob 1)), { tape := [ok (.int 0), ok (ob 5), ok (ob 3), ok (ob 3), item (ob 4), ok (.int 1), yes, ok (tx "a"), ok (tx "a"), ok (.int 0), ok (.at 0 []), yes, ok (.int 0), ok (ob 5), ok (.int 1), ok (.at 0 []), ok (ob 2), ok (ob 5), ok (.int 1), ok (ob 0), yes, no, err "ValueError" 2] }

theorem rpParse_wrong3 : Refuted (rpParse_only nW 60) (rpParse_w3 nW 60) :=
  bad (rpParse_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), no, no] }

theorem rpParse_wrong4 : Refuted (rpParse_only nW 60) (rpParse_w4 nW 60) :=
  bad (rpParse_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0), ok (.int 1), no, no] }

theorem rpFindEntry_wrong1 : Refuted (rpFindEntry_only nW 60) (rpFindEntry_w1 nW 60) :=
  bad (rpFindEntry_only nW 60), ((ob 2), (tx "")), { tape := [ok (ob 0), ok (tx "a"), ok (.at 0 []), ok (ob 1), ok (tx "a"), ok (tx "a"), no, ok (ob 3), ok (ob 0)] }

theorem rpFindEntry_wrong2 : Refuted (rpFindEntry_only nW 60) (rpFindEntry_w2 nW 60) :=
  bad (rpFindEntry_only nW 60), ((tx "a"), (tx "a")), { tape := [ok (ob 2), ok (ob 3), ok (.at 0 []), ok (ob 0), ok (ob 0), ok (ob 0), item (ob 4), ok (.int 1)] }

theorem rpFindEntry_wrong3 : Refuted (rpFindEntry_only nW 60) (rpFindEntry_w3 nW 60) :=
  bad (rpFindEntry_only nW 60), ((.int 1), (ob 3)), { tape := [ok (tx ""), ok (ob 4), ok (ob 0)] }

theorem rpCanFetch_wrong1 : Refuted (rpCanFetch_only nW) (rpCanFetch_w1 nW) :=
  bad (rpCanFetch_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no, ok (ob 3), no, ok (tx "")] }

theorem rpCanFetch_wrong2 : Refuted (rpCanFetch_only nW) (rpCanFetch_w2 nW) :=
  bad (rpCanFetch_only nW), ((ob 2), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (tx ""), ok (ob 0), yes, ok (tx ""), ok (ob 4), ok (tx ""), ok (.int 1), yes] }

theorem rpCanFetch_wrong3 : Refuted (rpCanFetch_only nW) (rpCanFetch_w3 nW) :=
  bad (rpCanFetch_only nW), ((tx "a"), (.int 1), (.int 1)), { tape := [ok (.at 0 []), ok (.int 0), ok (ob 3), yes, ok (.int 0), err "ValueError" 2] }

theorem rpCanFetch_wrong4 : Refuted (rpCanFetch_only nW) (rpCanFetch_w4 nW) :=
  bad (rpCanFetch_only nW), ((.int 1), (ob 3), (tx "a")), { tape := [ok (ob 4), no, ok (ob 3), no, ok (tx "")] }

theorem rpCrawlDelay_wrong1 : Refuted (rpCrawlDelay_only nW) (rpCrawlDelay_w1 nW) :=
  bad (rpCrawlDelay_only nW), ((ob 2), (tx "a")), { tape := [ok (ob 4), yes, ok (.int 0), ok (ob 4)] }

theorem rpCrawlDelay_wrong2 : Refuted (rpCrawlDelay_only nW) (rpCrawlDelay_w2 nW) :=
  bad (rpCrawlDelay_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem rpCrawlDelay_wrong3 : Refuted (rpCrawlDelay_only nW) (rpCrawlDelay_w3 nW) :=
  bad (rpCrawlDelay_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem rpRequestRate_wrong1 : Refuted (rpRequestRate_only nW) (rpRequestRate_w1 nW) :=
  bad (rpRequestRate_only nW), ((ob 2), (tx "a")), { tape := [ok (ob 4), yes, ok (.int 0), ok (ob 4)] }

theorem rpRequestRate_wrong2 : Refuted (rpRequestRate_only nW) (rpRequestRate_w2 nW) :=
  bad (rpRequestRate_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem rpRequestRate_wrong3 : Refuted (rpRequestRate_only nW) (rpRequestRate_w3 nW) :=
  bad (rpRequestRate_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem rpSiteMaps_wrong1 : Refuted (rpSiteMaps_only nW) (rpSiteMaps_w1 nW) :=
  bad (rpSiteMaps_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rpSiteMaps_wrong2 : Refuted (rpSiteMaps_only nW) (rpSiteMaps_w2 nW) :=
  bad (rpSiteMaps_only nW), (.int 1), { tape := [ok (.int 1), ok (.int 1)] }

theorem rpSiteMaps_wrong3 : Refuted (rpSiteMaps_only nW) (rpSiteMaps_w3 nW) :=
  bad (rpSiteMaps_only nW), (.int 1), { tape := [ok (tx "")] }

theorem rpStr_wrong1 : Refuted (rpStr_only nW) (rpStr_w1 nW) :=
  bad (rpStr_only nW), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), ok (ob 3), ok (ob 0), ok (tx "")] }

theorem rpStr_wrong2 : Refuted (rpStr_only nW) (rpStr_w2 nW) :=
  bad (rpStr_only nW), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }

theorem rpStr_wrong3 : Refuted (rpStr_only nW) (rpStr_w3 nW) :=
  bad (rpStr_only nW), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }
end PyLean.CoreLibs.NetMod
