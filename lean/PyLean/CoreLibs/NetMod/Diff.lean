import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.NetMod.CjDatesTape
import PyLean.CoreLibs.NetMod.CjWordsTape
import PyLean.CoreLibs.NetMod.CjCookieTape
import PyLean.CoreLibs.NetMod.CjPolicyTape
import PyLean.CoreLibs.NetMod.CjJarTape
import PyLean.CoreLibs.NetMod.CjFilesTape
import PyLean.CoreLibs.NetMod.UrlErrTape
import PyLean.CoreLibs.NetMod.UrlRespTape
import PyLean.CoreLibs.NetMod.RpFileTape
import PyLean.CoreLibs.NetMod.RpRulesTape
import PyLean.CoreLibs.NetMod.RqCoreTape
import PyLean.CoreLibs.NetMod.RqOpenTape
import PyLean.CoreLibs.NetMod.RqAuthTape
import PyLean.CoreLibs.NetMod.RqDigestTape
import PyLean.CoreLibs.NetMod.RqHttpTape
import PyLean.CoreLibs.NetMod.RqFileTape
import PyLean.CoreLibs.NetMod.RqProxyTape

/-! `netmod.*` difftest cases, see difftest/corelibs_net.py and corelibs_net_request.py. The runner takes three characters off the name: `cj:` and so on. -/

namespace PyLean.CoreLibs.NetMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def cookiejarIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) := cjDatesIn W fn l <|> cjWordsIn W fn l <|> cjCookieIn W fn l <|> cjPolicyIn W fn l <|> cjJarIn W fn l <|> cjFilesIn W fn l
def requestIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) := rqCoreIn W fn l <|> rqOpenIn W fn l <|> rqAuthIn W fn l <|> rqDigestIn W fn l <|> rqHttpIn W fn l <|> rqFileIn W fn l <|> rqProxyIn W fn l
def handler : Handler := fun fn j => some (match (fn.take 3).toString with
  | "cj:" => runWith (cookiejarIn nW) fn j
  | "er:" => runWith (urlErrIn nW) fn j
  | "rs:" => runWith (urlRespIn nW) fn j
  | "rp:" => runWith (fun fn l => rpFileIn nW fn l <|> rpRulesIn nW fn l) fn j
  | "rq:" => runWith (requestIn nW) fn j
  | _ => .error s!"no {fn}")
end PyLean.CoreLibs.NetMod
