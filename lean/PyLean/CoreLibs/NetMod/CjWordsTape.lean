import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjWords

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjWordsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "unmatched" => unmatched W (x.v 0)
  | "split_header_words" => splitHeaderWords W fuel (x.v 0)
  | "join_header_words" => joinHeaderWords W fuel (x.v 0)
  | "strip_quotes" => stripQuotes W (x.v 0)
  | "parse_ns_headers" => parseNsHeaders W fuel (x.v 0)
  | "is_HDN" => isHDN W (x.v 0)
  | "domain_match" => domainMatch W (x.v 0, x.v 1)
  | "liberal_is_HDN" => liberalIsHDN W (x.v 0)
  | "user_domain_match" => userDomainMatch W (x.v 0, x.v 1)
  | "request_host" => requestHost W (x.v 0)
  | "eff_request_host" => effRequestHost W (x.v 0)
  | "request_path" => requestPath W (x.v 0)
  | "request_port" => requestPort W (x.v 0)
  | "uppercase_escaped_char" => uppercaseEscapedChar W (x.v 0)
  | "escape_path" => escapePath W (x.v 0)
  | "reach" => reach W (x.v 0)
  | "is_third_party" => isThirdParty W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
