import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RpFile

/-! Lib/urllib/robotparser.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rpFileIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "RobotFileParser.__init__" => rpInit W (x.v 0, x.o 1)
  | "RobotFileParser.mtime" => rpMtime W (x.v 0)
  | "RobotFileParser.modified" => rpModified W (x.v 0)
  | "RobotFileParser.set_url" => rpSetUrl W (x.v 0, x.v 1)
  | "RobotFileParser.read" => rpRead W (x.v 0)
  | "RobotFileParser._add_entry" => rpAddEntry W fuel (x.v 0, x.v 1)
  | "RobotFileParser.parse" => rpParse W fuel (x.v 0, x.v 1)
  | "RobotFileParser._find_entry" => rpFindEntry W fuel (x.v 0, x.v 1)
  | "RobotFileParser.can_fetch" => rpCanFetch W (x.v 0, x.v 1, x.v 2)
  | "RobotFileParser.crawl_delay" => rpCrawlDelay W (x.v 0, x.v 1)
  | "RobotFileParser.request_rate" => rpRequestRate W (x.v 0, x.v 1)
  | "RobotFileParser.site_maps" => rpSiteMaps W (x.v 0)
  | "RobotFileParser.__str__" => rpStr W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
