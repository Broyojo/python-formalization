import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjDates

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjDatesIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_debug" => cjDebug W (x.v 0)
  | "_warn_unhandled_exception" => cjWarn W ()
  | "_timegm" => cjTimegm W (x.v 0)
  | "time2isoz" => time2isoz W (x.o 0)
  | "time2netscape" => time2netscape W (x.o 0)
  | "offset_from_tz_string" => offsetFromTz W (x.v 0)
  | "_str2time" => str2time W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6)
  | "http2time" => http2time W (x.v 0)
  | "iso2time" => iso2time W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
