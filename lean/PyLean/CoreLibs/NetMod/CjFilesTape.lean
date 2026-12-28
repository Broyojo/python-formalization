import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjFiles

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjFilesIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "FileCookieJar.__init__" => fjInit W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "FileCookieJar.save" => fjSave W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "FileCookieJar.load" => fjLoad W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "FileCookieJar.revert" => fjRevert W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "lwp_cookie_str" => lwpCookieStr W fuel (x.v 0)
  | "LWPCookieJar.as_lwp_str" => lwpAsStr W fuel (x.v 0, x.o 1, x.o 2)
  | "LWPCookieJar.save" => lwpSave W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "LWPCookieJar._really_load" => lwpReallyLoad W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "MozillaCookieJar._really_load" => mozReallyLoad W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "MozillaCookieJar.save" => mozSave W fuel (x.v 0, x.o 1, x.o 2, x.o 3)
  | _ => none
end PyLean.CoreLibs.NetMod
