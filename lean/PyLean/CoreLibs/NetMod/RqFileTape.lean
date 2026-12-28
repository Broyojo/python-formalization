import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqFile

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqFileIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "FileHandler.get_names" => fhNames W (x.v 0)
  | "FileHandler.open_local_file" => fhOpen W (x.v 0, x.v 1)
  | "_is_local_authority" => rqIsLocal W (x.v 0, x.v 1)
  | "FTPHandler.connect_ftp" => ftConnect W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6)
  | "CacheFTPHandler.__init__" => cfInit W (x.v 0)
  | "CacheFTPHandler.setTimeout" => cfSetTimeout W (x.v 0, x.v 1)
  | "CacheFTPHandler.setMaxConns" => cfSetMax W (x.v 0, x.v 1)
  | "CacheFTPHandler.connect_ftp" => cfConnect W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6)
  | "CacheFTPHandler.check_cache" => cfCheck W fuel (x.v 0)
  | "CacheFTPHandler.clear_cache" => cfClear W fuel (x.v 0)
  | "DataHandler.data_open" => dtOpen W (x.v 0, x.v 1)
  | "url2pathname" => rqUrl2path W (x.v 0, x.o 1, x.o 2)
  | "pathname2url" => rqPath2url W (x.v 0, x.o 1)
  | "localhost" => rqLocalhost W ()
  | "thishost" => rqThishost W ()
  | "ftperrors" => rqFtperrors W ()
  | "noheaders" => rqNoheaders W ()
  | "ftpwrapper.__init__" => fwInit W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.o 6, x.o 7)
  | "ftpwrapper.init" => fwInitConn W (x.v 0)
  | "ftpwrapper.close" => fwClose W (x.v 0)
  | "ftpwrapper.file_close" => fwFileClose W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
