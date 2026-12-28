import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqFileSpec
import PyLean.CoreLibs.NetMod.RqFileWrongDefs

/-! Lib/urllib/request.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem fhNames_wrong1 : Refuted (fhNames_only nW) (fhNames_w1 nW) :=
  bad (fhNames_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem fhNames_wrong2 : Refuted (fhNames_only nW) (fhNames_w2 nW) :=
  bad (fhNames_only nW), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 1), err "ValueError" 1] }

theorem fhNames_wrong3 : Refuted (fhNames_only nW) (fhNames_w3 nW) :=
  bad (fhNames_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem fhOpen_wrong1 : Refuted (fhOpen_only nW) (fhOpen_w1 nW) :=
  bad (fhOpen_only nW), ((ob 2), (tx "")), { tape := [ok (ob 2), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 3), ok (tx ""), ok (.int 1), err "ValueError" 1] }

theorem fhOpen_wrong2 : Refuted (fhOpen_only nW) (fhOpen_w2 nW) :=
  bad (fhOpen_only nW), ((.int 1), (.at 0 [])), { tape := [ok (ob 5), ok (.int 1), ok (ob 5), ok (ob 3), ok (ob 3), ok (tx "a"), ok (ob 1), ok (ob 4), ok (tx ""), ok (tx ""), ok (ob 1), err "KeyboardInterrupt" 1] }

theorem fhOpen_wrong3 : Refuted (fhOpen_only nW) (fhOpen_w3 nW) :=
  bad (fhOpen_only nW), ((ob 3), (.int 1)), { tape := [ok (tx ""), ok (ob 3), ok (.int 0), ok (ob 4), err "OSError" 0, ok (tx "a")] }

theorem fhOpen_wrong4 : Refuted (fhOpen_only nW) (fhOpen_w4 nW) :=
  bad (fhOpen_only nW), ((ob 3), (.int 1)), { tape := [ok (tx ""), ok (ob 3), ok (.int 0), ok (ob 4), err "OSError" 0, ok (tx "a")] }

theorem rqIsLocal_wrong1 : Refuted (rqIsLocal_only nW) (rqIsLocal_w1 nW) :=
  bad (rqIsLocal_only nW), ((ob 3), (ob 5)), { tape := [yes, no, ok (tx "a"), no, no] }

theorem rqIsLocal_wrong2 : Refuted (rqIsLocal_only nW) (rqIsLocal_w2 nW) :=
  bad (rqIsLocal_only nW), ((.int 1), (ob 3)), { tape := [no, ok (ob 5), yes] }

theorem rqIsLocal_wrong3 : Refuted (rqIsLocal_only nW) (rqIsLocal_w3 nW) :=
  bad (rqIsLocal_only nW), ((.int 1), (ob 3)), { tape := [yes] }

theorem ftConnect_wrong1 : Refuted (ftConnect_only nW) (ftConnect_w1 nW) :=
  bad (ftConnect_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 [])] }

theorem ftConnect_wrong2 : Refuted (ftConnect_only nW) (ftConnect_w2 nW) :=
  bad (ftConnect_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 [])] }

theorem ftConnect_wrong3 : Refuted (ftConnect_only nW) (ftConnect_w3 nW) :=
  bad (ftConnect_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 [])] }

theorem cfInit_wrong1 : Refuted (cfInit_only nW) (cfInit_w1 nW) :=
  bad (cfInit_only nW), (.int 1), { tape := [ok (.at 0 []), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 1), err "KeyboardInterrupt" 1] }

theorem cfInit_wrong2 : Refuted (cfInit_only nW) (cfInit_w2 nW) :=
  bad (cfInit_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a"), ok (ob 5), ok (ob 3), ok (tx ""), ok (.at 0 []), ok (ob 2)] }

theorem cfInit_wrong3 : Refuted (cfInit_only nW) (cfInit_w3 nW) :=
  bad (cfInit_only nW), (.int 1), { tape := [ok (.int 1), err "ValueError" 1] }

theorem cfSetTimeout_wrong1 : Refuted (cfSetTimeout_only nW) (cfSetTimeout_w1 nW) :=
  bad (cfSetTimeout_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfSetTimeout_wrong2 : Refuted (cfSetTimeout_only nW) (cfSetTimeout_w2 nW) :=
  bad (cfSetTimeout_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfSetTimeout_wrong3 : Refuted (cfSetTimeout_only nW) (cfSetTimeout_w3 nW) :=
  bad (cfSetTimeout_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfSetMax_wrong1 : Refuted (cfSetMax_only nW) (cfSetMax_w1 nW) :=
  bad (cfSetMax_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfSetMax_wrong2 : Refuted (cfSetMax_only nW) (cfSetMax_w2 nW) :=
  bad (cfSetMax_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfSetMax_wrong3 : Refuted (cfSetMax_only nW) (cfSetMax_w3 nW) :=
  bad (cfSetMax_only nW), ((.int 1), (ob 3)), { tape := [ok (tx "")] }

theorem cfConnect_wrong1 : Refuted (cfConnect_only nW) (cfConnect_w1 nW) :=
  bad (cfConnect_only nW), ((ob 5), (ob 3), (ob 4), (tx ""), (ob 5), (tx ""), (ob 3)), { tape := [ok (tx "a"), ok (tx "a"), ok (.int 0), ok (.at 0 []), err "ValueError" 1] }

theorem cfConnect_wrong2 : Refuted (cfConnect_only nW) (cfConnect_w2 nW) :=
  bad (cfConnect_only nW), ((.int 1), (ob 3), (.at 0 []), (tx "a"), (tx ""), (.at 0 []), (ob 3)), { tape := [ok (.int 0), ok (ob 1), ok (tx ""), ok (.int 1), ok (ob 4), ok (tx ""), ok (tx ""), ok (.at 0 []), ok (.int 0), ok (tx "")] }

theorem cfConnect_wrong3 : Refuted (cfConnect_only nW) (cfConnect_w3 nW) :=
  bad (cfConnect_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (tx "")), { tape := [ok (.at 0 []), ok (ob 2), ok (.int 1), err "ValueError" 2] }

theorem cfConnect_wrong4 : Refuted (cfConnect_only nW) (cfConnect_w4 nW) :=
  bad (cfConnect_only nW), ((ob 3), (ob 0), (ob 1), (.int 0), (tx "a"), (.int 0), (.at 0 [])), { tape := [ok (.int 0), ok (ob 3), ok (ob 2), ok (.int 1), ok (.int 0), err "KeyboardInterrupt" 2] }

theorem cfCheck_wrong1 : Refuted (cfCheck_only nW 60) (cfCheck_w1 nW 60) :=
  bad (cfCheck_only nW 60), (ob 5), { tape := [ok (.int 1), ok (ob 3), yes, ok (ob 5), ok (ob 5), ok (.int 0), ok (ob 3), item (tx ""), ok (tupV [(tx ""), (ob 0)]), err "OSError" 2] }

theorem cfCheck_wrong2 : Refuted (cfCheck_only nW 60) (cfCheck_w2 nW 60) :=
  bad (cfCheck_only nW 60), (.at 0 []), { tape := [ok (.at 0 []), ok (tx ""), yes, ok (.at 0 []), ok (.int 1), ok (.int 0), ok (tx "a"), item (tx "a"), ok (tupV [(ob 1), (tx "")]), yes, ok (.at 0 []), err "OSError" 2] }

theorem cfCheck_wrong3 : Refuted (cfCheck_only nW 60) (cfCheck_w3 nW 60) :=
  bad (cfCheck_only nW 60), (.int 1), { tape := [ok (.int 1), ok (.int 1), no, ok (tx ""), ok (.at 0 []), ok (ob 4), ok (ob 3), ok (tx ""), ok (ob 1), ok (.int 1), ok (tx ""), no] }

theorem cfCheck_wrong4 : Refuted (cfCheck_only nW 60) (cfCheck_w4 nW 60) :=
  bad (cfCheck_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), no, ok (.int 0), ok (ob 4), err "ValueError" 0] }

theorem cfClear_wrong1 : Refuted (cfClear_only nW 60) (cfClear_w1 nW 60) :=
  bad (cfClear_only nW 60), (ob 5), { tape := [ok (.int 1), ok (tx "a"), ok (.at 0 []), no, ok (.at 0 []), ok (.int 1), err "ValueError" 0] }

theorem cfClear_wrong2 : Refuted (cfClear_only nW 60) (cfClear_w2 nW 60) :=
  bad (cfClear_only nW 60), (tx "a"), { tape := [ok (ob 4), ok (.at 0 []), ok (ob 3), item (tx "a"), err "ValueError" 1] }

theorem cfClear_wrong3 : Refuted (cfClear_only nW 60) (cfClear_w3 nW 60) :=
  bad (cfClear_only nW 60), (ob 1), { tape := [ok (ob 0), ok (.int 0), ok (ob 4), no, err "KeyboardInterrupt" 2] }

theorem dtOpen_wrong1 : Refuted (dtOpen_only nW) (dtOpen_w1 nW) :=
  bad (dtOpen_only nW), ((.int 0), (ob 1)), { tape := [ok (ob 5), ok (.int 1), ok (tupV [(ob 2), (.int 0)]), ok (.at 0 []), ok (tupV [(tx "a"), (tx "a")]), ok (tx ""), ok (ob 3), ok (.int 1), ok (tx ""), err "OSError" 2] }

theorem dtOpen_wrong2 : Refuted (dtOpen_only nW) (dtOpen_w2 nW) :=
  bad (dtOpen_only nW), ((.int 1), (ob 3)), { tape := [ok (.int 1), ok (.at 0 []), err "KeyboardInterrupt" 0] }

theorem dtOpen_wrong3 : Refuted (dtOpen_only nW) (dtOpen_w3 nW) :=
  bad (dtOpen_only nW), ((ob 4), (ob 1)), { tape := [ok (ob 5), ok (.int 0), ok (tupV [(ob 3), (.int 0)]), ok (.at 0 []), ok (tupV [(.at 0 []), (ob 5)]), ok (tx ""), ok (.int 1), ok (.at 0 []), ok (tx ""), err "ValueError" 0] }

theorem dtOpen_wrong4 : Refuted (dtOpen_only nW) (dtOpen_w4 nW) :=
  bad (dtOpen_only nW), ((ob 5), (ob 1)), { tape := [ok (.int 0), ok (ob 5), ok (tupV [(ob 2), (ob 3)]), ok (tx "a"), ok (tupV [(ob 3), (ob 5)]), ok (.int 1)] }

theorem rqUrl2path_wrong1 : Refuted (rqUrl2path_only nW) (rqUrl2path_w1 nW) :=
  bad (rqUrl2path_only nW), ((.int 1), (some (.int 1)), none), { tape := [ok (ob 5), ok (.at 0 []), ok (tupV [(.at 0 []), (ob 3), (ob 1)]), yes] }

theorem rqUrl2path_wrong2 : Refuted (rqUrl2path_only nW) (rqUrl2path_w2 nW) :=
  bad (rqUrl2path_only nW), ((.int 1), (some (tx "")), none), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tupV [(.at 0 []), (.at 0 [])])] }

theorem rqUrl2path_wrong3 : Refuted (rqUrl2path_only nW) (rqUrl2path_w3 nW) :=
  bad (rqUrl2path_only nW), ((ob 3), (some (ob 5)), none), { tape := [yes, ok (tx "a"), ok (.int 1), ok (tupV [(ob 1), (ob 3), (ob 4)]), no, yes, ok (ob 2), no, err "ValueError" 0] }

theorem rqUrl2path_wrong4 : Refuted (rqUrl2path_only nW) (rqUrl2path_w4 nW) :=
  bad (rqUrl2path_only nW), ((.int 1), (some (tx "")), none), { tape := [ok (tx "a"), ok (ob 5), ok (ob 3), ok (tupV [(.at 0 []), (.at 0 [])])] }

theorem rqPath2url_wrong1 : Refuted (rqPath2url_only nW) (rqPath2url_w1 nW) :=
  bad (rqPath2url_only nW), ((ob 2), (some (.at 0 []))), { tape := [no, ok (ob 0), ok (ob 3), ok (ob 4), ok (tupV [(.int 0), (ob 2), (ob 1)]), yes, err "OSError" 0] }

theorem rqPath2url_wrong2 : Refuted (rqPath2url_only nW) (rqPath2url_w2 nW) :=
  bad (rqPath2url_only nW), ((ob 4), (some (ob 0))), { tape := [no, ok (.int 0), ok (tx "a"), err "KeyboardInterrupt" 1] }

theorem rqPath2url_wrong3 : Refuted (rqPath2url_only nW) (rqPath2url_w3 nW) :=
  bad (rqPath2url_only nW), ((.int 1), none), { tape := [no, ok (tx "a"), ok (.int 0), ok (ob 1), ok (tupV [(ob 4), (.at 0 []), (tx "a")]), no, ok (tx "a"), err "OSError" 2] }

theorem rqPath2url_wrong4 : Refuted (rqPath2url_only nW) (rqPath2url_w4 nW) :=
  bad (rqPath2url_only nW), ((.int 1), (some (tx ""))), { tape := [yes, err "ValueError" 2] }

theorem rqLocalhost_wrong1 : Refuted (rqLocalhost_only nW) (rqLocalhost_w1 nW) :=
  bad (rqLocalhost_only nW), (), { tape := [ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (tx "a")] }

theorem rqLocalhost_wrong2 : Refuted (rqLocalhost_only nW) (rqLocalhost_w2 nW) :=
  bad (rqLocalhost_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem rqLocalhost_wrong3 : Refuted (rqLocalhost_only nW) (rqLocalhost_w3 nW) :=
  bad (rqLocalhost_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem rqThishost_wrong1 : Refuted (rqThishost_only nW) (rqThishost_w1 nW) :=
  bad (rqThishost_only nW), (), { tape := [ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (tx "a"), err "ValueError" 1] }

theorem rqThishost_wrong2 : Refuted (rqThishost_only nW) (rqThishost_w2 nW) :=
  bad (rqThishost_only nW), (), { tape := [ok (.at 0 []), err "OSError" 2] }

theorem rqThishost_wrong3 : Refuted (rqThishost_only nW) (rqThishost_w3 nW) :=
  bad (rqThishost_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem rqFtperrors_wrong1 : Refuted (rqFtperrors_only nW) (rqFtperrors_w1 nW) :=
  bad (rqFtperrors_only nW), (), { tape := [ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (tx "a"), ok (ob 5)] }

theorem rqFtperrors_wrong2 : Refuted (rqFtperrors_only nW) (rqFtperrors_w2 nW) :=
  bad (rqFtperrors_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem rqFtperrors_wrong3 : Refuted (rqFtperrors_only nW) (rqFtperrors_w3 nW) :=
  bad (rqFtperrors_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem rqNoheaders_wrong1 : Refuted (rqNoheaders_only nW) (rqNoheaders_w1 nW) :=
  bad (rqNoheaders_only nW), (), { tape := [ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (tx "a")] }

theorem rqNoheaders_wrong2 : Refuted (rqNoheaders_only nW) (rqNoheaders_w2 nW) :=
  bad (rqNoheaders_only nW), (), { tape := [ok (.at 0 []), ok (tx "a"), ok (.int 0), ok (tx "a")] }

theorem rqNoheaders_wrong3 : Refuted (rqNoheaders_only nW) (rqNoheaders_w3 nW) :=
  bad (rqNoheaders_only nW), (), { tape := [ok (.int 0), ok (tx "")] }

theorem fwInit_wrong1 : Refuted (fwInit_only nW) (fwInit_w1 nW) :=
  bad (fwInit_only nW), ((ob 0), (ob 1), (ob 5), (ob 2), (tx ""), (.int 1), none, (some (.int 1))), { tape := [ok (tx ""), ok (.int 1), ok (.int 1), ok (ob 2), ok (ob 1), ok (.int 1), ok (.int 1), ok (ob 0), err "OSError" 1, ok (tx "")] }

theorem fwInit_wrong2 : Refuted (fwInit_only nW) (fwInit_w2 nW) :=
  bad (fwInit_only nW), ((ob 3), (ob 1), (.int 1), (ob 5), (.int 1), (ob 1), (some (.at 0 [])), (some (ob 2))), { tape := [ok (tx ""), ok (ob 0), ok (tx ""), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 1), err "ValueError" 2] }

theorem fwInit_wrong3 : Refuted (fwInit_only nW) (fwInit_w3 nW) :=
  bad (fwInit_only nW), ((.int 1), (ob 3), (tx "a"), (ob 4), (.int 1), (tx "a"), (some (ob 3)), none), { tape := [ok (.at 0 []), ok (ob 2), ok (.int 1), err "ValueError" 2] }
end PyLean.CoreLibs.NetMod
