import PyLean.TextLibs.Lg.WrongDefs
import PyLean.TextLibs.Lg.FmtSpec
import PyLean.TextLibs.Lg.HandSpec
import PyLean.TextLibs.Lg.LoggerSpec
import PyLean.TextLibs.Lg.ConfSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/__init__.py that it is named after. -/

namespace PyLean.TextLibs.Lg
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `basicConfig` is not `configFirst`. -/
theorem lgbasicConfig_wrong1 : Refuted (basicConfig_only lW 200) (configFirst lW 200) :=
  bad (basicConfig_only lW 200), (ob 4), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }, ok (ob 2)] }

/-- `basicConfig` is not `configAdds`. -/
theorem lgbasicConfig_wrong2 : Refuted (basicConfig_only lW 200) (configAdds lW 200) :=
  bad (basicConfig_only lW 200), (ob 4), { tape := [ok (ob 4), ok (none_), ok (ob 4), ok (none_), { raise := some (errV "OSError" 1) }, ok (ob 0)] }

/-- `basicConfig`: the answer of `_ in _` the other way round -/
theorem lgbasicConfig_wrong3 : Refuted (basicConfig_only lW 200) (basicConfig (deny "_ in _" lW) 200) :=
  bad (basicConfig_only lW 200), (ob 3), { tape := [ok (ob 5), ok (none_), ok (none_), ok (none_), ok (ob 2), is 0, ok (ob 5), yes, ok (ob 5)] }

/-- `basicConfig`: `_.flush()` in place of `_.close()` -/
theorem lgbasicConfig_wrong4 : Refuted (basicConfig_only lW 200) (basicConfig (swap "_.close()" "_.flush()" lW) 200) :=
  bad (basicConfig_only lW 200), (ob 3), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 0), yes, ok (ob 1), ok (ob 2), ok (ob 0), { o := ob 3, stop := false }, ok (ob 0), ok (ob 4), { stop := true }, ok (ob 1), is 1, ok (ob 0)] }

/-- `getLogger`: the answer of `isinstance(_, str)` the other way round -/
theorem lggetLogger_wrong1 : Refuted (getLogger_only lW) (getLogger (deny "isinstance(_, str)" lW)) :=
  bad (getLogger_only lW), (some (ob 1)), { tape := [yes, yes, { raise := some (errV "OSError" 1) }] }

/-- `getLogger`: `_ != _` in place of `_ == _` -/
theorem lggetLogger_wrong2 : Refuted (getLogger_only lW) (getLogger (swap "_ == _" "_ != _" lW)) :=
  bad (getLogger_only lW), (some (ob 1)), { tape := [yes, yes, ok (ob 2), yes] }

/-- `getLogger`: the arguments of `_.getLogger(_)` the other way round -/
theorem lggetLogger_wrong3 : Refuted (getLogger_only lW) (getLogger (turn "_.getLogger(_)" lW)) :=
  bad (getLogger_only lW), (some (ob 2)), { tape := [yes, no, ok (ob 4), ok (ob 3)] }

/-- `getLogger`: without `isinstance(_, str)`, as if it gave None, no or 0 -/
theorem lggetLogger_wrong4 : Refuted (getLogger_only lW) (getLogger (skip "isinstance(_, str)" lW)) :=
  bad (getLogger_only lW), (some (ob 1)), { tape := [yes, { raise := some (errV "OSError" 2) }] }

/-- `critical` is not `rootLog "_.error(_, *_, **_)"`. -/
theorem lgcritical_wrong1 : Refuted (rootLog_only lW "_.critical(_, *_, **_)") (rootLog lW "_.error(_, *_, **_)") :=
  bad (rootLog_only lW "_.critical(_, *_, **_)"), (ob 5, ob 3, ob 0), { tape := [ok (ob 5), is 5, ok (ob 2)] }

/-- `critical` is not `modFatal`. -/
theorem lgcritical_wrong2 : Refuted (rootLog_only lW "_.critical(_, *_, **_)") (modFatal lW) :=
  bad (rootLog_only lW "_.critical(_, *_, **_)"), (ob 4, ob 3, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `critical`: the arguments of `_.critical(_, *_, **_)` the other way round -/
theorem lgcritical_wrong3 : Refuted (rootLog_only lW "_.critical(_, *_, **_)") (rootLog (turn "_.critical(_, *_, **_)" lW) "_.critical(_, *_, **_)") :=
  bad (rootLog_only lW "_.critical(_, *_, **_)"), (ob 5, ob 3, ob 0), { tape := [ok (ob 5), is 5, ok (ob 2)] }

/-- `critical`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgcritical_wrong4 : Refuted (rootLog_only lW "_.critical(_, *_, **_)") (rootLog (skip "len(_)" lW) "_.critical(_, *_, **_)") :=
  bad (rootLog_only lW "_.critical(_, *_, **_)"), (ob 0, ob 2, ob 0), { tape := [ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `fatal` is not `rootLog "_.critical(_, *_, **_)"`. -/
theorem lgfatal_wrong1 : Refuted (modFatal_only lW) (rootLog lW "_.critical(_, *_, **_)") :=
  bad (modFatal_only lW), (ob 0, ob 1, ob 1), { tape := [ok (ob 5)] }

/-- `fatal`: the arguments of `critical(_, *_, **_)` the other way round -/
theorem lgfatal_wrong2 : Refuted (modFatal_only lW) (modFatal (turn "critical(_, *_, **_)" lW)) :=
  bad (modFatal_only lW), (ob 0, ob 1, ob 1), { tape := [ok (ob 5)] }

/-- `fatal`: without `critical(_, *_, **_)`, as if it gave None, no or 0 -/
theorem lgfatal_wrong3 : Refuted (modFatal_only lW) (modFatal (skip "critical(_, *_, **_)" lW)) :=
  bad (modFatal_only lW), (ob 0, ob 1, ob 1), { tape := [ok (ob 5)] }

/-- `fatal`: all of it twice -/
theorem lgfatal_wrong4 : Refuted (modFatal_only lW) (fun a => again (modFatal lW a)) :=
  bad (modFatal_only lW), (ob 0, ob 1, ob 1), { tape := [ok (ob 5)] }

/-- `error` is not `rootLog "_.critical(_, *_, **_)"`. -/
theorem lgerror_wrong1 : Refuted (rootLog_only lW "_.error(_, *_, **_)") (rootLog lW "_.critical(_, *_, **_)") :=
  bad (rootLog_only lW "_.error(_, *_, **_)"), (ob 4, ob 0, ob 3), { tape := [ok (ob 1), is 2, ok (ob 2)] }

/-- `error`: the arguments of `_.error(_, *_, **_)` the other way round -/
theorem lgerror_wrong2 : Refuted (rootLog_only lW "_.error(_, *_, **_)") (rootLog (turn "_.error(_, *_, **_)" lW) "_.error(_, *_, **_)") :=
  bad (rootLog_only lW "_.error(_, *_, **_)"), (ob 4, ob 0, ob 3), { tape := [ok (ob 1), is 2, ok (ob 2)] }

/-- `error`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgerror_wrong3 : Refuted (rootLog_only lW "_.error(_, *_, **_)") (rootLog (skip "len(_)" lW) "_.error(_, *_, **_)") :=
  bad (rootLog_only lW "_.error(_, *_, **_)"), (ob 3, ob 1, ob 1), { tape := [ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `error`: the attribute `other` in place of `handlers` -/
theorem lgerror_wrong4 : Refuted (rootLog_only lW "_.error(_, *_, **_)") (rootLog (swap "handlers" "other" lW) "_.error(_, *_, **_)") :=
  bad (rootLog_only lW "_.error(_, *_, **_)"), (ob 3, ob 4, ob 2), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `exception`: the arguments of `error(_, *_, exc_info=_, **_)` the other way round -/
theorem lgexception_wrong1 : Refuted (modException_only lW) (modException (turn "error(_, *_, exc_info=_, **_)" lW)) :=
  bad (modException_only lW), (ob 3, ob 3, ob 2, some (none_)), { tape := [ok (ob 0)] }

/-- `exception`: without `error(_, *_, exc_info=_, **_)`, as if it gave None, no or 0 -/
theorem lgexception_wrong2 : Refuted (modException_only lW) (modException (skip "error(_, *_, exc_info=_, **_)" lW)) :=
  bad (modException_only lW), (ob 3, ob 3, ob 2, some (none_)), { tape := [ok (ob 0)] }

/-- `exception`: all of it twice -/
theorem lgexception_wrong3 : Refuted (modException_only lW) (fun a => again (modException lW a)) :=
  bad (modException_only lW), (ob 3, ob 3, ob 2, some (none_)), { tape := [ok (ob 0)] }

/-- `exception`: a value in place of each exception -/
theorem lgexception_wrong4 : Refuted (modException_only lW) (fun a => mute () (modException lW a)) :=
  bad (modException_only lW), (ob 2, ob 4, ob 0, some (none_)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `warning` is not `modWarn`. -/
theorem lgwarning_wrong1 : Refuted (rootLog_only lW "_.warning(_, *_, **_)") (modWarn lW) :=
  bad (rootLog_only lW "_.warning(_, *_, **_)"), (ob 2, ob 3, ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `warning` is not `rootLog "_.info(_, *_, **_)"`. -/
theorem lgwarning_wrong2 : Refuted (rootLog_only lW "_.warning(_, *_, **_)") (rootLog lW "_.info(_, *_, **_)") :=
  bad (rootLog_only lW "_.warning(_, *_, **_)"), (ob 3, ob 4, ob 4), { tape := [ok (ob 2), is 1, ok (ob 2)] }

/-- `warning`: the arguments of `_.warning(_, *_, **_)` the other way round -/
theorem lgwarning_wrong3 : Refuted (rootLog_only lW "_.warning(_, *_, **_)") (rootLog (turn "_.warning(_, *_, **_)" lW) "_.warning(_, *_, **_)") :=
  bad (rootLog_only lW "_.warning(_, *_, **_)"), (ob 3, ob 4, ob 4), { tape := [ok (ob 2), is 1, ok (ob 2)] }

/-- `warning`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgwarning_wrong4 : Refuted (rootLog_only lW "_.warning(_, *_, **_)") (rootLog (skip "len(_)" lW) "_.warning(_, *_, **_)") :=
  bad (rootLog_only lW "_.warning(_, *_, **_)"), (ob 0, ob 5, ob 5), { tape := [ok (ob 2), { raise := some (errV "OSError" 0) }] }

/-- `warn`: the arguments of `_.warn(_, _, _)` the other way round -/
theorem lgwarn_wrong1 : Refuted (modWarn_only lW) (modWarn (turn "_.warn(_, _, _)" lW)) :=
  bad (modWarn_only lW), (ob 5, ob 5, ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `warn`: without `_.warn(_, _, _)`, as if it gave None, no or 0 -/
theorem lgwarn_wrong2 : Refuted (modWarn_only lW) (modWarn (skip "_.warn(_, _, _)" lW)) :=
  bad (modWarn_only lW), (ob 5, ob 5, ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `warn`: the text 'x' in place of "The 'warn' function is deprecated, use 'warning' instead" -/
theorem lgwarn_wrong3 : Refuted (modWarn_only lW) (modWarn (text' "The 'warn' function is deprecated, use 'warning' instead" "x" lW)) :=
  bad (modWarn_only lW), (ob 5, ob 5, ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `warn`: all of it twice -/
theorem lgwarn_wrong4 : Refuted (modWarn_only lW) (fun a => again (modWarn lW a)) :=
  bad (modWarn_only lW), (ob 5, ob 0, ob 5), { tape := [ok (ob 0), ok (ob 5)] }

/-- `info` is not `rootLog "_.debug(_, *_, **_)"`. -/
theorem lginfo_wrong1 : Refuted (rootLog_only lW "_.info(_, *_, **_)") (rootLog lW "_.debug(_, *_, **_)") :=
  bad (rootLog_only lW "_.info(_, *_, **_)"), (ob 3, ob 2, ob 2), { tape := [ok (ob 5), is 2, ok (ob 1)] }

/-- `info`: the arguments of `_.info(_, *_, **_)` the other way round -/
theorem lginfo_wrong2 : Refuted (rootLog_only lW "_.info(_, *_, **_)") (rootLog (turn "_.info(_, *_, **_)" lW) "_.info(_, *_, **_)") :=
  bad (rootLog_only lW "_.info(_, *_, **_)"), (ob 3, ob 2, ob 2), { tape := [ok (ob 5), is 2, ok (ob 1)] }

/-- `info`: without `len(_)`, as if it gave None, no or 0 -/
theorem lginfo_wrong3 : Refuted (rootLog_only lW "_.info(_, *_, **_)") (rootLog (skip "len(_)" lW) "_.info(_, *_, **_)") :=
  bad (rootLog_only lW "_.info(_, *_, **_)"), (ob 2, ob 1, ob 2), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `info`: the attribute `other` in place of `handlers` -/
theorem lginfo_wrong4 : Refuted (rootLog_only lW "_.info(_, *_, **_)") (rootLog (swap "handlers" "other" lW) "_.info(_, *_, **_)") :=
  bad (rootLog_only lW "_.info(_, *_, **_)"), (ob 1, ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `debug` is not `rootLog "_.info(_, *_, **_)"`. -/
theorem lgdebug_wrong1 : Refuted (rootLog_only lW "_.debug(_, *_, **_)") (rootLog lW "_.info(_, *_, **_)") :=
  bad (rootLog_only lW "_.debug(_, *_, **_)"), (ob 0, ob 1, ob 3), { tape := [ok (ob 5), is 1, ok (ob 2)] }

/-- `debug`: the arguments of `_.debug(_, *_, **_)` the other way round -/
theorem lgdebug_wrong2 : Refuted (rootLog_only lW "_.debug(_, *_, **_)") (rootLog (turn "_.debug(_, *_, **_)" lW) "_.debug(_, *_, **_)") :=
  bad (rootLog_only lW "_.debug(_, *_, **_)"), (ob 0, ob 1, ob 3), { tape := [ok (ob 5), is 1, ok (ob 2)] }

/-- `debug`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgdebug_wrong3 : Refuted (rootLog_only lW "_.debug(_, *_, **_)") (rootLog (skip "len(_)" lW) "_.debug(_, *_, **_)") :=
  bad (rootLog_only lW "_.debug(_, *_, **_)"), (ob 0, ob 1, ob 3), { tape := [ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `debug`: the attribute `other` in place of `handlers` -/
theorem lgdebug_wrong4 : Refuted (rootLog_only lW "_.debug(_, *_, **_)") (rootLog (swap "handlers" "other" lW) "_.debug(_, *_, **_)") :=
  bad (rootLog_only lW "_.debug(_, *_, **_)"), (ob 0, ob 1, ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `log`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lglog_wrong1 : Refuted (modLog_only lW) (modLog (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW)) :=
  bad (modLog_only lW), (ob 5, ob 0, ob 3, ob 0), { tape := [ok (ob 0), is 2, ok (ob 4)] }

/-- `log`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lglog_wrong2 : Refuted (modLog_only lW) (modLog (turn "_.log(_, _, *_, **_)" lW)) :=
  bad (modLog_only lW), (ob 5, ob 0, ob 3, ob 0), { tape := [ok (ob 0), is 2, ok (ob 4)] }

/-- `log`: without `len(_)`, as if it gave None, no or 0 -/
theorem lglog_wrong3 : Refuted (modLog_only lW) (modLog (skip "len(_)" lW)) :=
  bad (modLog_only lW), (ob 2, ob 2, ob 4, ob 2), { tape := [ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `log`: the attribute `other` in place of `handlers` -/
theorem lglog_wrong4 : Refuted (modLog_only lW) (modLog (swap "handlers" "other" lW)) :=
  bad (modLog_only lW), (ob 3, ob 1, ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `disable`: `disable` is not set -/
theorem lgdisable_wrong1 : Refuted (disable_only lW) (disable (skip "disable" lW)) :=
  bad (disable_only lW), (some (.int 0)), { tape := [ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `disable`: without `_._clear_cache()`, as if it gave None, no or 0 -/
theorem lgdisable_wrong2 : Refuted (disable_only lW) (disable (skip "_._clear_cache()" lW)) :=
  bad (disable_only lW), (some (.int 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 1)] }

/-- `disable`: `other` is set in place of `disable` -/
theorem lgdisable_wrong3 : Refuted (disable_only lW) (disable (swap "disable" "other" lW)) :=
  bad (disable_only lW), (some (.int 0)), { tape := [ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `disable`: the attribute `other` in place of `manager` -/
theorem lgdisable_wrong4 : Refuted (disable_only lW) (disable (swap "manager" "other" lW)) :=
  bad (disable_only lW), (some (.int 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `_showwarning`: the arguments of `_.formatwarning(_, _, _, _, _)` the other way round -/
theorem lg_showwarning_wrong1 : Refuted (showWarning_only lW) (showWarning (turn "_.formatwarning(_, _, _, _, _)" lW)) :=
  bad (showWarning_only lW), ⟨ob 3, ob 2, ob 5, ob 4, some (none_), some (none_)⟩, { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `_showwarning`: without `_warnings_showwarning`, as if it gave None, no or 0 -/
theorem lg_showwarning_wrong2 : Refuted (showWarning_only lW) (showWarning (skip "_warnings_showwarning" lW)) :=
  bad (showWarning_only lW), ⟨ob 2, ob 5, ob 4, ob 1, some (ob 2), some (none_)⟩, { tape := [ok (none_)] }

/-- `_showwarning`: the attribute `other` in place of `handlers` -/
theorem lg_showwarning_wrong3 : Refuted (showWarning_only lW) (showWarning (swap "handlers" "other" lW)) :=
  bad (showWarning_only lW), ⟨ob 1, ob 3, ob 3, ob 1, some (none_), some (none_)⟩, { tape := [ok (ob 1), ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `_showwarning`: a value that is true is taken for a false one, and the other way round -/
theorem lg_showwarning_wrong4 : Refuted (showWarning_only lW) (showWarning (denyAll lW)) :=
  bad (showWarning_only lW), ⟨ob 4, ob 0, ob 5, ob 3, some (none_), some (none_)⟩, { tape := [ok (ob 5), ok (ob 5), ok (ob 0), no, { raise := some (errV "OSError" 0) }] }

/-- `captureWarnings` is not `captureTwice`. -/
theorem lgcaptureWarnings_wrong1 : Refuted (captureWarnings_only lW) (captureTwice lW) :=
  bad (captureWarnings_only lW), (ob 3), { tape := [yes, ok (ob 2)] }

/-- `captureWarnings`: `showwarning` is not set -/
theorem lgcaptureWarnings_wrong2 : Refuted (captureWarnings_only lW) (captureWarnings (skip "showwarning" lW)) :=
  bad (captureWarnings_only lW), (ob 5), { tape := [no, ok (ob 2), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `captureWarnings`: without `_warnings_showwarning`, as if it gave None, no or 0 -/
theorem lgcaptureWarnings_wrong3 : Refuted (captureWarnings_only lW) (captureWarnings (skip "_warnings_showwarning" lW)) :=
  bad (captureWarnings_only lW), (ob 3), { tape := [yes, ok (ob 2)] }

/-- `captureWarnings`: `other` is set in place of `showwarning` -/
theorem lgcaptureWarnings_wrong4 : Refuted (captureWarnings_only lW) (captureWarnings (swap "showwarning" "other" lW)) :=
  bad (captureWarnings_only lW), (ob 3), { tape := [yes, ok (none_), { raise := some (errV "OSError" 2) }] }

/-- `__getattr__`: the answer of `_ == _` the other way round -/
theorem lg__getattr___wrong1 : Refuted (moduleGetattr_only lW) (moduleGetattr (deny "_ == _" lW)) :=
  bad (moduleGetattr_only lW), (tx "x"), { tape := [] }

/-- `__getattr__`: `_ != _` in place of `_ == _` -/
theorem lg__getattr___wrong2 : Refuted (moduleGetattr_only lW) (moduleGetattr (swap "_ == _" "_ != _" lW)) :=
  bad (moduleGetattr_only lW), (tx "x"), { tape := [] }

/-- `__getattr__`: the arguments of `_deprecated(_, remove=_)` the other way round -/
theorem lg__getattr___wrong3 : Refuted (moduleGetattr_only lW) (moduleGetattr (turn "_deprecated(_, remove=_)" lW)) :=
  bad (moduleGetattr_only lW), (tx "__version__"), { tape := [ok (ob 4), ok (ob 2)] }

/-- `__getattr__`: without `from warnings import _deprecated`, as if it gave None, no or 0 -/
theorem lg__getattr___wrong4 : Refuted (moduleGetattr_only lW) (moduleGetattr (skip "from warnings import _deprecated" lW)) :=
  bad (moduleGetattr_only lW), (tx "__date__"), { tape := [{ raise := some (errV "OSError" 1) }] }

end PyLean.TextLibs.Lg
