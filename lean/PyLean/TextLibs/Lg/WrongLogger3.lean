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

/-- `LoggerAdapter.isEnabledFor`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLoggerAdapter_isEnabledFor_wrong1 : Refuted (viaLogger_only lW "_.isEnabledFor(_)") (viaLogger (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) "_.isEnabledFor(_)") :=
  bad (viaLogger_only lW "_.isEnabledFor(_)"), (ob 3, [ob 5]), { tape := [ok (ob 3), ok (ob 2)] }

/-- `LoggerAdapter.isEnabledFor`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLoggerAdapter_isEnabledFor_wrong2 : Refuted (viaLogger_only lW "_.isEnabledFor(_)") (viaLogger (turn "_.isEnabledFor(_)" lW) "_.isEnabledFor(_)") :=
  bad (viaLogger_only lW "_.isEnabledFor(_)"), (ob 3, [ob 5]), { tape := [ok (ob 3), ok (ob 2)] }

/-- `LoggerAdapter.isEnabledFor`: without `_.isEnabledFor(_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_isEnabledFor_wrong3 : Refuted (viaLogger_only lW "_.isEnabledFor(_)") (viaLogger (skip "_.isEnabledFor(_)" lW) "_.isEnabledFor(_)") :=
  bad (viaLogger_only lW "_.isEnabledFor(_)"), (ob 3, [ob 5]), { tape := [ok (ob 3), ok (ob 2)] }

/-- `LoggerAdapter.isEnabledFor`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_isEnabledFor_wrong4 : Refuted (viaLogger_only lW "_.isEnabledFor(_)") (viaLogger (swap "logger" "other" lW) "_.isEnabledFor(_)") :=
  bad (viaLogger_only lW "_.isEnabledFor(_)"), (ob 1, [ob 2]), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.setLevel`: the arguments of `_.setLevel(_)` the other way round -/
theorem lgLoggerAdapter_setLevel_wrong1 : Refuted (adaptSetLevel_only lW) (adaptSetLevel (turn "_.setLevel(_)" lW)) :=
  bad (adaptSetLevel_only lW), (ob 0, ob 3), { tape := [ok (ob 2), ok (ob 1)] }

/-- `LoggerAdapter.setLevel`: without `_.setLevel(_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_setLevel_wrong2 : Refuted (adaptSetLevel_only lW) (adaptSetLevel (skip "_.setLevel(_)" lW)) :=
  bad (adaptSetLevel_only lW), (ob 4, ob 4), { tape := [ok (ob 4), ok (ob 1)] }

/-- `LoggerAdapter.setLevel`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_setLevel_wrong3 : Refuted (adaptSetLevel_only lW) (adaptSetLevel (swap "logger" "other" lW)) :=
  bad (adaptSetLevel_only lW), (ob 2, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.setLevel`: all of it twice -/
theorem lgLoggerAdapter_setLevel_wrong4 : Refuted (adaptSetLevel_only lW) (fun a => again (adaptSetLevel lW a)) :=
  bad (adaptSetLevel_only lW), (ob 4, ob 4), { tape := [ok (ob 4), ok (ob 1)] }

/-- `LoggerAdapter.getEffectiveLevel`: `_.getLevel()` in place of `_.getEffectiveLevel()` -/
theorem lgLoggerAdapter_getEffectiveLevel_wrong1 : Refuted (viaLogger_only lW "_.getEffectiveLevel()") (viaLogger (swap "_.getEffectiveLevel()" "_.getLevel()" lW) "_.getEffectiveLevel()") :=
  bad (viaLogger_only lW "_.getEffectiveLevel()"), (ob 4, []), { tape := [ok (ob 3), ok (ob 0)] }

/-- `LoggerAdapter.getEffectiveLevel`: without `_.getEffectiveLevel()`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_getEffectiveLevel_wrong2 : Refuted (viaLogger_only lW "_.getEffectiveLevel()") (viaLogger (skip "_.getEffectiveLevel()" lW) "_.getEffectiveLevel()") :=
  bad (viaLogger_only lW "_.getEffectiveLevel()"), (ob 4, []), { tape := [ok (ob 3), ok (ob 0)] }

/-- `LoggerAdapter.getEffectiveLevel`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_getEffectiveLevel_wrong3 : Refuted (viaLogger_only lW "_.getEffectiveLevel()") (viaLogger (swap "logger" "other" lW) "_.getEffectiveLevel()") :=
  bad (viaLogger_only lW "_.getEffectiveLevel()"), (ob 1, []), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.getEffectiveLevel`: all of it twice -/
theorem lgLoggerAdapter_getEffectiveLevel_wrong4 : Refuted (viaLogger_only lW "_.getEffectiveLevel()") (fun a => again (viaLogger lW "_.getEffectiveLevel()" a)) :=
  bad (viaLogger_only lW "_.getEffectiveLevel()"), (ob 4, []), { tape := [ok (ob 3), ok (ob 0)] }

/-- `LoggerAdapter.hasHandlers`: `_.isEnabledFor()` in place of `_.hasHandlers()` -/
theorem lgLoggerAdapter_hasHandlers_wrong1 : Refuted (viaLogger_only lW "_.hasHandlers()") (viaLogger (swap "_.hasHandlers()" "_.isEnabledFor()" lW) "_.hasHandlers()") :=
  bad (viaLogger_only lW "_.hasHandlers()"), (ob 0, []), { tape := [ok (ob 3), ok (ob 1)] }

/-- `LoggerAdapter.hasHandlers`: without `_.hasHandlers()`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_hasHandlers_wrong2 : Refuted (viaLogger_only lW "_.hasHandlers()") (viaLogger (skip "_.hasHandlers()" lW) "_.hasHandlers()") :=
  bad (viaLogger_only lW "_.hasHandlers()"), (ob 0, []), { tape := [ok (ob 3), ok (ob 1)] }

/-- `LoggerAdapter.hasHandlers`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_hasHandlers_wrong3 : Refuted (viaLogger_only lW "_.hasHandlers()") (viaLogger (swap "logger" "other" lW) "_.hasHandlers()") :=
  bad (viaLogger_only lW "_.hasHandlers()"), (ob 5, []), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.hasHandlers`: all of it twice -/
theorem lgLoggerAdapter_hasHandlers_wrong4 : Refuted (viaLogger_only lW "_.hasHandlers()") (fun a => again (viaLogger lW "_.hasHandlers()" a)) :=
  bad (viaLogger_only lW "_.hasHandlers()"), (ob 0, []), { tape := [ok (ob 3), ok (ob 1)] }

/-- `LoggerAdapter._log` that asks first whether the level is enabled -/
theorem lgLoggerAdapter__log_wrong1 : Refuted (adaptLow_only lW) (fun a => do adaptLog lW a; return none_) :=
  bad (adaptLow_only lW), (ob 3, ob 1, ob 0, ob 5, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter._log`: `_.log(_, _, _, **_)` in place of `_._log(_, _, _, **_)` -/
theorem lgLoggerAdapter__log_wrong2 : Refuted (adaptLow_only lW) (adaptLow (swap "_._log(_, _, _, **_)" "_.log(_, _, _, **_)" lW)) :=
  bad (adaptLow_only lW), (ob 4, ob 5, ob 4, ob 5, ob 3), { tape := [ok (ob 4), ok (ob 3)] }

/-- `LoggerAdapter._log`: the arguments of `_._log(_, _, _, **_)` the other way round -/
theorem lgLoggerAdapter__log_wrong3 : Refuted (adaptLow_only lW) (adaptLow (turn "_._log(_, _, _, **_)" lW)) :=
  bad (adaptLow_only lW), (ob 4, ob 5, ob 4, ob 5, ob 3), { tape := [ok (ob 4), ok (ob 3)] }

/-- `LoggerAdapter._log`: without `_._log(_, _, _, **_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter__log_wrong4 : Refuted (adaptLow_only lW) (adaptLow (skip "_._log(_, _, _, **_)" lW)) :=
  bad (adaptLow_only lW), (ob 4, ob 5, ob 4, ob 5, ob 3), { tape := [ok (ob 4), ok (ob 3)] }

/-- `LoggerAdapter.manager:1991`: `manager` in place of `logger` -/
theorem lgLoggerAdapter_manager_1991_wrong1 : Refuted (loggerAttr_only lW "manager") (loggerAttr (swap "logger" "manager" lW) "manager") :=
  bad (loggerAttr_only lW "manager"), (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.manager:1991`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_manager_1991_wrong2 : Refuted (loggerAttr_only lW "manager") (loggerAttr (swap "logger" "other" lW) "manager") :=
  bad (loggerAttr_only lW "manager"), (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.manager:1991`: all of it twice -/
theorem lgLoggerAdapter_manager_1991_wrong3 : Refuted (loggerAttr_only lW "manager") (fun a => again (loggerAttr lW "manager" a)) :=
  bad (loggerAttr_only lW "manager"), (ob 1), { tape := [ok (ob 1), ok (ob 2)] }

/-- `LoggerAdapter.manager:1991`: None in place of the value -/
theorem lgLoggerAdapter_manager_1991_wrong4 : Refuted (loggerAttr_only lW "manager") (fun a => forget (loggerAttr lW "manager" a)) :=
  bad (loggerAttr_only lW "manager"), (ob 1), { tape := [ok (ob 1), ok (ob 2)] }

/-- `LoggerAdapter.manager:1995`: `manager` is not set -/
theorem lgLoggerAdapter_manager_1995_wrong1 : Refuted (adaptSetManager_only lW) (adaptSetManager (skip "manager" lW)) :=
  bad (adaptSetManager_only lW), (ob 2, ob 0), { tape := [ok (ob 0), ok (ob 5)] }

/-- `LoggerAdapter.manager:1995`: `other` is set in place of `manager` -/
theorem lgLoggerAdapter_manager_1995_wrong2 : Refuted (adaptSetManager_only lW) (adaptSetManager (swap "manager" "other" lW)) :=
  bad (adaptSetManager_only lW), (ob 2, ob 0), { tape := [ok (ob 0), ok (ob 5)] }

/-- `LoggerAdapter.manager:1995`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_manager_1995_wrong3 : Refuted (adaptSetManager_only lW) (adaptSetManager (swap "logger" "other" lW)) :=
  bad (adaptSetManager_only lW), (ob 3, ob 4), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.manager:1995`: all of it twice -/
theorem lgLoggerAdapter_manager_1995_wrong4 : Refuted (adaptSetManager_only lW) (fun a => again (adaptSetManager lW a)) :=
  bad (adaptSetManager_only lW), (ob 2, ob 0), { tape := [ok (ob 0), ok (ob 5)] }

/-- `LoggerAdapter.name`: `name` in place of `logger` -/
theorem lgLoggerAdapter_name_wrong1 : Refuted (loggerAttr_only lW "name") (loggerAttr (swap "logger" "name" lW) "name") :=
  bad (loggerAttr_only lW "name"), (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.name`: the attribute `other` in place of `logger` -/
theorem lgLoggerAdapter_name_wrong2 : Refuted (loggerAttr_only lW "name") (loggerAttr (swap "logger" "other" lW) "name") :=
  bad (loggerAttr_only lW "name"), (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.name`: all of it twice -/
theorem lgLoggerAdapter_name_wrong3 : Refuted (loggerAttr_only lW "name") (fun a => again (loggerAttr lW "name" a)) :=
  bad (loggerAttr_only lW "name"), (ob 0), { tape := [ok (ob 5), ok (ob 1)] }

/-- `LoggerAdapter.name`: None in place of the value -/
theorem lgLoggerAdapter_name_wrong4 : Refuted (loggerAttr_only lW "name") (fun a => forget (loggerAttr lW "name" a)) :=
  bad (loggerAttr_only lW "name"), (ob 0), { tape := [ok (ob 5), ok (ob 1)] }

/-- `LoggerAdapter.__repr__` is not `loggerRepr`. -/
theorem lgLoggerAdapter___repr___wrong1 : Refuted (adapterRepr_only lW) (loggerRepr lW) :=
  bad (adapterRepr_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.__repr__`: `_.getLevel()` in place of `_.getEffectiveLevel()` -/
theorem lgLoggerAdapter___repr___wrong2 : Refuted (adapterRepr_only lW) (adapterRepr (swap "_.getEffectiveLevel()" "_.getLevel()" lW)) :=
  bad (adapterRepr_only lW), (ob 0), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.__repr__`: without `_.getEffectiveLevel()`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter___repr___wrong3 : Refuted (adapterRepr_only lW) (adapterRepr (skip "_.getEffectiveLevel()" lW)) :=
  bad (adapterRepr_only lW), (ob 0), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.__repr__`: `__class__` in place of `logger` -/
theorem lgLoggerAdapter___repr___wrong4 : Refuted (adapterRepr_only lW) (adapterRepr (swap "logger" "__class__" lW)) :=
  bad (adapterRepr_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

end PyLean.TextLibs.Lg
