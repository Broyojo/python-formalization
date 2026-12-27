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

/-- `StringTemplateStyle.usesTime` is not `percentTime`. -/
theorem lgStringTemplateStyle_usesTime_wrong1 : Refuted (dollarTime_only lW) (percentTime lW) :=
  bad (dollarTime_only lW), (ob 5), { tape := [ok (ob 2), is 0] }

/-- `StringTemplateStyle.usesTime`: `_.rfind(_)` in place of `_.find(_)` -/
theorem lgStringTemplateStyle_usesTime_wrong2 : Refuted (dollarTime_only lW) (dollarTime (swap "_.find(_)" "_.rfind(_)" lW)) :=
  bad (dollarTime_only lW), (ob 5), { tape := [ok (ob 2), is 0] }

/-- `StringTemplateStyle.usesTime`: without `_.find(_)`, as if it gave None, no or 0 -/
theorem lgStringTemplateStyle_usesTime_wrong3 : Refuted (dollarTime_only lW) (dollarTime (skip "_.find(_)" lW)) :=
  bad (dollarTime_only lW), (ob 5), { tape := [ok (ob 2), is 0] }

/-- `StringTemplateStyle.usesTime`: `asctime_search` in place of `_fmt` -/
theorem lgStringTemplateStyle_usesTime_wrong4 : Refuted (dollarTime_only lW) (dollarTime (swap "_fmt" "asctime_search" lW)) :=
  bad (dollarTime_only lW), (ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `StringTemplateStyle.validate`: the answer of `_ == _` the other way round -/
theorem lgStringTemplateStyle_validate_wrong1 : Refuted (dollarValidate_only lW 200) (dollarValidate (deny "_ == _" lW) 200) :=
  bad (dollarValidate_only lW 200), (ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 1), ok (ob 1), { o := ob 0, stop := false }, ok (ob 2), ok (ob 4), no, ok (ob 2), no, ok (ob 2), yes] }

/-- `StringTemplateStyle.validate`: `_ != _` in place of `_ == _` -/
theorem lgStringTemplateStyle_validate_wrong2 : Refuted (dollarValidate_only lW 200) (dollarValidate (swap "_ == _" "_ != _" lW) 200) :=
  bad (dollarValidate_only lW 200), (ob 1), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 3), { o := ob 3, stop := false }, ok (ob 0), ok (ob 1), no, ok (ob 3), no, ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `StringTemplateStyle.validate`: the arguments of `_.finditer(_)` the other way round -/
theorem lgStringTemplateStyle_validate_wrong3 : Refuted (dollarValidate_only lW 200) (dollarValidate (turn "_.finditer(_)" lW) 200) :=
  bad (dollarValidate_only lW 200), (ob 5), { tape := [ok (ob 3), ok (ob 2), { raise := some (errV "OSError" 0) }] }

/-- `StringTemplateStyle.validate`: without `Template.pattern`, as if it gave None, no or 0 -/
theorem lgStringTemplateStyle_validate_wrong4 : Refuted (dollarValidate_only lW 200) (dollarValidate (skip "Template.pattern" lW) 200) :=
  bad (dollarValidate_only lW 200), (ob 4), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `StringTemplateStyle._format` is not `braceFormat_`. -/
theorem lgStringTemplateStyle__format_wrong1 : Refuted (dollarFormat__only lW) (braceFormat_ lW) :=
  bad (dollarFormat__only lW), (ob 3, ob 1), { tape := [ok (ob 1), no, ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `StringTemplateStyle._format`: the arguments of `_ | _` the other way round -/
theorem lgStringTemplateStyle__format_wrong2 : Refuted (dollarFormat__only lW) (dollarFormat_ (turn "_ | _" lW)) :=
  bad (dollarFormat__only lW), (ob 3, ob 3), { tape := [ok (ob 1), yes, ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `StringTemplateStyle._format`: without `_ | _`, as if it gave None, no or 0 -/
theorem lgStringTemplateStyle__format_wrong3 : Refuted (dollarFormat__only lW) (dollarFormat_ (skip "_ | _" lW)) :=
  bad (dollarFormat__only lW), (ob 3, ob 3), { tape := [ok (ob 1), yes, ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `StringTemplateStyle._format`: `__dict__` in place of `_defaults` -/
theorem lgStringTemplateStyle__format_wrong4 : Refuted (dollarFormat__only lW) (dollarFormat_ (swap "_defaults" "__dict__" lW)) :=
  bad (dollarFormat__only lW), (ob 5, ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Formatter.__init__`: the answer of `_ in _` the other way round -/
theorem lgFormatter___init___wrong1 : Refuted (formatterInit_only lW) (formatterInit (deny "_ in _" lW)) :=
  bad (formatterInit_only lW), (ob 4, ⟨some (ob 2), some (none_), none, some (ob 0), some (ob 4)⟩), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `Formatter.__init__`: `_.values()` in place of `_.keys()` -/
theorem lgFormatter___init___wrong2 : Refuted (formatterInit_only lW) (formatterInit (swap "_.keys()" "_.values()" lW)) :=
  bad (formatterInit_only lW), (ob 4, ⟨some (ob 2), some (none_), none, some (ob 0), some (ob 4)⟩), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `Formatter.__init__`: `_style` is not set -/
theorem lgFormatter___init___wrong3 : Refuted (formatterInit_only lW) (formatterInit (skip "_style" lW)) :=
  bad (formatterInit_only lW), (ob 5, ⟨none, some (none_), some (ob 1), some (ob 1), none⟩), { tape := [yes, ok (ob 1), ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `Formatter.__init__`: the arguments of `_[_]` the other way round -/
theorem lgFormatter___init___wrong4 : Refuted (formatterInit_only lW) (formatterInit (turn "_[_]" lW)) :=
  bad (formatterInit_only lW), (ob 0, ⟨some (none_), some (ob 0), some (none_), some (none_), none⟩), { tape := [yes, { raise := some (errV "OSError" 0) }] }

/-- `Formatter.__repr__`: `__name__` in place of `__class__` -/
theorem lgFormatter___repr___wrong1 : Refuted (reprOf_only lW "_fmt") (reprOf (swap "__class__" "__name__" lW) "_fmt") :=
  bad (reprOf_only lW "_fmt"), (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Formatter.__repr__`: the attribute `other` in place of `__class__` -/
theorem lgFormatter___repr___wrong2 : Refuted (reprOf_only lW "_fmt") (reprOf (swap "__class__" "other" lW) "_fmt") :=
  bad (reprOf_only lW "_fmt"), (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Formatter.__repr__`: all of it twice -/
theorem lgFormatter___repr___wrong3 : Refuted (reprOf_only lW "_fmt") (fun a => again (reprOf lW "_fmt" a)) :=
  bad (reprOf_only lW "_fmt"), (ob 0), { tape := [ok (ob 4), ok (ob 1), { t := cs "" }, ok (ob 2), { t := cs "" }] }

/-- `Formatter.__repr__`: None in place of the value -/
theorem lgFormatter___repr___wrong4 : Refuted (reprOf_only lW "_fmt") (fun a => forget (reprOf lW "_fmt" a)) :=
  bad (reprOf_only lW "_fmt"), (ob 0), { tape := [ok (ob 4), ok (ob 1), { t := cs "" }, ok (ob 2), { t := cs "" }] }

/-- `Formatter.formatTime`: the arguments of `_.converter(_)` the other way round -/
theorem lgFormatter_formatTime_wrong1 : Refuted (formatTime_only lW) (formatTime (turn "_.converter(_)" lW)) :=
  bad (formatTime_only lW), (ob 2, ob 3, some (none_)), { tape := [ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `Formatter.formatTime`: without `_.converter(_)`, as if it gave None, no or 0 -/
theorem lgFormatter_formatTime_wrong2 : Refuted (formatTime_only lW) (formatTime (skip "_.converter(_)" lW)) :=
  bad (formatTime_only lW), (ob 2, ob 3, some (none_)), { tape := [ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `Formatter.formatTime`: `default_time_format` in place of `created` -/
theorem lgFormatter_formatTime_wrong3 : Refuted (formatTime_only lW) (formatTime (swap "created" "default_time_format" lW)) :=
  bad (formatTime_only lW), (ob 2, ob 3, some (none_)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Formatter.formatTime`: the attribute `other` in place of `created` -/
theorem lgFormatter_formatTime_wrong4 : Refuted (formatTime_only lW) (formatTime (swap "created" "other" lW)) :=
  bad (formatTime_only lW), (ob 2, ob 3, some (none_)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Formatter.formatException`: the answer of `_ == _` the other way round -/
theorem lgFormatter_formatException_wrong1 : Refuted (formatException_only lW) (formatException (deny "_ == _" lW)) :=
  bad (formatException_only lW), (ob 3, ob 1), { tape := [ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 4), ok (ob 1), no] }

/-- `Formatter.formatException`: `_.flush()` in place of `_.close()` -/
theorem lgFormatter_formatException_wrong2 : Refuted (formatException_only lW) (formatException (swap "_.close()" "_.flush()" lW)) :=
  bad (formatException_only lW), (ob 1, ob 0), { tape := [ok (ob 1), ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 3), ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `Formatter.formatException`: the arguments of `_[_]` the other way round -/
theorem lgFormatter_formatException_wrong3 : Refuted (formatException_only lW) (formatException (turn "_[_]" lW)) :=
  bad (formatException_only lW), (ob 5, ob 2), { tape := [ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `Formatter.formatException`: without `io.StringIO()`, as if it gave None, no or 0 -/
theorem lgFormatter_formatException_wrong4 : Refuted (formatException_only lW) (formatException (skip "io.StringIO()" lW)) :=
  bad (formatException_only lW), (ob 2, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Formatter.usesTime`: without `_.usesTime()`, as if it gave None, no or 0 -/
theorem lgFormatter_usesTime_wrong1 : Refuted (usesTime_only lW) (usesTime (skip "_.usesTime()" lW)) :=
  bad (usesTime_only lW), (ob 1), { tape := [ok (ob 2), ok (ob 3)] }

/-- `Formatter.usesTime`: the attribute `other` in place of `_style` -/
theorem lgFormatter_usesTime_wrong2 : Refuted (usesTime_only lW) (usesTime (swap "_style" "other" lW)) :=
  bad (usesTime_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Formatter.usesTime`: all of it twice -/
theorem lgFormatter_usesTime_wrong3 : Refuted (usesTime_only lW) (fun a => again (usesTime lW a)) :=
  bad (usesTime_only lW), (ob 1), { tape := [ok (ob 2), ok (ob 3)] }

/-- `Formatter.usesTime`: None in place of the value -/
theorem lgFormatter_usesTime_wrong4 : Refuted (usesTime_only lW) (fun a => forget (usesTime lW a)) :=
  bad (usesTime_only lW), (ob 1), { tape := [ok (ob 2), ok (ob 3)] }

/-- `Formatter.formatMessage`: the arguments of `_.format(_)` the other way round -/
theorem lgFormatter_formatMessage_wrong1 : Refuted (formatMessage_only lW) (formatMessage (turn "_.format(_)" lW)) :=
  bad (formatMessage_only lW), (ob 4, ob 5), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Formatter.formatMessage`: without `_.format(_)`, as if it gave None, no or 0 -/
theorem lgFormatter_formatMessage_wrong2 : Refuted (formatMessage_only lW) (formatMessage (skip "_.format(_)" lW)) :=
  bad (formatMessage_only lW), (ob 4, ob 5), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Formatter.formatMessage`: the attribute `other` in place of `_style` -/
theorem lgFormatter_formatMessage_wrong3 : Refuted (formatMessage_only lW) (formatMessage (swap "_style" "other" lW)) :=
  bad (formatMessage_only lW), (ob 2, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Formatter.formatMessage`: all of it twice -/
theorem lgFormatter_formatMessage_wrong4 : Refuted (formatMessage_only lW) (fun a => again (formatMessage lW a)) :=
  bad (formatMessage_only lW), (ob 4, ob 5), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Formatter.formatStack` is not `noStack`. -/
theorem lgFormatter_formatStack_wrong1 : Refuted (formatStack_only (U := St) (O := V)) (noStack lW) :=
  bad (formatStack_only (U := St) (O := V)), (ob 4, ob 0), { tape := [] }

/-- `Formatter.format` is not `formatFresh`. -/
theorem lgFormatter_format_wrong1 : Refuted (format_only lW) (formatFresh lW) :=
  bad (format_only lW), (ob 3, ob 0), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), no, ok (ob 1), ok (ob 5), yes, { raise := some (errV "OSError" 2) }] }

/-- `Formatter.format`: the answer of `_ != _` the other way round -/
theorem lgFormatter_format_wrong2 : Refuted (format_only lW) (format (deny "_ != _" lW)) :=
  bad (format_only lW), (ob 0, ob 2), { tape := [ok (ob 3), ok (ob 2), ok (ob 5), no, ok (ob 0), ok (ob 5), no, ok (ob 5), yes, ok (ob 1), yes, ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `Formatter.format`: `_.formatException(_, _)` in place of `_.formatTime(_, _)` -/
theorem lgFormatter_format_wrong3 : Refuted (format_only lW) (format (swap "_.formatTime(_, _)" "_.formatException(_, _)" lW)) :=
  bad (format_only lW), (ob 2, ob 4), { tape := [ok (ob 0), ok (ob 0), ok (ob 4), yes, ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `Formatter.format`: `message` is not set -/
theorem lgFormatter_format_wrong4 : Refuted (format_only lW) (format (skip "message" lW)) :=
  bad (format_only lW), (ob 3, ob 2), { tape := [ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `BufferingFormatter.__init__`: `linefmt` is not set -/
theorem lgBufferingFormatter___init___wrong1 : Refuted (buffInit_only lW) (buffInit (skip "linefmt" lW)) :=
  bad (buffInit_only lW), (ob 2, some (none_)), { tape := [ok (ob 1)] }

/-- `BufferingFormatter.__init__`: `other` is set in place of `linefmt` -/
theorem lgBufferingFormatter___init___wrong2 : Refuted (buffInit_only lW) (buffInit (swap "linefmt" "other" lW)) :=
  bad (buffInit_only lW), (ob 2, some (none_)), { tape := [ok (ob 1)] }

/-- `BufferingFormatter.__init__`: a value that is true is taken for a false one, and the other way round -/
theorem lgBufferingFormatter___init___wrong3 : Refuted (buffInit_only lW) (buffInit (denyAll lW)) :=
  bad (buffInit_only lW), (ob 2, some (none_)), { tape := [ok (ob 1)] }

/-- `BufferingFormatter.__init__`: None is not known as None -/
theorem lgBufferingFormatter___init___wrong4 : Refuted (buffInit_only lW) (buffInit (noNone lW)) :=
  bad (buffInit_only lW), (ob 0, none), { tape := [ok (ob 0)] }

/-- `BufferingFormatter.formatHeader` is not `lineOf`. -/
theorem lgBufferingFormatter_formatHeader_wrong1 : Refuted (noText_only lW) (lineOf lW) :=
  bad (noText_only lW), (ob 0, ob 0), { tape := [] }

/-- `BufferingFormatter.formatFooter` is not `lineOf`. -/
theorem lgBufferingFormatter_formatFooter_wrong1 : Refuted (noText_only lW) (lineOf lW) :=
  bad (noText_only lW), (ob 4, ob 2), { tape := [] }

/-- `BufferingFormatter.format`: `_.formatFooter(_)` in place of `_.formatHeader(_)` -/
theorem lgBufferingFormatter_format_wrong1 : Refuted (buffFormat_only lW 200) (buffFormat (swap "_.formatHeader(_)" "_.formatFooter(_)" lW) 200) :=
  bad (buffFormat_only lW 200), (ob 5, ob 3), { tape := [is 2, { raise := some (errV "OSError" 1) }] }

/-- `BufferingFormatter.format`: the arguments of `_.formatHeader(_)` the other way round -/
theorem lgBufferingFormatter_format_wrong2 : Refuted (buffFormat_only lW 200) (buffFormat (turn "_.formatHeader(_)" lW) 200) :=
  bad (buffFormat_only lW 200), (ob 5, ob 3), { tape := [is 2, { raise := some (errV "OSError" 1) }] }

/-- `BufferingFormatter.format`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgBufferingFormatter_format_wrong3 : Refuted (buffFormat_only lW 200) (buffFormat (skip "len(_)" lW) 200) :=
  bad (buffFormat_only lW 200), (ob 0, ob 1), { tape := [is 0] }

/-- `BufferingFormatter.format`: the attribute `other` in place of `linefmt` -/
theorem lgBufferingFormatter_format_wrong4 : Refuted (buffFormat_only lW 200) (buffFormat (swap "linefmt" "other" lW) 200) :=
  bad (buffFormat_only lW 200), (ob 2, ob 1), { tape := [is 2, ok (ob 3), ok (ob 4), ok (ob 1), { o := ob 5, stop := false }, { raise := some (errV "OSError" 2) }] }

/-- `Filter.__repr__`: `__name__` in place of `__class__` -/
theorem lgFilter___repr___wrong1 : Refuted (reprOf_only lW "name") (reprOf (swap "__class__" "__name__" lW) "name") :=
  bad (reprOf_only lW "name"), (ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Filter.__repr__`: the attribute `other` in place of `__class__` -/
theorem lgFilter___repr___wrong2 : Refuted (reprOf_only lW "name") (reprOf (swap "__class__" "other" lW) "name") :=
  bad (reprOf_only lW "name"), (ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Filter.__repr__`: all of it twice -/
theorem lgFilter___repr___wrong3 : Refuted (reprOf_only lW "name") (fun a => again (reprOf lW "name" a)) :=
  bad (reprOf_only lW "name"), (ob 2), { tape := [ok (ob 3), ok (ob 3), { t := cs "" }, ok (ob 4), { t := cs "" }] }

/-- `Filter.__repr__`: None in place of the value -/
theorem lgFilter___repr___wrong4 : Refuted (reprOf_only lW "name") (fun a => forget (reprOf lW "name" a)) :=
  bad (reprOf_only lW "name"), (ob 2), { tape := [ok (ob 3), ok (ob 3), { t := cs "" }, ok (ob 4), { t := cs "" }] }

/-- `getLoggerClass` is not `getGlobal "_logRecordFactory"`. -/
theorem lggetLoggerClass_wrong1 : Refuted (getGlobal_only lW "_loggerClass") (getGlobal lW "_logRecordFactory") :=
  bad (getGlobal_only lW "_loggerClass"), (), { tape := [ok (ob 5)] }

/-- `getLoggerClass`: `loggerClass` in place of `_loggerClass` -/
theorem lggetLoggerClass_wrong2 : Refuted (getGlobal_only lW "_loggerClass") (getGlobal (swap "_loggerClass" "loggerClass" lW) "_loggerClass") :=
  bad (getGlobal_only lW "_loggerClass"), (), { tape := [ok (ob 5)] }

/-- `getLoggerClass`: without `_loggerClass`, as if it gave None, no or 0 -/
theorem lggetLoggerClass_wrong3 : Refuted (getGlobal_only lW "_loggerClass") (getGlobal (skip "_loggerClass" lW) "_loggerClass") :=
  bad (getGlobal_only lW "_loggerClass"), (), { tape := [ok (ob 5)] }

/-- `getLoggerClass`: all of it twice -/
theorem lggetLoggerClass_wrong4 : Refuted (getGlobal_only lW "_loggerClass") (fun a => again (getGlobal lW "_loggerClass" a)) :=
  bad (getGlobal_only lW "_loggerClass"), (), { tape := [ok (ob 5)] }

end PyLean.TextLibs.Lg
