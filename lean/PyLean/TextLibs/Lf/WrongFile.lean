import PyLean.TextLibs.Lf.WrongDefs
import PyLean.TextLibs.Lf.Tape
import PyLean.TextLibs.Lf.FileSpec
import PyLean.TextLibs.Lf.DictSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/config.py that it is named after. -/

namespace PyLean.TextLibs.Lf
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `fileConfig` is not `clearEarly`. -/
theorem lffileConfig_wrong1 : Refuted (fileConfig_only fW) (clearEarly fW) :=
  bad (fileConfig_only fW), ⟨ob 4, some none_, none, none⟩, { tape := [ok (ob 0), no, yes, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `fileConfig`: the opposite of what `isinstance(_, str)` says -/
theorem lffileConfig_wrong2 : Refuted (fileConfig_only fW) (fileConfig (deny "isinstance(_, str)" fW)) :=
  bad (fileConfig_only fW), ⟨ob 5, some none_, some none_, some (ob 5)⟩, { tape := [ok (ob 2), no, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `fileConfig`: no `except configparser.ParsingError` -/
theorem lffileConfig_wrong3 : Refuted (fileConfig_only fW) (fileConfig (lose "configparser.ParsingError" fW)) :=
  bad (fileConfig_only fW), ⟨ob 4, none, some none_, none⟩, { tape := [ok (ob 5), no, no, { raise := some (errV "configparser.ParsingError" 2) }, { t := cs "a" }, { t := cs "a" }] }

/-- `fileConfig`: without `_install_handlers(_, _)`, as if it gave None, no or 0 -/
theorem lffileConfig_wrong4 : Refuted (fileConfig_only fW) (fileConfig (skip "_install_handlers(_, _)" fW)) :=
  bad (fileConfig_only fW), ⟨ob 3, some (ob 5), some none_, some none_⟩, { tape := [ok (ob 1), no, yes, ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `_resolve` is not `importOnly`. -/
theorem lf_resolve_wrong1 : Refuted (resolveName_only fW fuel) (importOnly fW) :=
  bad (resolveName_only fW fuel), (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }] }

/-- `_resolve`: `_ - _` in place of `_ + _` -/
theorem lf_resolve_wrong2 : Refuted (resolveName_only fW fuel) (resolveName (swap "_ + _" "_ - _" fW) fuel) :=
  bad (resolveName_only fW fuel), (ob 4), { tape := [ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 3), { stop := false, o := ob 2 }, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `_resolve`: `except AttributeError` takes every exception -/
theorem lf_resolve_wrong3 : Refuted (resolveName_only fW fuel) (resolveName (grab "AttributeError" fW) fuel) :=
  bad (resolveName_only fW fuel), (ob 4), { tape := [ok (ob 3), ok (ob 1), ok (ob 3), ok (ob 5), { stop := false, o := ob 1 }, ok (ob 1), ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `_resolve`: without `getattr(_, _)`, as if it gave None, no or 0 -/
theorem lf_resolve_wrong4 : Refuted (resolveName_only fW fuel) (resolveName (skip "getattr(_, _)" fW) fuel) :=
  bad (resolveName_only fW fuel), (ob 4), { tape := [ok (ob 3), ok (ob 1), ok (ob 3), ok (ob 5), { stop := false, o := ob 1 }, ok (ob 1), ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `_strip_spaces`: without `map(_, _)`, as if it gave None, no or 0 -/
theorem lf_strip_spaces_wrong1 : Refuted (stripSpaces_only fW) (stripSpaces (skip "map(_, _)" fW)) :=
  bad (stripSpaces_only fW), (ob 4), { tape := [ok (ob 5)] }

/-- `_strip_spaces`: the arguments of `map(_, _)` the other way round -/
theorem lf_strip_spaces_wrong2 : Refuted (stripSpaces_only fW) (stripSpaces (turn "map(_, _)" fW)) :=
  bad (stripSpaces_only fW), (ob 4), { tape := [ok (ob 5)] }

/-- `_strip_spaces`: None in place of its value -/
theorem lf_strip_spaces_wrong3 : Refuted (stripSpaces_only fW) (fun a => forget (stripSpaces fW a)) :=
  bad (stripSpaces_only fW), (ob 4), { tape := [ok (ob 5)] }

/-- `_strip_spaces`: all of it twice -/
theorem lf_strip_spaces_wrong4 : Refuted (stripSpaces_only fW) (fun a => again (stripSpaces fW a)) :=
  bad (stripSpaces_only fW), (ob 4), { tape := [ok (ob 5)] }

/-- `_create_formatters`: each truth is taken for its opposite -/
theorem lf_create_formatters_wrong1 : Refuted (createFormatters_only fW fuel) (createFormatters (denyAll fW) fuel) :=
  bad (createFormatters_only fW fuel), (ob 3), { tape := [ok (ob 1), ok (ob 1), is 2, ok (ob 0), ok (ob 4), ok (ob 5), ok (ob 5), { stop := false, o := ob 0 }, ok (ob 5), {}, ok (ob 2), {}, {}, ok (ob 0), ok (ob 5), yes, { raise := some (errV "ValueError" 0) }] }

/-- `_create_formatters`: None is not known as None -/
theorem lf_create_formatters_wrong2 : Refuted (createFormatters_only fW fuel) (createFormatters (noNone fW) fuel) :=
  bad (createFormatters_only fW fuel), (ob 2), { tape := [ok (ob 2), ok (ob 3), is 2, ok (ob 3), ok (ob 1), ok (ob 2), ok (ob 0), { stop := false, o := ob 2 }, ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `_create_formatters`: without `_strip_spaces(_)`, as if it gave None, no or 0 -/
theorem lf_create_formatters_wrong3 : Refuted (createFormatters_only fW fuel) (createFormatters (skip "_strip_spaces(_)" fW) fuel) :=
  bad (createFormatters_only fW fuel), (ob 4), { tape := [ok (ob 1), ok (ob 1), is 1, ok (ob 3), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `_create_formatters`: the text `,x` in place of `,` -/
theorem lf_create_formatters_wrong4 : Refuted (createFormatters_only fW fuel) (createFormatters (text' "," ",x" fW) fuel) :=
  bad (createFormatters_only fW fuel), (ob 1), { tape := [ok (ob 4), ok (ob 4), is 1, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `_install_handlers`: the opposite of what `_ in _` says -/
theorem lf_install_handlers_wrong1 : Refuted (installHandlers_only fW fuel) (installHandlers (deny "_ in _" fW) fuel) :=
  bad (installHandlers_only fW fuel), (ob 4, ob 3), { tape := [ok (ob 0), ok (ob 0), is 2, ok (ob 3), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), { stop := false, o := ob 1 }, ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 1), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 5), ok (ob 5), ok (ob 5), ok (ob 2), no, is 2, { raise := some (errV "ValueError" 1) }] }

/-- `_install_handlers`: `except AttributeError` takes every exception -/
theorem lf_install_handlers_wrong2 : Refuted (installHandlers_only fW fuel) (installHandlers (grab "AttributeError" fW) fuel) :=
  bad (installHandlers_only fW fuel), (ob 0, ob 4), { tape := [ok (ob 2), ok (ob 4), is 1, ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 5), { stop := false, o := ob 0 }, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 2), yes, ok (ob 1), ok (ob 1), is 5, ok (ob 1), ok (ob 2), no, ok (ob 2), { stop := false, o := ob 0 }, ok (ob 4), ok (ob 1), ok (ob 0), ok (ob 4), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `_install_handlers`: without `_[_] = _`, as if it gave None, no or 0 -/
theorem lf_install_handlers_wrong3 : Refuted (installHandlers_only fW fuel) (installHandlers (skip "_[_] = _" fW) fuel) :=
  bad (installHandlers_only fW fuel), (ob 3, ob 4), { tape := [ok (ob 2), ok (ob 5), is 5, ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 2), { stop := false, o := ob 4 }, ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 3), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 3), no, is 0, yes, ok (ob 3), is 0, ok (ob 5), { raise := some (errV "AttributeError" 2) }] }

/-- `_install_handlers`: `name` is not set -/
theorem lf_install_handlers_wrong4 : Refuted (installHandlers_only fW fuel) (installHandlers (skip "name" fW) fuel) :=
  bad (installHandlers_only fW fuel), (ob 1, ob 1), { tape := [ok (ob 2), ok (ob 3), is 2, ok (ob 1), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 5), { stop := false, o := ob 4 }, ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 1), { raise := some (errV "ValueError" 0) }] }

/-- `_handle_existing_loggers` is not `disableAll`. -/
theorem lf_handle_existing_loggers_wrong1 : Refuted (existingLoggers_only fW fuel) (disableAll fW fuel) :=
  bad (existingLoggers_only fW fuel), (ob 5, ob 0, (.at 1 [0])), { tape := [ok (ob 1), ok (ob 5), { stop := false, o := ob 5 }, ok (ob 2), ok (ob 1), ok (ob 0), { raise := some (errV "ValueError" 0) }] }

/-- `_handle_existing_loggers`: the opposite of what `_ in _` says -/
theorem lf_handle_existing_loggers_wrong2 : Refuted (existingLoggers_only fW fuel) (existingLoggers (deny "_ in _" fW) fuel) :=
  bad (existingLoggers_only fW fuel), (ob 5, ob 3, ob 1), { tape := [ok (ob 2), ok (ob 5), { stop := false, o := ob 1 }, ok (ob 2), ok (ob 2), ok (ob 5), no, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `_handle_existing_loggers`: without `logging.root`, as if it gave None, no or 0 -/
theorem lf_handle_existing_loggers_wrong3 : Refuted (existingLoggers_only fW fuel) (existingLoggers (skip "logging.root" fW) fuel) :=
  bad (existingLoggers_only fW fuel), (ob 5, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_handle_existing_loggers`: `disabled` is not set -/
theorem lf_handle_existing_loggers_wrong4 : Refuted (existingLoggers_only fW fuel) (existingLoggers (skip "disabled" fW) fuel) :=
  bad (existingLoggers_only fW fuel), (ob 5, ob 3, ob 1), { tape := [ok (ob 2), ok (ob 5), { stop := false, o := ob 1 }, ok (ob 2), ok (ob 2), ok (ob 5), no, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `_install_loggers` is not `namesLate`. -/
theorem lf_install_loggers_wrong1 : Refuted (installLoggers_only fW fuel) (namesLate fW fuel) :=
  bad (installLoggers_only fW fuel), (ob 3, ob 5, (.at 1 [1])), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 2), ok (ob 3), no, ok (ob 0), ok (ob 2), ok (ob 4), {}, ok (ob 3), is 0, ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 2), {}, ok (ob 0)] }

/-- `_install_loggers`: `_ - _` in place of `_ + _` -/
theorem lf_install_loggers_wrong2 : Refuted (installLoggers_only fW fuel) (installLoggers (swap "_ + _" "_ - _" fW) fuel) :=
  bad (installLoggers_only fW fuel), (ob 0, ob 0, (.at 1 [1])), { tape := [ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 4), no, ok (ob 5), ok (ob 3), ok (ob 1), { stop := false, o := ob 0 }, ok (ob 0), {}, ok (ob 3), is 2, ok (ob 4), ok (ob 1), ok (ob 3), {}, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 1), { stop := false, o := ob 5 }, ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 5), yes, ok (ob 5), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `_install_loggers`: without `_.removeHandler(_)`, as if it gave None, no or 0 -/
theorem lf_install_loggers_wrong3 : Refuted (installLoggers_only fW fuel) (installLoggers (skip "_.removeHandler(_)" fW) fuel) :=
  bad (installLoggers_only fW fuel), (ob 1, ob 0, (.at 1 [1])), { tape := [ok (ob 4), ok (ob 5), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 2), no, ok (ob 5), ok (ob 3), ok (ob 0), { stop := false, o := ob 4 }, { raise := some (errV "OSError" 2) }] }

/-- `_install_loggers`: `propagate` is not set -/
theorem lf_install_loggers_wrong4 : Refuted (installLoggers_only fW fuel) (installLoggers (skip "propagate" fW) fuel) :=
  bad (installLoggers_only fW fuel), (ob 2, ob 2, ob 1), { tape := [ok (ob 4), ok (ob 5), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 5), ok (ob 0), no, ok (ob 1), ok (ob 0), ok (ob 3), { stop := false, o := ob 4 }, ok (ob 2), {}, ok (ob 3), is 0, ok (ob 2), ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 3), ok (ob 0), ok (ob 1), { stop := false, o := ob 3 }, ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 3), no, no, ok (ob 1), ok (ob 5), ok (ob 1), { stop := false, o := ob 3 }, ok (ob 4), { stop := false, o := ob 2 }, ok (ob 3), {}, ok (ob 2), ok (ob 2), ok (ob 2), is 0, {}, ok (ob 2)] }

/-- `_clearExistingHandlers` is not `clearItself`. -/
theorem lf_clearExistingHandlers_wrong1 : Refuted (clearHandlers_only fW) (clearItself fW) :=
  bad (clearHandlers_only fW), (), { tape := [ok (ob 0), ok (ob 0), ok (ob 0), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `_clearExistingHandlers`: without `logging.shutdown(_)`, as if it gave None, no or 0 -/
theorem lf_clearExistingHandlers_wrong2 : Refuted (clearHandlers_only fW) (clearHandlers (skip "logging.shutdown(_)" fW)) :=
  bad (clearHandlers_only fW), (), { tape := [ok (ob 0), ok (ob 3), ok (ob 1), ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `_clearExistingHandlers`: all of it twice -/
theorem lf_clearExistingHandlers_wrong3 : Refuted (clearHandlers_only fW) (fun a => again (clearHandlers fW a)) :=
  bad (clearHandlers_only fW), (), { tape := [ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 0)] }

/-- `_clearExistingHandlers`: without `_.clear()`, as if it gave None, no or 0 -/
theorem lf_clearExistingHandlers_wrong4 : Refuted (clearHandlers_only fW) (clearHandlers (skip "_.clear()" fW)) :=
  bad (clearHandlers_only fW), (), { tape := [ok (ob 1), { raise := some (errV "OSError" 1) }] }

/-- `valid_ident` is not `identFalse`. -/
theorem lfvalid_ident_wrong1 : Refuted (validIdent_only fW) (identFalse fW) :=
  bad (validIdent_only fW), (ob 4), { tape := [ok (ob 3), no, ok (ob 0)] }

/-- `valid_ident`: each truth is taken for its opposite -/
theorem lfvalid_ident_wrong2 : Refuted (validIdent_only fW) (validIdent (denyAll fW)) :=
  bad (validIdent_only fW), (ob 4), { tape := [ok (ob 0), yes] }

/-- `valid_ident`: without `_ % _`, as if it gave None, no or 0 -/
theorem lfvalid_ident_wrong3 : Refuted (validIdent_only fW) (validIdent (skip "_ % _" fW)) :=
  bad (validIdent_only fW), (ob 4), { tape := [ok (ob 3), no, ok (ob 0)] }

/-- `valid_ident`: the text `Not a valid Python identifier: %rx` in place of `Not a valid Python identifier: %r` -/
theorem lfvalid_ident_wrong4 : Refuted (validIdent_only fW) (validIdent (text' "Not a valid Python identifier: %r" "Not a valid Python identifier: %rx" fW)) :=
  bad (validIdent_only fW), (ob 4), { tape := [ok (ob 3), no, ok (ob 0)] }
end PyLean.TextLibs.Lf
