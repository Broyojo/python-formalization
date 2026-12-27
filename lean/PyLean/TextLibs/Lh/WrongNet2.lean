import PyLean.TextLibs.Lh.WrongDefs
import PyLean.TextLibs.Lh.FilesSpec
import PyLean.TextLibs.Lh.NetSpec
import PyLean.TextLibs.Lh.QueueSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/handlers.py that it is named after. -/

namespace PyLean.TextLibs.Lh
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `SMTPHandler.__init__`: the opposite of what `isinstance(_, str)` says -/
theorem lhSMTPHandler___init___wrong1 : Refuted (mailInit_only hW) (mailInit (deny "isinstance(_, str)" hW)) :=
  bad (mailInit_only hW), (ob 5, ⟨tupV [(ob 1), (ob 2)], ob 1, ob 1, ob 0, none, none, none⟩), { tape := [ok (ob 3), yes, ok (ob 3), ok (ob 2), no, ok (ob 2), ok (ob 1), no, { raise := some (errV "ValueError" 1) }] }

/-- `SMTPHandler.__init__`: None is not known as None -/
theorem lhSMTPHandler___init___wrong2 : Refuted (mailInit_only hW) (mailInit (noNone hW)) :=
  bad (mailInit_only hW), (ob 5, ⟨tupV [(ob 4), (ob 4)], ob 2, ob 5, ob 4, none, some (ob 2), some none_⟩), { tape := [ok (ob 4), no, ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.__init__`: without `isinstance(_, (list, tuple))`, as if it gave None, no or 0 -/
theorem lhSMTPHandler___init___wrong3 : Refuted (mailInit_only hW) (mailInit (skip "isinstance(_, (list, tuple))" hW)) :=
  bad (mailInit_only hW), (ob 5, ⟨tupV [(ob 3), (ob 1)], ob 3, ob 0, ob 1, some none_, some none_, some none_⟩), { tape := [ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.__init__`: `password` is not set -/
theorem lhSMTPHandler___init___wrong4 : Refuted (mailInit_only hW) (mailInit (skip "password" hW)) :=
  bad (mailInit_only hW), (ob 2, ⟨tupV [(ob 5), (ob 1)], ob 1, ob 3, ob 5, some (tupV [(ob 1), (ob 2)]), some none_, none⟩), { tape := [ok (ob 0), no, ok (ob 5), ok (ob 3), yes, ok (ob 5), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.getSubject`: the attribute `subject` has another name -/
theorem lhSMTPHandler_getSubject_wrong1 : Refuted (attrOf_only hW "subject") (attrOf (swap "subject" "other" hW) "subject") :=
  bad (attrOf_only hW "subject"), (ob 3, ob 5), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.getSubject`: None in place of its value -/
theorem lhSMTPHandler_getSubject_wrong2 : Refuted (attrOf_only hW "subject") (fun a => forget (attrOf hW "subject" a)) :=
  bad (attrOf_only hW "subject"), (ob 1, ob 5), { tape := [ok (ob 5)] }

/-- `SMTPHandler.getSubject`: all of it twice -/
theorem lhSMTPHandler_getSubject_wrong3 : Refuted (attrOf_only hW "subject") (fun a => again (attrOf hW "subject" a)) :=
  bad (attrOf_only hW "subject"), (ob 1, ob 5), { tape := [ok (ob 5)] }

/-- `SMTPHandler.getSubject`: no exception gets out -/
theorem lhSMTPHandler_getSubject_wrong4 : Refuted (attrOf_only hW "subject") (fun a => mute none_ (attrOf hW "subject" a)) :=
  bad (attrOf_only hW "subject"), (ob 3, ob 5), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.emit` is not `mailEarly`. -/
theorem lhSMTPHandler_emit_wrong1 : Refuted (mailEmit_only hW) (mailEarly hW) :=
  bad (mailEmit_only hW), (ob 2, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.emit`: each truth is taken for its opposite -/
theorem lhSMTPHandler_emit_wrong2 : Refuted (mailEmit_only hW) (mailEmit (denyAll hW)) :=
  bad (mailEmit_only hW), (ob 5, ob 0), { tape := [ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 0), no, ok (ob 4), ok (ob 4), { raise := some (errV "OSError" 1) }, ok (ob 4)] }

/-- `SMTPHandler.emit`: `except Exception` takes every exception -/
theorem lhSMTPHandler_emit_wrong3 : Refuted (mailEmit_only hW) (mailEmit (grab "Exception" hW)) :=
  bad (mailEmit_only hW), (ob 2, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `SMTPHandler.emit`: without `import email.utils`, as if it gave None, no or 0 -/
theorem lhSMTPHandler_emit_wrong4 : Refuted (mailEmit_only hW) (mailEmit (skip "import email.utils" hW)) :=
  bad (mailEmit_only hW), (ob 4, ob 2), { tape := [ok (ob 1), ok (ob 0), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `NTEventLogHandler.__init__`: each truth is taken for its opposite -/
theorem lhNTEventLogHandler___init___wrong1 : Refuted (ntInit_only hW) (ntInit (denyAll hW)) :=
  bad (ntInit_only hW), (ob 0, ob 5, some none_, some (ob 1)), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 1), { raise := some (errV "ValueError" 2) }] }

/-- `NTEventLogHandler.__init__`: no `except ImportError` -/
theorem lhNTEventLogHandler___init___wrong2 : Refuted (ntInit_only hW) (ntInit (lose "ImportError" hW)) :=
  bad (ntInit_only hW), (ob 3, ob 0, none, some (ob 1)), { tape := [ok (ob 0), ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 5), { raise := some (errV "ImportError" 2) }, { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `NTEventLogHandler.__init__`: without `logging.Handler.__init__(_)`, as if it gave None, no or 0 -/
theorem lhNTEventLogHandler___init___wrong3 : Refuted (ntInit_only hW) (ntInit (skip "logging.Handler.__init__(_)" hW)) :=
  bad (ntInit_only hW), (ob 4, ob 1, some none_, some (ob 1)), { tape := [{ raise := some (errV "ImportError" 0) }] }

/-- `NTEventLogHandler.__init__`: `logtype` is not set -/
theorem lhNTEventLogHandler___init___wrong4 : Refuted (ntInit_only hW) (ntInit (skip "logtype" hW)) :=
  bad (ntInit_only hW), (ob 0, ob 0, some (ob 3), none), { tape := [ok (ob 5), ok (ob 3), ok (ob 4), ok (ob 5), yes, ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 2)] }

/-- `NTEventLogHandler._add_source_to_registry`: each truth is taken for its opposite -/
theorem lhNTEventLogHandler__add_source_to_registry_wrong1 : Refuted (addSource_only hW) (addSource (denyAll hW)) :=
  bad (addSource_only hW), (ob 4, none_, ob 0), { tape := [ok (ob 1), { t := cs "" }, { t := cs "a" }, ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 4)] }

/-- `NTEventLogHandler._add_source_to_registry`: without `winreg.CreateKey(_, _)`, as if it gave None, no or 0 -/
theorem lhNTEventLogHandler__add_source_to_registry_wrong2 : Refuted (addSource_only hW) (addSource (skip "winreg.CreateKey(_, _)" hW)) :=
  bad (addSource_only hW), (ob 4, none_, ob 4), { tape := [ok (ob 5), { t := cs "a" }, { t := cs "a" }, { raise := some (errV "ValueError" 1) }] }

/-- `NTEventLogHandler._add_source_to_registry`: 1 in place of 0 -/
theorem lhNTEventLogHandler__add_source_to_registry_wrong3 : Refuted (addSource_only hW) (addSource (int' 0 1 hW)) :=
  bad (addSource_only hW), (ob 4, none_, ob 0), { tape := [ok (ob 1), { t := cs "" }, { t := cs "a" }, ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 4)] }

/-- `NTEventLogHandler._add_source_to_registry`: the arguments of `winreg.CreateKey(_, _)` the other way round -/
theorem lhNTEventLogHandler__add_source_to_registry_wrong4 : Refuted (addSource_only hW) (addSource (turn "winreg.CreateKey(_, _)" hW)) :=
  bad (addSource_only hW), (ob 4, none_, ob 4), { tape := [ok (ob 5), { t := cs "a" }, { t := cs "a" }, { raise := some (errV "ValueError" 1) }] }

/-- `NTEventLogHandler.getMessageID`: None in place of its value -/
theorem lhNTEventLogHandler_getMessageID_wrong1 : Refuted (constInt_only hW 1) (fun a => forget (constInt hW 1 a)) :=
  bad (constInt_only hW 1), (ob 4, ob 2), { tape := [] }

/-- `NTEventLogHandler.getEventCategory`: None in place of its value -/
theorem lhNTEventLogHandler_getEventCategory_wrong1 : Refuted (constInt_only hW 0) (fun a => forget (constInt hW 0 a)) :=
  bad (constInt_only hW 0), (ob 5, ob 0), { tape := [] }

/-- `NTEventLogHandler.getEventType`: without `_.get(_, _)`, as if it gave None, no or 0 -/
theorem lhNTEventLogHandler_getEventType_wrong1 : Refuted (eventType_only hW) (eventType (skip "_.get(_, _)" hW)) :=
  bad (eventType_only hW), (ob 1, ob 0), { tape := [ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 3)] }

/-- `NTEventLogHandler.getEventType`: the attribute `deftype` has another name -/
theorem lhNTEventLogHandler_getEventType_wrong2 : Refuted (eventType_only hW) (eventType (swap "deftype" "other" hW)) :=
  bad (eventType_only hW), (ob 2, ob 0), { tape := [ok (ob 3), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `NTEventLogHandler.getEventType`: the arguments of `_.get(_, _)` the other way round -/
theorem lhNTEventLogHandler_getEventType_wrong3 : Refuted (eventType_only hW) (eventType (turn "_.get(_, _)" hW)) :=
  bad (eventType_only hW), (ob 1, ob 0), { tape := [ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 3)] }

/-- `NTEventLogHandler.getEventType`: None in place of its value -/
theorem lhNTEventLogHandler_getEventType_wrong4 : Refuted (eventType_only hW) (fun a => forget (eventType hW a)) :=
  bad (eventType_only hW), (ob 1, ob 0), { tape := [ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 3)] }

/-- `NTEventLogHandler.emit` is not `ntLeak`. -/
theorem lhNTEventLogHandler_emit_wrong1 : Refuted (ntEmit_only hW) (ntLeak hW) :=
  bad (ntEmit_only hW), (ob 5, ob 4), { tape := [ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }, ok (ob 4), ok (ob 0), ok (ob 4)] }

/-- `NTEventLogHandler.emit`: None is not known as None -/
theorem lhNTEventLogHandler_emit_wrong2 : Refuted (ntEmit_only hW) (ntEmit (noNone hW)) :=
  bad (ntEmit_only hW), (ob 3, ob 3), { tape := [ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 1), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `NTEventLogHandler.emit`: without `_.getEventType(_)`, as if it gave None, no or 0 -/
theorem lhNTEventLogHandler_emit_wrong3 : Refuted (ntEmit_only hW) (ntEmit (skip "_.getEventType(_)" hW)) :=
  bad (ntEmit_only hW), (ob 1, ob 0), { tape := [ok (ob 4), ok (ob 0), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `NTEventLogHandler.emit`: the attribute `appname` has another name -/
theorem lhNTEventLogHandler_emit_wrong4 : Refuted (ntEmit_only hW) (ntEmit (swap "appname" "other" hW)) :=
  bad (ntEmit_only hW), (ob 5, ob 0), { tape := [ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 1), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `NTEventLogHandler.close`: without `logging.Handler.close(_)`, as if it gave None, no or 0 -/
theorem lhNTEventLogHandler_close_wrong1 : Refuted (ntClose_only hW) (ntClose (skip "logging.Handler.close(_)" hW)) :=
  bad (ntClose_only hW), (ob 3), { tape := [ok (ob 1)] }

/-- `NTEventLogHandler.close`: all of it twice -/
theorem lhNTEventLogHandler_close_wrong2 : Refuted (ntClose_only hW) (fun a => again (ntClose hW a)) :=
  bad (ntClose_only hW), (ob 3), { tape := [ok (ob 1)] }

/-- `NTEventLogHandler.close`: no exception gets out -/
theorem lhNTEventLogHandler_close_wrong3 : Refuted (ntClose_only hW) (fun a => mute () (ntClose hW a)) :=
  bad (ntClose_only hW), (ob 4), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `HTTPHandler.__init__`: `_ != _` in place of `_ == _` -/
theorem lhHTTPHandler___init___wrong1 : Refuted (httpInit_only hW) (httpInit (swap "_ == _" "_ != _" hW)) :=
  bad (httpInit_only hW), (ob 5, ⟨ob 1, ob 5, none, some none_, some none_, some (ob 4)⟩), { tape := [ok (ob 1), ok (ob 3), yes] }

/-- `HTTPHandler.__init__`: None is not known as None -/
theorem lhHTTPHandler___init___wrong2 : Refuted (httpInit_only hW) (httpInit (noNone hW)) :=
  bad (httpInit_only hW), (ob 1, ⟨ob 1, ob 3, some (ob 1), some none_, some (ob 3), some none_⟩), { tape := [ok (ob 2), ok (ob 1), yes, { raise := some (errV "ValueError" 2) }] }

/-- `HTTPHandler.__init__`: without `logging.Handler.__init__(_)`, as if it gave None, no or 0 -/
theorem lhHTTPHandler___init___wrong3 : Refuted (httpInit_only hW) (httpInit (skip "logging.Handler.__init__(_)" hW)) :=
  bad (httpInit_only hW), (ob 5, ⟨ob 2, ob 3, none, some none_, some none_, some none_⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `HTTPHandler.__init__`: `context` is not set -/
theorem lhHTTPHandler___init___wrong4 : Refuted (httpInit_only hW) (httpInit (skip "context" hW)) :=
  bad (httpInit_only hW), (ob 1, ⟨ob 5, ob 3, some (ob 1), some none_, some none_, some none_⟩), { tape := [ok (ob 0), ok (ob 5), yes, ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 3), ok (ob 1), ok (ob 1)] }

/-- `HTTPHandler.mapLogRecord`: the attribute `__dict__` has another name -/
theorem lhHTTPHandler_mapLogRecord_wrong1 : Refuted (mapRecord_only hW) (mapRecord (swap "__dict__" "other" hW)) :=
  bad (mapRecord_only hW), (ob 4, ob 3), { tape := [ok (ob 1)] }

/-- `HTTPHandler.mapLogRecord`: None in place of its value -/
theorem lhHTTPHandler_mapLogRecord_wrong2 : Refuted (mapRecord_only hW) (fun a => forget (mapRecord hW a)) :=
  bad (mapRecord_only hW), (ob 4, ob 3), { tape := [ok (ob 1)] }

/-- `HTTPHandler.mapLogRecord`: all of it twice -/
theorem lhHTTPHandler_mapLogRecord_wrong3 : Refuted (mapRecord_only hW) (fun a => again (mapRecord hW a)) :=
  bad (mapRecord_only hW), (ob 4, ob 3), { tape := [ok (ob 1)] }

/-- `HTTPHandler.mapLogRecord`: no exception gets out -/
theorem lhHTTPHandler_mapLogRecord_wrong4 : Refuted (mapRecord_only hW) (fun a => mute none_ (mapRecord hW a)) :=
  bad (mapRecord_only hW), (ob 2, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `HTTPHandler.getConnection`: each truth is taken for its opposite -/
theorem lhHTTPHandler_getConnection_wrong1 : Refuted (getConnection_only hW) (getConnection (denyAll hW)) :=
  bad (getConnection_only hW), (ob 0, ob 3, ob 1), { tape := [ok (ob 2), no, ok (ob 5)] }

/-- `HTTPHandler.getConnection`: without `http.client.HTTPConnection(_)`, as if it gave None, no or 0 -/
theorem lhHTTPHandler_getConnection_wrong2 : Refuted (getConnection_only hW) (getConnection (skip "http.client.HTTPConnection(_)" hW)) :=
  bad (getConnection_only hW), (ob 0, ob 3, ob 1), { tape := [ok (ob 2), no, ok (ob 5)] }

/-- `HTTPHandler.getConnection`: the attribute `context` has another name -/
theorem lhHTTPHandler_getConnection_wrong3 : Refuted (getConnection_only hW) (getConnection (swap "context" "other" hW)) :=
  bad (getConnection_only hW), (ob 3, ob 1, ob 5), { tape := [ok (ob 4), yes, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `HTTPHandler.getConnection`: the arguments of `http.client.HTTPSConnection(_, context=_)` the other way round -/
theorem lhHTTPHandler_getConnection_wrong4 : Refuted (getConnection_only hW) (getConnection (turn "http.client.HTTPSConnection(_, context=_)" hW)) :=
  bad (getConnection_only hW), (ob 5, ob 1, ob 0), { tape := [ok (ob 4), yes, ok (ob 3), ok (ob 0)] }

/-- `HTTPHandler.emit`: `_ - _` in place of `_ + _` -/
theorem lhHTTPHandler_emit_wrong1 : Refuted (httpEmit_only hW) (httpEmit (swap "_ + _" "_ - _" hW)) :=
  bad (httpEmit_only hW), (ob 1, ob 5), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 1), ok (ob 4), ok (ob 1), yes, is 3, ok (ob 0), ok (ob 3), { raise := some (errV "ValueError" 2) }, ok (ob 3)] }

/-- `HTTPHandler.emit`: no `except Exception` -/
theorem lhHTTPHandler_emit_wrong2 : Refuted (httpEmit_only hW) (httpEmit (lose "Exception" hW)) :=
  bad (httpEmit_only hW), (ob 3, ob 3), { tape := [{ raise := some (errV "ValueError" 2) }, ok (ob 5)] }

/-- `HTTPHandler.emit`: without `_.endheaders()`, as if it gave None, no or 0 -/
theorem lhHTTPHandler_emit_wrong3 : Refuted (httpEmit_only hW) (httpEmit (skip "_.endheaders()" hW)) :=
  bad (httpEmit_only hW), (ob 0, ob 0), { tape := [ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 2), ok (ob 1), ok (ob 5), no, ok (ob 3), ok (ob 0), is (-1), ok (ob 5), no, ok (ob 0), no, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `HTTPHandler.emit`: the text `POSTx` in place of `POST` -/
theorem lhHTTPHandler_emit_wrong4 : Refuted (httpEmit_only hW) (httpEmit (text' "POST" "POSTx" hW)) :=
  bad (httpEmit_only hW), (ob 0, ob 3), { tape := [ok (ob 0), ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 4), no, ok (ob 1), ok (ob 2), is 3, ok (ob 2), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 2) }] }
end PyLean.TextLibs.Lh
