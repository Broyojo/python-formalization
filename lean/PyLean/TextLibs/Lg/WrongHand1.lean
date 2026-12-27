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

/-- `Filter.__init__`: `name` is not set -/
theorem lgFilter___init___wrong1 : Refuted (filterInit_only lW) (filterInit (skip "name" lW)) :=
  bad (filterInit_only lW), (ob 5, some (tx "")), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Filter.__init__`: without `len(_)`, as if it gave None, no or 0 -/
theorem lgFilter___init___wrong2 : Refuted (filterInit_only lW) (filterInit (skip "len(_)" lW)) :=
  bad (filterInit_only lW), (ob 0, some (tx "a.b")), { tape := [ok (ob 2), ok (ob 2)] }

/-- `Filter.__init__`: `other` is set in place of `name` -/
theorem lgFilter___init___wrong3 : Refuted (filterInit_only lW) (filterInit (swap "name" "other" lW)) :=
  bad (filterInit_only lW), (ob 5, some (tx "")), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Filter.__init__`: 1 in place of 0 -/
theorem lgFilter___init___wrong4 : Refuted (filterInit_only lW) (filterInit (int' 0 1 lW)) :=
  bad (filterInit_only lW), (ob 1, some (tx "")), { tape := [ok (ob 5), ok (ob 5)] }

/-- `Filter.filter` is not `filterPrefix`. -/
theorem lgFilter_filter_wrong1 : Refuted (nameFilter_only lW) (filterPrefix lW) :=
  bad (nameFilter_only lW), (ob 3, ob 0), { tape := [ok (.int 1), ok (ob 2), ok (ob 5), ok (ob 4), no, ok (ob 5), ok (ob 1), ok (.int 1), is 0, { raise := some (errV "OSError" 0) }] }

/-- `Filter.filter`: `_ != _` in place of `_ == _` -/
theorem lgFilter_filter_wrong2 : Refuted (nameFilter_only lW) (nameFilter (swap "_ == _" "_ != _" lW)) :=
  bad (nameFilter_only lW), (ob 1, ob 1), { tape := [ok (.int 0)] }

/-- `Filter.filter`: the arguments of `_ == _` the other way round -/
theorem lgFilter_filter_wrong3 : Refuted (nameFilter_only lW) (nameFilter (turn "_ == _" lW)) :=
  bad (nameFilter_only lW), (ob 3, ob 5), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `Filter.filter`: without `_ == _`, as if it gave None, no or 0 -/
theorem lgFilter_filter_wrong4 : Refuted (nameFilter_only lW) (nameFilter (skip "_ == _" lW)) :=
  bad (nameFilter_only lW), (ob 1, ob 1), { tape := [ok (.int 0)] }

/-- `Filterer.__init__`: `filters` is not set -/
theorem lgFilterer___init___wrong1 : Refuted (filtererInit_only lW) (filtererInit (skip "filters" lW)) :=
  bad (filtererInit_only lW), (ob 2), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Filterer.__init__`: without `[]`, as if it gave None, no or 0 -/
theorem lgFilterer___init___wrong2 : Refuted (filtererInit_only lW) (filtererInit (skip "[]" lW)) :=
  bad (filtererInit_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Filterer.__init__`: `other` is set in place of `filters` -/
theorem lgFilterer___init___wrong3 : Refuted (filtererInit_only lW) (filtererInit (swap "filters" "other" lW)) :=
  bad (filtererInit_only lW), (ob 2), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Filterer.__init__`: all of it twice -/
theorem lgFilterer___init___wrong4 : Refuted (filtererInit_only lW) (fun a => again (filtererInit lW a)) :=
  bad (filtererInit_only lW), (ob 2), { tape := [ok (ob 1), ok (ob 0)] }

/-- `Filterer.addFilter` is not `removeFilter`. -/
theorem lgFilterer_addFilter_wrong1 : Refuted (addFilter_only lW) (removeFilter lW) :=
  bad (addFilter_only lW), (ob 4, ob 4), { tape := [ok (ob 3), yes] }

/-- `Filterer.addFilter`: the answer of `_ in _` the other way round -/
theorem lgFilterer_addFilter_wrong2 : Refuted (addFilter_only lW) (addFilter (deny "_ in _" lW)) :=
  bad (addFilter_only lW), (ob 4, ob 4), { tape := [ok (ob 3), yes] }

/-- `Filterer.addFilter`: `_.remove(_)` in place of `_.append(_)` -/
theorem lgFilterer_addFilter_wrong3 : Refuted (addFilter_only lW) (addFilter (swap "_.append(_)" "_.remove(_)" lW)) :=
  bad (addFilter_only lW), (ob 5, ob 5), { tape := [ok (ob 1), no, ok (ob 4), ok (ob 4)] }

/-- `Filterer.addFilter`: the arguments of `_.append(_)` the other way round -/
theorem lgFilterer_addFilter_wrong4 : Refuted (addFilter_only lW) (addFilter (turn "_.append(_)" lW)) :=
  bad (addFilter_only lW), (ob 5, ob 5), { tape := [ok (ob 1), no, ok (ob 4), ok (ob 4)] }

/-- `Filterer.removeFilter` is not `addFilter`. -/
theorem lgFilterer_removeFilter_wrong1 : Refuted (removeFilter_only lW) (addFilter lW) :=
  bad (removeFilter_only lW), (ob 4, ob 1), { tape := [ok (ob 3), no] }

/-- `Filterer.removeFilter`: the answer of `_ in _` the other way round -/
theorem lgFilterer_removeFilter_wrong2 : Refuted (removeFilter_only lW) (removeFilter (deny "_ in _" lW)) :=
  bad (removeFilter_only lW), (ob 4, ob 1), { tape := [ok (ob 3), no] }

/-- `Filterer.removeFilter`: `_.append(_)` in place of `_.remove(_)` -/
theorem lgFilterer_removeFilter_wrong3 : Refuted (removeFilter_only lW) (removeFilter (swap "_.remove(_)" "_.append(_)" lW)) :=
  bad (removeFilter_only lW), (ob 1, ob 1), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 5)] }

/-- `Filterer.removeFilter`: the arguments of `_.remove(_)` the other way round -/
theorem lgFilterer_removeFilter_wrong4 : Refuted (removeFilter_only lW) (removeFilter (turn "_.remove(_)" lW)) :=
  bad (removeFilter_only lW), (ob 1, ob 1), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 5)] }

/-- `Filterer.filter` is not `filterFirst`. -/
theorem lgFilterer_filter_wrong1 : Refuted (filtererFilter_only lW 200) (filterFirst lW 200) :=
  bad (filtererFilter_only lW 200), (ob 0, ob 0), { tape := [ok (ob 5), ok (ob 4), { o := ob 4, stop := false }, yes, ok (ob 5), yes, yes, { o := ob 5, stop := false }, no, ok (ob 0), no] }

/-- `Filterer.filter` is not `filterTrue`. -/
theorem lgFilterer_filter_wrong2 : Refuted (filtererFilter_only lW 200) (filterTrue lW 200) :=
  bad (filtererFilter_only lW 200), (ob 0, ob 4), { tape := [ok (ob 1), ok (ob 2), { stop := true }] }

/-- `Filterer.filter`: the answer of `hasattr(_, 'filter')` the other way round -/
theorem lgFilterer_filter_wrong3 : Refuted (filtererFilter_only lW 200) (filtererFilter (deny "hasattr(_, 'filter')" lW) 200) :=
  bad (filtererFilter_only lW 200), (ob 5, ob 1), { tape := [ok (ob 5), ok (ob 0), { o := ob 0, stop := false }, no, { raise := some (errV "OSError" 2) }] }

/-- `Filterer.filter`: `_.handle(_)` in place of `_.filter(_)` -/
theorem lgFilterer_filter_wrong4 : Refuted (filtererFilter_only lW 200) (filtererFilter (swap "_.filter(_)" "_.handle(_)" lW) 200) :=
  bad (filtererFilter_only lW 200), (ob 2, ob 1), { tape := [ok (ob 5), ok (ob 4), { o := ob 1, stop := false }, yes, { raise := some (errV "OSError" 0) }] }

/-- `_removeHandlerRef`: `_.append(_)` in place of `_.remove(_)` -/
theorem lg_removeHandlerRef_wrong1 : Refuted (removeRef_only lW) (removeRef (swap "_.remove(_)" "_.append(_)" lW)) :=
  bad (removeRef_only lW), (ob 4), { tape := [yes, yes, ok (ob 3), ok (ob 0), ok (ob 1)] }

/-- `_removeHandlerRef`: the arguments of `_.remove(_)` the other way round -/
theorem lg_removeHandlerRef_wrong2 : Refuted (removeRef_only lW) (removeRef (turn "_.remove(_)" lW)) :=
  bad (removeRef_only lW), (ob 4), { tape := [yes, yes, ok (ob 3), ok (ob 0), ok (ob 1)] }

/-- `_removeHandlerRef`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lg_removeHandlerRef_wrong3 : Refuted (removeRef_only lW) (removeRef (skip "_.__enter__()" lW)) :=
  bad (removeRef_only lW), (ob 3), { tape := [yes, yes, { raise := some (errV "OSError" 1) }] }

/-- `_removeHandlerRef`: an exception of the class ValueError is not caught by its clause -/
theorem lg_removeHandlerRef_wrong4 : Refuted (removeRef_only lW) (removeRef (lose "ValueError" lW)) :=
  bad (removeRef_only lW), (ob 2), { tape := [yes, yes, ok (ob 2), { raise := some (errV "ValueError" 1) }, ok (ob 4)] }

/-- `_addHandlerRef`: `_.remove(_)` in place of `_.append(_)` -/
theorem lg_addHandlerRef_wrong1 : Refuted (addRef_only lW) (addRef (swap "_.append(_)" "_.remove(_)" lW)) :=
  bad (addRef_only lW), (ob 0), { tape := [ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 3)] }

/-- `_addHandlerRef`: the arguments of `weakref.ref(_, _)` the other way round -/
theorem lg_addHandlerRef_wrong2 : Refuted (addRef_only lW) (addRef (turn "weakref.ref(_, _)" lW)) :=
  bad (addRef_only lW), (ob 4), { tape := [ok (ob 4), { raise := some (errV "OSError" 0) }, ok (ob 1)] }

/-- `_addHandlerRef`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lg_addHandlerRef_wrong3 : Refuted (addRef_only lW) (addRef (skip "_.__enter__()" lW)) :=
  bad (addRef_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_addHandlerRef`: all of it twice -/
theorem lg_addHandlerRef_wrong4 : Refuted (addRef_only lW) (fun a => again (addRef lW a)) :=
  bad (addRef_only lW), (ob 0), { tape := [ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 3)] }

/-- `getHandlerByName`: the arguments of `_.get(_)` the other way round -/
theorem lggetHandlerByName_wrong1 : Refuted (handlerByName_only lW) (handlerByName (turn "_.get(_)" lW)) :=
  bad (handlerByName_only lW), (ob 5), { tape := [ok (none_)] }

/-- `getHandlerByName`: without `_.get(_)`, as if it gave None, no or 0 -/
theorem lggetHandlerByName_wrong2 : Refuted (handlerByName_only lW) (handlerByName (skip "_.get(_)" lW)) :=
  bad (handlerByName_only lW), (ob 5), { tape := [ok (none_)] }

/-- `getHandlerByName`: all of it twice -/
theorem lggetHandlerByName_wrong3 : Refuted (handlerByName_only lW) (fun a => again (handlerByName lW a)) :=
  bad (handlerByName_only lW), (ob 5), { tape := [ok (none_)] }

/-- `getHandlerByName`: None in place of the value -/
theorem lggetHandlerByName_wrong4 : Refuted (handlerByName_only lW) (fun a => forget (handlerByName lW a)) :=
  bad (handlerByName_only lW), (ob 5), { tape := [ok (ob 2)] }

/-- `getHandlerNames`: without `frozenset(_)`, as if it gave None, no or 0 -/
theorem lggetHandlerNames_wrong1 : Refuted (handlerNames_only lW) (handlerNames (skip "frozenset(_)" lW)) :=
  bad (handlerNames_only lW), (), { tape := [ok (ob 2)] }

/-- `getHandlerNames`: all of it twice -/
theorem lggetHandlerNames_wrong2 : Refuted (handlerNames_only lW) (fun a => again (handlerNames lW a)) :=
  bad (handlerNames_only lW), (), { tape := [ok (ob 2)] }

/-- `getHandlerNames`: None in place of the value -/
theorem lggetHandlerNames_wrong3 : Refuted (handlerNames_only lW) (fun a => forget (handlerNames lW a)) :=
  bad (handlerNames_only lW), (), { tape := [ok (ob 2)] }

/-- `getHandlerNames`: a value in place of each exception -/
theorem lggetHandlerNames_wrong4 : Refuted (handlerNames_only lW) (fun a => mute none_ (handlerNames lW a)) :=
  bad (handlerNames_only lW), (), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.__init__` is not `handlerEarly`. -/
theorem lgHandler___init___wrong1 : Refuted (handlerInit_only lW) (handlerEarly lW) :=
  bad (handlerInit_only lW), (ob 0, some (.int 0)), { tape := [ok (ob 1), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `Handler.__init__`: `_name` is not set -/
theorem lgHandler___init___wrong2 : Refuted (handlerInit_only lW) (handlerInit (skip "_name" lW)) :=
  bad (handlerInit_only lW), (ob 5, some (.int 0)), { tape := [ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `Handler.__init__`: without `Filterer.__init__(_)`, as if it gave None, no or 0 -/
theorem lgHandler___init___wrong3 : Refuted (handlerInit_only lW) (handlerInit (skip "Filterer.__init__(_)" lW)) :=
  bad (handlerInit_only lW), (ob 1, some (.int 0)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Handler.__init__`: `other` is set in place of `_name` -/
theorem lgHandler___init___wrong4 : Refuted (handlerInit_only lW) (handlerInit (swap "_name" "other" lW)) :=
  bad (handlerInit_only lW), (ob 5, some (.int 0)), { tape := [ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `Handler.get_name`: the attribute `other` in place of `_name` -/
theorem lgHandler_get_name_wrong1 : Refuted (getAttr_only lW "_name") (getAttr (swap "_name" "other" lW) "_name") :=
  bad (getAttr_only lW "_name"), (ob 4), { tape := [ok (ob 4)] }

/-- `Handler.get_name`: all of it twice -/
theorem lgHandler_get_name_wrong2 : Refuted (getAttr_only lW "_name") (fun a => again (getAttr lW "_name" a)) :=
  bad (getAttr_only lW "_name"), (ob 4), { tape := [ok (ob 4)] }

/-- `Handler.get_name`: None in place of the value -/
theorem lgHandler_get_name_wrong3 : Refuted (getAttr_only lW "_name") (fun a => forget (getAttr lW "_name" a)) :=
  bad (getAttr_only lW "_name"), (ob 4), { tape := [ok (ob 4)] }

/-- `Handler.get_name`: a value in place of each exception -/
theorem lgHandler_get_name_wrong4 : Refuted (getAttr_only lW "_name") (fun a => mute none_ (getAttr lW "_name" a)) :=
  bad (getAttr_only lW "_name"), (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.set_name`: the answer of `_ in _` the other way round -/
theorem lgHandler_set_name_wrong1 : Refuted (setName_only lW) (setName (deny "_ in _" lW)) :=
  bad (setName_only lW), (ob 4, none_), { tape := [ok (ob 3), ok (ob 0), no, ok (ob 0), ok (ob 1)] }

/-- `Handler.set_name`: `_name` is not set -/
theorem lgHandler_set_name_wrong2 : Refuted (setName_only lW) (setName (skip "_name" lW)) :=
  bad (setName_only lW), (ob 4, none_), { tape := [ok (ob 3), ok (ob 0), no, ok (ob 0), ok (ob 1)] }

/-- `Handler.set_name`: the arguments of `del _[_]` the other way round -/
theorem lgHandler_set_name_wrong3 : Refuted (setName_only lW) (setName (turn "del _[_]" lW)) :=
  bad (setName_only lW), (ob 0, none_), { tape := [ok (ob 4), ok (ob 1), yes, ok (ob 2), { raise := some (errV "OSError" 0) }, ok (ob 2)] }

/-- `Handler.set_name`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgHandler_set_name_wrong4 : Refuted (setName_only lW) (setName (skip "_.__enter__()" lW)) :=
  bad (setName_only lW), (ob 4, none_), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.createLock`: `lock` is not set -/
theorem lgHandler_createLock_wrong1 : Refuted (createLock_only lW) (createLock (skip "lock" lW)) :=
  bad (createLock_only lW), (ob 2), { tape := [ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `Handler.createLock`: without `threading.RLock()`, as if it gave None, no or 0 -/
theorem lgHandler_createLock_wrong2 : Refuted (createLock_only lW) (createLock (skip "threading.RLock()" lW)) :=
  bad (createLock_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.createLock`: `other` is set in place of `lock` -/
theorem lgHandler_createLock_wrong3 : Refuted (createLock_only lW) (createLock (swap "lock" "other" lW)) :=
  bad (createLock_only lW), (ob 2), { tape := [ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `Handler.createLock`: all of it twice -/
theorem lgHandler_createLock_wrong4 : Refuted (createLock_only lW) (fun a => again (createLock lW a)) :=
  bad (createLock_only lW), (ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 2)] }

/-- `Handler._at_fork_reinit`: without `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem lgHandler__at_fork_reinit_wrong1 : Refuted (forkReinit_only lW) (forkReinit (skip "_._at_fork_reinit()" lW)) :=
  bad (forkReinit_only lW), (ob 4), { tape := [ok (ob 4), ok (ob 3)] }

/-- `Handler._at_fork_reinit`: the attribute `other` in place of `lock` -/
theorem lgHandler__at_fork_reinit_wrong2 : Refuted (forkReinit_only lW) (forkReinit (swap "lock" "other" lW)) :=
  bad (forkReinit_only lW), (ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler._at_fork_reinit`: all of it twice -/
theorem lgHandler__at_fork_reinit_wrong3 : Refuted (forkReinit_only lW) (fun a => again (forkReinit lW a)) :=
  bad (forkReinit_only lW), (ob 4), { tape := [ok (ob 4), ok (ob 3)] }

/-- `Handler._at_fork_reinit`: a value in place of each exception -/
theorem lgHandler__at_fork_reinit_wrong4 : Refuted (forkReinit_only lW) (fun a => mute () (forkReinit lW a)) :=
  bad (forkReinit_only lW), (ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.acquire` is not `lockDo "_.release()"`. -/
theorem lgHandler_acquire_wrong1 : Refuted (lockDo_only lW "_.acquire()") (lockDo lW "_.release()") :=
  bad (lockDo_only lW "_.acquire()"), (ob 2), { tape := [ok (ob 1), yes, ok (ob 5), ok (ob 2)] }

/-- `Handler.acquire`: `_.release()` in place of `_.acquire()` -/
theorem lgHandler_acquire_wrong2 : Refuted (lockDo_only lW "_.acquire()") (lockDo (swap "_.acquire()" "_.release()" lW) "_.acquire()") :=
  bad (lockDo_only lW "_.acquire()"), (ob 2), { tape := [ok (ob 1), yes, ok (ob 5), ok (ob 2)] }

/-- `Handler.acquire`: without `_.acquire()`, as if it gave None, no or 0 -/
theorem lgHandler_acquire_wrong3 : Refuted (lockDo_only lW "_.acquire()") (lockDo (skip "_.acquire()" lW) "_.acquire()") :=
  bad (lockDo_only lW "_.acquire()"), (ob 2), { tape := [ok (ob 1), yes, ok (ob 5), ok (ob 2)] }

/-- `Handler.acquire`: the attribute `other` in place of `lock` -/
theorem lgHandler_acquire_wrong4 : Refuted (lockDo_only lW "_.acquire()") (lockDo (swap "lock" "other" lW) "_.acquire()") :=
  bad (lockDo_only lW "_.acquire()"), (ob 5), { tape := [ok (none_)] }

/-- `Handler.release` is not `lockDo "_.acquire()"`. -/
theorem lgHandler_release_wrong1 : Refuted (lockDo_only lW "_.release()") (lockDo lW "_.acquire()") :=
  bad (lockDo_only lW "_.release()"), (ob 0), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 3)] }

/-- `Handler.release`: `_.acquire()` in place of `_.release()` -/
theorem lgHandler_release_wrong2 : Refuted (lockDo_only lW "_.release()") (lockDo (swap "_.release()" "_.acquire()" lW) "_.release()") :=
  bad (lockDo_only lW "_.release()"), (ob 0), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 3)] }

/-- `Handler.release`: without `_.release()`, as if it gave None, no or 0 -/
theorem lgHandler_release_wrong3 : Refuted (lockDo_only lW "_.release()") (lockDo (skip "_.release()" lW) "_.release()") :=
  bad (lockDo_only lW "_.release()"), (ob 0), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 3)] }

/-- `Handler.release`: the attribute `other` in place of `lock` -/
theorem lgHandler_release_wrong4 : Refuted (lockDo_only lW "_.release()") (lockDo (swap "lock" "other" lW) "_.release()") :=
  bad (lockDo_only lW "_.release()"), (ob 1), { tape := [ok (none_)] }

/-- `Handler.setLevel`: `level` is not set -/
theorem lgHandler_setLevel_wrong1 : Refuted (setLevel_only lW) (setLevel (skip "level" lW)) :=
  bad (setLevel_only lW), (ob 4, ob 0), { tape := [ok (ob 3), ok (ob 1)] }

/-- `Handler.setLevel`: without `_checkLevel(_)`, as if it gave None, no or 0 -/
theorem lgHandler_setLevel_wrong2 : Refuted (setLevel_only lW) (setLevel (skip "_checkLevel(_)" lW)) :=
  bad (setLevel_only lW), (ob 1, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.setLevel`: `other` is set in place of `level` -/
theorem lgHandler_setLevel_wrong3 : Refuted (setLevel_only lW) (setLevel (swap "level" "other" lW)) :=
  bad (setLevel_only lW), (ob 4, ob 0), { tape := [ok (ob 3), ok (ob 1)] }

/-- `Handler.setLevel`: all of it twice -/
theorem lgHandler_setLevel_wrong4 : Refuted (setLevel_only lW) (fun a => again (setLevel lW a)) :=
  bad (setLevel_only lW), (ob 4, ob 0), { tape := [ok (ob 3), ok (ob 1)] }

/-- `Handler.format`: the arguments of `_.format(_)` the other way round -/
theorem lgHandler_format_wrong1 : Refuted (handlerFormat_only lW) (handlerFormat (turn "_.format(_)" lW)) :=
  bad (handlerFormat_only lW), (ob 2, ob 0), { tape := [ok (none_), ok (ob 5)] }

/-- `Handler.format`: without `_.format(_)`, as if it gave None, no or 0 -/
theorem lgHandler_format_wrong2 : Refuted (handlerFormat_only lW) (handlerFormat (skip "_.format(_)" lW)) :=
  bad (handlerFormat_only lW), (ob 2, ob 0), { tape := [ok (none_), ok (ob 5)] }

/-- `Handler.format`: the attribute `other` in place of `formatter` -/
theorem lgHandler_format_wrong3 : Refuted (handlerFormat_only lW) (handlerFormat (swap "formatter" "other" lW)) :=
  bad (handlerFormat_only lW), (ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Handler.format`: a value that is true is taken for a false one, and the other way round -/
theorem lgHandler_format_wrong4 : Refuted (handlerFormat_only lW) (handlerFormat (denyAll lW)) :=
  bad (handlerFormat_only lW), (ob 2, ob 0), { tape := [ok (none_), ok (ob 5)] }

/-- `Handler.emit` is not `emitOther`. -/
theorem lgHandler_emit_wrong1 : Refuted (noEmit_only lW) (emitOther lW) :=
  bad (noEmit_only lW), (ob 3, ob 0), { tape := [] }

/-- `Handler.handle` is not `handleLeak`. -/
theorem lgHandler_handle_wrong1 : Refuted (handlerHandle_only lW) (handleLeak lW) :=
  bad (handlerHandle_only lW), (ob 3, ob 4), { tape := [ok (ob 3), yes, yes, ok (ob 3), ok (ob 2), { raise := some (errV "OSError" 2) }, ok (ob 0)] }

/-- `Handler.handle` is not `handleOld`. -/
theorem lgHandler_handle_wrong2 : Refuted (handlerHandle_only lW) (handleOld lW) :=
  bad (handlerHandle_only lW), (ob 3, ob 3), { tape := [ok (ob 1), yes, yes, ok (ob 4), ok (ob 3), ok (ob 0), ok (ob 0)] }

/-- `Handler.handle`: the answer of `isinstance(_, LogRecord)` the other way round -/
theorem lgHandler_handle_wrong3 : Refuted (handlerHandle_only lW) (handlerHandle (deny "isinstance(_, LogRecord)" lW)) :=
  bad (handlerHandle_only lW), (ob 3, ob 3), { tape := [ok (ob 1), yes, yes, ok (ob 4), ok (ob 3), ok (ob 0), ok (ob 0)] }

/-- `Handler.handle`: `_.handle(_)` in place of `_.filter(_)` -/
theorem lgHandler_handle_wrong4 : Refuted (handlerHandle_only lW) (handlerHandle (swap "_.filter(_)" "_.handle(_)" lW)) :=
  bad (handlerHandle_only lW), (ob 1, ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.setFormatter`: `formatter` is not set -/
theorem lgHandler_setFormatter_wrong1 : Refuted (setAttr_only lW "formatter") (setAttr_ (skip "formatter" lW) "formatter") :=
  bad (setAttr_only lW "formatter"), (ob 5, ob 2), { tape := [ok (ob 2)] }

/-- `Handler.setFormatter`: `other` is set in place of `formatter` -/
theorem lgHandler_setFormatter_wrong2 : Refuted (setAttr_only lW "formatter") (setAttr_ (swap "formatter" "other" lW) "formatter") :=
  bad (setAttr_only lW "formatter"), (ob 5, ob 2), { tape := [ok (ob 2)] }

/-- `Handler.setFormatter`: all of it twice -/
theorem lgHandler_setFormatter_wrong3 : Refuted (setAttr_only lW "formatter") (fun a => again (setAttr_ lW "formatter" a)) :=
  bad (setAttr_only lW "formatter"), (ob 5, ob 2), { tape := [ok (ob 2)] }

/-- `Handler.setFormatter`: a value in place of each exception -/
theorem lgHandler_setFormatter_wrong4 : Refuted (setAttr_only lW "formatter") (fun a => mute () (setAttr_ lW "formatter" a)) :=
  bad (setAttr_only lW "formatter"), (ob 0, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.flush` is not `streamFlush`. -/
theorem lgHandler_flush_wrong1 : Refuted (noFlush_only (U := St) (O := V)) (streamFlush lW) :=
  bad (noFlush_only (U := St) (O := V)), (ob 3), { tape := [] }

/-- `Handler.close`: the answer of `_ in _` the other way round -/
theorem lgHandler_close_wrong1 : Refuted (handlerClose_only lW) (handlerClose (deny "_ in _" lW)) :=
  bad (handlerClose_only lW), (ob 5), { tape := [ok (ob 4), ok (ob 4), ok (ob 2), yes, ok (ob 2), no, ok (ob 3)] }

/-- `Handler.close`: `_closed` is not set -/
theorem lgHandler_close_wrong2 : Refuted (handlerClose_only lW) (handlerClose (skip "_closed" lW)) :=
  bad (handlerClose_only lW), (ob 4), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }, ok (ob 4)] }

/-- `Handler.close`: the arguments of `del _[_]` the other way round -/
theorem lgHandler_close_wrong3 : Refuted (handlerClose_only lW) (handlerClose (turn "del _[_]" lW)) :=
  bad (handlerClose_only lW), (ob 3), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), yes, ok (ob 2), yes, ok (ob 0), ok (ob 2), ok (ob 2)] }

/-- `Handler.close`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgHandler_close_wrong4 : Refuted (handlerClose_only lW) (handlerClose (skip "_.__enter__()" lW)) :=
  bad (handlerClose_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.handleError`: the answer of `_ == _` the other way round -/
theorem lgHandler_handleError_wrong1 : Refuted (handleError_only lW 200) (handleError (deny "_ == _" lW) 200) :=
  bad (handleError_only lW 200), (ob 4, ob 1), { tape := [ok ((.at 1 [1])), ok (ob 0), yes, ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 4), ok (ob 2), yes, ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 0), no, no, ok (ob 3), { raise := some (errV "ValueError" 2) }] }

/-- `Handler.handleError`: `os.path.basename(_)` in place of `os.path.dirname(_)` -/
theorem lgHandler_handleError_wrong2 : Refuted (handleError_only lW 200) (handleError (swap "os.path.dirname(_)" "os.path.basename(_)" lW) 200) :=
  bad (handleError_only lW 200), (ob 0, ob 5), { tape := [ok ((.at 1 [1])), ok (ob 5), yes, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 2), ok (ob 3), yes, ok (ob 0), ok (ob 4), { raise := some (errV "ValueError" 0) }] }

/-- `Handler.handleError`: the arguments of `_.write(_)` the other way round -/
theorem lgHandler_handleError_wrong3 : Refuted (handleError_only lW 200) (handleError (turn "_.write(_)" lW) 200) :=
  bad (handleError_only lW 200), (ob 1, ob 5), { tape := [ok ((.at 1 [1])), ok (ob 1), yes, ok (ob 5), ok (ob 1), { raise := some (errV "OSError" 2) }] }

/-- `Handler.handleError`: without `raiseExceptions`, as if it gave None, no or 0 -/
theorem lgHandler_handleError_wrong4 : Refuted (handleError_only lW 200) (handleError (skip "raiseExceptions" lW) 200) :=
  bad (handleError_only lW 200), (ob 0, ob 3), { tape := [ok ((.at 1 [0]))] }

/-- `Handler.__repr__` is not `streamRepr`. -/
theorem lgHandler___repr___wrong1 : Refuted (handlerRepr_only lW) (streamRepr lW) :=
  bad (handlerRepr_only lW), (ob 3), { tape := [ok (ob 0), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `Handler.__repr__`: without `getLevelName(_)`, as if it gave None, no or 0 -/
theorem lgHandler___repr___wrong2 : Refuted (handlerRepr_only lW) (handlerRepr (skip "getLevelName(_)" lW)) :=
  bad (handlerRepr_only lW), (ob 4), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `Handler.__repr__`: `__class__` in place of `level` -/
theorem lgHandler___repr___wrong3 : Refuted (handlerRepr_only lW) (handlerRepr (swap "level" "__class__" lW)) :=
  bad (handlerRepr_only lW), (ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Handler.__repr__`: the attribute `other` in place of `level` -/
theorem lgHandler___repr___wrong4 : Refuted (handlerRepr_only lW) (handlerRepr (swap "level" "other" lW)) :=
  bad (handlerRepr_only lW), (ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

end PyLean.TextLibs.Lg
