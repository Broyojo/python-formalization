import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SelectMod.Tape0
import PyLean.CoreLibs.SelectMod.MapsSpec
import PyLean.CoreLibs.SelectMod.MapsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_fileobj_to_fd` that takes a negative number -/
theorem fileobjToFd_wrong1 : Refuted (fileobjToFd_only sW) (fileobjToFd_w1 sW) :=
  bad (fileobjToFd_only sW), (.int (-1)), { tape := [yes] }
/-- A `_fileobj_to_fd` that lets a TypeError go on, as that of a `fileno` that gives None -/
theorem fileobjToFd_wrong2 : Refuted (fileobjToFd_only sW) (fileobjToFd_w2 sW) :=
  bad (fileobjToFd_only sW), (.int (-1)), { tape := [no, err "TypeError" 0, ok (ob 3)] }
/-- A `_fileobj_to_fd` that gives what `fileno()` gives, without `int` -/
theorem fileobjToFd_wrong3 : Refuted (fileobjToFd_only sW) (fileobjToFd_w3 sW) :=
  bad (fileobjToFd_only sW), (.int 3), { tape := [no, ok (ob 1), ok (.int 4)] }
/-- A `_fileobj_to_fd` that does not have the step `isinstance(_, int)`, as if it gave None, no or 0 -/
theorem fileobjToFd_wrong4 : Refuted (fileobjToFd_only sW) (fileobjToFd (skip "isinstance(_, int)" sW)) :=
  bad (fileobjToFd_only sW), (.int 3), { tape := [yes] }
/-- A `_SelectorMapping.__init__` that stores the map of the selector at that time -/
theorem mapInit_wrong1 : Refuted (mapInit_only sW) (mapInit_w1 sW) :=
  bad (mapInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 4)] }
/-- A `_SelectorMapping.__init__` that does not have the step `_selector`, as if it gave None, no or 0 -/
theorem mapInit_wrong2 : Refuted (mapInit_only sW) (mapInit (skip "_selector" sW)) :=
  bad (mapInit_only sW), ((ob 4), (ob 1)), { tape := [ok (ob 4)] }
/-- A `_SelectorMapping.__len__` that gives the length of the mapping of the selector, which is this one again -/
theorem mapLen_wrong1 : Refuted (mapLen_only sW) (mapLen_w1 sW) :=
  bad (mapLen_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3), is 0] }
/-- A `_SelectorMapping.__len__` that counts one less -/
theorem mapLen_wrong2 : Refuted (mapLen_only sW) (mapLen_w2 sW) :=
  bad (mapLen_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3), is 0] }
/-- A `_SelectorMapping.__len__` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem mapLen_wrong3 : Refuted (mapLen_only sW) (mapLen (skip "len(_)" sW)) :=
  bad (mapLen_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3), is 0] }
/-- A `_SelectorMapping.get` that looks for the file object itself in the dict -/
theorem mapGet_wrong1 : Refuted (mapGet_only sW) (mapGet_w1 sW) :=
  bad (mapGet_only sW), ((ob 3), (ob 0), (some (.at 0 []))), { tape := [ok (ob 5), ok (.int 3), ok (ob 4), ok (ob 1), ok (.at 0 [])] }
/-- A `_SelectorMapping.get` that forgets the default value -/
theorem mapGet_wrong2 : Refuted (mapGet_only sW) (mapGet_w2 sW) :=
  bad (mapGet_only sW), ((ob 4), (ob 0), (some (ob 2))), { tape := [ok (ob 1), ok (.int 3), ok (ob 0), ok (ob 1), ok (.at 0 [])] }
/-- A `_SelectorMapping.get` that gives the default value for a file object that is not valid too -/
theorem mapGet_wrong3 : Refuted (mapGet_only sW) (mapGet_w3 sW) :=
  bad (mapGet_only sW), ((ob 5), (ob 1), (some (.at 0 []))), { tape := [ok (ob 3), err "ValueError" 0] }
/-- A `_SelectorMapping.get` that does not have the step `_._fileobj_lookup(_)`, as if it gave None, no or 0 -/
theorem mapGet_wrong4 : Refuted (mapGet_only sW) (mapGet (skip "_._fileobj_lookup(_)" sW)) :=
  bad (mapGet_only sW), ((ob 3), (ob 2), (some (.at 0 []))), { tape := [ok (ob 3), err "OSError" 2] }
/-- A `_SelectorMapping.__getitem__` that gives None for a file object that is not registered -/
theorem mapItem_wrong1 : Refuted (mapItem_only sW) (mapItem_w1 sW) :=
  bad (mapItem_only sW), ((ob 1), (ob 3)), { tape := [ok (ob 4), ok (.int 0), ok (ob 4), ok (ob 1), ok (.at 0 []), txt ""] }
/-- A `_SelectorMapping.__getitem__` that names the number in place of the file object -/
theorem mapItem_wrong2 : Refuted (mapItem_only sW) (mapItem_w2 sW) :=
  bad (mapItem_only sW), ((ob 1), (ob 3)), { tape := [ok (ob 4), ok (.int 0), ok (ob 4), ok (ob 1), ok (.at 0 []), txt ""] }
/-- A `_SelectorMapping.__getitem__` that raises a ValueError -/
theorem mapItem_wrong3 : Refuted (mapItem_only sW) (mapItem_w3 sW) :=
  bad (mapItem_only sW), ((ob 1), (ob 3)), { tape := [ok (ob 4), ok (.int 0), ok (ob 4), ok (ob 1), ok (.at 0 []), txt ""] }
/-- A `_SelectorMapping.__getitem__` that does not have the step `_._fileobj_lookup(_)`, as if it gave None, no or 0 -/
theorem mapItem_wrong4 : Refuted (mapItem_only sW) (mapItem (skip "_._fileobj_lookup(_)" sW)) :=
  bad (mapItem_only sW), ((ob 3), (ob 0)), { tape := [ok (ob 4), err "OSError" 1] }
/-- A `_SelectorMapping.__iter__` that goes over the keys in place of the numbers -/
theorem mapIter_wrong1 : Refuted (mapIter_only sW) (mapIter_w1 sW) :=
  bad (mapIter_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 2)] }
/-- A `_SelectorMapping.__iter__` that goes over the mapping of the selector -/
theorem mapIter_wrong2 : Refuted (mapIter_only sW) (mapIter_w2 sW) :=
  bad (mapIter_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 2)] }
/-- A `_SelectorMapping.__iter__` that does not have the step `iter(_)`, as if it gave None, no or 0 -/
theorem mapIter_wrong3 : Refuted (mapIter_only sW) (mapIter (skip "iter(_)" sW)) :=
  bad (mapIter_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 2)] }
/-- A `BaseSelector.register` that gives None -/
theorem baseRegister_wrong1 : Refuted (baseRegister_only sW) (baseRegister_w1 sW) :=
  bad (baseRegister_only sW), ((ob 0), (ob 3), (ob 0), (some (.at 0 []))), { tape := [] }
/-- A `BaseSelector.unregister` that raises a RuntimeError -/
theorem baseUnregister_wrong1 : Refuted (baseUnregister_only sW) (baseUnregister_w1 sW) :=
  bad (baseUnregister_only sW), ((ob 1), (ob 1)), { tape := [] }
/-- A `BaseSelector.modify` that registers first -/
theorem baseModify_wrong1 : Refuted (baseModify_only sW) (baseModify_w1 sW) :=
  bad (baseModify_only sW), ((ob 3), (ob 0), (ob 5), (some (.at 0 []))), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `BaseSelector.modify` that forgets the data -/
theorem baseModify_wrong2 : Refuted (baseModify_only sW) (baseModify_w2 sW) :=
  bad (baseModify_only sW), ((ob 1), (ob 0), (ob 4), (some (ob 1))), { tape := [ok (ob 1), ok (ob 4)] }
/-- A `BaseSelector.modify` that gives the key from before -/
theorem baseModify_wrong3 : Refuted (baseModify_only sW) (baseModify_w3 sW) :=
  bad (baseModify_only sW), ((ob 3), (ob 0), (ob 5), (some (.at 0 []))), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `BaseSelector.modify` that does not have the step `_.unregister(_)`, as if it gave None, no or 0 -/
theorem baseModify_wrong4 : Refuted (baseModify_only sW) (baseModify (skip "_.unregister(_)" sW)) :=
  bad (baseModify_only sW), ((ob 3), (ob 0), (ob 5), (some (.at 0 []))), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `BaseSelector.select` that gives an empty list -/
theorem baseSelect_wrong1 : Refuted (baseSelect_only sW) (baseSelect_w1 sW) :=
  bad (baseSelect_only sW), ((ob 2), (some (.at 0 []))), { tape := [] }
/-- A `BaseSelector.close` that gives the selector -/
theorem baseClose_wrong1 : Refuted (baseClose_only sW) (baseClose_w1 sW) :=
  bad (baseClose_only sW), (ob 3), { tape := [] }
/-- A `BaseSelector.close` that does not know None as None -/
theorem baseClose_wrong2 : Refuted (baseClose_only sW) (baseClose (noNone sW)) :=
  bad (baseClose_only sW), (ob 3), { tape := [] }
/-- A `BaseSelector.get_key` that does not look whether the selector is closed -/
theorem baseGetKey_wrong1 : Refuted (baseGetKey_only sW) (baseGetKey_w1 sW) :=
  bad (baseGetKey_only sW), ((ob 4), (ob 3)), { tape := [ok (.at 0 [])] }
/-- A `BaseSelector.get_key` that asks for the truth of the map, so that an empty one counts as closed -/
theorem baseGetKey_wrong2 : Refuted (baseGetKey_only sW) (baseGetKey_w2 sW) :=
  bad (baseGetKey_only sW), ((ob 5), (ob 5)), { tape := [ok (ob 0), ok (ob 2)] }
/-- A `BaseSelector.get_key` that hides a ValueError too -/
theorem baseGetKey_wrong3 : Refuted (baseGetKey_only sW) (baseGetKey_w3 sW) :=
  bad (baseGetKey_only sW), ((ob 2), (ob 1)), { tape := [ok (ob 1), err "ValueError" 1] }
/-- A `BaseSelector.get_key` that does not have the step `_.get_map()`, as if it gave None, no or 0 -/
theorem baseGetKey_wrong4 : Refuted (baseGetKey_only sW) (baseGetKey (skip "_.get_map()" sW)) :=
  bad (baseGetKey_only sW), ((ob 4), (ob 3)), { tape := [ok (.at 0 [])] }
/-- A `BaseSelector.get_map` that gives None, as if it were closed -/
theorem baseGetMap_wrong1 : Refuted (baseGetMap_only sW) (baseGetMap_w1 sW) :=
  bad (baseGetMap_only sW), (ob 3), { tape := [] }
/-- A `BaseSelector.__enter__` that gives None -/
theorem baseEnter_wrong1 : Refuted (baseEnter_only sW) (baseEnter_w1 sW) :=
  bad (baseEnter_only sW), (ob 0), { tape := [] }
/-- A `BaseSelector.__exit__` that gives what `close` gives, so that a true value would hide an exception -/
theorem baseExit_wrong1 : Refuted (baseExit_only sW) (baseExit_w1 sW) :=
  bad (baseExit_only sW), ((ob 0), (tupV [])), { tape := [ok (ob 2)] }
/-- A `BaseSelector.__exit__` that does not close -/
theorem baseExit_wrong2 : Refuted (baseExit_only sW) (baseExit_w2 sW) :=
  bad (baseExit_only sW), ((ob 0), (tupV [])), { tape := [ok (ob 2)] }
/-- A `BaseSelector.__exit__` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem baseExit_wrong3 : Refuted (baseExit_only sW) (baseExit (skip "_.close()" sW)) :=
  bad (baseExit_only sW), ((ob 0), (tupV [])), { tape := [ok (ob 2)] }
/-- A `_BaseSelectorImpl.__init__` that makes the mapping of the dict -/
theorem implInit_wrong1 : Refuted (implInit_only sW) (implInit_w1 sW) :=
  bad (implInit_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2)] }
/-- A `_BaseSelectorImpl.__init__` that has no mapping -/
theorem implInit_wrong2 : Refuted (implInit_only sW) (implInit_w2 sW) :=
  bad (implInit_only sW), (ob 1), { tape := [ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2)] }
/-- A `_BaseSelectorImpl.__init__` that makes the mapping before the dict -/
theorem implInit_wrong3 : Refuted (implInit_only sW) (implInit_w3 sW) :=
  bad (implInit_only sW), (ob 0), { tape := [err "OSError" 1] }
/-- A `_BaseSelectorImpl.__init__` that does not have the step `{}`, as if it gave None, no or 0 -/
theorem implInit_wrong4 : Refuted (implInit_only sW) (implInit (skip "{}" sW)) :=
  bad (implInit_only sW), (ob 0), { tape := [err "OSError" 1] }
/-- A `_BaseSelectorImpl._fileobj_lookup` that does not look for a file object that has been closed -/
theorem implLookup_wrong1 : Refuted (implLookup_only sW 9) (implLookup_w1 sW 9) :=
  bad (implLookup_only sW 9), ((ob 1), (ob 3)), { tape := [err "ValueError" 2, err "OSError" 2] }
/-- A `_BaseSelectorImpl._fileobj_lookup` that looks also after another exception -/
theorem implLookup_wrong2 : Refuted (implLookup_only sW 9) (implLookup_w2 sW 9) :=
  bad (implLookup_only sW 9), ((ob 5), (ob 5)), { tape := [err "OSError" 0] }
/-- A `_BaseSelectorImpl._fileobj_lookup` that gives the key in place of its number -/
theorem implLookup_wrong3 : Refuted (implLookup_only sW 9) (implLookup_w3 sW 9) :=
  bad (implLookup_only sW 9), ((ob 5), (ob 0)), { tape := [err "ValueError" 0, ok (ob 2), ok (ob 1), ok (ob 4), item (ob 3), ok (ob 0), ok (.int 3)] }
/-- A `_BaseSelectorImpl._fileobj_lookup` that does not have the step `_fileobj_to_fd(_)`, as if it gave None, no or 0 -/
theorem implLookup_wrong4 : Refuted (implLookup_only sW 9) (implLookup (skip "_fileobj_to_fd(_)" sW) 9) :=
  bad (implLookup_only sW 9), ((ob 3), (ob 3)), { tape := [ok (.int 4)] }
/-- A `_BaseSelectorImpl.register` that takes an event 4 -/
theorem implRegister_wrong1 : Refuted (implRegister_only sW) (implRegister_w1 sW) :=
  bad (implRegister_only sW), ((ob 1), (ob 2), (.int 4), (some (.at 0 []))), { tape := [] }
/-- A `_BaseSelectorImpl.register` that takes no event for valid -/
theorem implRegister_wrong2 : Refuted (implRegister_only sW) (implRegister_w2 sW) :=
  bad (implRegister_only sW), ((ob 2), (ob 2), (.int 0), (some (.at 0 []))), { tape := [] }
/-- A `_BaseSelectorImpl.register` that registers a number a second time -/
theorem implRegister_wrong3 : Refuted (implRegister_only sW) (implRegister_w3 sW) :=
  bad (implRegister_only sW), ((ob 2), (ob 0), (.int 2), (some (ob 5))), { tape := [ok (.int 3), ok (ob 2), ok (.int 4), ok (ob 5), yes, ok (.int 0), txt ""] }
/-- A `_BaseSelectorImpl.register` that stores the key only in the result -/
theorem implRegister_wrong4 : Refuted (implRegister_only sW) (implRegister_w4 sW) :=
  bad (implRegister_only sW), ((ob 1), (ob 4), (.int 3), (some (.at 0 []))), { tape := [ok (.int 3), ok (ob 4), ok (.int 4), ok (ob 0), no, ok (ob 1), ok (.int 4), ok (ob 0)] }
/-- A `_BaseSelectorImpl.register` that does not have the step `_._fileobj_lookup(_)`, as if it gave None, no or 0 -/
theorem implRegister_wrong5 : Refuted (implRegister_only sW) (implRegister (skip "_._fileobj_lookup(_)" sW)) :=
  bad (implRegister_only sW), ((ob 3), (ob 2), (.int 3), (some (.at 0 []))), { tape := [err "OSError" 1] }
/-- A `_BaseSelectorImpl.unregister` that leaves the key in the dict -/
theorem implUnregister_wrong1 : Refuted (implUnregister_only sW) (implUnregister_w1 sW) :=
  bad (implUnregister_only sW), ((ob 2), (ob 5)), { tape := [ok (ob 2), ok (.int 4), ok (ob 1)] }
/-- A `_BaseSelectorImpl.unregister` that hides a ValueError of the lookup too -/
theorem implUnregister_wrong2 : Refuted (implUnregister_only sW) (implUnregister_w2 sW) :=
  bad (implUnregister_only sW), ((ob 4), (ob 2)), { tape := [err "OSError" 0] }
/-- A `_BaseSelectorImpl.unregister` that gives None if it is not registered -/
theorem implUnregister_wrong3 : Refuted (implUnregister_only sW) (implUnregister_w3 sW) :=
  bad (implUnregister_only sW), ((ob 5), (ob 1)), { tape := [err "KeyError" 1, txt "", ok (ob 5)] }
/-- A `_BaseSelectorImpl.unregister` that does not have the step `_._fileobj_lookup(_)`, as if it gave None, no or 0 -/
theorem implUnregister_wrong4 : Refuted (implUnregister_only sW) (implUnregister (skip "_._fileobj_lookup(_)" sW)) :=
  bad (implUnregister_only sW), ((ob 2), (ob 5)), { tape := [ok (ob 2), ok (.int 4), ok (ob 1)] }
/-- A `_BaseSelectorImpl.modify` that registers new events without the data -/
theorem implModify_wrong1 : Refuted (implModify_only sW) (implModify_w1 sW) :=
  bad (implModify_only sW), ((ob 4), (ob 5), (.int 3), (some (ob 3))), { tape := [ok (ob 0), ok (.int 3), ok (ob 0), ok (.int 1), ok (ob 1), ok (ob 1)] }
/-- A `_BaseSelectorImpl.modify` that does not store the key with the new data -/
theorem implModify_wrong2 : Refuted (implModify_only sW) (implModify_w2 sW) :=
  bad (implModify_only sW), ((ob 0), (ob 5), (.int 1), (some (.at 0 []))), { tape := [ok (ob 4), ok (.int 3), ok (ob 0), ok (.int 1), ok (ob 5), yes, ok (ob 1), ok (ob 2), ok (.int 4), ok (ob 2)] }
/-- A `_BaseSelectorImpl.modify` that gives the old key after a change of the data -/
theorem implModify_wrong3 : Refuted (implModify_only sW) (implModify_w3 sW) :=
  bad (implModify_only sW), ((ob 0), (ob 5), (.int 1), (some (.at 0 []))), { tape := [ok (ob 4), ok (.int 3), ok (ob 0), ok (.int 1), ok (ob 5), yes, ok (ob 1), ok (ob 2), ok (.int 4), ok (ob 2)] }
/-- A `_BaseSelectorImpl.modify` that takes it for the first registration without `unregister` -/
theorem implModify_wrong4 : Refuted (implModify_only sW) (implModify_w4 sW) :=
  bad (implModify_only sW), ((ob 4), (ob 4), (.int 2), (some (.at 0 []))), { tape := [ok (ob 5), ok (.int 0), ok (ob 4), ok (.int 5), ok (ob 5), ok (ob 3)] }
/-- A `_BaseSelectorImpl.modify` that does not have the step `_ != _`, as if it gave None, no or 0 -/
theorem implModify_wrong5 : Refuted (implModify_only sW) (implModify (skip "_ != _" sW)) :=
  bad (implModify_only sW), ((ob 4), (ob 0), (.int 3), (some (.at 0 []))), { tape := [ok (ob 0), ok (.int 4), ok (ob 4), ok (.int 3), ok (.at 0 []), no] }
/-- A `_BaseSelectorImpl.close` that keeps the map -/
theorem implClose_wrong1 : Refuted (implClose_only sW) (implClose_w1 sW) :=
  bad (implClose_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- A `_BaseSelectorImpl.close` that keeps the keys -/
theorem implClose_wrong2 : Refuted (implClose_only sW) (implClose_w2 sW) :=
  bad (implClose_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- A `_BaseSelectorImpl.close` that sets the dict to None -/
theorem implClose_wrong3 : Refuted (implClose_only sW) (implClose_w3 sW) :=
  bad (implClose_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- A `_BaseSelectorImpl.close` that does not have the step `_.clear()`, as if it gave None, no or 0 -/
theorem implClose_wrong4 : Refuted (implClose_only sW) (implClose (skip "_.clear()" sW)) :=
  bad (implClose_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- A `_BaseSelectorImpl.get_map` that gives the dict itself, which one could change -/
theorem implGetMap_wrong1 : Refuted (implGetMap_only sW) (implGetMap_w1 sW) :=
  bad (implGetMap_only sW), (ob 3), { tape := [ok (.at 0 [])] }
/-- A `_BaseSelectorImpl.get_map` that makes a new mapping each time, also after `close` -/
theorem implGetMap_wrong2 : Refuted (implGetMap_only sW) (implGetMap_w2 sW) :=
  bad (implGetMap_only sW), (ob 3), { tape := [ok (.at 0 [])] }
/-- A `_BaseSelectorImpl.get_map` that gives None -/
theorem implGetMap_wrong3 : Refuted (implGetMap_only sW) (implGetMap_w3 sW) :=
  bad (implGetMap_only sW), (ob 3), { tape := [ok (ob 4)] }
/-- A `SelectSelector.__init__` that has one set for both -/
theorem selInit_wrong1 : Refuted (selInit_only sW) (selInit_w1 sW) :=
  bad (selInit_only sW), (ob 1), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 1)] }
/-- A `SelectSelector.__init__` that does not call the base class -/
theorem selInit_wrong2 : Refuted (selInit_only sW) (selInit_w2 sW) :=
  bad (selInit_only sW), (ob 3), { tape := [err "OSError" 2] }
/-- A `SelectSelector.__init__` that does not have the step `super().__init__()`, as if it gave None, no or 0 -/
theorem selInit_wrong3 : Refuted (selInit_only sW) (selInit (skip "super().__init__()" sW)) :=
  bad (selInit_only sW), (ob 3), { tape := [err "OSError" 2] }
/-- A `SelectSelector.register` that exchanges the two sets -/
theorem selRegister_wrong1 : Refuted (selRegister_only sW) (selRegister_w1 sW) :=
  bad (selRegister_only sW), ((ob 5), (ob 4), (.int 1), (some (.at 0 []))), { tape := [ok (ob 2), ok (ob 0), ok (.int 4), ok (ob 2)] }
/-- A `SelectSelector.register` that watches for reading only -/
theorem selRegister_wrong2 : Refuted (selRegister_only sW) (selRegister_w2 sW) :=
  bad (selRegister_only sW), ((ob 4), (ob 0), (.int 2), (some (.at 0 []))), { tape := [ok (ob 4), ok (ob 5), ok (.int 3), ok (ob 4)] }
/-- A `SelectSelector.register` that forgets the data -/
theorem selRegister_wrong3 : Refuted (selRegister_only sW) (selRegister_w3 sW) :=
  bad (selRegister_only sW), ((ob 3), (ob 0), (.int 0), (some (ob 3))), { tape := [ok (ob 1)] }
/-- A `SelectSelector.register` that does not have the step `super().register(_, _, _)`, as if it gave None, no or 0 -/
theorem selRegister_wrong4 : Refuted (selRegister_only sW) (selRegister (skip "super().register(_, _, _)" sW)) :=
  bad (selRegister_only sW), ((ob 5), (ob 0), (.int 0), (some (.at 0 []))), { tape := [ok (ob 3)] }
/-- A `SelectSelector.unregister` that goes on waiting until one can write -/
theorem selUnregister_wrong1 : Refuted (selUnregister_only sW) (selUnregister_w1 sW) :=
  bad (selUnregister_only sW), ((ob 1), (ob 0)), { tape := [ok (ob 4), ok (ob 4), ok (.int 0), ok (ob 5), ok (ob 3), ok (.int 4), ok (ob 2)] }
/-- A `SelectSelector.unregister` that removes it, which is a KeyError if it is not there -/
theorem selUnregister_wrong2 : Refuted (selUnregister_only sW) (selUnregister_w2 sW) :=
  bad (selUnregister_only sW), ((ob 5), (ob 1)), { tape := [ok (ob 3), ok (ob 2), ok (.int 4), err "OSError" 1] }
/-- A `SelectSelector.unregister` that does not have the step `super().unregister(_)`, as if it gave None, no or 0 -/
theorem selUnregister_wrong3 : Refuted (selUnregister_only sW) (selUnregister (skip "super().unregister(_)" sW)) :=
  bad (selUnregister_only sW), ((ob 1), (ob 4)), { tape := [err "OSError" 0] }
/-- A `SelectSelector.select` that gives the events that it was not asked for too -/
theorem selSelect_wrong1 : Refuted (selSelect_only sW 9) (selSelect_w1 sW 9) :=
  bad (selSelect_only sW 9), ((ob 4), (some (ob 4))), { tape := [ok (ob 3), ok (ob 3), ok (ob 1), ok (tupV [(ob 3), (ob 3), (ob 2)]), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 2), item (ob 4), ok (ob 1), yes, yes, yes, ok (.int 0), {}] }
/-- A `SelectSelector.select` that exchanges reading and writing -/
theorem selSelect_wrong2 : Refuted (selSelect_only sW 9) (selSelect_w2 sW 9) :=
  bad (selSelect_only sW 9), ((ob 5), (some (.at 0 []))), { tape := [ok (ob 2), ok (ob 5), ok (tupV [(ob 0), (ob 0), (ob 0)]), ok (ob 4), ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 5), item (ob 5), ok (ob 0), yes, yes, no, ok (ob 3), ok (.int 5), ok (.int 0), {}] }
/-- A `SelectSelector.select` that lets an InterruptedError go on -/
theorem selSelect_wrong3 : Refuted (selSelect_only sW 9) (selSelect_w3 sW 9) :=
  bad (selSelect_only sW 9), ((ob 4), (some (.at 0 []))), { tape := [err "InterruptedError" 1] }
/-- A `SelectSelector.select` that passes a negative timeout on -/
theorem selSelect_wrong4 : Refuted (selSelect_only sW 9) (selSelect_w4 sW 9) :=
  bad (selSelect_only sW 9), ((ob 2), (some (.int 0))), { tape := [err "OSError" 2] }
/-- A `SelectSelector.select` that does not have the step `_._select(_, _, _, _)`, as if it gave None, no or 0 -/
theorem selSelect_wrong5 : Refuted (selSelect_only sW 9) (selSelect (skip "_._select(_, _, _, _)" sW) 9) :=
  bad (selSelect_only sW 9), ((ob 3), (some (.at 0 []))), { tape := [ok (ob 5), ok (ob 2), ok (ob 1), ok (tupV [(ob 1)])] }
end PyLean.CoreLibs.SelectMod
