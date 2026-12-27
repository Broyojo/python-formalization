import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `iselement`: asks for the class in place of the attribute `tag` -/
theorem etiselement_wrong1 : Refuted (isElement_only eW) (isElement (swap "hasattr(_, 'tag')" "isinstance(_, Element)" eW)) :=
  bad (isElement_only eW), (.int 0), { tape := [yes] }

/-- `iselement`: the opposite of what `hasattr(_, 'tag')` says -/
theorem etiselement_wrong2 : Refuted (isElement_only eW) (isElement (deny "hasattr(_, 'tag')" eW)) :=
  bad (isElement_only eW), (.int 0), { tape := [yes] }

/-- `iselement`: None in place of its value -/
theorem etiselement_wrong3 : Refuted (isElement_only eW) (fun a => forget (isElement eW a)) :=
  bad (isElement_only eW), (.int 0), { tape := [yes] }

/-- `iselement`: does all of it twice -/
theorem etiselement_wrong4 : Refuted (isElement_only eW) (fun a => again (isElement eW a)) :=
  bad (isElement_only eW), (.int 0), { tape := [yes] }

/-- `Element.__init__`: keeps the given dict itself, without the keywords, in place of a new dict -/
theorem etElement___init___wrong1 : Refuted (elemInit_only eW) (elemInit (skip1 "{**_, **_}" eW)) :=
  bad (elemInit_only eW), (none_, .int 0, none, ob 0), { tape := [yes, ok (.int 0), { raise := some (errV "OSError" 2) }] }

/-- `Element.__init__`: the opposite of what `isinstance(_, (dict, frozendict))` says -/
theorem etElement___init___wrong2 : Refuted (elemInit_only eW) (elemInit (deny "isinstance(_, (dict, frozendict))" eW)) :=
  bad (elemInit_only eW), (tx "", ob 5, some (.int 0), ob 4), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `Element.__init__`: without `.tag=` -/
theorem etElement___init___wrong3 : Refuted (elemInit_only eW) (elemInit (skip "tag" eW)) :=
  bad (elemInit_only eW), (tx "x", tx "x", some (.int 0), ob 1), { tape := [yes, { raise := some (errV "OSError" 2) }] }

/-- `Element.__init__`: does all of it twice -/
theorem etElement___init___wrong4 : Refuted (elemInit_only eW) (fun a => again (elemInit eW a)) :=
  bad (elemInit_only eW), (none_, ob 1, some (ob 5), .int 0), { tape := [yes, ok (tx ""), ok (.int 0), ok none_, ok (.int 0), ok (ob 3)] }

/-- `Element.__repr__`: shows the text in place of the tag -/
theorem etElement___repr___wrong1 : Refuted (elemRepr_only eW) (elemRepr (swap "tag" "text" eW)) :=
  bad (elemRepr_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), is 1, { t := cs "" }] }

/-- `Element.__repr__`: None in place of its value -/
theorem etElement___repr___wrong2 : Refuted (elemRepr_only eW) (fun a => forget (elemRepr eW a)) :=
  bad (elemRepr_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), is 1, { t := cs "" }] }

/-- `Element.__repr__`: without `id(_)`, as if it gave None or 0 -/
theorem etElement___repr___wrong3 : Refuted (elemRepr_only eW) (elemRepr (skip "id(_)" eW)) :=
  bad (elemRepr_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), is 1, { t := cs "" }] }

/-- `Element.__repr__`: does all of it twice -/
theorem etElement___repr___wrong4 : Refuted (elemRepr_only eW) (fun a => again (elemRepr eW a)) :=
  bad (elemRepr_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), is 1, { t := cs "" }] }

/-- `Element.makeelement`: makes an Element, whatever the class of the element is -/
theorem etElement_makeelement_wrong1 : Refuted (makeElement_only eW) (makePlain eW) :=
  bad (makeElement_only eW), (.int 0, .int 0, none_), { tape := [ok (.int 0), ok (ob 1)] }

/-- `Element.makeelement`: None in place of its value -/
theorem etElement_makeelement_wrong2 : Refuted (makeElement_only eW) (fun a => forget (makeElement eW a)) :=
  bad (makeElement_only eW), (.int 0, .int 0, none_), { tape := [ok (.int 0), ok (ob 1)] }

/-- `Element.makeelement`: without `_(_, _)`, as if it gave None or 0 -/
theorem etElement_makeelement_wrong3 : Refuted (makeElement_only eW) (makeElement (skip "_(_, _)" eW)) :=
  bad (makeElement_only eW), (.int 0, .int 0, none_), { tape := [ok (.int 0), ok (ob 1)] }

/-- `Element.makeelement`: does all of it twice -/
theorem etElement_makeelement_wrong4 : Refuted (makeElement_only eW) (fun a => again (makeElement eW a)) :=
  bad (makeElement_only eW), (.int 0, .int 0, none_), { tape := [ok (.int 0), ok (ob 1)] }

/-- `Element.__copy__`: a copy without the tail -/
theorem etElement___copy___wrong1 : Refuted (elemCopy_only eW) (elemCopy (skip "tail" eW)) :=
  bad (elemCopy_only eW), (ob 2), { tape := [ok (.int 0), ok (ob 1), ok (ob 0), ok (.int 0), ok (tx ""), ok (.int 0), ok (tx ""), ok (ob 5)] }

/-- `Element.__copy__`: None in place of its value -/
theorem etElement___copy___wrong2 : Refuted (elemCopy_only eW) (fun a => forget (elemCopy eW a)) :=
  bad (elemCopy_only eW), (ob 2), { tape := [ok (.int 0), ok (ob 1), ok (ob 0), ok (.int 0), ok (tx ""), ok (.int 0), ok (tx ""), ok (ob 5)] }

/-- `Element.__copy__`: without `_.makeelement(_, _)`, as if it gave None or 0 -/
theorem etElement___copy___wrong3 : Refuted (elemCopy_only eW) (elemCopy (skip "_.makeelement(_, _)" eW)) :=
  bad (elemCopy_only eW), (.int 0), { tape := [ok none_, ok none_, { raise := some (errV "KeyError" 1) }] }

/-- `Element.__copy__`: does all of it twice -/
theorem etElement___copy___wrong4 : Refuted (elemCopy_only eW) (fun a => again (elemCopy eW a)) :=
  bad (elemCopy_only eW), (ob 2), { tape := [ok (.int 0), ok (ob 1), ok (ob 0), ok (.int 0), ok (tx ""), ok (.int 0), ok (tx ""), ok (ob 5)] }

/-- `Element.__len__`: counts the attributes -/
theorem etElement___len___wrong1 : Refuted (elemLen_only eW) (elemLen (swap "_children" "attrib" eW)) :=
  bad (elemLen_only eW), (.int 0), { tape := [ok (.int 0), is 0] }

/-- `Element.__len__`: None in place of its value -/
theorem etElement___len___wrong2 : Refuted (elemLen_only eW) (fun a => forget (elemLen eW a)) :=
  bad (elemLen_only eW), (.int 0), { tape := [ok (.int 0), is 0] }

/-- `Element.__len__`: without `len(_)`, as if it gave None or 0 -/
theorem etElement___len___wrong3 : Refuted (elemLen_only eW) (elemLen (skip "len(_)" eW)) :=
  bad (elemLen_only eW), (.int 0), { tape := [ok (.int 0), is 0] }

/-- `Element.__len__`: does all of it twice -/
theorem etElement___len___wrong4 : Refuted (elemLen_only eW) (fun a => again (elemLen eW a)) :=
  bad (elemLen_only eW), (.int 0), { tape := [ok (.int 0), is 0] }

/-- `Element.__bool__`: gives no warning -/
theorem etElement___bool___wrong1 : Refuted (elemBool_only eW) (elemBool (skip "warnings.warn(_, _, stacklevel=_)" eW)) :=
  bad (elemBool_only eW), (.int 0), { tape := [ok (.int 0), ok none_, is 0] }

/-- `Element.__bool__`: None in place of its value -/
theorem etElement___bool___wrong2 : Refuted (elemBool_only eW) (fun a => forget (elemBool eW a)) :=
  bad (elemBool_only eW), (.int 0), { tape := [ok (.int 0), ok none_, is 0] }

/-- `Element.__bool__`: without `len(_)`, as if it gave None or 0 -/
theorem etElement___bool___wrong3 : Refuted (elemBool_only eW) (elemBool (skip "len(_)" eW)) :=
  bad (elemBool_only eW), (.int 0), { tape := [ok (.int 0), ok none_, is 0] }

/-- `Element.__bool__`: does all of it twice -/
theorem etElement___bool___wrong4 : Refuted (elemBool_only eW) (fun a => again (elemBool eW a)) :=
  bad (elemBool_only eW), (.int 0), { tape := [ok (.int 0), ok none_, is 0] }

/-- `Element.__getitem__`: looks into the attributes -/
theorem etElement___getitem___wrong1 : Refuted (elemGetItem_only eW) (elemGetItem (swap "_children" "attrib" eW)) :=
  bad (elemGetItem_only eW), (.int 0, .int 0), { tape := [ok (tx ""), ok (.int 0)] }

/-- `Element.__getitem__`: None in place of its value -/
theorem etElement___getitem___wrong2 : Refuted (elemGetItem_only eW) (fun a => forget (elemGetItem eW a)) :=
  bad (elemGetItem_only eW), (.int 0, .int 0), { tape := [ok (tx ""), ok (.int 0)] }

/-- `Element.__getitem__`: without `_[_]`, as if it gave None or 0 -/
theorem etElement___getitem___wrong3 : Refuted (elemGetItem_only eW) (elemGetItem (skip "_[_]" eW)) :=
  bad (elemGetItem_only eW), (.int 0, .int 0), { tape := [ok (tx ""), ok (.int 0)] }

/-- `Element.__getitem__`: does all of it twice -/
theorem etElement___getitem___wrong4 : Refuted (elemGetItem_only eW) (fun a => again (elemGetItem eW a)) :=
  bad (elemGetItem_only eW), (.int 0, .int 0), { tape := [ok (tx ""), ok (.int 0)] }

/-- `Element.__setitem__`: takes any object as a child -/
theorem etElement___setitem___wrong1 : Refuted (elemSetItem_only eW fuel) (elemSetItem (skip "_._assert_is_element(_)" eW) fuel) :=
  bad (elemSetItem_only eW fuel), (.int 0, .int 0, ob 5), { tape := [no, ok (.int 0), ok (ob 5), ok (.int 0)] }

/-- `Element.__setitem__`: the opposite of what `isinstance(_, slice)` says -/
theorem etElement___setitem___wrong2 : Refuted (elemSetItem_only eW fuel) (elemSetItem (deny "isinstance(_, slice)" eW) fuel) :=
  bad (elemSetItem_only eW fuel), (.int 0, .int 0, ob 5), { tape := [no, ok (.int 0), ok (ob 5), ok (.int 0)] }

/-- `Element.__setitem__`: without `_[_] = _`, as if it gave None or 0 -/
theorem etElement___setitem___wrong3 : Refuted (elemSetItem_only eW fuel) (elemSetItem (skip "_[_] = _" eW) fuel) :=
  bad (elemSetItem_only eW fuel), (.int 0, .int 0, ob 5), { tape := [no, ok (.int 0), ok (ob 5), ok (.int 0)] }

/-- `Element.__setitem__`: does all of it twice -/
theorem etElement___setitem___wrong4 : Refuted (elemSetItem_only eW fuel) (fun a => again (elemSetItem eW fuel a)) :=
  bad (elemSetItem_only eW fuel), (.int 0, .int 0, ob 5), { tape := [no, ok (.int 0), ok (ob 5), ok (.int 0)] }

/-- `Element.__delitem__`: deletes an attribute -/
theorem etElement___delitem___wrong1 : Refuted (elemDelItem_only eW) (elemDelItem (swap "_children" "attrib" eW)) :=
  bad (elemDelItem_only eW), (.int 0, tx "x"), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.__delitem__`: without `del _[_]`, as if it gave None or 0 -/
theorem etElement___delitem___wrong2 : Refuted (elemDelItem_only eW) (elemDelItem (skip "del _[_]" eW)) :=
  bad (elemDelItem_only eW), (.int 0, tx "x"), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.__delitem__`: does all of it twice -/
theorem etElement___delitem___wrong3 : Refuted (elemDelItem_only eW) (fun a => again (elemDelItem eW a)) :=
  bad (elemDelItem_only eW), (.int 0, tx "x"), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.__delitem__`: another attribute than `_children` -/
theorem etElement___delitem___wrong4 : Refuted (elemDelItem_only eW) (elemDelItem (swap "_children" "_children_" eW)) :=
  bad (elemDelItem_only eW), (.int 0, tx "x"), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.append`: takes any object as a child -/
theorem etElement_append_wrong1 : Refuted (elemAppend_only eW) (elemAppend (skip "_._assert_is_element(_)" eW)) :=
  bad (elemAppend_only eW), (ob 1, .int 0), { tape := [ok none_, ok (.int 0), ok (.int 0)] }

/-- `Element.append`: without `_.append(_)`, as if it gave None or 0 -/
theorem etElement_append_wrong2 : Refuted (elemAppend_only eW) (elemAppend (skip "_.append(_)" eW)) :=
  bad (elemAppend_only eW), (ob 1, .int 0), { tape := [ok none_, ok (.int 0), ok (.int 0)] }

/-- `Element.append`: does all of it twice -/
theorem etElement_append_wrong3 : Refuted (elemAppend_only eW) (fun a => again (elemAppend eW a)) :=
  bad (elemAppend_only eW), (ob 1, .int 0), { tape := [ok none_, ok (.int 0), ok (.int 0)] }

/-- `Element.append`: another attribute than `_children` -/
theorem etElement_append_wrong4 : Refuted (elemAppend_only eW) (elemAppend (swap "_children" "_children_" eW)) :=
  bad (elemAppend_only eW), (ob 1, .int 0), { tape := [ok none_, ok (.int 0), ok (.int 0)] }

/-- `Element.extend`: looks at all elements before it adds the first -/
theorem etElement_extend_wrong1 : Refuted (elemExtend_only eW fuel) (extendLate eW fuel) :=
  bad (elemExtend_only eW fuel), (.int 0, tx ""), { tape := [ok (.int 0), {}] }

/-- `Element.extend`: without `iter(_)`, as if it gave None or 0 -/
theorem etElement_extend_wrong2 : Refuted (elemExtend_only eW fuel) (elemExtend (skip "iter(_)" eW) fuel) :=
  bad (elemExtend_only eW fuel), (.int 0, tx ""), { tape := [ok (.int 0), {}] }

/-- `Element.extend`: does all of it twice -/
theorem etElement_extend_wrong3 : Refuted (elemExtend_only eW fuel) (fun a => again (elemExtend eW fuel a)) :=
  bad (elemExtend_only eW fuel), (.int 0, tx ""), { tape := [ok (.int 0), {}] }

/-- `Element.extend`: another attribute than `_children` -/
theorem etElement_extend_wrong4 : Refuted (elemExtend_only eW fuel) (elemExtend (swap "_children" "_children_" eW) fuel) :=
  bad (elemExtend_only eW fuel), (none_, .int 0), { tape := [ok (ob 1), { stop := false, o := (.int 0) }, ok (.int 0), ok (ob 5), ok none_, {}] }

/-- `Element.insert`: puts each element first -/
theorem etElement_insert_wrong1 : Refuted (elemInsert_only eW) (fun (a, _, x) => elemInsert eW (a, .int 0, x)) :=
  bad (elemInsert_only eW), (.int 0, ob 5, .int 0), { tape := [ok (tx ""), ok (tx ""), ok (.int 0)] }

/-- `Element.insert`: without `_._assert_is_element(_)`, as if it gave None or 0 -/
theorem etElement_insert_wrong2 : Refuted (elemInsert_only eW) (elemInsert (skip "_._assert_is_element(_)" eW)) :=
  bad (elemInsert_only eW), (.int 0, .int 0, .int 0), { tape := [ok (.at 1 [1]), ok none_, ok none_] }

/-- `Element.insert`: does all of it twice -/
theorem etElement_insert_wrong3 : Refuted (elemInsert_only eW) (fun a => again (elemInsert eW a)) :=
  bad (elemInsert_only eW), (.int 0, .int 0, .int 0), { tape := [ok (.at 1 [1]), ok none_, ok none_] }

/-- `Element.insert`: another attribute than `_children` -/
theorem etElement_insert_wrong4 : Refuted (elemInsert_only eW) (elemInsert (swap "_children" "_children_" eW)) :=
  bad (elemInsert_only eW), (.int 0, .int 0, .int 0), { tape := [ok (.at 1 [1]), ok none_, ok none_] }

/-- `Element._assert_is_element`: takes every object with a `tag` -/
theorem etElement__assert_is_element_wrong1 : Refuted (assertElem_only eW) (assertElem (swap "isinstance(_, _Element_Py)" "hasattr(_, 'tag')" eW)) :=
  bad (assertElem_only eW), (.int 0, .int 0), { tape := [yes] }

/-- `Element._assert_is_element`: the opposite of what `isinstance(_, _Element_Py)` says -/
theorem etElement__assert_is_element_wrong2 : Refuted (assertElem_only eW) (assertElem (deny "isinstance(_, _Element_Py)" eW)) :=
  bad (assertElem_only eW), (.int 0, .int 0), { tape := [yes] }

/-- `Element._assert_is_element`: without `type(_)`, as if it gave None or 0 -/
theorem etElement__assert_is_element_wrong3 : Refuted (assertElem_only eW) (assertElem (skip "type(_)" eW)) :=
  bad (assertElem_only eW), (ob 0, .int 0), { tape := [no, ok (.int 0), ok (.int 0), ok (.int 0)] }

/-- `Element._assert_is_element`: does all of it twice -/
theorem etElement__assert_is_element_wrong4 : Refuted (assertElem_only eW) (fun a => again (assertElem eW a)) :=
  bad (assertElem_only eW), (.int 0, .int 0), { tape := [yes] }

/-- `Element.remove`: raises nothing for an element that is not there -/
theorem etElement_remove_wrong1 : Refuted (elemRemove_only eW) (fun a => mute () (elemRemove eW a)) :=
  bad (elemRemove_only eW), (.int 0, .int 0), { tape := [{ raise := some (errV "KeyError" 2) }] }

/-- `Element.remove`: no `except ValueError` -/
theorem etElement_remove_wrong2 : Refuted (elemRemove_only eW) (elemRemove (lose "ValueError" eW)) :=
  bad (elemRemove_only eW), (tx "", ob 3), { tape := [{ raise := some (errV "ValueError" 1) }, { raise := some (errV "OSError" 2) }] }

/-- `Element.remove`: the opposite of what `isinstance(_, type)` says -/
theorem etElement_remove_wrong3 : Refuted (elemRemove_only eW) (elemRemove (deny "isinstance(_, type)" eW)) :=
  bad (elemRemove_only eW), (none_, none_), { tape := [{ raise := some (errV "ValueError" 1) }, no, yes, { t := cs "b/c" }, { t := cs "a" }, ok (.int 0)] }

/-- `Element.remove`: without `_.remove(_)`, as if it gave None or 0 -/
theorem etElement_remove_wrong4 : Refuted (elemRemove_only eW) (elemRemove (skip "_.remove(_)" eW)) :=
  bad (elemRemove_only eW), (.int 0, .int 0), { tape := [ok (.int 0), ok (ob 1)] }

/-- `Element.find`: gives all that match, not the first -/
theorem etElement_find_wrong1 : Refuted (elemFind_only eW) (elemFindall eW) :=
  bad (elemFind_only eW), (none_, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.find`: None in place of its value -/
theorem etElement_find_wrong2 : Refuted (elemFind_only eW) (fun a => forget (elemFind eW a)) :=
  bad (elemFind_only eW), (none_, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.find`: without `ElementPath.find(_, _, _)`, as if it gave None or 0 -/
theorem etElement_find_wrong3 : Refuted (elemFind_only eW) (elemFind (skip "ElementPath.find(_, _, _)" eW)) :=
  bad (elemFind_only eW), (none_, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.find`: does all of it twice -/
theorem etElement_find_wrong4 : Refuted (elemFind_only eW) (fun a => again (elemFind eW a)) :=
  bad (elemFind_only eW), (none_, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.findtext`: takes the default for the namespaces and the other way round -/
theorem etElement_findtext_wrong1 : Refuted (elemFindtext_only eW) (fun (a, p, d, n) => elemFindtext eW (a, p, n, d)) :=
  bad (elemFindtext_only eW), (.int 0, tx "", some (.int 0), some (.at 1 [1])), { tape := [ok (.int 0)] }

/-- `Element.findtext`: None in place of its value -/
theorem etElement_findtext_wrong2 : Refuted (elemFindtext_only eW) (fun a => forget (elemFindtext eW a)) :=
  bad (elemFindtext_only eW), (.int 0, tx "", some (.int 0), some (.at 1 [1])), { tape := [ok (.int 0)] }

/-- `Element.findtext`: without `ElementPath.findtext(_, _, _, _)`, as if it gave None or 0 -/
theorem etElement_findtext_wrong3 : Refuted (elemFindtext_only eW) (elemFindtext (skip "ElementPath.findtext(_, _, _, _)" eW)) :=
  bad (elemFindtext_only eW), (.int 0, tx "", some (.int 0), some (.at 1 [1])), { tape := [ok (.int 0)] }

/-- `Element.findtext`: does all of it twice -/
theorem etElement_findtext_wrong4 : Refuted (elemFindtext_only eW) (fun a => again (elemFindtext eW a)) :=
  bad (elemFindtext_only eW), (.int 0, tx "", some (.int 0), some (.at 1 [1])), { tape := [ok (.int 0)] }

/-- `Element.findall`: gives an iterator, not a list -/
theorem etElement_findall_wrong1 : Refuted (elemFindall_only eW) (elemIterfind eW) :=
  bad (elemFindall_only eW), (.int 0, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.findall`: None in place of its value -/
theorem etElement_findall_wrong2 : Refuted (elemFindall_only eW) (fun a => forget (elemFindall eW a)) :=
  bad (elemFindall_only eW), (.int 0, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.findall`: without `ElementPath.findall(_, _, _)`, as if it gave None or 0 -/
theorem etElement_findall_wrong3 : Refuted (elemFindall_only eW) (elemFindall (skip "ElementPath.findall(_, _, _)" eW)) :=
  bad (elemFindall_only eW), (.int 0, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.findall`: does all of it twice -/
theorem etElement_findall_wrong4 : Refuted (elemFindall_only eW) (fun a => again (elemFindall eW a)) :=
  bad (elemFindall_only eW), (.int 0, none_, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.iterfind`: gives a list, not an iterator -/
theorem etElement_iterfind_wrong1 : Refuted (elemIterfind_only eW) (elemFindall eW) :=
  bad (elemIterfind_only eW), (.int 0, ob 5, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.iterfind`: None in place of its value -/
theorem etElement_iterfind_wrong2 : Refuted (elemIterfind_only eW) (fun a => forget (elemIterfind eW a)) :=
  bad (elemIterfind_only eW), (.int 0, ob 5, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.iterfind`: without `ElementPath.iterfind(_, _, _)`, as if it gave None or 0 -/
theorem etElement_iterfind_wrong3 : Refuted (elemIterfind_only eW) (elemIterfind (skip "ElementPath.iterfind(_, _, _)" eW)) :=
  bad (elemIterfind_only eW), (.int 0, ob 5, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.iterfind`: does all of it twice -/
theorem etElement_iterfind_wrong4 : Refuted (elemIterfind_only eW) (fun a => again (elemIterfind eW a)) :=
  bad (elemIterfind_only eW), (.int 0, ob 5, some (.int 0)), { tape := [ok (.int 0)] }

/-- `Element.clear`: keeps the tail -/
theorem etElement_clear_wrong1 : Refuted (elemClear_only eW) (elemClear (skip "tail" eW)) :=
  bad (elemClear_only eW), (tx ""), { tape := [ok (.int 0), ok none_, ok (ob 1), ok (ob 3), ok (.int 0), ok (.int 0)] }

/-- `Element.clear`: without `_.clear()`, as if it gave None or 0 -/
theorem etElement_clear_wrong2 : Refuted (elemClear_only eW) (elemClear (skip "_.clear()" eW)) :=
  bad (elemClear_only eW), (.int 0), { tape := [ok (.int 0), { raise := some (errV "OSError" 0) }] }

/-- `Element.clear`: does all of it twice -/
theorem etElement_clear_wrong3 : Refuted (elemClear_only eW) (fun a => again (elemClear eW a)) :=
  bad (elemClear_only eW), (tx ""), { tape := [ok (.int 0), ok none_, ok (ob 1), ok (ob 3), ok (.int 0), ok (.int 0)] }

/-- `Element.clear`: another attribute than `attrib` -/
theorem etElement_clear_wrong4 : Refuted (elemClear_only eW) (elemClear (swap "attrib" "attrib_" eW)) :=
  bad (elemClear_only eW), (.int 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Element.get`: drops the default -/
theorem etElement_get_wrong1 : Refuted (elemGet_only eW) (fun (a, k, _) => elemGet eW (a, k, none)) :=
  bad (elemGet_only eW), (ob 3, none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.get`: None in place of its value -/
theorem etElement_get_wrong2 : Refuted (elemGet_only eW) (fun a => forget (elemGet eW a)) :=
  bad (elemGet_only eW), (ob 3, none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.get`: without `_.get(_, _)`, as if it gave None or 0 -/
theorem etElement_get_wrong3 : Refuted (elemGet_only eW) (elemGet (skip "_.get(_, _)" eW)) :=
  bad (elemGet_only eW), (ob 3, none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.get`: does all of it twice -/
theorem etElement_get_wrong4 : Refuted (elemGet_only eW) (fun a => again (elemGet eW a)) :=
  bad (elemGet_only eW), (ob 3, none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.set`: keeps the old value of an attribute -/
theorem etElement_set_wrong1 : Refuted (elemSet_only eW) (elemSet (swap "_[_] = _" "_.setdefault(_, _)" eW)) :=
  bad (elemSet_only eW), (.int 0, tx "", tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.set`: without `_[_] = _`, as if it gave None or 0 -/
theorem etElement_set_wrong2 : Refuted (elemSet_only eW) (elemSet (skip "_[_] = _" eW)) :=
  bad (elemSet_only eW), (.int 0, tx "", tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.set`: does all of it twice -/
theorem etElement_set_wrong3 : Refuted (elemSet_only eW) (fun a => again (elemSet eW a)) :=
  bad (elemSet_only eW), (.int 0, tx "", tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.set`: another attribute than `attrib` -/
theorem etElement_set_wrong4 : Refuted (elemSet_only eW) (elemSet (swap "attrib" "attrib_" eW)) :=
  bad (elemSet_only eW), (.int 0, tx "", tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.keys`: gives the items -/
theorem etElement_keys_wrong1 : Refuted (elemKeys_only eW) (elemItems eW) :=
  bad (elemKeys_only eW), (.int 0), { tape := [ok (.int 0), ok none_] }

/-- `Element.keys`: None in place of its value -/
theorem etElement_keys_wrong2 : Refuted (elemKeys_only eW) (fun a => forget (elemKeys eW a)) :=
  bad (elemKeys_only eW), (none_), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.keys`: without `_.keys()`, as if it gave None or 0 -/
theorem etElement_keys_wrong3 : Refuted (elemKeys_only eW) (elemKeys (skip "_.keys()" eW)) :=
  bad (elemKeys_only eW), (.int 0), { tape := [ok (.int 0), ok none_] }

/-- `Element.keys`: does all of it twice -/
theorem etElement_keys_wrong4 : Refuted (elemKeys_only eW) (fun a => again (elemKeys eW a)) :=
  bad (elemKeys_only eW), (.int 0), { tape := [ok (.int 0), ok none_] }

/-- `Element.items`: gives the keys -/
theorem etElement_items_wrong1 : Refuted (elemItems_only eW) (elemKeys eW) :=
  bad (elemItems_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.items`: None in place of its value -/
theorem etElement_items_wrong2 : Refuted (elemItems_only eW) (fun a => forget (elemItems eW a)) :=
  bad (elemItems_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.items`: without `_.items()`, as if it gave None or 0 -/
theorem etElement_items_wrong3 : Refuted (elemItems_only eW) (elemItems (skip "_.items()" eW)) :=
  bad (elemItems_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.items`: does all of it twice -/
theorem etElement_items_wrong4 : Refuted (elemItems_only eW) (fun a => again (elemItems eW a)) :=
  bad (elemItems_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Element.iter`: leaves out the element itself -/
theorem etElement_iter_wrong1 : Refuted (elemIter_only eW fuel) (iterBelow eW fuel) :=
  bad (elemIter_only eW fuel), (.int 0, some (ob 1)), { tape := [yes, ok (.int 0), ok (ob 1), ok (.int 0), {}] }

/-- `Element.iter`: the opposite of what `_ == _` says -/
theorem etElement_iter_wrong2 : Refuted (elemIter_only eW fuel) (elemIter (deny "_ == _" eW) fuel) :=
  bad (elemIter_only eW fuel), (.int 0, some (ob 1)), { tape := [yes, ok (.int 0), ok (ob 1), ok (.int 0), {}] }

/-- `Element.iter`: without `yield`, as if it gave None or 0 -/
theorem etElement_iter_wrong3 : Refuted (elemIter_only eW fuel) (elemIter (skip "yield" eW) fuel) :=
  bad (elemIter_only eW fuel), (.int 0, some (ob 1)), { tape := [yes, ok (.int 0), ok (ob 1), ok (.int 0), {}] }

/-- `Element.iter`: does all of it twice -/
theorem etElement_iter_wrong4 : Refuted (elemIter_only eW fuel) (fun a => again (elemIter eW fuel a)) :=
  bad (elemIter_only eW fuel), (.int 0, some (ob 1)), { tape := [yes, ok (.int 0), ok (ob 1), ok (.int 0), {}] }

/-- `Element.itertext`: goes on with the tail of the element itself -/
theorem etElement_itertext_wrong1 : Refuted (elemItertext_only eW fuel) (itertextTail eW fuel) :=
  bad (elemItertext_only eW fuel), (.int 0), { tape := [ok (.int 0), no] }

/-- `Element.itertext`: the opposite of what `isinstance(_, str)` says -/
theorem etElement_itertext_wrong2 : Refuted (elemItertext_only eW fuel) (elemItertext (deny "isinstance(_, str)" eW) fuel) :=
  bad (elemItertext_only eW fuel), (.int 0), { tape := [ok (.int 0), no] }

/-- `Element.itertext`: without `yield`, as if it gave None or 0 -/
theorem etElement_itertext_wrong3 : Refuted (elemItertext_only eW fuel) (elemItertext (skip "yield" eW) fuel) :=
  bad (elemItertext_only eW fuel), (none_), { tape := [ok (.int 0), yes, ok (.at 1 [1]), ok (ob 2), ok (.int 0), {}] }

/-- `Element.itertext`: does all of it twice -/
theorem etElement_itertext_wrong4 : Refuted (elemItertext_only eW fuel) (fun a => again (elemItertext eW fuel a)) :=
  bad (elemItertext_only eW fuel), (.int 0), { tape := [ok (.int 0), no] }

/-- `SubElement`: does not put the element into its parent -/
theorem etSubElement_wrong1 : Refuted (subElement_only eW) (subElement (skip "_.append(_)" eW)) :=
  bad (subElement_only eW), (ob 2, ob 5, some (tx ""), .int 0), { tape := [ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `SubElement`: None in place of its value -/
theorem etSubElement_wrong2 : Refuted (subElement_only eW) (fun a => forget (subElement eW a)) :=
  bad (subElement_only eW), (ob 2, ob 5, some (tx ""), .int 0), { tape := [ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `SubElement`: without `{**_, **_}`, as if it gave None or 0 -/
theorem etSubElement_wrong3 : Refuted (subElement_only eW) (subElement (skip "{**_, **_}" eW)) :=
  bad (subElement_only eW), (ob 2, ob 5, some (tx ""), .int 0), { tape := [ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `SubElement`: does all of it twice -/
theorem etSubElement_wrong4 : Refuted (subElement_only eW) (fun a => again (subElement eW a)) :=
  bad (subElement_only eW), (ob 2, ob 5, some (tx ""), .int 0), { tape := [ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `Comment`: makes a processing instruction -/
theorem etComment_wrong1 : Refuted (comment_only eW) (comment (swap "Comment" "ProcessingInstruction" eW)) :=
  bad (comment_only eW), (some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Comment`: None in place of its value -/
theorem etComment_wrong2 : Refuted (comment_only eW) (fun a => forget (comment eW a)) :=
  bad (comment_only eW), (some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Comment`: without `Element(_)`, as if it gave None or 0 -/
theorem etComment_wrong3 : Refuted (comment_only eW) (comment (skip "Element(_)" eW)) :=
  bad (comment_only eW), (some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `Comment`: does all of it twice -/
theorem etComment_wrong4 : Refuted (comment_only eW) (fun a => again (comment eW a)) :=
  bad (comment_only eW), (some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ProcessingInstruction`: writes target and text without a space -/
theorem etProcessingInstruction_wrong1 : Refuted (procInst_only eW) (procInst (text' " " "" eW)) :=
  bad (procInst_only eW), (ob 4, some (.at 1 [1])), { tape := [ok (.int 0), ok (tx ""), ok (.int 0), ok none_, ok (ob 2), ok (.int 0)] }

/-- `ProcessingInstruction`: each truth is taken for its opposite -/
theorem etProcessingInstruction_wrong2 : Refuted (procInst_only eW) (procInst (denyAll eW)) :=
  bad (procInst_only eW), (none_, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ProcessingInstruction`: None in place of its value -/
theorem etProcessingInstruction_wrong3 : Refuted (procInst_only eW) (fun a => forget (procInst eW a)) :=
  bad (procInst_only eW), (none_, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ProcessingInstruction`: without `Element(_)`, as if it gave None or 0 -/
theorem etProcessingInstruction_wrong4 : Refuted (procInst_only eW) (procInst (skip "Element(_)" eW)) :=
  bad (procInst_only eW), (none_, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `QName.__init__`: drops the tag -/
theorem etQName___init___wrong1 : Refuted (qnameInit_only eW) (fun (a, u, _) => qnameInit eW (a, u, none)) :=
  bad (qnameInit_only eW), (.int 0, .int 0, some (tx "x")), { tape := [ok (ob 5)] }

/-- `QName.__init__`: each truth is taken for its opposite -/
theorem etQName___init___wrong2 : Refuted (qnameInit_only eW) (qnameInit (denyAll eW)) :=
  bad (qnameInit_only eW), (tx "", .int 0, some (.int 0)), { tape := [ok (.int 0)] }

/-- `QName.__init__`: without `.text=` -/
theorem etQName___init___wrong3 : Refuted (qnameInit_only eW) (qnameInit (skip "text" eW)) :=
  bad (qnameInit_only eW), (tx "", .int 0, some (.int 0)), { tape := [ok (.int 0)] }

/-- `QName.__init__`: does all of it twice -/
theorem etQName___init___wrong4 : Refuted (qnameInit_only eW) (fun a => again (qnameInit eW a)) :=
  bad (qnameInit_only eW), (tx "", .int 0, some (.int 0)), { tape := [ok (.int 0)] }

/-- `QName.__str__`: gives another attribute -/
theorem etQName___str___wrong1 : Refuted (qnameStr_only eW) (qnameStr (swap "text" "tag" eW)) :=
  bad (qnameStr_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `QName.__str__`: None in place of its value -/
theorem etQName___str___wrong2 : Refuted (qnameStr_only eW) (fun a => forget (qnameStr eW a)) :=
  bad (qnameStr_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `QName.__str__`: does all of it twice -/
theorem etQName___str___wrong3 : Refuted (qnameStr_only eW) (fun a => again (qnameStr eW a)) :=
  bad (qnameStr_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `QName.__str__`: another attribute than `text` -/
theorem etQName___str___wrong4 : Refuted (qnameStr_only eW) (qnameStr (swap "text" "text_" eW)) :=
  bad (qnameStr_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `QName.__repr__`: shows another attribute -/
theorem etQName___repr___wrong1 : Refuted (qnameRepr_only eW) (qnameRepr (swap "text" "tag" eW)) :=
  bad (qnameRepr_only eW), (.int 0), { tape := [ok none_, ok (.int 0), ok (tx ""), { t := cs "" }] }

/-- `QName.__repr__`: None in place of its value -/
theorem etQName___repr___wrong2 : Refuted (qnameRepr_only eW) (fun a => forget (qnameRepr eW a)) :=
  bad (qnameRepr_only eW), (.int 0), { tape := [ok none_, ok (.int 0), ok (tx ""), { t := cs "" }] }

/-- `QName.__repr__`: does all of it twice -/
theorem etQName___repr___wrong3 : Refuted (qnameRepr_only eW) (fun a => again (qnameRepr eW a)) :=
  bad (qnameRepr_only eW), (.int 0), { tape := [ok none_, ok (.int 0), ok (tx ""), { t := cs "" }] }

/-- `QName.__repr__`: another attribute than `__class__` -/
theorem etQName___repr___wrong4 : Refuted (qnameRepr_only eW) (qnameRepr (swap "__class__" "__class___" eW)) :=
  bad (qnameRepr_only eW), (.int 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `QName.__hash__`: hashes by identity, so that equal names differ -/
theorem etQName___hash___wrong1 : Refuted (qnameHash_only eW) (qnameHash (swap "hash(_)" "id(_)" eW)) :=
  bad (qnameHash_only eW), (.int 0), { tape := [ok (.int 0), ok (tx "")] }

/-- `QName.__hash__`: None in place of its value -/
theorem etQName___hash___wrong2 : Refuted (qnameHash_only eW) (fun a => forget (qnameHash eW a)) :=
  bad (qnameHash_only eW), (.int 0), { tape := [ok (.int 0), ok (tx "")] }

/-- `QName.__hash__`: without `hash(_)`, as if it gave None or 0 -/
theorem etQName___hash___wrong3 : Refuted (qnameHash_only eW) (qnameHash (skip "hash(_)" eW)) :=
  bad (qnameHash_only eW), (.int 0), { tape := [ok (.int 0), ok (tx "")] }

/-- `QName.__hash__`: does all of it twice -/
theorem etQName___hash___wrong4 : Refuted (qnameHash_only eW) (fun a => again (qnameHash eW a)) :=
  bad (qnameHash_only eW), (.int 0), { tape := [ok (.int 0), ok (tx "")] }

/-- `QName.__le__`: is `<` -/
theorem etQName___le___wrong1 : Refuted (qnameCmp_only eW "_ <= _") (qnameCmp eW "_ < _") :=
  bad (qnameCmp_only eW "_ <= _"), (tx "", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__le__`: the opposite of what `isinstance(_, QName)` says -/
theorem etQName___le___wrong2 : Refuted (qnameCmp_only eW "_ <= _") (qnameCmp (deny "isinstance(_, QName)" eW) "_ <= _") :=
  bad (qnameCmp_only eW "_ <= _"), (tx "", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__le__`: None in place of its value -/
theorem etQName___le___wrong3 : Refuted (qnameCmp_only eW "_ <= _") (fun a => forget (qnameCmp eW "_ <= _" a)) :=
  bad (qnameCmp_only eW "_ <= _"), (tx "", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__le__`: without `_ <= _`, as if it gave None or 0 -/
theorem etQName___le___wrong4 : Refuted (qnameCmp_only eW "_ <= _") (qnameCmp (skip "_ <= _" eW) "_ <= _") :=
  bad (qnameCmp_only eW "_ <= _"), (tx "", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__lt__`: is `<=` -/
theorem etQName___lt___wrong1 : Refuted (qnameCmp_only eW "_ < _") (qnameCmp eW "_ <= _") :=
  bad (qnameCmp_only eW "_ < _"), (.int 0, .at 1 [1]), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__lt__`: the opposite of what `isinstance(_, QName)` says -/
theorem etQName___lt___wrong2 : Refuted (qnameCmp_only eW "_ < _") (qnameCmp (deny "isinstance(_, QName)" eW) "_ < _") :=
  bad (qnameCmp_only eW "_ < _"), (.int 0, .at 1 [1]), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__lt__`: None in place of its value -/
theorem etQName___lt___wrong3 : Refuted (qnameCmp_only eW "_ < _") (fun a => forget (qnameCmp eW "_ < _" a)) :=
  bad (qnameCmp_only eW "_ < _"), (.int 0, .at 1 [1]), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__lt__`: without `_ < _`, as if it gave None or 0 -/
theorem etQName___lt___wrong4 : Refuted (qnameCmp_only eW "_ < _") (qnameCmp (skip "_ < _" eW) "_ < _") :=
  bad (qnameCmp_only eW "_ < _"), (.int 0, .at 1 [1]), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__ge__`: is `>` -/
theorem etQName___ge___wrong1 : Refuted (qnameCmp_only eW "_ >= _") (qnameCmp eW "_ > _") :=
  bad (qnameCmp_only eW "_ >= _"), (.int 0, .int 0), { tape := [no, ok (.int 0), ok none_] }

/-- `QName.__ge__`: the opposite of what `isinstance(_, QName)` says -/
theorem etQName___ge___wrong2 : Refuted (qnameCmp_only eW "_ >= _") (qnameCmp (deny "isinstance(_, QName)" eW) "_ >= _") :=
  bad (qnameCmp_only eW "_ >= _"), (.int 0, .int 0), { tape := [no, ok (.int 0), ok none_] }

/-- `QName.__ge__`: None in place of its value -/
theorem etQName___ge___wrong3 : Refuted (qnameCmp_only eW "_ >= _") (fun a => forget (qnameCmp eW "_ >= _" a)) :=
  bad (qnameCmp_only eW "_ >= _"), (.int 0, ob 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__ge__`: without `_ >= _`, as if it gave None or 0 -/
theorem etQName___ge___wrong4 : Refuted (qnameCmp_only eW "_ >= _") (qnameCmp (skip "_ >= _" eW) "_ >= _") :=
  bad (qnameCmp_only eW "_ >= _"), (.int 0, .int 0), { tape := [no, ok (.int 0), ok none_] }

/-- `QName.__gt__`: is `>=` -/
theorem etQName___gt___wrong1 : Refuted (qnameCmp_only eW "_ > _") (qnameCmp eW "_ >= _") :=
  bad (qnameCmp_only eW "_ > _"), (tx "x", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__gt__`: the opposite of what `isinstance(_, QName)` says -/
theorem etQName___gt___wrong2 : Refuted (qnameCmp_only eW "_ > _") (qnameCmp (deny "isinstance(_, QName)" eW) "_ > _") :=
  bad (qnameCmp_only eW "_ > _"), (tx "x", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__gt__`: None in place of its value -/
theorem etQName___gt___wrong3 : Refuted (qnameCmp_only eW "_ > _") (fun a => forget (qnameCmp eW "_ > _" a)) :=
  bad (qnameCmp_only eW "_ > _"), (tx "x", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__gt__`: without `_ > _`, as if it gave None or 0 -/
theorem etQName___gt___wrong4 : Refuted (qnameCmp_only eW "_ > _") (qnameCmp (skip "_ > _" eW) "_ > _") :=
  bad (qnameCmp_only eW "_ > _"), (tx "x", .int 0), { tape := [no, ok (.int 0), ok (.int 0)] }

/-- `QName.__eq__`: says no to all that is not a QName -/
theorem etQName___eq___wrong1 : Refuted (qnameCmp_only eW "_ == _") (eqStrict eW) :=
  bad (qnameCmp_only eW "_ == _"), (.int 0, none_), { tape := [no, ok none_, ok (.int 0)] }

/-- `QName.__eq__`: the opposite of what `isinstance(_, QName)` says -/
theorem etQName___eq___wrong2 : Refuted (qnameCmp_only eW "_ == _") (qnameCmp (deny "isinstance(_, QName)" eW) "_ == _") :=
  bad (qnameCmp_only eW "_ == _"), (.int 0, none_), { tape := [no, ok none_, ok (.int 0)] }

/-- `QName.__eq__`: None in place of its value -/
theorem etQName___eq___wrong3 : Refuted (qnameCmp_only eW "_ == _") (fun a => forget (qnameCmp eW "_ == _" a)) :=
  bad (qnameCmp_only eW "_ == _"), (.int 0, none_), { tape := [no, ok none_, ok (.int 0)] }

/-- `QName.__eq__`: without `_ == _`, as if it gave None or 0 -/
theorem etQName___eq___wrong4 : Refuted (qnameCmp_only eW "_ == _") (qnameCmp (skip "_ == _" eW) "_ == _") :=
  bad (qnameCmp_only eW "_ == _"), (.int 0, none_), { tape := [no, ok none_, ok (.int 0)] }

end PyLean.TextLibs.Et
