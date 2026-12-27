import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `ElementTree.__init__`: takes any object as the root -/
theorem etElementTree___init___wrong1 : Refuted (treeInit_only eW) (treeInitAny eW) :=
  bad (treeInit_only eW), (.int 0, some (tx ""), some (.int 0)), { tape := [yes, ok (.int 0)] }

/-- `ElementTree.__init__`: the opposite of what `iselement(_)` says -/
theorem etElementTree___init___wrong2 : Refuted (treeInit_only eW) (treeInit (deny "iselement(_)" eW)) :=
  bad (treeInit_only eW), (.int 0, some (tx ""), some (.int 0)), { tape := [yes, ok (.int 0)] }

/-- `ElementTree.__init__`: without `._root=` -/
theorem etElementTree___init___wrong3 : Refuted (treeInit_only eW) (treeInit (skip "_root" eW)) :=
  bad (treeInit_only eW), (.int 0, none, some none_), { tape := [ok (.int 0)] }

/-- `ElementTree.__init__`: does all of it twice -/
theorem etElementTree___init___wrong4 : Refuted (treeInit_only eW) (fun a => again (treeInit eW a)) :=
  bad (treeInit_only eW), (.int 0, none, some none_), { tape := [ok (.int 0)] }

/-- `ElementTree.getroot`: gives another attribute -/
theorem etElementTree_getroot_wrong1 : Refuted (getRoot_only eW) (qnameStr eW) :=
  bad (getRoot_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.getroot`: None in place of its value -/
theorem etElementTree_getroot_wrong2 : Refuted (getRoot_only eW) (fun a => forget (getRoot eW a)) :=
  bad (getRoot_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.getroot`: does all of it twice -/
theorem etElementTree_getroot_wrong3 : Refuted (getRoot_only eW) (fun a => again (getRoot eW a)) :=
  bad (getRoot_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.getroot`: another attribute than `_root` -/
theorem etElementTree_getroot_wrong4 : Refuted (getRoot_only eW) (getRoot (swap "_root" "_root_" eW)) :=
  bad (getRoot_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `ElementTree._setroot`: takes any object as the root -/
theorem etElementTree__setroot_wrong1 : Refuted (setRoot_only eW) (setRoot (sure "iselement(_)" eW)) :=
  bad (setRoot_only eW), (.at 1 [1], tx ""), { tape := [no, ok (.int 0), ok (.int 0), ok none_] }

/-- `ElementTree._setroot`: the opposite of what `iselement(_)` says -/
theorem etElementTree__setroot_wrong2 : Refuted (setRoot_only eW) (setRoot (deny "iselement(_)" eW)) :=
  bad (setRoot_only eW), (.int 0, .int 0), { tape := [yes, ok (tx "")] }

/-- `ElementTree._setroot`: without `type(_)`, as if it gave None or 0 -/
theorem etElementTree__setroot_wrong3 : Refuted (setRoot_only eW) (setRoot (skip "type(_)" eW)) :=
  bad (setRoot_only eW), (.at 1 [1], tx ""), { tape := [no, ok (.int 0), ok (.int 0), ok none_] }

/-- `ElementTree._setroot`: does all of it twice -/
theorem etElementTree__setroot_wrong4 : Refuted (setRoot_only eW) (fun a => again (setRoot eW a)) :=
  bad (setRoot_only eW), (.int 0, .int 0), { tape := [yes, ok (tx "")] }

/-- `ElementTree.parse`: takes only an object that can seek for a file -/
theorem etElementTree_parse_wrong1 : Refuted (treeParse_only eW fuel) (treeParse (swap "hasattr(_, 'read')" "hasattr(_, 'seek')" eW) fuel) :=
  bad (treeParse_only eW fuel), (.int 0, ob 0, some none_), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `ElementTree.parse`: the opposite of what `hasattr(_, 'read')` says -/
theorem etElementTree_parse_wrong2 : Refuted (treeParse_only eW fuel) (treeParse (deny "hasattr(_, 'read')" eW) fuel) :=
  bad (treeParse_only eW fuel), (.int 0, tx "", some (.int 0)), { tape := [no, { raise := some (errV "OSError" 2) }] }

/-- `ElementTree.parse`: None in place of its value -/
theorem etElementTree_parse_wrong3 : Refuted (treeParse_only eW fuel) (fun a => forget (treeParse eW fuel a)) :=
  bad (treeParse_only eW fuel), (.int 0, ob 5, some (ob 5)), { tape := [yes, ok (.int 0), ok (.int 0), ok (.int 0), ok (.int 0)] }

/-- `ElementTree.parse`: without `_.read(_)`, as if it gave None or 0 -/
theorem etElementTree_parse_wrong4 : Refuted (treeParse_only eW fuel) (treeParse (skip "_.read(_)" eW) fuel) :=
  bad (treeParse_only eW fuel), (.int 0, ob 5, some (ob 5)), { tape := [yes, ok (.int 0), ok (.int 0), ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iter`: drops the tag -/
theorem etElementTree_iter_wrong1 : Refuted (treeIter_only eW) (fun (a, _) => treeIter eW (a, none)) :=
  bad (treeIter_only eW), (.int 0, some (ob 3)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iter`: None in place of its value -/
theorem etElementTree_iter_wrong2 : Refuted (treeIter_only eW) (fun a => forget (treeIter eW a)) :=
  bad (treeIter_only eW), (.int 0, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iter`: without `_.iter(_)`, as if it gave None or 0 -/
theorem etElementTree_iter_wrong3 : Refuted (treeIter_only eW) (treeIter (skip "_.iter(_)" eW)) :=
  bad (treeIter_only eW), (.int 0, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iter`: does all of it twice -/
theorem etElementTree_iter_wrong4 : Refuted (treeIter_only eW) (fun a => again (treeIter eW a)) :=
  bad (treeIter_only eW), (.int 0, none), { tape := [ok (.int 0), ok (.int 0)] }

/-- `ElementTree.find`: drops the namespaces -/
theorem etElementTree_find_wrong1 : Refuted (treeFind_only eW) (fun (a, p, _) => treeFind eW (a, p, none)) :=
  bad (treeFind_only eW), (.int 0, ob 4, some (ob 3)), { tape := [ok (.int 0), no, ok (.int 0), ok (ob 2)] }

/-- `ElementTree.find`: the opposite of what `_ == _` says -/
theorem etElementTree_find_wrong2 : Refuted (treeFind_only eW) (treeFind (deny "_ == _" eW)) :=
  bad (treeFind_only eW), (none_, .int 0, none), { tape := [ok (.int 0), no, ok (tx ""), ok (.int 0)] }

/-- `ElementTree.find`: None in place of its value -/
theorem etElementTree_find_wrong3 : Refuted (treeFind_only eW) (fun a => forget (treeFind eW a)) :=
  bad (treeFind_only eW), (none_, .int 0, none), { tape := [ok (.int 0), no, ok (tx ""), ok (.int 0)] }

/-- `ElementTree.find`: without `_[:1]`, as if it gave None or 0 -/
theorem etElementTree_find_wrong4 : Refuted (treeFind_only eW) (treeFind (skip "_[:1]" eW)) :=
  bad (treeFind_only eW), (none_, .int 0, none), { tape := [ok (.int 0), no, ok (tx ""), ok (.int 0)] }

/-- `ElementTree.findtext`: takes the default for the namespaces and the other way round -/
theorem etElementTree_findtext_wrong1 : Refuted (treeFindtext_only eW) (fun (a, p, d, n) => treeFindtext eW (a, p, n, d)) :=
  bad (treeFindtext_only eW), (.int 0, .int 0, some (tx ""), none), { tape := [ok none_, no, ok (.at 1 [1]), ok (.int 0)] }

/-- `ElementTree.findtext`: the opposite of what `_ == _` says -/
theorem etElementTree_findtext_wrong2 : Refuted (treeFindtext_only eW) (treeFindtext (deny "_ == _" eW)) :=
  bad (treeFindtext_only eW), (.int 0, .int 0, some (tx ""), none), { tape := [ok none_, no, ok (.at 1 [1]), ok (.int 0)] }

/-- `ElementTree.findtext`: None in place of its value -/
theorem etElementTree_findtext_wrong3 : Refuted (treeFindtext_only eW) (fun a => forget (treeFindtext eW a)) :=
  bad (treeFindtext_only eW), (.int 0, .int 0, some (tx ""), none), { tape := [ok none_, no, ok (.at 1 [1]), ok (.int 0)] }

/-- `ElementTree.findtext`: without `_[:1]`, as if it gave None or 0 -/
theorem etElementTree_findtext_wrong4 : Refuted (treeFindtext_only eW) (treeFindtext (skip "_[:1]" eW)) :=
  bad (treeFindtext_only eW), (.int 0, .int 0, some (tx ""), none), { tape := [ok none_, no, ok (.at 1 [1]), ok (.int 0)] }

/-- `ElementTree.findall`: gives only the first -/
theorem etElementTree_findall_wrong1 : Refuted (treeFindall_only eW) (treeFind eW) :=
  bad (treeFindall_only eW), (.int 0, ob 4, some (tx "x")), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.findall`: the opposite of what `_ == _` says -/
theorem etElementTree_findall_wrong2 : Refuted (treeFindall_only eW) (treeFindall (deny "_ == _" eW)) :=
  bad (treeFindall_only eW), (.int 0, ob 4, some (tx "x")), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.findall`: None in place of its value -/
theorem etElementTree_findall_wrong3 : Refuted (treeFindall_only eW) (fun a => forget (treeFindall eW a)) :=
  bad (treeFindall_only eW), (.int 0, ob 4, some (tx "x")), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.findall`: without `_[:1]`, as if it gave None or 0 -/
theorem etElementTree_findall_wrong4 : Refuted (treeFindall_only eW) (treeFindall (skip "_[:1]" eW)) :=
  bad (treeFindall_only eW), (.int 0, ob 4, some (.int 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `ElementTree.iterfind`: gives a list, not an iterator -/
theorem etElementTree_iterfind_wrong1 : Refuted (treeIterfind_only eW) (treeFindall eW) :=
  bad (treeIterfind_only eW), (none_, ob 5, some none_), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iterfind`: the opposite of what `_ == _` says -/
theorem etElementTree_iterfind_wrong2 : Refuted (treeIterfind_only eW) (treeIterfind (deny "_ == _" eW)) :=
  bad (treeIterfind_only eW), (none_, ob 5, some none_), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iterfind`: None in place of its value -/
theorem etElementTree_iterfind_wrong3 : Refuted (treeIterfind_only eW) (fun a => forget (treeIterfind eW a)) :=
  bad (treeIterfind_only eW), (none_, ob 5, some none_), { tape := [ok (.int 0), no, ok (.int 0), ok (.int 0)] }

/-- `ElementTree.iterfind`: without `_[:1]`, as if it gave None or 0 -/
theorem etElementTree_iterfind_wrong4 : Refuted (treeIterfind_only eW) (treeIterfind (skip "_[:1]" eW)) :=
  bad (treeIterfind_only eW), (.int 0, .int 0, none), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `ElementTree.write`: writes UTF-8 if no encoding is given -/
theorem etElementTree_write_wrong1 : Refuted (treeWrite_only eW) (treeWrite (text' "us-ascii" "utf-8" eW)) :=
  bad (treeWrite_only eW), (ob 5, ob 4, ⟨some none_, none, none, none, some (.int 0)⟩), { tape := [ok (ob 5), no, { raise := some (errV "TypeError" 0) }] }

/-- `ElementTree.write`: the opposite of what `_ == _` says -/
theorem etElementTree_write_wrong2 : Refuted (treeWrite_only eW) (treeWrite (deny "_ == _" eW)) :=
  bad (treeWrite_only eW), (ob 3, none_, ⟨some none_, some (tx "x"), some (ob 2), some (.int 0), some none_⟩), { tape := [ok (ob 5), yes, { raise := some (errV "TypeError" 1) }] }

/-- `ElementTree.write`: without `_get_writer(_, _)`, as if it gave None or 0 -/
theorem etElementTree_write_wrong3 : Refuted (treeWrite_only eW) (treeWrite (skip "_get_writer(_, _)" eW)) :=
  bad (treeWrite_only eW), (ob 3, none_, ⟨some none_, some (tx "x"), some (ob 2), some (.int 0), some none_⟩), { tape := [ok (ob 5), yes, { raise := some (errV "TypeError" 1) }] }

/-- `ElementTree.write`: does all of it twice -/
theorem etElementTree_write_wrong4 : Refuted (treeWrite_only eW) (fun a => again (treeWrite eW a)) :=
  bad (treeWrite_only eW), (none_, none_, ⟨some (.at 1 [1]), none, some (.int 0), some none_, none⟩), { tape := [ok (ob 1), ok (.at 1 [1]), ok (tupV [ob 5, ob 3]), no, yes, ok (ob 4), ok (tx "x"), ok (.int 0)] }

/-- `ElementTree.write_c14n`: writes plain XML -/
theorem etElementTree_write_c14n_wrong1 : Refuted (writeC14n_only eW) (writeC14n (text' "c14n" "xml" eW)) :=
  bad (writeC14n_only eW), (none_, .int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.write_c14n`: None in place of its value -/
theorem etElementTree_write_c14n_wrong2 : Refuted (writeC14n_only eW) (fun a => forget (writeC14n eW a)) :=
  bad (writeC14n_only eW), (none_, .int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.write_c14n`: without `_.write(_, method=_)`, as if it gave None or 0 -/
theorem etElementTree_write_c14n_wrong3 : Refuted (writeC14n_only eW) (writeC14n (skip "_.write(_, method=_)" eW)) :=
  bad (writeC14n_only eW), (none_, .int 0), { tape := [ok (.int 0)] }

/-- `ElementTree.write_c14n`: does all of it twice -/
theorem etElementTree_write_c14n_wrong4 : Refuted (writeC14n_only eW) (fun a => again (writeC14n eW a)) :=
  bad (writeC14n_only eW), (none_, .int 0), { tape := [ok (.int 0)] }

end PyLean.TextLibs.Et
