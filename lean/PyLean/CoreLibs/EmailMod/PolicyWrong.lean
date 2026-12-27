import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailMod.PolicyWrongDefs
import PyLean.CoreLibs.EmailMod.PolicySpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/email/_policybase.py or Lib/email/policy.py that it is named after. -/

namespace PyLean.CoreLibs.EmailMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (none_)

/-- `validate_header_name` that puts the name itself in the text, not its repr -/
theorem validate_header_name_wrong1 : Refuted (validateName_only eW) (nameBare eW) :=
  bad (validateName_only eW), ob 2, { tape := [ok (ob 0), no, txt ""] }
/-- `validate_header_name`: the opposite of each truth of an object -/
theorem validate_header_name_wrong2 : Refuted (validateName_only eW) (validateName (denyAll eW)) :=
  bad (validateName_only eW), ob 4, { tape := [ok (ob 3), yes] }
/-- `validate_header_name`: without `valid_header_name_re.match(_)`, as if it gave None -/
theorem validate_header_name_wrong3 : Refuted (validateName_only eW) (validateName (skip "valid_header_name_re.match(_)" eW)) :=
  bad (validateName_only eW), ob 4, { tape := [ok (ob 3), yes] }
/-- `_PolicyBase.__init__` that passes over a keyword it does not know -/
theorem PolicyBase___init_wrong1 : Refuted (baseInit_only eW) (initLoose eW) :=
  bad (baseInit_only eW), (ob 1, [(tx "x", ob 1)]), { tape := [no, ok (ob 2), ok (ob 5), ok (ob 3)] }
/-- `_PolicyBase.__init__`: the opposite of what `hasattr(_, _)` says -/
theorem PolicyBase___init_wrong2 : Refuted (baseInit_only eW) (baseInit (deny "hasattr(_, _)" eW)) :=
  bad (baseInit_only eW), (ob 2, [(tx "x", ob 5)]), { tape := [yes, ok (ob 3)] }
/-- `_PolicyBase.__init__`: without `super(_PolicyBase, _).__setattr__(_, _)`, as if it gave None -/
theorem PolicyBase___init_wrong3 : Refuted (baseInit_only eW) (baseInit (skip "super(_PolicyBase, _).__setattr__(_, _)" eW)) :=
  bad (baseInit_only eW), (ob 2, [(tx "x", ob 5)]), { tape := [yes, ok (ob 3)] }
/-- `_PolicyBase.__repr__` with the names alone -/
theorem PolicyBase___repr_wrong1 : Refuted (baseRepr_only eW fuel) (reprNames eW fuel) :=
  bad (baseRepr_only eW fuel), ob 1, { tape := [ok (ob 5), ok (ob 0), ok (ob 1), item (ob 3), ok (tupV [ob 0, ob 3]), err "OSError" 1] }
/-- `_PolicyBase.__repr__`: without `_.items()`, as if it gave None -/
theorem PolicyBase___repr_wrong2 : Refuted (baseRepr_only eW fuel) (baseRepr (skip "_.items()" eW) fuel) :=
  bad (baseRepr_only eW fuel), ob 5, { tape := [ok (ob 4), err "OSError" 2] }
/-- `_PolicyBase.__repr__`: the arguments of `_.join(_)` the other way round -/
theorem PolicyBase___repr_wrong3 : Refuted (baseRepr_only eW fuel) (baseRepr (turn "_.join(_)" eW) fuel) :=
  bad (baseRepr_only eW fuel), ob 1, { tape := [ok (ob 0), ok (ob 0), ok (ob 3), no, ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 0)] }
/-- `_PolicyBase.clone` that sets a keyword whether or not there is such an attribute -/
theorem PolicyBase_clone_wrong1 : Refuted (clone_only eW fuel) (cloneLoose eW fuel) :=
  bad (clone_only eW fuel), (ob 1, [(tx "x", ob 3)]), { tape := [ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 1), ok (ob 1), no, yes, ok (ob 4)] }
/-- `_PolicyBase.clone`: the opposite of what `hasattr(_, _)` says -/
theorem PolicyBase_clone_wrong2 : Refuted (clone_only eW fuel) (clone (deny "hasattr(_, _)" eW) fuel) :=
  bad (clone_only eW fuel), (ob 1, [(tx "x", ob 3)]), { tape := [ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 1), ok (ob 1), no, yes, ok (ob 4)] }
/-- `_PolicyBase.clone`: without `_.__new__(_)`, as if it gave None -/
theorem PolicyBase_clone_wrong3 : Refuted (clone_only eW fuel) (clone (skip "_.__new__(_)" eW) fuel) :=
  bad (clone_only eW fuel), (ob 4, []), { tape := [ok (ob 4), ok (ob 4), err "OSError" 1] }
/-- `_PolicyBase.__setattr__` that sets an attribute that is there -/
theorem PolicyBase___setattr_wrong1 : Refuted (baseSetattr_only eW) (setattrWorks eW) :=
  bad (baseSetattr_only eW), (ob 3, tx "x", ob 4), { tape := [yes, ok (ob 4), ok (ob 2), ok (ob 4)] }
/-- `_PolicyBase.__setattr__`: the opposite of what `hasattr(_, _)` says -/
theorem PolicyBase___setattr_wrong2 : Refuted (baseSetattr_only eW) (baseSetattr (deny "hasattr(_, _)" eW)) :=
  bad (baseSetattr_only eW), (ob 3, tx "x", ob 4), { tape := [yes, ok (ob 4), ok (ob 2), ok (ob 4)] }
/-- `_PolicyBase.__setattr__`: without `_.format(_, _)`, as if it gave None -/
theorem PolicyBase___setattr_wrong3 : Refuted (baseSetattr_only eW) (baseSetattr (skip "_.format(_, _)" eW)) :=
  bad (baseSetattr_only eW), (ob 3, tx "x", ob 4), { tape := [yes, ok (ob 4), ok (ob 2), ok (ob 4)] }
/-- `_PolicyBase.__add__` where the left one wins -/
theorem PolicyBase___add_wrong1 : Refuted (baseAdd_only eW) (addLeft eW) :=
  bad (baseAdd_only eW), (ob 2, ob 3), { tape := [ok (ob 5), ok (ob 2)] }
/-- `_PolicyBase.__add__`: without `_.clone(**_)`, as if it gave None -/
theorem PolicyBase___add_wrong2 : Refuted (baseAdd_only eW) (baseAdd (skip "_.clone(**_)" eW)) :=
  bad (baseAdd_only eW), (ob 2, ob 3), { tape := [ok (ob 5), ok (ob 2)] }
/-- `_PolicyBase.__add__`: the arguments of `_.clone(**_)` the other way round -/
theorem PolicyBase___add_wrong3 : Refuted (baseAdd_only eW) (baseAdd (turn "_.clone(**_)" eW)) :=
  bad (baseAdd_only eW), (ob 2, ob 3), { tape := [ok (ob 5), ok (ob 2)] }
/-- `_append_doc` that keeps the first line of the added text -/
theorem append_doc_wrong1 : Refuted (appendDoc_only eW) (appendWhole eW) :=
  bad (appendDoc_only eW), (ob 4, none_), { tape := [ok (ob 1), ok (ob 5), err "OSError" 2] }
/-- `_append_doc`: without `_.rsplit(_, _)`, as if it gave None -/
theorem append_doc_wrong2 : Refuted (appendDoc_only eW) (appendDoc (skip "_.rsplit(_, _)" eW)) :=
  bad (appendDoc_only eW), (ob 5, none_), { tape := [err "OSError" 1] }
/-- `_append_doc`: the arguments of `_.rsplit(_, _)` the other way round -/
theorem append_doc_wrong3 : Refuted (appendDoc_only eW) (appendDoc (turn "_.rsplit(_, _)" eW)) :=
  bad (appendDoc_only eW), (ob 5, none_), { tape := [err "OSError" 1] }
/-- `_extend_docstrings` that leaves the docstring of the class itself alone -/
theorem extend_docstrings_wrong1 : Refuted (extendDocs_only eW fuel) (extendMembers eW fuel) :=
  bad (extendDocs_only eW fuel), ob 0, { tape := [err "OSError" 0] }
/-- `_extend_docstrings`: the opposite of each truth of an object -/
theorem extend_docstrings_wrong2 : Refuted (extendDocs_only eW fuel) (extendDocs (denyAll eW) fuel) :=
  bad (extendDocs_only eW fuel), ob 3, { tape := [ok none_, err "OSError" 1] }
/-- `_extend_docstrings`: without `_.items()`, as if it gave None -/
theorem extend_docstrings_wrong3 : Refuted (extendDocs_only eW fuel) (extendDocs (skip "_.items()" eW) fuel) :=
  bad (extendDocs_only eW fuel), ob 0, { tape := [ok none_, ok (ob 4), ok (ob 2), ok (ob 4), no] }
/-- `Policy.handle_defect` that also registers a defect that it raises -/
theorem Policy_handle_defect_wrong1 : Refuted (handleDefect_only eW) (handleBoth eW) :=
  bad (handleDefect_only eW), (ob 2, ob 1, errV "ValueError" 2), { tape := [ok (ob 3), yes] }
/-- `Policy.handle_defect`: the opposite of each truth of an object -/
theorem Policy_handle_defect_wrong2 : Refuted (handleDefect_only eW) (handleDefect (denyAll eW)) :=
  bad (handleDefect_only eW), (ob 2, ob 1, errV "ValueError" 2), { tape := [ok (ob 3), yes] }
/-- `Policy.handle_defect`: without `_.register_defect(_, _)`, as if it gave None -/
theorem Policy_handle_defect_wrong3 : Refuted (handleDefect_only eW) (handleDefect (skip "_.register_defect(_, _)" eW)) :=
  bad (handleDefect_only eW), (ob 5, ob 3, errV "ValueError" 2), { tape := [ok (ob 1), no, ok (ob 5)] }
/-- `Policy.register_defect` that keeps the defect on the policy -/
theorem Policy_register_defect_wrong1 : Refuted (registerDefect_only eW) (registerHere eW) :=
  bad (registerDefect_only eW), (ob 4, ob 2, ob 5), { tape := [ok (ob 1), ok (ob 0)] }
/-- `Policy.register_defect`: without `_.append(_)`, as if it gave None -/
theorem Policy_register_defect_wrong2 : Refuted (registerDefect_only eW) (registerDefect (skip "_.append(_)" eW)) :=
  bad (registerDefect_only eW), (ob 1, ob 1, ob 1), { tape := [ok (ob 3), ok (ob 5)] }
/-- `Policy.register_defect`: the arguments of `_.append(_)` the other way round -/
theorem Policy_register_defect_wrong3 : Refuted (registerDefect_only eW) (registerDefect (turn "_.append(_)" eW)) :=
  bad (registerDefect_only eW), (ob 1, ob 1, ob 1), { tape := [ok (ob 3), ok (ob 5)] }
/-- `Policy.header_max_count` that allows one -/
theorem Policy_header_max_count_wrong1 : Refuted (maxCount_only eW) (maxOne eW) :=
  bad (maxCount_only eW), (ob 0, ob 3), { tape := [] }
/-- The methods of Policy that raise NotImplementedError, giving None -/
theorem Policy_header_source_parse_wrong1 : Refuted (notHere_only eW) (nothing eW) :=
  bad (notHere_only eW), (ob 2, [ob 5]), { tape := [] }
/-- `Compat32._sanitize_header` that makes a Header of each str -/
theorem Compat32__sanitize_header_wrong1 : Refuted (sanitize_only eW) (sanitizeAll eW) :=
  bad (sanitize_only eW), (ob 2, ob 0, ob 4), { tape := [yes, ok (ob 0), no] }
/-- `Compat32._sanitize_header`: the opposite of what `isinstance(_, str)` says -/
theorem Compat32__sanitize_header_wrong2 : Refuted (sanitize_only eW) (sanitize (deny "isinstance(_, str)" eW)) :=
  bad (sanitize_only eW), (ob 2, ob 1, ob 0), { tape := [no] }
/-- `Compat32._sanitize_header`: without `_has_surrogates(_)`, as if it gave None -/
theorem Compat32__sanitize_header_wrong3 : Refuted (sanitize_only eW) (sanitize (skip "_has_surrogates(_)" eW)) :=
  bad (sanitize_only eW), (ob 2, ob 0, ob 4), { tape := [yes, ok (ob 0), no] }
/-- `header_source_parse` that also takes blanks off the right end -/
theorem Compat32_header_source_parse_wrong1 : Refuted (sourceParse_only eW) (parseTrim eW) :=
  bad (sourceParse_only eW), (ob 0, ob 4), { tape := [ok (ob 0), ok (ob 1), ok (tupV [ob 2, ob 5]), ok (ob 4), ok (tupV [ob 2]), ok (ob 4), ok (ob 3), ok (ob 0)] }
/-- `Compat32.header_source_parse`: without `_.split(_, _)`, as if it gave None -/
theorem Compat32_header_source_parse_wrong2 : Refuted (sourceParse_only eW) (sourceParse (skip "_.split(_, _)" eW)) :=
  bad (sourceParse_only eW), (ob 0, ob 4), { tape := [ok (ob 3), ok (ob 0), ok (tupV [ob 5])] }
/-- `Compat32.header_source_parse`: the arguments of `_[_]` the other way round -/
theorem Compat32_header_source_parse_wrong3 : Refuted (sourceParse_only eW) (sourceParse (turn "_[_]" eW)) :=
  bad (sourceParse_only eW), (ob 5, ob 5), { tape := [err "OSError" 1] }
/-- `Compat32.header_store_parse` that does not check the name -/
theorem Compat32_header_store_parse_wrong1 : Refuted (storeParse_only eW) (storeUnchecked eW) :=
  bad (storeParse_only eW), (ob 5, ob 5, ob 0), { tape := [ok (ob 2)] }
/-- `Compat32.header_store_parse` with the value first -/
theorem Compat32_header_store_parse_wrong2 : Refuted (storeParse_only eW) (storeTurned eW) :=
  bad (storeParse_only eW), (ob 5, ob 5, ob 0), { tape := [ok (ob 2)] }
/-- `Compat32.header_store_parse`: without `validate_header_name(_)`, as if it gave None -/
theorem Compat32_header_store_parse_wrong3 : Refuted (storeParse_only eW) (storeParse (skip "validate_header_name(_)" eW)) :=
  bad (storeParse_only eW), (ob 5, ob 5, ob 0), { tape := [ok (ob 2)] }
/-- `Compat32.header_fetch_parse` that gives the value as it is stored -/
theorem Compat32_header_fetch_parse_wrong1 : Refuted (fetchParse_only eW) (fetchRaw eW) :=
  bad (fetchParse_only eW), (ob 4, ob 3, ob 2), { tape := [ok (ob 2)] }
/-- `Compat32.header_fetch_parse`: without `_._sanitize_header(_, _)`, as if it gave None -/
theorem Compat32_header_fetch_parse_wrong2 : Refuted (fetchParse_only eW) (fetchParse (skip "_._sanitize_header(_, _)" eW)) :=
  bad (fetchParse_only eW), (ob 4, ob 3, ob 2), { tape := [ok (ob 2)] }
/-- `Compat32.header_fetch_parse`: the arguments of `_._sanitize_header(_, _)` the other way round -/
theorem Compat32_header_fetch_parse_wrong3 : Refuted (fetchParse_only eW) (fetchParse (turn "_._sanitize_header(_, _)" eW)) :=
  bad (fetchParse_only eW), (ob 4, ob 3, ob 2), { tape := [ok (ob 2)] }
/-- `Compat32.fold` that keeps raw bytes -/
theorem Compat32_fold_wrong1 : Refuted (fold_only eW) (foldRaw eW) :=
  bad (fold_only eW), (ob 3, ob 0, ob 3), { tape := [ok (ob 2)] }
/-- `Compat32.fold`: without `_._fold(_, _, sanitize=_)`, as if it gave None -/
theorem Compat32_fold_wrong2 : Refuted (fold_only eW) (fold (skip "_._fold(_, _, sanitize=_)" eW)) :=
  bad (fold_only eW), (ob 3, ob 0, ob 3), { tape := [ok (ob 2)] }
/-- `Compat32.fold`: the arguments of `_._fold(_, _, sanitize=_)` the other way round -/
theorem Compat32_fold_wrong3 : Refuted (fold_only eW) (fold (turn "_._fold(_, _, sanitize=_)" eW)) :=
  bad (fold_only eW), (ob 3, ob 0, ob 3), { tape := [ok (ob 2)] }
/-- `Compat32.fold_binary` that sanitizes for 8bit -/
theorem Compat32_fold_binary_wrong1 : Refuted (foldBinary_only eW) (foldEight eW) :=
  bad (foldBinary_only eW), (ob 1, ob 5, ob 1), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 3)] }
/-- `Compat32.fold_binary`: without `_._fold(_, _, sanitize=_)`, as if it gave None -/
theorem Compat32_fold_binary_wrong2 : Refuted (foldBinary_only eW) (foldBinary (skip "_._fold(_, _, sanitize=_)" eW)) :=
  bad (foldBinary_only eW), (ob 1, ob 5, ob 1), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 3)] }
/-- `Compat32.fold_binary`: the arguments of `_ == _` the other way round -/
theorem Compat32_fold_binary_wrong3 : Refuted (foldBinary_only eW) (foldBinary (turn "_ == _" eW)) :=
  bad (foldBinary_only eW), (ob 1, ob 5, ob 1), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 3)] }
/-- `Compat32._fold` with a line length of 78 where the policy has None -/
theorem Compat32__fold_wrong1 : Refuted (foldWith_only eW) (fold78 eW) :=
  bad (foldWith_only eW), (ob 1, ob 1, ob 4, ob 1), { tape := [ok (ob 2), no, ok none_, ok (ob 4), ok (ob 5), ok (ob 3), ok (ob 3)] }
/-- `Compat32._fold`: the opposite of what `isinstance(_, str)` says -/
theorem Compat32__fold_wrong2 : Refuted (foldWith_only eW) (foldWith (deny "isinstance(_, str)" eW)) :=
  bad (foldWith_only eW), (ob 4, ob 2, none_, boolV true), { tape := [ok (ob 1), no, ok (ob 4), ok (ob 4)] }
/-- `Compat32._fold`: without `_.join(_)`, as if it gave None -/
theorem Compat32__fold_wrong3 : Refuted (foldWith_only eW) (foldWith (skip "_.join(_)" eW)) :=
  bad (foldWith_only eW), (ob 4, ob 2, none_, boolV true), { tape := [ok (ob 1), no, ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.__init__` that leaves the factory of the class to all instances -/
theorem EmailPolicy___init_wrong1 : Refuted (newInit_only eW) (initShared eW) :=
  bad (newInit_only eW), (ob 3, []), { tape := [ok (ob 1), ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.__init__`: without `HeaderRegistry()`, as if it gave None -/
theorem EmailPolicy___init_wrong2 : Refuted (newInit_only eW) (newInit (skip "HeaderRegistry()" eW)) :=
  bad (newInit_only eW), (ob 3, []), { tape := [ok (ob 1), ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.__init__`: the arguments of `object.__setattr__(_, _, _)` the other way round -/
theorem EmailPolicy___init_wrong3 : Refuted (newInit_only eW) (newInit (turn "object.__setattr__(_, _, _)" eW)) :=
  bad (newInit_only eW), (ob 3, []), { tape := [ok (ob 1), ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.header_max_count` of the factory, for every name -/
theorem EmailPolicy_header_max_count_wrong1 : Refuted (newMaxCount_only eW) (maxOfFactory eW) :=
  bad (newMaxCount_only eW), (ob 3, ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.header_max_count`: the arguments of `_[_]` the other way round -/
theorem EmailPolicy_header_max_count_wrong2 : Refuted (newMaxCount_only eW) (newMaxCount (turn "_[_]" eW)) :=
  bad (newMaxCount_only eW), (ob 1, ob 1), { tape := [ok (ob 5), ok (ob 5), ok (ob 3)] }
/-- `EmailPolicy.header_max_count`: without `_[_]`, as if it gave None -/
theorem EmailPolicy_header_max_count_wrong3 : Refuted (newMaxCount_only eW) (newMaxCount (skip "_[_]" eW)) :=
  bad (newMaxCount_only eW), (ob 3, ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 4)] }
/-- `EmailPolicy.header_store_parse` that takes each value with a `name`, whatever the name is -/
theorem EmailPolicy_header_store_parse_wrong1 : Refuted (newStore_only eW) (storeAnyName eW) :=
  bad (newStore_only eW), (ob 3, ob 1, ob 4), { tape := [ok (ob 3), yes, err "OSError" 2] }
/-- `EmailPolicy.header_store_parse`: the opposite of what `hasattr(_, 'name')` says -/
theorem EmailPolicy_header_store_parse_wrong2 : Refuted (newStore_only eW) (newStore (deny "hasattr(_, 'name')" eW)) :=
  bad (newStore_only eW), (ob 1, ob 1, ob 1), { tape := [ok (ob 0), no, no, ok (ob 5)] }
/-- `EmailPolicy.header_store_parse`: without `validate_header_name(_)`, as if it gave None -/
theorem EmailPolicy_header_store_parse_wrong3 : Refuted (newStore_only eW) (newStore (skip "validate_header_name(_)" eW)) :=
  bad (newStore_only eW), (ob 2, ob 1, ob 2), { tape := [err "OSError" 1] }
/-- `EmailPolicy.header_fetch_parse` that puts a blank for each line end -/
theorem EmailPolicy_header_fetch_parse_wrong1 : Refuted (newFetch_only eW) (fetchBlank eW) :=
  bad (newFetch_only eW), (ob 2, ob 1, ob 4), { tape := [no, ok (ob 1), ok (ob 5), ok (ob 4)] }
/-- `EmailPolicy.header_fetch_parse`: the opposite of what `hasattr(_, 'name')` says -/
theorem EmailPolicy_header_fetch_parse_wrong2 : Refuted (newFetch_only eW) (newFetch (deny "hasattr(_, 'name')" eW)) :=
  bad (newFetch_only eW), (ob 2, ob 2, ob 4), { tape := [yes] }
/-- `EmailPolicy.header_fetch_parse`: without `linesep_splitter.split(_)`, as if it gave None -/
theorem EmailPolicy_header_fetch_parse_wrong3 : Refuted (newFetch_only eW) (newFetch (skip "linesep_splitter.split(_)" eW)) :=
  bad (newFetch_only eW), (ob 2, ob 1, ob 4), { tape := [no, ok (ob 1), ok (ob 5), ok (ob 4)] }
/-- `EmailPolicy.fold` that keeps raw bytes -/
theorem EmailPolicy_fold_wrong1 : Refuted (newFold_only eW) (newFoldRaw eW) :=
  bad (newFold_only eW), (ob 4, ob 3, ob 0), { tape := [ok (ob 3)] }
/-- `EmailPolicy.fold`: without `_._fold(_, _, refold_binary=_)`, as if it gave None -/
theorem EmailPolicy_fold_wrong2 : Refuted (newFold_only eW) (newFold (skip "_._fold(_, _, refold_binary=_)" eW)) :=
  bad (newFold_only eW), (ob 4, ob 3, ob 0), { tape := [ok (ob 3)] }
/-- `EmailPolicy.fold`: the arguments of `_._fold(_, _, refold_binary=_)` the other way round -/
theorem EmailPolicy_fold_wrong3 : Refuted (newFold_only eW) (newFold (turn "_._fold(_, _, refold_binary=_)" eW)) :=
  bad (newFold_only eW), (ob 4, ob 3, ob 0), { tape := [ok (ob 3)] }
/-- `EmailPolicy.fold_binary` that always encodes as ascii -/
theorem EmailPolicy_fold_binary_wrong1 : Refuted (newFoldBinary_only eW) (foldAscii eW) :=
  bad (newFoldBinary_only eW), (ob 3, ob 0, ob 5), { tape := [ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 2), yes, ok (ob 1)] }
/-- `EmailPolicy.fold_binary`: the opposite of each truth of an object -/
theorem EmailPolicy_fold_binary_wrong2 : Refuted (newFoldBinary_only eW) (newFoldBinary (denyAll eW)) :=
  bad (newFoldBinary_only eW), (ob 3, ob 0, ob 5), { tape := [ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 2), yes, ok (ob 1)] }
/-- `EmailPolicy.fold_binary`: without `_._fold(_, _, refold_binary=_)`, as if it gave None -/
theorem EmailPolicy_fold_binary_wrong3 : Refuted (newFoldBinary_only eW) (newFoldBinary (skip "_._fold(_, _, refold_binary=_)" eW)) :=
  bad (newFoldBinary_only eW), (ob 4, ob 3, ob 3), { tape := [ok (ob 3), ok (ob 1), err "OSError" 2] }
/-- `EmailPolicy._fold` that looks only for `long`, so that `all` keeps short lines -/
theorem EmailPolicy__fold_wrong1 : Refuted (newFoldWith_only eW fuel) (foldLongOnly eW fuel) :=
  bad (newFoldWith_only eW fuel), (ob 3, ob 1, ob 1, none), { tape := [no, ok (.int 0), ok (ob 0), err "OSError" 2] }
/-- `EmailPolicy._fold`: the opposite of what `hasattr(_, 'name')` says -/
theorem EmailPolicy__fold_wrong2 : Refuted (newFoldWith_only eW fuel) (newFoldWith (deny "hasattr(_, 'name')" eW) fuel) :=
  bad (newFoldWith_only eW fuel), (ob 3, ob 1, ob 2, some (boolV true)), { tape := [yes, ok (ob 3)] }
/-- `EmailPolicy._fold`: without `_.fold(policy=_)`, as if it gave None -/
theorem EmailPolicy__fold_wrong3 : Refuted (newFoldWith_only eW fuel) (newFoldWith (skip "_.fold(policy=_)" eW) fuel) :=
  bad (newFoldWith_only eW fuel), (ob 3, ob 1, ob 2, some (boolV true)), { tape := [yes, ok (ob 3)] }
end PyLean.CoreLibs.EmailMod
