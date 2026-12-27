import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailMod.MsgWrongDefs
import PyLean.CoreLibs.EmailMod.MsgOneSpec
import PyLean.CoreLibs.EmailMod.MsgTwoSpec
import PyLean.CoreLibs.EmailMod.MsgThreeSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/email/message.py that it is named after. -/

namespace PyLean.CoreLibs.EmailMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (none_)

/-- `Message.values` as they are stored -/
theorem Message_values_wrong1 : Refuted (msgValues_only eW fuel) (valuesRaw eW fuel) :=
  bad (msgValues_only eW fuel), ob 1, { tape := [ok (ob 3), ok (ob 5), item (ob 4), ok (tupV [ob 1, ob 1]), ok (ob 1), ok (ob 1), no] }
/-- `Message.values`: without `_.header_fetch_parse(_, _)`, as if it gave None -/
theorem Message_values_wrong2 : Refuted (msgValues_only eW fuel) (msgValues (skip "_.header_fetch_parse(_, _)" eW) fuel) :=
  bad (msgValues_only eW fuel), ob 1, { tape := [ok (ob 3), ok (ob 5), item (ob 4), ok (tupV [ob 1, ob 1]), ok (ob 1), ok (ob 1), no] }
/-- `Message.values`: the arguments of `_.header_fetch_parse(_, _)` the other way round -/
theorem Message_values_wrong3 : Refuted (msgValues_only eW fuel) (msgValues (turn "_.header_fetch_parse(_, _)" eW) fuel) :=
  bad (msgValues_only eW fuel), ob 5, { tape := [ok (ob 2), ok (ob 3), item (ob 2), ok (tupV [ob 5, ob 5]), ok (ob 0), ok (ob 2), no] }
/-- `Message.items` as they are stored -/
theorem Message_items_wrong1 : Refuted (msgItems_only eW fuel) (itemsRaw eW fuel) :=
  bad (msgItems_only eW fuel), ob 3, { tape := [ok (ob 1), ok (ob 4), item (ob 1), ok (tupV [ob 4, ob 0]), ok (ob 2), ok (ob 3), no] }
/-- `Message.items`: without `_.header_fetch_parse(_, _)`, as if it gave None -/
theorem Message_items_wrong2 : Refuted (msgItems_only eW fuel) (msgItems (skip "_.header_fetch_parse(_, _)" eW) fuel) :=
  bad (msgItems_only eW fuel), ob 3, { tape := [ok (ob 1), ok (ob 4), item (ob 1), ok (tupV [ob 4, ob 0]), ok (ob 2), ok (ob 3), no] }
/-- `Message.items`: the arguments of `_.header_fetch_parse(_, _)` the other way round -/
theorem Message_items_wrong3 : Refuted (msgItems_only eW fuel) (msgItems (turn "_.header_fetch_parse(_, _)" eW) fuel) :=
  bad (msgItems_only eW fuel), ob 3, { tape := [ok (ob 1), ok (ob 4), item (ob 1), ok (tupV [ob 4, ob 0]), ok (ob 2), ok (ob 3), no] }
/-- `Message.get` that gives the last header of the name -/
theorem Message_get_wrong1 : Refuted (msgGet_only eW fuel) (getLast eW fuel) :=
  bad (msgGet_only eW fuel), (ob 5, ob 4, some none_), { tape := [ok (ob 2), ok (ob 0), ok (ob 5), item (ob 0), ok (tupV [ob 0, ob 2]), ok (ob 5), yes, ok (ob 2), ok (ob 2)] }
/-- `Message.get`: the opposite of what `_ == _` says -/
theorem Message_get_wrong2 : Refuted (msgGet_only eW fuel) (msgGet (deny "_ == _" eW) fuel) :=
  bad (msgGet_only eW fuel), (ob 2, ob 3, some none_), { tape := [ok (ob 4), ok (ob 3), ok (ob 4), item (ob 3), ok (tupV [ob 3, ob 0]), ok (ob 4), no, no] }
/-- `Message.get`: without `_.lower()`, as if it gave None -/
theorem Message_get_wrong3 : Refuted (msgGet_only eW fuel) (msgGet (skip "_.lower()" eW) fuel) :=
  bad (msgGet_only eW fuel), (ob 4, ob 1, some none_), { tape := [err "OSError" 0] }
/-- `Message.set_raw` through the policy -/
theorem Message_set_raw_wrong1 : Refuted (setRaw_only eW) (rawStored eW) :=
  bad (setRaw_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Message.set_raw`: without `_.append(_)`, as if it gave None -/
theorem Message_set_raw_wrong2 : Refuted (setRaw_only eW) (setRaw (skip "_.append(_)" eW)) :=
  bad (setRaw_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Message.set_raw`: the arguments of `_.append(_)` the other way round -/
theorem Message_set_raw_wrong3 : Refuted (setRaw_only eW) (setRaw (turn "_.append(_)" eW)) :=
  bad (setRaw_only eW), (ob 2, ob 1, ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Message.raw_items` of the list itself, without a copy -/
theorem Message_raw_items_wrong1 : Refuted (rawItems_only eW) (rawLive eW) :=
  bad (rawItems_only eW), ob 1, { tape := [ok (ob 1), ok (ob 1), ok (ob 0)] }
/-- `Message.raw_items` as a list -/
theorem Message_raw_items_wrong2 : Refuted (rawItems_only eW) (rawList eW) :=
  bad (rawItems_only eW), ob 1, { tape := [ok (ob 1), ok (ob 1), ok (ob 0)] }
/-- `Message.raw_items`: without `_.copy()`, as if it gave None -/
theorem Message_raw_items_wrong3 : Refuted (rawItems_only eW) (rawItems (skip "_.copy()" eW)) :=
  bad (rawItems_only eW), ob 1, { tape := [ok (ob 1), ok (ob 1), ok (ob 0)] }
/-- `Message.get_all` that gives an empty list, not `failobj`, if there is none -/
theorem Message_get_all_wrong1 : Refuted (getAll_only eW fuel) (getAllList eW fuel) :=
  bad (getAll_only eW fuel), (ob 2, ob 0, some none_), { tape := [ok (ob 0), ok (ob 1), ok (ob 0), no] }
/-- `Message.get_all`: the opposite of what `_ == _` says -/
theorem Message_get_all_wrong2 : Refuted (getAll_only eW fuel) (getAll (deny "_ == _" eW) fuel) :=
  bad (getAll_only eW fuel), (ob 5, ob 4, some none_), { tape := [ok (ob 2), ok (ob 4), ok (ob 5), item (ob 5), ok (tupV [ob 4, ob 0]), ok (ob 2), no, no] }
/-- `Message.get_all`: without `_.lower()`, as if it gave None -/
theorem Message_get_all_wrong3 : Refuted (getAll_only eW fuel) (getAll (skip "_.lower()" eW) fuel) :=
  bad (getAll_only eW fuel), (ob 2, ob 1, some none_), { tape := [err "OSError" 2] }
/-- `Message.add_header` that keeps `_` in the names of the parameters -/
theorem Message_add_header_wrong1 : Refuted (addHeader_only eW) (addUnderscore eW) :=
  bad (addHeader_only eW), (ob 0, ob 1, none_, [(tx "x", none_)]), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }
/-- `Message.add_header`: without `_.join(_)`, as if it gave None -/
theorem Message_add_header_wrong2 : Refuted (addHeader_only eW) (addHeader (skip "_.join(_)" eW)) :=
  bad (addHeader_only eW), (ob 3, ob 1, none_, []), { tape := [ok (ob 2), ok (ob 2)] }
/-- `Message.add_header`: the arguments of `_.join(_)` the other way round -/
theorem Message_add_header_wrong3 : Refuted (addHeader_only eW) (addHeader (turn "_.join(_)" eW)) :=
  bad (addHeader_only eW), (ob 3, ob 1, none_, []), { tape := [ok (ob 2), ok (ob 2)] }
/-- `Message.replace_header` that replaces every header of the name -/
theorem Message_replace_header_wrong1 : Refuted (replaceHeader_only eW fuel) (replaceAll eW fuel) :=
  bad (replaceHeader_only eW fuel), (ob 2, ob 4, ob 2), { tape := [ok (ob 3), ok (ob 0), is 0, ok (ob 0), ok (ob 2)] }
/-- `Message.replace_header`: the opposite of what `_ == _` says -/
theorem Message_replace_header_wrong2 : Refuted (replaceHeader_only eW fuel) (replaceHeader (deny "_ == _" eW) fuel) :=
  bad (replaceHeader_only eW fuel), (ob 1, ob 1, ob 2), { tape := [ok (ob 5), ok (ob 2), is 1, ok (ob 2), ok (ob 5), item (ob 4), ok (tupV [ob 4, ob 4]), ok (ob 5), no] }
/-- `Message.replace_header`: without `_.lower()`, as if it gave None -/
theorem Message_replace_header_wrong3 : Refuted (replaceHeader_only eW fuel) (replaceHeader (skip "_.lower()" eW) fuel) :=
  bad (replaceHeader_only eW fuel), (ob 1, ob 5, ob 4), { tape := [err "OSError" 2] }
/-- `Message.get_content_type` that gives a value without `/` as it is -/
theorem Message_get_content_type_wrong1 : Refuted (contentType_only eW) (typeAsIs eW) :=
  bad (contentType_only eW), ob 5, { tape := [ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 2), is 1] }
/-- `Message.get_content_type`: without `object()`, as if it gave None -/
theorem Message_get_content_type_wrong2 : Refuted (contentType_only eW) (contentType (skip "object()" eW)) :=
  bad (contentType_only eW), ob 2, { tape := [ok (ob 3), ok (ob 3), ok (ob 0)] }
/-- `Message.get_content_type`: the arguments of `_.get(_, _)` the other way round -/
theorem Message_get_content_type_wrong3 : Refuted (contentType_only eW) (contentType (turn "_.get(_, _)" eW)) :=
  bad (contentType_only eW), ob 2, { tape := [ok (ob 3), ok (ob 3), ok (ob 0)] }
/-- `Message.get_content_maintype` as `typePart W 1` -/
theorem Message_get_content_maintype_wrong1 : Refuted (mainType_only eW) (typePart eW 1) :=
  bad (mainType_only eW), ob 5, { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- `Message.get_content_maintype`: without `_.get_content_type()`, as if it gave None -/
theorem Message_get_content_maintype_wrong2 : Refuted (mainType_only eW) (typePart (skip "_.get_content_type()" eW) 0) :=
  bad (mainType_only eW), ob 5, { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- `Message.get_content_maintype`: the arguments of `_.split(_)` the other way round -/
theorem Message_get_content_maintype_wrong3 : Refuted (mainType_only eW) (typePart (turn "_.split(_)" eW) 0) :=
  bad (mainType_only eW), ob 5, { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- `Message.get_content_subtype` as `typePart W 0` -/
theorem Message_get_content_subtype_wrong1 : Refuted (subType_only eW) (typePart eW 0) :=
  bad (subType_only eW), ob 1, { tape := [ok (ob 3), ok (ob 0), ok (ob 0)] }
/-- `Message.get_content_subtype`: without `_.get_content_type()`, as if it gave None -/
theorem Message_get_content_subtype_wrong2 : Refuted (subType_only eW) (typePart (skip "_.get_content_type()" eW) 1) :=
  bad (subType_only eW), ob 1, { tape := [ok (ob 3), ok (ob 0), ok (ob 0)] }
/-- `Message.get_content_subtype`: the arguments of `_.split(_)` the other way round -/
theorem Message_get_content_subtype_wrong3 : Refuted (subType_only eW) (typePart (turn "_.split(_)" eW) 1) :=
  bad (subType_only eW), ob 1, { tape := [ok (ob 3), ok (ob 0), ok (ob 0)] }
/-- `Message.get_default_type` as `getOne W "default_type"` -/
theorem Message_get_default_type_wrong1 : Refuted (getDefaultType_only eW) (getOne eW "default_type") :=
  bad (getDefaultType_only eW), ob 4, { tape := [ok (ob 4)] }
/-- `Message.set_default_type` as `setOne W "_unixfrom"` -/
theorem Message_set_default_type_wrong1 : Refuted (setDefaultType_only eW) (setOne eW "_unixfrom") :=
  bad (setDefaultType_only eW), (ob 2, ob 2), { tape := [ok (ob 5)] }
/-- `Message._get_params_preserve` that gives None in place of `failobj` -/
theorem Message__get_params_preserve_wrong1 : Refuted (paramsKept_only eW fuel) (paramsNone eW fuel) :=
  bad (paramsKept_only eW fuel), (ob 4, ob 0, ob 0), { tape := [ok (ob 2), ok (ob 2)] }
/-- `Message._get_params_preserve`: without `object()`, as if it gave None -/
theorem Message__get_params_preserve_wrong2 : Refuted (paramsKept_only eW fuel) (paramsKept (skip "object()" eW) fuel) :=
  bad (paramsKept_only eW fuel), (ob 4, ob 0, ob 0), { tape := [ok (ob 2), ok (ob 2)] }
/-- `Message._get_params_preserve`: the arguments of `_.get(_, _)` the other way round -/
theorem Message__get_params_preserve_wrong3 : Refuted (paramsKept_only eW fuel) (paramsKept (turn "_.get(_, _)" eW) fuel) :=
  bad (paramsKept_only eW fuel), (ob 4, ob 0, ob 0), { tape := [ok (ob 2), ok (ob 2)] }
/-- `Message.get_params` that never takes the quotes off -/
theorem Message_get_params_wrong1 : Refuted (getParams_only eW fuel) (paramsQuoted eW fuel) :=
  bad (getParams_only eW fuel), ⟨ob 3, some none_, some none_, some (ob 4)⟩, { tape := [ok (ob 5), ok (ob 4), no] }
/-- `Message.get_params`: the opposite of each truth of an object -/
theorem Message_get_params_wrong2 : Refuted (getParams_only eW fuel) (getParams (denyAll eW) fuel) :=
  bad (getParams_only eW fuel), ⟨ob 5, some none_, some none_, some none_⟩, { tape := [ok (ob 0), ok (ob 3)] }
/-- `Message.get_params`: without `object()`, as if it gave None -/
theorem Message_get_params_wrong3 : Refuted (getParams_only eW fuel) (getParams (skip "object()" eW) fuel) :=
  bad (getParams_only eW fuel), ⟨ob 5, some none_, some none_, some none_⟩, { tape := [ok (ob 0), ok (ob 3)] }
/-- `Message.get_param` that compares the name as it is written -/
theorem Message_get_param_wrong1 : Refuted (getParam_only eW fuel) (paramCase eW fuel) :=
  bad (getParam_only eW fuel), (ob 1, ⟨ob 4, some none_, some none_, some none_⟩), { tape := [yes, ok (ob 3), ok (ob 0), item (ob 5), ok (tupV [ob 4, ob 5]), ok (ob 5), ok (ob 0), yes] }
/-- `Message.get_param`: the opposite of what `_ in _` says -/
theorem Message_get_param_wrong2 : Refuted (getParam_only eW fuel) (getParam (deny "_ in _" eW) fuel) :=
  bad (getParam_only eW fuel), (ob 4, ⟨ob 4, some none_, some none_, some none_⟩), { tape := [no] }
/-- `Message.get_param`: without `_._get_params_preserve(_, _)`, as if it gave None -/
theorem Message_get_param_wrong3 : Refuted (getParam_only eW fuel) (getParam (skip "_._get_params_preserve(_, _)" eW) fuel) :=
  bad (getParam_only eW fuel), (ob 1, ⟨ob 3, some none_, some none_, some none_⟩), { tape := [yes, ok (ob 3), ok (ob 4), no] }
/-- `Message.set_param` that leaves the header at its place, whatever `replace` says -/
theorem Message_set_param_wrong1 : Refuted (setParam_only eW fuel) (paramInPlace eW fuel) :=
  bad (setParam_only eW fuel), ⟨ob 1, ob 2, ob 1, some none_, some (ob 4), none, some none_, some (ob 0)⟩, { tape := [no, yes, ok none_, ok (ob 3), no, ok (ob 1), ok none_, yes, yes, ok (ob 4)] }
/-- `Message.set_param`: the opposite of what `isinstance(_, tuple)` says -/
theorem Message_set_param_wrong2 : Refuted (setParam_only eW fuel) (setParam (deny "isinstance(_, tuple)" eW) fuel) :=
  bad (setParam_only eW fuel), ⟨ob 2, ob 5, ob 2, some none_, some none_, some (ob 3), none, some none_⟩, { tape := [no, err "OSError" 2] }
/-- `Message.set_param`: without `_.lower()`, as if it gave None -/
theorem Message_set_param_wrong3 : Refuted (setParam_only eW fuel) (setParam (skip "_.lower()" eW) fuel) :=
  bad (setParam_only eW fuel), ⟨ob 3, ob 1, ob 3, none, some none_, some none_, some (ob 1), some none_⟩, { tape := [yes, no, err "OSError" 1] }
/-- `Message.del_param` that removes the whole header -/
theorem Message_del_param_wrong1 : Refuted (delParam_only eW fuel) (delWhole eW) :=
  bad (delParam_only eW fuel), (ob 0, ob 3, some none_, some none_), { tape := [no] }
/-- `Message.del_param`: the opposite of what `_ in _` says -/
theorem Message_del_param_wrong2 : Refuted (delParam_only eW fuel) (delParam (deny "_ in _" eW) fuel) :=
  bad (delParam_only eW fuel), (ob 0, ob 3, some none_, some none_), { tape := [no] }
/-- `Message.del_param`: without `_.get_params(header=_, unquote=_)`, as if it gave None -/
theorem Message_del_param_wrong3 : Refuted (delParam_only eW fuel) (delParam (skip "_.get_params(header=_, unquote=_)" eW) fuel) :=
  bad (delParam_only eW fuel), (ob 1, ob 3, some none_, some none_), { tape := [yes, err "OSError" 2] }
/-- `Message.set_type` that drops the old parameters -/
theorem Message_set_type_wrong1 : Refuted (setType_only eW fuel) (typeAlone eW) :=
  bad (setType_only eW fuel), (ob 5, ob 5, some none_, some none_), { tape := [is 1, ok (ob 4), no, no, ok (ob 4)] }
/-- `Message.set_type`: the opposite of what `_ == _` says -/
theorem Message_set_type_wrong2 : Refuted (setType_only eW fuel) (setType (deny "_ == _" eW) fuel) :=
  bad (setType_only eW fuel), (ob 5, ob 5, some none_, some none_), { tape := [is 1, ok (ob 4), no, no, ok (ob 4)] }
/-- `Message.set_type`: without `_.lower()`, as if it gave None -/
theorem Message_set_type_wrong3 : Refuted (setType_only eW fuel) (setType (skip "_.lower()" eW) fuel) :=
  bad (setType_only eW fuel), (ob 1, ob 2, some none_, some none_), { tape := [is 1, err "OSError" 2] }
/-- `Message.get_filename` without a look at `name` of content-type -/
theorem Message_get_filename_wrong1 : Refuted (getFilename_only eW) (filenameOnly eW) :=
  bad (getFilename_only eW), (ob 1, some none_), { tape := [ok (ob 0), ok (ob 0), ok (ob 0)] }
/-- `Message.get_filename`: without `object()`, as if it gave None -/
theorem Message_get_filename_wrong2 : Refuted (getFilename_only eW) (getFilename (skip "object()" eW)) :=
  bad (getFilename_only eW), (ob 1, some none_), { tape := [ok (ob 0), ok (ob 0), ok (ob 0)] }
/-- `Message.get_filename`: the arguments of `_.get_param(_, _, _)` the other way round -/
theorem Message_get_filename_wrong3 : Refuted (getFilename_only eW) (getFilename (turn "_.get_param(_, _, _)" eW)) :=
  bad (getFilename_only eW), (ob 1, some none_), { tape := [ok (ob 0), ok (ob 0), ok (ob 0)] }
/-- `Message.get_boundary` that strips the left end too -/
theorem Message_get_boundary_wrong1 : Refuted (getBoundary_only eW) (boundaryStrip eW) :=
  bad (getBoundary_only eW), (ob 0, some none_), { tape := [ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 0)] }
/-- `Message.get_boundary`: without `object()`, as if it gave None -/
theorem Message_get_boundary_wrong2 : Refuted (getBoundary_only eW) (getBoundary (skip "object()" eW)) :=
  bad (getBoundary_only eW), (ob 3, some none_), { tape := [ok (ob 3), ok (ob 3)] }
/-- `Message.get_boundary`: the arguments of `_.get_param(_, _)` the other way round -/
theorem Message_get_boundary_wrong3 : Refuted (getBoundary_only eW) (getBoundary (turn "_.get_param(_, _)" eW)) :=
  bad (getBoundary_only eW), (ob 2, some none_), { tape := [ok (ob 5), ok (ob 5)] }
/-- `Message.set_boundary` by `set_param`, which puts the header at the end -/
theorem Message_set_boundary_wrong1 : Refuted (setBoundary_only eW fuel) (boundaryLast eW) :=
  bad (setBoundary_only eW fuel), (ob 1, ob 1), { tape := [ok (ob 4), ok (ob 4)] }
/-- `Message.set_boundary`: the opposite of what `_ == _` says -/
theorem Message_set_boundary_wrong2 : Refuted (setBoundary_only eW fuel) (setBoundary (deny "_ == _" eW) fuel) :=
  bad (setBoundary_only eW fuel), (ob 5, ob 1), { tape := [ok (ob 5), ok (ob 0), ok (ob 1), item (ob 2), ok (tupV [ob 3, ob 2]), ok (ob 4), no, err "OSError" 2] }
/-- `Message.set_boundary`: without `object()`, as if it gave None -/
theorem Message_set_boundary_wrong3 : Refuted (setBoundary_only eW fuel) (setBoundary (skip "object()" eW) fuel) :=
  bad (setBoundary_only eW fuel), (ob 1, ob 1), { tape := [ok (ob 4), ok (ob 4)] }
/-- `Message.get_content_charset` that keeps the case -/
theorem Message_get_content_charset_wrong1 : Refuted (contentCharset_only eW) (charsetCase eW) :=
  bad (contentCharset_only eW), (ob 3, some none_), { tape := [ok (ob 5), ok (ob 2), no, ok (ob 0), ok (ob 4)] }
/-- `Message.get_content_charset`: the opposite of what `isinstance(_, tuple)` says -/
theorem Message_get_content_charset_wrong2 : Refuted (contentCharset_only eW) (contentCharset (deny "isinstance(_, tuple)" eW)) :=
  bad (contentCharset_only eW), (ob 3, some none_), { tape := [ok (ob 5), ok (ob 2), no, ok (ob 0), ok (ob 4)] }
/-- `Message.get_content_charset`: without `object()`, as if it gave None -/
theorem Message_get_content_charset_wrong3 : Refuted (contentCharset_only eW) (contentCharset (skip "object()" eW)) :=
  bad (contentCharset_only eW), (ob 1, some none_), { tape := [ok (ob 0), ok (ob 0)] }
/-- `Message.get_charsets` of the message alone -/
theorem Message_get_charsets_wrong1 : Refuted (getCharsets_only eW fuel) (charsetsOne eW) :=
  bad (getCharsets_only eW fuel), (ob 1, some none_), { tape := [ok (ob 1), ok (ob 4), no] }
/-- `Message.get_charsets`: without `_.walk()`, as if it gave None -/
theorem Message_get_charsets_wrong2 : Refuted (getCharsets_only eW fuel) (getCharsets (skip "_.walk()" eW) fuel) :=
  bad (getCharsets_only eW fuel), (ob 1, some none_), { tape := [ok (ob 1), ok (ob 4), no] }
/-- `Message.get_charsets`: the arguments of `_.get_content_charset(_)` the other way round -/
theorem Message_get_charsets_wrong3 : Refuted (getCharsets_only eW fuel) (getCharsets (turn "_.get_content_charset(_)" eW) fuel) :=
  bad (getCharsets_only eW fuel), (ob 5, some none_), { tape := [ok (ob 2), ok (ob 2), item (ob 0), ok (ob 2), no] }
end PyLean.CoreLibs.EmailMod
