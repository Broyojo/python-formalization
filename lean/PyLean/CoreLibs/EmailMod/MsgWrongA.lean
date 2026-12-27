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

/-- `_splitparam` that gives the empty text, not None, where there is no `;` -/
theorem splitparam_wrong1 : Refuted (splitParam_only eW) (splitEmpty eW) :=
  bad (splitParam_only eW), ob 5, { tape := [txt "", ok (ob 0), ok (tupV [ob 5, ob 1, ob 4]), no, ok (ob 2)] }
/-- `_splitparam`: the opposite of each truth of an object -/
theorem splitparam_wrong2 : Refuted (splitParam_only eW) (splitParam (denyAll eW)) :=
  bad (splitParam_only eW), ob 5, { tape := [txt "", ok (ob 0), ok (tupV [ob 5, ob 1, ob 4]), no, ok (ob 2)] }
/-- `_splitparam`: without `_.partition(_)`, as if it gave None -/
theorem splitparam_wrong3 : Refuted (splitParam_only eW) (splitParam (skip "_.partition(_)" eW)) :=
  bad (splitParam_only eW), ob 0, { tape := [txt "", err "OSError" 1] }
/-- `_formatparam` that writes `name=""` for an empty value -/
theorem formatparam_wrong1 : Refuted (formatParam_only eW) (formatEmpty eW) :=
  bad (formatParam_only eW), (ob 0, some (ob 1), none), { tape := [is 0] }
/-- `_formatparam`: the opposite of what `isinstance(_, tuple)` says -/
theorem formatparam_wrong2 : Refuted (formatParam_only eW) (formatParam (deny "isinstance(_, tuple)" eW)) :=
  bad (formatParam_only eW), (ob 3, some (ob 0), none), { tape := [is 1, no, ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- `_formatparam`: without `_.encode(_)`, as if it gave None -/
theorem formatparam_wrong3 : Refuted (formatParam_only eW) (formatParam (skip "_.encode(_)" eW)) :=
  bad (formatParam_only eW), (ob 3, some (ob 0), none), { tape := [is 1, no, ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- `_parseparam` that ends a parameter at the next `;`, in quotes or not -/
theorem parseparam_wrong1 : Refuted (parseParam_only eW fuel) (parsePlain eW fuel) :=
  bad (parseParam_only eW fuel), ob 1, { tape := [txt "a", is 0, is 3, err "OSError" 1] }
/-- `_parseparam`: without `_.strip()`, as if it gave None -/
theorem parseparam_wrong2 : Refuted (parseParam_only eW fuel) (parseParam (skip "_.strip()" eW) fuel) :=
  bad (parseParam_only eW fuel), ob 1, { tape := [txt "", is 0, is (-1), is (-1), ok (ob 3), ok (ob 2), is 0] }
/-- `_parseparam`: the arguments of `_[_:_]` the other way round -/
theorem parseparam_wrong3 : Refuted (parseParam_only eW fuel) (parseParam (turn "_[_:_]" eW) fuel) :=
  bad (parseParam_only eW fuel), ob 1, { tape := [txt "", is 0, is (-1), is (-1), ok (ob 3), ok (ob 2), is 0] }
/-- `_unquotevalue` that gives only the text of a tuple -/
theorem unquotevalue_wrong1 : Refuted (unquoteValue_only eW) (unquoteThird eW) :=
  bad (unquoteValue_only eW), ob 2, { tape := [yes, err "OSError" 1] }
/-- `_unquotevalue`: the opposite of what `isinstance(_, tuple)` says -/
theorem unquotevalue_wrong2 : Refuted (unquoteValue_only eW) (unquoteValue (deny "isinstance(_, tuple)" eW)) :=
  bad (unquoteValue_only eW), ob 4, { tape := [no, ok (ob 3)] }
/-- `_unquotevalue`: without `utils.unquote(_)`, as if it gave None -/
theorem unquotevalue_wrong3 : Refuted (unquoteValue_only eW) (unquoteValue (skip "utils.unquote(_)" eW)) :=
  bad (unquoteValue_only eW), ob 4, { tape := [no, ok (ob 3)] }
/-- `_decode_uu` that begins to decode at the first line, without a look for `begin` -/
theorem decode_uu_wrong1 : Refuted (decodeUu_only eW fuel) (decodeAll eW fuel) :=
  bad (decodeUu_only eW fuel), ob 2, { tape := [ok (ob 5), ok (ob 1), ok (ob 1), no] }
/-- `_decode_uu`: the opposite of what `_ == _` says -/
theorem decode_uu_wrong2 : Refuted (decodeUu_only eW fuel) (decodeUu (deny "_ == _" eW) fuel) :=
  bad (decodeUu_only eW fuel), ob 3, { tape := [ok (ob 1), ok (ob 1), ok (ob 0), item (ob 4), ok (ob 2), yes, ok (ob 1), ok (ob 3), ok (tupV [ob 2, ob 1, ob 2]), ok (ob 3), ok (ob 2), item (ob 3), yes, ok (ob 0), yes, ok (ob 4)] }
/-- `_decode_uu`: without `_.splitlines()`, as if it gave None -/
theorem decode_uu_wrong3 : Refuted (decodeUu_only eW fuel) (decodeUu (skip "_.splitlines()" eW) fuel) :=
  bad (decodeUu_only eW fuel), ob 4, { tape := [err "OSError" 1] }
/-- `Message.__init__` with an empty list as the payload -/
theorem Message___init_wrong1 : Refuted (msgInit_only eW) (initList eW) :=
  bad (msgInit_only eW), (ob 4, some none_), { tape := [ok (ob 0), ok (ob 1), ok (ob 0), err "OSError" 1] }
/-- `Message.__init__` that shares one empty list between the headers and the defects -/
theorem Message___init_wrong2 : Refuted (msgInit_only eW) (initSharesList eW) :=
  bad (msgInit_only eW), (ob 0, some none_), { tape := [ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 3)] }
/-- `Message.__init__` that calls the policy that is left out None -/
theorem Message___init_wrong3 : Refuted (msgInit_only eW) (initNoPolicy eW) :=
  bad (msgInit_only eW), (ob 2, none), { tape := [err "OSError" 2] }
/-- `Message.__str__` as `callSelf W "_.as_bytes()"` -/
theorem Message___str_wrong1 : Refuted (msgStr_only eW) (callSelf eW "_.as_bytes()") :=
  bad (msgStr_only eW), ob 3, { tape := [ok (ob 4)] }
/-- `Message.__str__` with the envelope line -/
theorem Message___str_wrong2 : Refuted (msgStr_only eW) (strUnixfrom eW) :=
  bad (msgStr_only eW), ob 3, { tape := [ok (ob 4)] }
/-- `Message.__str__`: without `_.as_string()`, as if it gave None -/
theorem Message___str_wrong3 : Refuted (msgStr_only eW) (callSelf (skip "_.as_string()" eW) "_.as_string()") :=
  bad (msgStr_only eW), ob 3, { tape := [ok (ob 4)] }
/-- `Message.as_string` that lets the Generator choose about `mangle_from_` -/
theorem Message_as_string_wrong1 : Refuted (asString_only eW) (stringMangled eW) :=
  bad (asString_only eW), ⟨ob 4, some none_, some none_, some (ob 2)⟩, { tape := [ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3), ok (ob 3)] }
/-- `Message.as_string`: without `StringIO()`, as if it gave None -/
theorem Message_as_string_wrong2 : Refuted (asString_only eW) (asString (skip "StringIO()" eW)) :=
  bad (asString_only eW), ⟨ob 5, some none_, some none_, some (ob 0)⟩, { tape := [ok (ob 1), err "OSError" 1] }
/-- `Message.as_string`: the arguments of `Generator(_, mangle_from_=_, maxheaderlen=_, policy=_)` the other way round -/
theorem Message_as_string_wrong3 : Refuted (asString_only eW) (asString (turn "Generator(_, mangle_from_=_, maxheaderlen=_, policy=_)" eW)) :=
  bad (asString_only eW), ⟨ob 4, some none_, some none_, some (ob 2)⟩, { tape := [ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3), ok (ob 3)] }
/-- `Message.__bytes__` as `callSelf W "_.as_string()"` -/
theorem Message___bytes_wrong1 : Refuted (msgBytes_only eW) (callSelf eW "_.as_string()") :=
  bad (msgBytes_only eW), ob 0, { tape := [ok (ob 1)] }
/-- `Message.__bytes__` that encodes the text -/
theorem Message___bytes_wrong2 : Refuted (msgBytes_only eW) (bytesOfText eW) :=
  bad (msgBytes_only eW), ob 0, { tape := [ok (ob 1)] }
/-- `Message.__bytes__`: without `_.as_bytes()`, as if it gave None -/
theorem Message___bytes_wrong3 : Refuted (msgBytes_only eW) (callSelf (skip "_.as_bytes()" eW) "_.as_bytes()") :=
  bad (msgBytes_only eW), ob 0, { tape := [ok (ob 1)] }
/-- `Message.as_bytes` that always writes the envelope line -/
theorem Message_as_bytes_wrong1 : Refuted (asBytes_only eW) (bytesUnixfrom eW) :=
  bad (asBytes_only eW), (ob 5, some none_, some (ob 0)), { tape := [ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 4)] }
/-- `Message.as_bytes`: without `BytesIO()`, as if it gave None -/
theorem Message_as_bytes_wrong2 : Refuted (asBytes_only eW) (asBytes (skip "BytesIO()" eW)) :=
  bad (asBytes_only eW), (ob 1, none, some (ob 5)), { tape := [ok (ob 3), err "OSError" 1] }
/-- `Message.as_bytes`: the arguments of `BytesGenerator(_, mangle_from_=_, policy=_)` the other way round -/
theorem Message_as_bytes_wrong3 : Refuted (asBytes_only eW) (asBytes (turn "BytesGenerator(_, mangle_from_=_, policy=_)" eW)) :=
  bad (asBytes_only eW), (ob 3, some none_, some (ob 0)), { tape := [ok (ob 5), ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 0)] }
/-- `Message.is_multipart` by the content type -/
theorem Message_is_multipart_wrong1 : Refuted (isMultipart_only eW) (multiByType eW) :=
  bad (isMultipart_only eW), ob 0, { tape := [ok (ob 3), yes] }
/-- `Message.is_multipart` that asks for a payload that is not empty -/
theorem Message_is_multipart_wrong2 : Refuted (isMultipart_only eW) (multiFull eW) :=
  bad (isMultipart_only eW), ob 0, { tape := [ok (ob 3), yes] }
/-- `Message.is_multipart`: the opposite of what `isinstance(_, list)` says -/
theorem Message_is_multipart_wrong3 : Refuted (isMultipart_only eW) (isMultipart (deny "isinstance(_, list)" eW)) :=
  bad (isMultipart_only eW), ob 0, { tape := [ok (ob 3), yes] }
/-- `Message.set_unixfrom` as `setOne W "unixfrom"` -/
theorem Message_set_unixfrom_wrong1 : Refuted (setUnixfrom_only eW) (setOne eW "unixfrom") :=
  bad (setUnixfrom_only eW), (ob 5, ob 3), { tape := [ok (ob 4)] }
/-- `Message.get_unixfrom` as `getOne W "_charset"` -/
theorem Message_get_unixfrom_wrong1 : Refuted (getUnixfrom_only eW) (getOne eW "_charset") :=
  bad (getUnixfrom_only eW), ob 0, { tape := [ok (ob 1)] }
/-- `Message.attach` that makes a list of a payload that is no list -/
theorem Message_attach_wrong1 : Refuted (attach_only eW) (attachAny eW) :=
  bad (attach_only eW), (ob 0, ob 3), { tape := [ok (ob 0), ok none_, ok (ob 4)] }
/-- `Message.attach`: without `_.append(_)`, as if it gave None -/
theorem Message_attach_wrong2 : Refuted (attach_only eW) (attach (skip "_.append(_)" eW)) :=
  bad (attach_only eW), (ob 0, ob 3), { tape := [ok (ob 0), ok none_, ok (ob 4)] }
/-- `Message.attach`: the arguments of `_.append(_)` the other way round -/
theorem Message_attach_wrong3 : Refuted (attach_only eW) (attach (turn "_.append(_)" eW)) :=
  bad (attach_only eW), (ob 0, ob 3), { tape := [ok (ob 0), ok none_, ok (ob 4)] }
/-- `Message.get_payload` that gives the list of a multipart also when it is told to decode -/
theorem Message_get_payload_wrong1 : Refuted (getPayload_only eW fuel) (payloadList eW fuel) :=
  bad (getPayload_only eW fuel), (ob 4, some (.int 0), some (boolV true)), { tape := [ok (ob 2), yes] }
/-- `Message.get_payload`: the opposite of what `hasattr(_, 'cte')` says -/
theorem Message_get_payload_wrong2 : Refuted (getPayload_only eW fuel) (getPayload (deny "hasattr(_, 'cte')" eW) fuel) :=
  bad (getPayload_only eW fuel), (ob 3, some none_, some (boolV false)), { tape := [ok (ob 3), no, ok (ob 5), ok (ob 0), yes, ok (ob 2), no] }
/-- `Message.get_payload`: without `_.is_multipart()`, as if it gave None -/
theorem Message_get_payload_wrong3 : Refuted (getPayload_only eW fuel) (getPayload (skip "_.is_multipart()" eW) fuel) :=
  bad (getPayload_only eW fuel), (ob 4, some (.int 0), some (boolV true)), { tape := [ok (ob 2), yes] }
/-- `Message.set_payload` that does not decode bytes -/
theorem Message_set_payload_wrong1 : Refuted (setPayload_only eW) (payloadBytes eW) :=
  bad (setPayload_only eW), (ob 1, ob 4, some none_), { tape := [no, no, ok (ob 0)] }
/-- `Message.set_payload`: the opposite of what `hasattr(_, 'encode')` says -/
theorem Message_set_payload_wrong2 : Refuted (setPayload_only eW) (setPayload (deny "hasattr(_, 'encode')" eW)) :=
  bad (setPayload_only eW), (ob 3, ob 5, some none_), { tape := [yes, ok (ob 2)] }
/-- `Message.set_payload`: without `_.decode(_, _)`, as if it gave None -/
theorem Message_set_payload_wrong3 : Refuted (setPayload_only eW) (setPayload (skip "_.decode(_, _)" eW)) :=
  bad (setPayload_only eW), (ob 1, ob 5, some none_), { tape := [no, yes, ok (ob 2), ok (ob 3)] }
/-- `Message.set_charset` that always adds a header Content-Type -/
theorem Message_set_charset_wrong1 : Refuted (setCharset_only eW) (charsetAdds eW) :=
  bad (setCharset_only eW), (ob 0, ob 3), { tape := [yes, ok (ob 0), yes, err "OSError" 2] }
/-- `Message.set_charset`: the opposite of what `isinstance(_, Charset)` says -/
theorem Message_set_charset_wrong2 : Refuted (setCharset_only eW) (setCharset (deny "isinstance(_, Charset)" eW)) :=
  bad (setCharset_only eW), (ob 5, ob 5), { tape := [yes, err "OSError" 1] }
/-- `Message.set_charset`: without `_.del_param(_)`, as if it gave None -/
theorem Message_set_charset_wrong3 : Refuted (setCharset_only eW) (setCharset (skip "_.del_param(_)" eW)) :=
  bad (setCharset_only eW), (ob 0, none_), { tape := [ok (ob 0), ok (ob 2)] }
/-- `Message.get_charset` as `getOne W "_default_type"` -/
theorem Message_get_charset_wrong1 : Refuted (getCharset_only eW) (getOne eW "_default_type") :=
  bad (getCharset_only eW), ob 0, { tape := [ok (ob 4)] }
/-- `Message.__len__` that counts each name once -/
theorem Message___len_wrong1 : Refuted (msgLen_only eW) (lenNames eW) :=
  bad (msgLen_only eW), ob 3, { tape := [ok (ob 4), is 1] }
/-- `Message.__len__` that counts the parts of the payload -/
theorem Message___len_wrong2 : Refuted (msgLen_only eW) (lenParts eW) :=
  bad (msgLen_only eW), ob 3, { tape := [ok (ob 4), is 1] }
/-- `Message.__len__` that gives one more -/
theorem Message___len_wrong3 : Refuted (msgLen_only eW) (lenMore eW) :=
  bad (msgLen_only eW), ob 3, { tape := [ok (ob 4), is 1] }
/-- `Message.__getitem__` with KeyError for a name that is not there -/
theorem Message___getitem_wrong1 : Refuted (msgGetitem_only eW) (getitemRaises eW) :=
  bad (msgGetitem_only eW), (ob 4, ob 3), { tape := [ok none_] }
/-- `Message.__getitem__` that gives the list of all values of the name -/
theorem Message___getitem_wrong2 : Refuted (msgGetitem_only eW) (getitemAll eW) :=
  bad (msgGetitem_only eW), (ob 4, ob 3), { tape := [ok none_] }
/-- `Message.__getitem__`: without `_.get(_)`, as if it gave None -/
theorem Message___getitem_wrong3 : Refuted (msgGetitem_only eW) (msgGetitem (skip "_.get(_)" eW)) :=
  bad (msgGetitem_only eW), (ob 4, ob 3), { tape := [ok none_] }
/-- `Message.__setitem__` that puts the header in the place of those of the name -/
theorem Message___setitem_wrong1 : Refuted (msgSetitem_only eW fuel) (setitemReplaces eW) :=
  bad (msgSetitem_only eW fuel), (ob 1, ob 1, ob 2), { tape := [err "OSError" 1] }
/-- `Message.__setitem__`: the opposite of what `_ == _` says -/
theorem Message___setitem_wrong2 : Refuted (msgSetitem_only eW fuel) (msgSetitem (deny "_ == _" eW) fuel) :=
  bad (msgSetitem_only eW fuel), (ob 4, ob 1, ob 4), { tape := [ok (ob 4), ok (.int 1), ok (ob 1), ok (ob 4), ok (ob 2), item (ob 2), ok (tupV [ob 4, ob 5]), ok (ob 4), yes, ok (ob 4)] }
/-- `Message.__setitem__`: without `_.header_max_count(_)`, as if it gave None -/
theorem Message___setitem_wrong3 : Refuted (msgSetitem_only eW fuel) (msgSetitem (skip "_.header_max_count(_)" eW) fuel) :=
  bad (msgSetitem_only eW fuel), (ob 1, ob 1, ob 3), { tape := [ok (ob 1), err "OSError" 0] }
/-- `Message.__delitem__` that does not make the names of the headers lower -/
theorem Message___delitem_wrong1 : Refuted (msgDelitem_only eW fuel) (delCase eW fuel) :=
  bad (msgDelitem_only eW fuel), (ob 1, ob 4), { tape := [ok (ob 1), ok (ob 1), ok (ob 1), item (ob 3), ok (tupV [ob 3, ob 2]), err "OSError" 0] }
/-- `Message.__delitem__`: the opposite of what `_ != _` says -/
theorem Message___delitem_wrong2 : Refuted (msgDelitem_only eW fuel) (msgDelitem (deny "_ != _" eW) fuel) :=
  bad (msgDelitem_only eW fuel), (ob 0, ob 5), { tape := [ok (ob 2), ok (ob 4), ok (ob 1), item (ob 4), ok (tupV [ob 1, ob 1]), ok (ob 4), yes, no, ok (ob 3)] }
/-- `Message.__delitem__`: without `_.lower()`, as if it gave None -/
theorem Message___delitem_wrong3 : Refuted (msgDelitem_only eW fuel) (msgDelitem (skip "_.lower()" eW) fuel) :=
  bad (msgDelitem_only eW fuel), (ob 1, ob 0), { tape := [err "OSError" 0] }
/-- `Message.__contains__` by `get`, so that a value None counts as missing -/
theorem Message___contains_wrong1 : Refuted (msgContains_only eW fuel) (containsGet eW) :=
  bad (msgContains_only eW fuel), (ob 2, ob 1), { tape := [err "OSError" 1] }
/-- `Message.__contains__`: the opposite of what `_ == _` says -/
theorem Message___contains_wrong2 : Refuted (msgContains_only eW fuel) (msgContains (deny "_ == _" eW) fuel) :=
  bad (msgContains_only eW fuel), (ob 4, ob 5), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), item (ob 2), ok (tupV [ob 3, ob 1]), ok (ob 2), yes] }
/-- `Message.__contains__`: without `_.lower()`, as if it gave None -/
theorem Message___contains_wrong3 : Refuted (msgContains_only eW fuel) (msgContains (skip "_.lower()" eW) fuel) :=
  bad (msgContains_only eW fuel), (ob 2, ob 1), { tape := [err "OSError" 1] }
/-- `Message.__iter__` that gives name and value -/
theorem Message___iter_wrong1 : Refuted (msgIter_only eW fuel) (iterPairs eW fuel) :=
  bad (msgIter_only eW fuel), ob 5, { tape := [ok (ob 3), ok (ob 0), item (ob 3), ok (tupV [ob 5, ob 1]), ok (ob 2), no] }
/-- `Message.__iter__` over a list made before -/
theorem Message___iter_wrong2 : Refuted (msgIter_only eW fuel) (iterKeys eW) :=
  bad (msgIter_only eW fuel), ob 1, { tape := [ok (ob 4), ok (ob 5), no] }
/-- `Message.__iter__`: without `yield _`, as if it gave None -/
theorem Message___iter_wrong3 : Refuted (msgIter_only eW fuel) (msgIter (skip "yield _" eW) fuel) :=
  bad (msgIter_only eW fuel), ob 5, { tape := [ok (ob 3), ok (ob 0), item (ob 3), ok (tupV [ob 5, ob 1]), ok (ob 2), no] }
/-- `Message.keys` in lower case -/
theorem Message_keys_wrong1 : Refuted (msgKeys_only eW fuel) (keysLower eW fuel) :=
  bad (msgKeys_only eW fuel), ob 2, { tape := [ok (ob 3), ok (ob 2), item (ob 1), ok (tupV [ob 1, ob 5]), no] }
/-- `Message.keys` with each name once -/
theorem Message_keys_wrong2 : Refuted (msgKeys_only eW fuel) (keysOnce eW fuel) :=
  bad (msgKeys_only eW fuel), ob 2, { tape := [ok (ob 3), ok (ob 2), item (ob 1), ok (tupV [ob 1, ob 5]), no] }
/-- `Message.keys` from the last to the first -/
theorem Message_keys_wrong3 : Refuted (msgKeys_only eW fuel) (keysBack eW fuel) :=
  bad (msgKeys_only eW fuel), ob 4, { tape := [ok (ob 2), ok (ob 0), item (ob 3), ok (tupV [ob 0, ob 3]), item (ob 1), ok (tupV [ob 5, ob 5]), no] }
end PyLean.CoreLibs.EmailMod
