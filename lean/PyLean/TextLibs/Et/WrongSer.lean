import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `_get_writer`: raises for a character that the encoding does not have -/
theorem et_get_writer_wrong1 : Refuted (getWriter_only eW) (getWriter (text' "xmlcharrefreplace" "strict" eW)) :=
  bad (getWriter_only eW), (ob 3, .int 0), { tape := [ok (ob 2), ok (tx ""), no, ok (ob 5), ok (ob 1), yes, { raise := some (errV "OSError" 1) }, ok (tx "x")] }

/-- `_get_writer`: no `except AttributeError` -/
theorem et_get_writer_wrong2 : Refuted (getWriter_only eW) (getWriter (lose "AttributeError" eW)) :=
  bad (getWriter_only eW), (.at 1 [1], none_), { tape := [{ raise := some (errV "AttributeError" 0) }, ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `_get_writer`: the opposite of what `_ == _` says -/
theorem et_get_writer_wrong3 : Refuted (getWriter_only eW) (getWriter (deny "_ == _" eW)) :=
  bad (getWriter_only eW), (ob 5, .int 0), { tape := [ok (.int 0), ok (ob 3), yes, ok (.int 0), ok (.int 0)] }

/-- `_get_writer`: without `_.lower()`, as if it gave None or 0 -/
theorem et_get_writer_wrong4 : Refuted (getWriter_only eW) (getWriter (skip "_.lower()" eW)) :=
  bad (getWriter_only eW), (ob 5, .int 0), { tape := [ok (.int 0), ok (ob 3), yes, ok (.int 0), ok (.int 0)] }

/-- `_namespaces`: cuts a name at its first `}` -/
theorem et_namespaces_wrong1 : Refuted (namespacesOf_only eW fuel) (namespacesOf (swap "_.rsplit(_, _)" "_.split(_, _)" eW) fuel) :=
  bad (namespacesOf_only eW fuel), (ob 2, some (tx "x")), { tape := [ok (ob 1), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 5), { stop := false, o := (ob 0) }, ok (gl "ProcessingInstruction"), yes, ok (ob 1), no, ok (ob 5), ok (ob 5), yes, ok (.int 0), { raise := some (errV "KeyError" 2) }] }

/-- `_namespaces`: no `except TypeError` -/
theorem et_namespaces_wrong2 : Refuted (namespacesOf_only eW fuel) (namespacesOf (lose "TypeError" eW) fuel) :=
  bad (namespacesOf_only eW fuel), (none_, some (tx "")), { tape := [ok (tx ""), ok (tx "x"), ok (tx ""), ok none_, { stop := false, o := (tupV [ob 3, none_]) }, ok (gl "Comment"), yes, ok none_, no, ok (.int 0), { raise := some (errV "TypeError" 2) }, ok (tx ""), ok (ob 4), ok (.at 1 [1]), { stop := false, o := (tupV [ob 2, none_]) }, yes, ok (.int 0), { raise := some (errV "TypeError" 2) }] }

/-- `_namespaces`: the opposite of what `isinstance(_, QName)` says -/
theorem et_namespaces_wrong3 : Refuted (namespacesOf_only eW fuel) (namespacesOf (deny "isinstance(_, QName)" eW) fuel) :=
  bad (namespacesOf_only eW fuel), (none_, some (tx "")), { tape := [ok (ob 2), ok (ob 3), ok (tx "x"), ok (ob 4), { stop := false, o := (.at 1 [1]) }, ok (ob 2), no, { raise := some (errV "KeyError" 1) }] }

/-- `_namespaces`: None in place of its value -/
theorem et_namespaces_wrong4 : Refuted (namespacesOf_only eW fuel) (fun a => forget (namespacesOf eW fuel a)) :=
  bad (namespacesOf_only eW fuel), (ob 3, some (.int 0)), { tape := [ok (ob 1), ok (.int 0), ok (.int 0), ok (.int 0), {}] }

/-- `_serialize_xml`: writes an empty element without the space -/
theorem et_serialize_xml_wrong1 : Refuted (serializeXml_only eW fuel) (serializeXml (text' " />" "/>" eW) fuel) :=
  bad (serializeXml_only eW fuel), (tx "", .at 1 [1], ob 3, none_, ob 1, ob 4), { tape := [ok (ob 2), ok (ob 3), ok (ob 5), ok none_, ok (ob 5), ok (ob 2), ok (tx ""), no, is 0, yes, ok (ob 0), ok none_] }

/-- `_serialize_xml`: the opposite of what `isinstance(_, QName)` says -/
theorem et_serialize_xml_wrong2 : Refuted (serializeXml_only eW fuel) (serializeXml (deny "isinstance(_, QName)" eW) fuel) :=
  bad (serializeXml_only eW fuel), (.at 1 [1], ob 4, ob 5, none_, .int 0, ob 3), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 0), ok (tx ""), ok (ob 4), ok (ob 3), yes, ok (ob 0), { stop := false, o := (tx "") }, ok (tupV [.int 0, tx "x"]), no, no, { raise := some (errV "OSError" 1) }] }

/-- `_serialize_xml`: without `_[_]`, as if it gave None or 0 -/
theorem et_serialize_xml_wrong3 : Refuted (serializeXml_only eW fuel) (serializeXml (skip "_[_]" eW) fuel) :=
  bad (serializeXml_only eW fuel), (ob 4, none_, ob 5, none_, .int 0, ob 1), { tape := [ok (ob 2), ok (.at 1 [1]), { raise := some (errV "OSError" 1) }] }

/-- `_serialize_xml`: does all of it twice -/
theorem et_serialize_xml_wrong4 : Refuted (serializeXml_only eW fuel) (fun a => again (serializeXml eW fuel a)) :=
  bad (serializeXml_only eW fuel), (ob 2, tx "", none_, none_, ob 5, .int 0), { tape := [ok (gl "Comment"), ok (ob 2), ok (.int 0), ok (ob 1), ok (.int 0)] }

/-- `_serialize_html`: escapes the text of `script` and `style` too -/
theorem et_serialize_html_wrong1 : Refuted (serializeHtml_only eW fuel) (serializeHtml (skip "_ in _CDATA_CONTENT_ELEMENTS" eW) fuel) :=
  bad (serializeHtml_only eW fuel), (tx "x", ob 0, ob 4, .int 0, tx "x"), { tape := [ok (ob 2), ok (tx "x"), ok (ob 1), ok (ob 3), ok (tx "x"), ok (tx ""), ok none_, ok (ob 1), ok (ob 5), { raise := some (errV "AttributeError" 2) }] }

/-- `_serialize_html`: the opposite of what `_ in _CDATA_CONTENT_ELEMENTS` says -/
theorem et_serialize_html_wrong2 : Refuted (serializeHtml_only eW fuel) (serializeHtml (deny "_ in _CDATA_CONTENT_ELEMENTS" eW) fuel) :=
  bad (serializeHtml_only eW fuel), (ob 3, ob 0, tx "", tx "", .at 1 [1]), { tape := [ok (ob 1), ok (tx "x"), ok (ob 0), ok (ob 1), ok (.int 0), ok (.int 0), ok (ob 5), no, ok (tx "x"), ok (.at 1 [1]), yes, ok (tx ""), { raise := some (errV "KeyError" 2) }] }

/-- `_serialize_html`: without `_[_]`, as if it gave None or 0 -/
theorem et_serialize_html_wrong3 : Refuted (serializeHtml_only eW fuel) (serializeHtml (skip "_[_]" eW) fuel) :=
  bad (serializeHtml_only eW fuel), (.int 0, .int 0, none_, tx "x", tx "x"), { tape := [ok (ob 1), ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `_serialize_html`: does all of it twice -/
theorem et_serialize_html_wrong4 : Refuted (serializeHtml_only eW fuel) (fun a => again (serializeHtml eW fuel a)) :=
  bad (serializeHtml_only eW fuel), (.int 0, .int 0, none_, tx "", .int 0), { tape := [ok (ob 1), ok (.int 0), ok none_, ok none_, {}, ok (ob 3), no] }

/-- `_serialize_text`: leaves out the tail -/
theorem et_serialize_text_wrong1 : Refuted (serializeText_only eW fuel) (textOnly eW fuel) :=
  bad (serializeText_only eW fuel), (.int 0, none_), { tape := [ok (.int 0), ok none_, {}, ok (.int 0)] }

/-- `_serialize_text`: each truth is taken for its opposite -/
theorem et_serialize_text_wrong2 : Refuted (serializeText_only eW fuel) (serializeText (denyAll eW) fuel) :=
  bad (serializeText_only eW fuel), (.int 0, none_), { tape := [ok (.int 0), ok none_, {}, ok (.int 0)] }

/-- `_serialize_text`: without `_.itertext()`, as if it gave None or 0 -/
theorem et_serialize_text_wrong3 : Refuted (serializeText_only eW fuel) (serializeText (skip "_.itertext()" eW) fuel) :=
  bad (serializeText_only eW fuel), (.int 0, none_), { tape := [ok (.int 0), ok none_, {}, ok (.int 0)] }

/-- `_serialize_text`: does all of it twice -/
theorem et_serialize_text_wrong4 : Refuted (serializeText_only eW fuel) (fun a => again (serializeText eW fuel a)) :=
  bad (serializeText_only eW fuel), (.int 0, none_), { tape := [ok (.int 0), ok none_, {}, ok (.int 0)] }

/-- `register_namespace`: refuses each prefix that begins like `ns1` -/
theorem etregister_namespace_wrong1 : Refuted (registerNamespace_only eW fuel) (registerNamespace (text' "ns\\d+$" "ns\\d+" eW) fuel) :=
  bad (registerNamespace_only eW fuel), (.int 0, .int 0), { tape := [ok (.at 1 [1])] }

/-- `register_namespace`: the opposite of what `_ == _` says -/
theorem etregister_namespace_wrong2 : Refuted (registerNamespace_only eW fuel) (registerNamespace (deny "_ == _" eW) fuel) :=
  bad (registerNamespace_only eW fuel), (ob 2, tx ""), { tape := [ok (tx ""), ok (.int 0), ok (.at 1 [1]), ok (ob 4), { stop := false, o := (tupV [ob 4, ob 5]) }, no, no, {}, ok (tx "")] }

/-- `register_namespace`: without `re.match(_, _)`, as if it gave None or 0 -/
theorem etregister_namespace_wrong3 : Refuted (registerNamespace_only eW fuel) (registerNamespace (skip "re.match(_, _)" eW) fuel) :=
  bad (registerNamespace_only eW fuel), (.int 0, .int 0), { tape := [ok (.at 1 [1])] }

/-- `register_namespace`: does all of it twice -/
theorem etregister_namespace_wrong4 : Refuted (registerNamespace_only eW fuel) (fun a => again (registerNamespace eW fuel a)) :=
  bad (registerNamespace_only eW fuel), (ob 1, .int 0), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), ok (ob 2), {}, ok (.at 1 [1])] }

/-- `_raise_serialization_error`: raises a ValueError -/
theorem et_raise_serialization_error_wrong1 : Refuted (serializationError_only eW) (serializationError (swap "TypeError" "ValueError" eW)) :=
  bad (serializationError_only eW), (.int 0), { tape := [{ t := cs "" }, ok (.int 0), ok (.int 0)] }

/-- `_raise_serialization_error`: without `type(_)`, as if it gave None or 0 -/
theorem et_raise_serialization_error_wrong2 : Refuted (serializationError_only eW) (serializationError (skip "type(_)" eW)) :=
  bad (serializationError_only eW), (.int 0), { tape := [{ t := cs "" }, ok (.int 0), ok (.int 0)] }

/-- `_raise_serialization_error`: another attribute than `__name__` -/
theorem et_raise_serialization_error_wrong3 : Refuted (serializationError_only eW) (serializationError (swap "__name__" "__name___" eW)) :=
  bad (serializationError_only eW), (.int 0), { tape := [{ t := cs "" }, ok (.int 0), ok (.int 0)] }

/-- `_raise_serialization_error`: no exception comes out -/
theorem et_raise_serialization_error_wrong4 : Refuted (serializationError_only eW) (fun a => mute () (serializationError eW a)) :=
  bad (serializationError_only eW), (.int 0), { tape := [{ t := cs "" }, ok (.int 0), ok (.int 0)] }

/-- `_escape_cdata`: escapes `&` last, so also the `&` of `&lt;` -/
theorem et_escape_cdata_wrong1 : Refuted (escapeCdata_only eW) (escapeWith eW [("<", "&lt;"), (">", "&gt;"), ("&", "&amp;")]) :=
  bad (escapeCdata_only eW), (.int 0), { tape := [no, no, no] }

/-- `_escape_cdata`: no `except TypeError` -/
theorem et_escape_cdata_wrong2 : Refuted (escapeCdata_only eW) (escapeCdata (lose "TypeError" eW)) :=
  bad (escapeCdata_only eW), (.int 0), { tape := [{ raise := some (errV "TypeError" 0) }, ok (ob 0)] }

/-- `_escape_cdata`: the opposite of what `_ in _` says -/
theorem et_escape_cdata_wrong3 : Refuted (escapeCdata_only eW) (escapeCdata (deny "_ in _" eW)) :=
  bad (escapeCdata_only eW), (.int 0), { tape := [no, no, no] }

/-- `_escape_cdata`: None in place of its value -/
theorem et_escape_cdata_wrong4 : Refuted (escapeCdata_only eW) (fun a => forget (escapeCdata eW a)) :=
  bad (escapeCdata_only eW), (.int 0), { tape := [no, no, no] }

/-- `_escape_attrib`: escapes only what HTML needs -/
theorem et_escape_attrib_wrong1 : Refuted (escapeAttrib_only eW) (escapeAttribHtml eW) :=
  bad (escapeAttrib_only eW), (.int 0), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `_escape_attrib`: no `except TypeError` -/
theorem et_escape_attrib_wrong2 : Refuted (escapeAttrib_only eW) (escapeAttrib (lose "TypeError" eW)) :=
  bad (escapeAttrib_only eW), (.int 0), { tape := [{ raise := some (errV "TypeError" 2) }, ok (ob 1)] }

/-- `_escape_attrib`: the opposite of what `_ in _` says -/
theorem et_escape_attrib_wrong3 : Refuted (escapeAttrib_only eW) (escapeAttrib (deny "_ in _" eW)) :=
  bad (escapeAttrib_only eW), (.int 0), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `_escape_attrib`: None in place of its value -/
theorem et_escape_attrib_wrong4 : Refuted (escapeAttrib_only eW) (fun a => forget (escapeAttrib eW a)) :=
  bad (escapeAttrib_only eW), (.int 0), { tape := [no, no, no, no, no, no, no] }

/-- `_escape_attrib_html`: leaves quotes as they are and escapes `<` -/
theorem et_escape_attrib_html_wrong1 : Refuted (escapeAttribHtml_only eW) (escapeCdata eW) :=
  bad (escapeAttribHtml_only eW), (.int 0), { tape := [no, no, no] }

/-- `_escape_attrib_html`: no `except TypeError` -/
theorem et_escape_attrib_html_wrong2 : Refuted (escapeAttribHtml_only eW) (escapeAttribHtml (lose "TypeError" eW)) :=
  bad (escapeAttribHtml_only eW), (none_), { tape := [{ raise := some (errV "TypeError" 0) }, ok (.int 0)] }

/-- `_escape_attrib_html`: the opposite of what `_ in _` says -/
theorem et_escape_attrib_html_wrong3 : Refuted (escapeAttribHtml_only eW) (escapeAttribHtml (deny "_ in _" eW)) :=
  bad (escapeAttribHtml_only eW), (.int 0), { tape := [no, no, no] }

/-- `_escape_attrib_html`: None in place of its value -/
theorem et_escape_attrib_html_wrong4 : Refuted (escapeAttribHtml_only eW) (fun a => forget (escapeAttribHtml eW a)) :=
  bad (escapeAttribHtml_only eW), (.int 0), { tape := [no, no, no] }

end PyLean.TextLibs.Et
