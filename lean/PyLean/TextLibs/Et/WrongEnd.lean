import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `_escape_cdata_c14n`: leaves CR as it is -/
theorem et_escape_cdata_c14n_wrong1 : Refuted (escapeCdataC14n_only eW) (escapeCdata eW) :=
  bad (escapeCdataC14n_only eW), (.int 0), { tape := [no, no, no, no] }

/-- `_escape_cdata_c14n`: no `except TypeError` -/
theorem et_escape_cdata_c14n_wrong2 : Refuted (escapeCdataC14n_only eW) (escapeCdataC14n (lose "TypeError" eW)) :=
  bad (escapeCdataC14n_only eW), (tx ""), { tape := [{ raise := some (errV "TypeError" 2) }, ok (.int 0)] }

/-- `_escape_cdata_c14n`: the opposite of what `_ in _` says -/
theorem et_escape_cdata_c14n_wrong3 : Refuted (escapeCdataC14n_only eW) (escapeCdataC14n (deny "_ in _" eW)) :=
  bad (escapeCdataC14n_only eW), (.int 0), { tape := [no, no, no, no] }

/-- `_escape_cdata_c14n`: None in place of its value -/
theorem et_escape_cdata_c14n_wrong4 : Refuted (escapeCdataC14n_only eW) (fun a => forget (escapeCdataC14n eW a)) :=
  bad (escapeCdataC14n_only eW), (.int 0), { tape := [no, no, no, no] }

/-- `_escape_attrib_c14n`: escapes as for plain XML -/
theorem et_escape_attrib_c14n_wrong1 : Refuted (escapeAttribC14n_only eW) (escapeAttrib eW) :=
  bad (escapeAttribC14n_only eW), (.int 0), { tape := [no, no, no, no, no, no] }

/-- `_escape_attrib_c14n`: no `except TypeError` -/
theorem et_escape_attrib_c14n_wrong2 : Refuted (escapeAttribC14n_only eW) (escapeAttribC14n (lose "TypeError" eW)) :=
  bad (escapeAttribC14n_only eW), (none_), { tape := [{ raise := some (errV "TypeError" 1) }, ok (.int 0)] }

/-- `_escape_attrib_c14n`: the opposite of what `_ in _` says -/
theorem et_escape_attrib_c14n_wrong3 : Refuted (escapeAttribC14n_only eW) (escapeAttribC14n (deny "_ in _" eW)) :=
  bad (escapeAttribC14n_only eW), (.int 0), { tape := [no, no, no, no, no, no] }

/-- `_escape_attrib_c14n`: None in place of its value -/
theorem et_escape_attrib_c14n_wrong4 : Refuted (escapeAttribC14n_only eW) (fun a => forget (escapeAttribC14n eW a)) :=
  bad (escapeAttribC14n_only eW), (.int 0), { tape := [no, no, no, no, no, no] }

/-- `__getattr__`: gives another version -/
theorem et__getattr___wrong1 : Refuted (moduleAttr_only eW) (moduleAttr (text' "1.3.0" "1.2.0" eW)) :=
  bad (moduleAttr_only eW), (.int 0), { tape := [yes, ok (.int 0), ok (.int 0)] }

/-- `__getattr__`: the opposite of what `_ == _` says -/
theorem et__getattr___wrong2 : Refuted (moduleAttr_only eW) (moduleAttr (deny "_ == _" eW)) :=
  bad (moduleAttr_only eW), (.int 0), { tape := [yes, ok (.int 0), ok (.int 0)] }

/-- `__getattr__`: None in place of its value -/
theorem et__getattr___wrong3 : Refuted (moduleAttr_only eW) (fun a => forget (moduleAttr eW a)) :=
  bad (moduleAttr_only eW), (.int 0), { tape := [yes, ok (.int 0), ok (.int 0)] }

/-- `__getattr__`: without `__name__`, as if it gave None or 0 -/
theorem et__getattr___wrong4 : Refuted (moduleAttr_only eW) (moduleAttr (skip "__name__" eW)) :=
  bad (moduleAttr_only eW), (.int 0), { tape := [no, ok (.int 0), { t := cs "" }, { t := cs "" }] }

end PyLean.TextLibs.Et
