import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `tostring`: gives a str for UTF-8 and bytes for `unicode` -/
theorem ettostring_wrong1 : Refuted (toString_only eW) (toString (text' "unicode" "utf-8" eW)) :=
  bad (toString_only eW), (tx "", ⟨none, some (.int 0), some none_, some (.int 0), none⟩), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `tostring`: the opposite of what `_ == _` says -/
theorem ettostring_wrong2 : Refuted (toString_only eW) (toString (deny "_ == _" eW)) :=
  bad (toString_only eW), (ob 5, ⟨some (.int 0), some (tx ""), none, none, some none_⟩), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `tostring`: None in place of its value -/
theorem ettostring_wrong3 : Refuted (toString_only eW) (fun a => forget (toString eW a)) :=
  bad (toString_only eW), (ob 4, ⟨none, some (.int 0), some (tx "x"), none, none⟩), { tape := [yes, ok (.int 0), ok (.int 0), ok (ob 1), ok (.int 0)] }

/-- `tostring`: without `io.StringIO()`, as if it gave None or 0 -/
theorem ettostring_wrong4 : Refuted (toString_only eW) (toString (skip "io.StringIO()" eW)) :=
  bad (toString_only eW), (ob 5, ⟨some (ob 0), none, some (.int 0), none, none⟩), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `_ListDataStream.__init__`: sets another attribute -/
theorem et_ListDataStream___init___wrong1 : Refuted (listInit_only eW) (listInit (swap "lst" "list" eW)) :=
  bad (listInit_only eW), (.int 0, .int 0), { tape := [ok (.int 0)] }

/-- `_ListDataStream.writable`: says no -/
theorem et_ListDataStream_writable_wrong1 : Refuted (listTrue_only eW) (fun _ => return .at 1 [0]) :=
  bad (listTrue_only eW), (.int 0), { tape := [] }

/-- `_ListDataStream.seekable`: says no -/
theorem et_ListDataStream_seekable_wrong1 : Refuted (listTrue_only eW) (fun _ => return .at 1 [0]) :=
  bad (listTrue_only eW), (.int 0), { tape := [] }

/-- `_ListDataStream.write`: adds the bytes one by one -/
theorem et_ListDataStream_write_wrong1 : Refuted (listWrite_only eW) (listWrite (swap "_.append(_)" "_.extend(_)" eW)) :=
  bad (listWrite_only eW), (none_, .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `_ListDataStream.write`: without `_.append(_)`, as if it gave None or 0 -/
theorem et_ListDataStream_write_wrong2 : Refuted (listWrite_only eW) (listWrite (skip "_.append(_)" eW)) :=
  bad (listWrite_only eW), (none_, .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `_ListDataStream.write`: does all of it twice -/
theorem et_ListDataStream_write_wrong3 : Refuted (listWrite_only eW) (fun a => again (listWrite eW a)) :=
  bad (listWrite_only eW), (none_, .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `_ListDataStream.write`: another attribute than `lst` -/
theorem et_ListDataStream_write_wrong4 : Refuted (listWrite_only eW) (listWrite (swap "lst" "lst_" eW)) :=
  bad (listWrite_only eW), (none_, .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `_ListDataStream.tell`: says 0 -/
theorem et_ListDataStream_tell_wrong1 : Refuted (listTell_only eW) (fun _ => return .int 0) :=
  bad (listTell_only eW), (.int 0), { tape := [ok (.int 0), is 5] }

/-- `_ListDataStream.tell`: None in place of its value -/
theorem et_ListDataStream_tell_wrong2 : Refuted (listTell_only eW) (fun a => forget (listTell eW a)) :=
  bad (listTell_only eW), (.int 0), { tape := [ok (.int 0), is 5] }

/-- `_ListDataStream.tell`: without `len(_)`, as if it gave None or 0 -/
theorem et_ListDataStream_tell_wrong3 : Refuted (listTell_only eW) (listTell (skip "len(_)" eW)) :=
  bad (listTell_only eW), (.int 0), { tape := [ok (.int 0), is 5] }

/-- `_ListDataStream.tell`: does all of it twice -/
theorem et_ListDataStream_tell_wrong4 : Refuted (listTell_only eW) (fun a => again (listTell eW a)) :=
  bad (listTell_only eW), (.int 0), { tape := [ok (.int 0), is 5] }

/-- `tostringlist`: gives one string -/
theorem ettostringlist_wrong1 : Refuted (toStringList_only eW) (toString eW) :=
  bad (toStringList_only eW), (.at 1 [1], ⟨some (.int 0), some (tx ""), some (.int 0), some (.int 0), some (ob 5)⟩), { tape := [{ raise := some (errV "KeyError" 2) }] }

/-- `tostringlist`: None in place of its value -/
theorem ettostringlist_wrong2 : Refuted (toStringList_only eW) (fun a => forget (toStringList eW a)) :=
  bad (toStringList_only eW), (.int 0, ⟨some (ob 4), some (ob 5), some (ob 4), some (.int 0), some none_⟩), { tape := [ok (.int 0), ok (.int 0), ok (tx ""), ok (.at 1 [1])] }

/-- `tostringlist`: without `[]`, as if it gave None or 0 -/
theorem ettostringlist_wrong3 : Refuted (toStringList_only eW) (toStringList (skip "[]" eW)) :=
  bad (toStringList_only eW), (.at 1 [1], ⟨some (.int 0), some (tx ""), some (.int 0), some (.int 0), some (ob 5)⟩), { tape := [{ raise := some (errV "KeyError" 2) }] }

/-- `tostringlist`: does all of it twice -/
theorem ettostringlist_wrong4 : Refuted (toStringList_only eW) (fun a => again (toStringList eW a)) :=
  bad (toStringList_only eW), (tx "", ⟨none, some none_, some (.int 0), some (.int 0), some (.int 0)⟩), { tape := [ok none_, ok (.int 0), ok (ob 5), ok (ob 3)] }

/-- `dump`: writes no newline at the end -/
theorem etdump_wrong1 : Refuted (dump_only eW) (dump (text' "\n" "" eW)) :=
  bad (dump_only eW), (.int 0), { tape := [yes, ok (.int 0), ok (tx ""), ok (tx ""), ok (tx "x"), ok (.int 0), no] }

/-- `dump`: the opposite of what `isinstance(_, ElementTree)` says -/
theorem etdump_wrong2 : Refuted (dump_only eW) (dump (deny "isinstance(_, ElementTree)" eW)) :=
  bad (dump_only eW), (.int 0), { tape := [yes, { raise := some (errV "OSError" 2) }] }

/-- `dump`: without `sys.stdout`, as if it gave None or 0 -/
theorem etdump_wrong3 : Refuted (dump_only eW) (dump (skip "sys.stdout" eW)) :=
  bad (dump_only eW), (.int 0), { tape := [yes, { raise := some (errV "OSError" 2) }] }

/-- `dump`: does all of it twice -/
theorem etdump_wrong4 : Refuted (dump_only eW) (fun a => again (dump eW a)) :=
  bad (dump_only eW), (.int 0), { tape := [yes, ok (.int 0), ok (tx ""), ok (tx ""), ok (tx "x"), ok (.int 0), no] }

/-- `indent`: drops the level -/
theorem etindent_wrong1 : Refuted (indent_only eW fuel) (fun (t, s, _) => indent eW fuel (t, s, none)) :=
  bad (indent_only eW fuel), (.int 0, some (ob 5), some (.at 1 [1])), { tape := [no, yes] }

/-- `indent`: the opposite of what `isinstance(_, ElementTree)` says -/
theorem etindent_wrong2 : Refuted (indent_only eW fuel) (indent (deny "isinstance(_, ElementTree)" eW) fuel) :=
  bad (indent_only eW fuel), (none_, some (.int 0), none), { tape := [no, yes] }

/-- `indent`: without `len(_)`, as if it gave None or 0 -/
theorem etindent_wrong3 : Refuted (indent_only eW fuel) (indent (skip "len(_)" eW) fuel) :=
  bad (indent_only eW fuel), (none_, some (.int 0), some (.int 0)), { tape := [no, no, is 0] }

/-- `indent`: does all of it twice -/
theorem etindent_wrong4 : Refuted (indent_only eW fuel) (fun a => again (indent eW fuel a)) :=
  bad (indent_only eW fuel), (none_, some (.int 0), some (.int 0)), { tape := [no, no, is 0] }

/-- `parse`: gives the root, not the tree -/
theorem etparse_wrong1 : Refuted (parseFile_only eW) (parseRoot eW) :=
  bad (parseFile_only eW), (.int 0, some (.int 0)), { tape := [ok (.int 0), ok (ob 5)] }

/-- `parse`: None in place of its value -/
theorem etparse_wrong2 : Refuted (parseFile_only eW) (fun a => forget (parseFile eW a)) :=
  bad (parseFile_only eW), (none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `parse`: without `ElementTree()`, as if it gave None or 0 -/
theorem etparse_wrong3 : Refuted (parseFile_only eW) (parseFile (skip "ElementTree()" eW)) :=
  bad (parseFile_only eW), (none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

/-- `parse`: does all of it twice -/
theorem etparse_wrong4 : Refuted (parseFile_only eW) (fun a => again (parseFile eW a)) :=
  bad (parseFile_only eW), (none_, some (.int 0)), { tape := [ok (.int 0), ok (.int 0)] }

end PyLean.TextLibs.Et
