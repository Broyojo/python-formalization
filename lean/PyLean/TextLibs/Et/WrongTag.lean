import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `C14NWriterTarget._qname`: cuts a name at its first `}` -/
theorem etC14NWriterTarget__qname_wrong1 : Refuted (c14nQname_only eW fuel) (c14nQname (swap "_.rsplit(_, _)" "_.split(_, _)" eW) fuel) :=
  bad (c14nQname_only eW fuel), (.int 0, ob 5, none), { tape := [ok (ob 2), yes, ok (ob 4), { raise := some (errV "KeyError" 2) }] }

/-- `C14NWriterTarget._qname`: the opposite of what `_ == _` says -/
theorem etC14NWriterTarget__qname_wrong2 : Refuted (c14nQname_only eW fuel) (c14nQname (deny "_ == _" eW) fuel) :=
  bad (c14nQname_only eW fuel), (.int 0, .int 0, none), { tape := [ok (ob 1), no, { raise := some (errV "KeyError" 1) }] }

/-- `C14NWriterTarget._qname`: None in place of its value -/
theorem etC14NWriterTarget__qname_wrong3 : Refuted (c14nQname_only eW fuel) (fun a => forget (c14nQname eW fuel a)) :=
  bad (c14nQname_only eW fuel), (ob 2, ob 2, some (.int 0)), { tape := [ok (tx "x"), ok (.int 0), ok (ob 4), ok none_, {}, ok none_, no] }

/-- `C14NWriterTarget._qname`: without `_[:1]`, as if it gave None or 0 -/
theorem etC14NWriterTarget__qname_wrong4 : Refuted (c14nQname_only eW fuel) (c14nQname (skip "_[:1]" eW) fuel) :=
  bad (c14nQname_only eW fuel), (tx "", .int 0, none), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `C14NWriterTarget.data`: takes only the data in excluded elements -/
theorem etC14NWriterTarget_data_wrong1 : Refuted (c14nData_only eW) (c14nData (denyAll eW)) :=
  bad (c14nData_only eW), (.int 0, .int 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget.data`: without `_.append(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget_data_wrong2 : Refuted (c14nData_only eW) (c14nData (skip "_.append(_)" eW)) :=
  bad (c14nData_only eW), (.int 0, .int 0), { tape := [ok (.int 0), ok none_, ok (ob 2)] }

/-- `C14NWriterTarget.data`: does all of it twice -/
theorem etC14NWriterTarget_data_wrong3 : Refuted (c14nData_only eW) (fun a => again (c14nData eW a)) :=
  bad (c14nData_only eW), (.int 0, .int 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget.data`: another attribute than `_ignored_depth` -/
theorem etC14NWriterTarget_data_wrong4 : Refuted (c14nData_only eW) (c14nData (swap "_ignored_depth" "_ignored_depth_" eW)) :=
  bad (c14nData_only eW), (.int 0, .int 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget._flush`: keeps the pieces, so that they are written again -/
theorem etC14NWriterTarget__flush_wrong1 : Refuted (c14nFlush_only eW) (c14nFlush (skip "del _[:]" eW)) :=
  bad (c14nFlush_only eW), (ob 0, some (ob 2)), { tape := [ok none_, ok none_, ok none_, ok (.int 0), ok (.int 0), ok none_] }

/-- `C14NWriterTarget._flush`: each truth is taken for its opposite -/
theorem etC14NWriterTarget__flush_wrong2 : Refuted (c14nFlush_only eW) (c14nFlush (denyAll eW)) :=
  bad (c14nFlush_only eW), (ob 0, some (ob 2)), { tape := [ok none_, ok none_, ok none_, ok (.int 0), ok (.int 0), ok none_] }

/-- `C14NWriterTarget._flush`: without `_(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget__flush_wrong3 : Refuted (c14nFlush_only eW) (c14nFlush (skip "_(_)" eW)) :=
  bad (c14nFlush_only eW), (tx "", some (.int 0)), { tape := [ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `C14NWriterTarget._flush`: does all of it twice -/
theorem etC14NWriterTarget__flush_wrong4 : Refuted (c14nFlush_only eW) (fun a => again (c14nFlush eW a)) :=
  bad (c14nFlush_only eW), (ob 0, some (ob 2)), { tape := [ok none_, ok none_, ok none_, ok (.int 0), ok (.int 0), ok none_] }

/-- `C14NWriterTarget.start_ns`: stores the prefix as the URI -/
theorem etC14NWriterTarget_start_ns_wrong1 : Refuted (c14nStartNs_only eW) (fun (a, p, u) => c14nStartNs eW (a, u, p)) :=
  bad (c14nStartNs_only eW), (ob 5, none_, ob 2), { tape := [ok none_, ok (.int 0), ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `C14NWriterTarget.start_ns`: each truth is taken for its opposite -/
theorem etC14NWriterTarget_start_ns_wrong2 : Refuted (c14nStartNs_only eW) (c14nStartNs (denyAll eW)) :=
  bad (c14nStartNs_only eW), (.int 0, tx "", .int 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget.start_ns`: without `_[-1]`, as if it gave None or 0 -/
theorem etC14NWriterTarget_start_ns_wrong3 : Refuted (c14nStartNs_only eW) (c14nStartNs (skip "_[-1]" eW)) :=
  bad (c14nStartNs_only eW), (ob 5, none_, ob 2), { tape := [ok none_, ok (.int 0), ok (ob 5), ok (.int 0), ok (.int 0)] }

/-- `C14NWriterTarget.start_ns`: does all of it twice -/
theorem etC14NWriterTarget_start_ns_wrong4 : Refuted (c14nStartNs_only eW) (fun a => again (c14nStartNs eW a)) :=
  bad (c14nStartNs_only eW), (.int 0, tx "", .int 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget.start`: forgets that it is in an excluded element -/
theorem etC14NWriterTarget_start_wrong1 : Refuted (c14nStart_only eW) (c14nStart (skip "_ignored_depth" eW)) :=
  bad (c14nStart_only eW), (none_, .int 0, .at 1 [1]), { tape := [ok (ob 5), ok (.at 1 [1]), ok (.int 0), ok (ob 3), ok (ob 1)] }

/-- `C14NWriterTarget.start`: the opposite of what `_ in _` says -/
theorem etC14NWriterTarget_start_wrong2 : Refuted (c14nStart_only eW) (c14nStart (deny "_ in _" eW)) :=
  bad (c14nStart_only eW), (ob 4, .at 1 [1], none_), { tape := [ok (ob 2), ok (.int 0), ok none_, yes, ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `C14NWriterTarget.start`: without `_ += _`, as if it gave None or 0 -/
theorem etC14NWriterTarget_start_wrong3 : Refuted (c14nStart_only eW) (c14nStart (skip "_ += _" eW)) :=
  bad (c14nStart_only eW), (none_, .int 0, .at 1 [1]), { tape := [ok (ob 5), ok (.at 1 [1]), ok (.int 0), ok (ob 3), ok (ob 1)] }

/-- `C14NWriterTarget.start`: does all of it twice -/
theorem etC14NWriterTarget_start_wrong4 : Refuted (c14nStart_only eW) (fun a => again (c14nStart eW a)) :=
  bad (c14nStart_only eW), (none_, .int 0, .at 1 [1]), { tape := [ok (ob 5), ok (.at 1 [1]), ok (.int 0), ok (ob 3), ok (ob 1)] }

/-- `C14NWriterTarget._start`: writes the attributes in the order in which they were given -/
theorem etC14NWriterTarget__start_wrong1 : Refuted (c14nStartTag_only eW fuel) (c14nStartTag (skip1 "sorted(_)" eW) fuel) :=
  bad (c14nStartTag_only eW fuel), (ob 5, ob 1, ob 5, ob 2, some (.int 0)), { tape := [ok none_, ok (tx "x"), ok (ob 1), ok none_, ok none_, ok (tx ""), ok none_, ok (ob 4), ok (tx "x"), ok none_, ok (ob 5), {}, no, ok (.int 0), yes, ok (tx "x"), ok (tx "x"), ok (ob 4), { raise := some (errV "ValueError" 2) }] }

/-- `C14NWriterTarget._start`: the opposite of what `_ in _` says -/
theorem etC14NWriterTarget__start_wrong2 : Refuted (c14nStartTag_only eW fuel) (c14nStartTag (deny "_ in _" eW) fuel) :=
  bad (c14nStartTag_only eW fuel), (ob 4, .at 1 [1], .at 1 [1], ob 4, none), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 0), { stop := false, o := (tupV [none_, tx "x"]) }, ok none_, yes, {}, ok (.int 0), { raise := some (errV "KeyError" 2) }] }

/-- `C14NWriterTarget._start`: without `{_, *_}`, as if it gave None or 0 -/
theorem etC14NWriterTarget__start_wrong3 : Refuted (c14nStartTag_only eW fuel) (c14nStartTag (skip "{_, *_}" eW) fuel) :=
  bad (c14nStartTag_only eW fuel), (none_, ob 2, ob 1, .int 0, some none_), { tape := [ok none_, { raise := some (errV "OSError" 0) }] }

/-- `C14NWriterTarget._start`: does all of it twice -/
theorem etC14NWriterTarget__start_wrong4 : Refuted (c14nStartTag_only eW fuel) (fun a => again (c14nStartTag eW fuel a)) :=
  bad (c14nStartTag_only eW fuel), (none_, ob 1, none_, ob 2, none), { tape := [ok none_, ok (tx "x"), ok (tx ""), ok none_, ok (tx "x"), ok (.at 1 [1]), ok (ob 5), ok (.int 0), {}, no, ok (.int 0), ok (ob 5), ok (ob 0), yes, ok (ob 5), ok (.int 0), ok (tx "x"), ok (ob 5), ok (.at 1 [1]), ok none_, ok none_, ok (tx ""), ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 1)] }

/-- `C14NWriterTarget.end`: does not note the end of the root -/
theorem etC14NWriterTarget_end_wrong1 : Refuted (c14nEnd_only eW) (c14nEnd (skip "_root_done" eW)) :=
  bad (c14nEnd_only eW), (.int 0, ob 1), { tape := [ok (.int 0), ok (.int 0), ok (ob 5), ok (tx "x"), ok (ob 2), ok (ob 5), ok (ob 2), ok (tx "x"), is 2, ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `C14NWriterTarget.end`: each truth is taken for its opposite -/
theorem etC14NWriterTarget_end_wrong2 : Refuted (c14nEnd_only eW) (c14nEnd (denyAll eW)) :=
  bad (c14nEnd_only eW), (none_, ob 3), { tape := [ok (.at 1 [1]), ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `C14NWriterTarget.end`: without `_._qname(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget_end_wrong3 : Refuted (c14nEnd_only eW) (c14nEnd (skip "_._qname(_)" eW)) :=
  bad (c14nEnd_only eW), (ob 1, .int 0), { tape := [ok none_, ok (.int 0), { raise := some (errV "OSError" 1) }] }

/-- `C14NWriterTarget.end`: does all of it twice -/
theorem etC14NWriterTarget_end_wrong4 : Refuted (c14nEnd_only eW) (fun a => again (c14nEnd eW a)) :=
  bad (c14nEnd_only eW), (none_, ob 3), { tape := [ok (.at 1 [1]), ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `C14NWriterTarget.comment`: writes no newline before or after the root -/
theorem etC14NWriterTarget_comment_wrong1 : Refuted (c14nComment_only eW) (c14nComment (text' "\n" "" eW)) :=
  bad (c14nComment_only eW), (ob 2, ob 2), { tape := [ok (tx "x"), ok (.int 0), ok (tx "x"), { raise := some (errV "TypeError" 1) }] }

/-- `C14NWriterTarget.comment`: each truth is taken for its opposite -/
theorem etC14NWriterTarget_comment_wrong2 : Refuted (c14nComment_only eW) (c14nComment (denyAll eW)) :=
  bad (c14nComment_only eW), (.int 0, .int 0), { tape := [ok (.int 0)] }

/-- `C14NWriterTarget.comment`: without `_._write(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget_comment_wrong3 : Refuted (c14nComment_only eW) (c14nComment (skip "_._write(_)" eW)) :=
  bad (c14nComment_only eW), (ob 2, ob 2), { tape := [ok (tx "x"), ok (.int 0), ok (tx "x"), { raise := some (errV "TypeError" 1) }] }

/-- `C14NWriterTarget.comment`: does all of it twice -/
theorem etC14NWriterTarget_comment_wrong4 : Refuted (c14nComment_only eW) (fun a => again (c14nComment eW a)) :=
  bad (c14nComment_only eW), (.int 0, .int 0), { tape := [ok (.int 0)] }

/-- `C14NWriterTarget.pi`: drops the data -/
theorem etC14NWriterTarget_pi_wrong1 : Refuted (c14nPi_only eW) (fun (a, t, _) => c14nPi eW (a, t, none_)) :=
  bad (c14nPi_only eW), (ob 1, .int 0, ob 0), { tape := [ok none_, ok (.at 1 [1]), ok (tx ""), no, ok (ob 3), ok (.at 1 [1])] }

/-- `C14NWriterTarget.pi`: each truth is taken for its opposite -/
theorem etC14NWriterTarget_pi_wrong2 : Refuted (c14nPi_only eW) (c14nPi (denyAll eW)) :=
  bad (c14nPi_only eW), (.int 0, .int 0, ob 0), { tape := [ok (.at 1 [1])] }

/-- `C14NWriterTarget.pi`: without `_._write(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget_pi_wrong3 : Refuted (c14nPi_only eW) (c14nPi (skip "_._write(_)" eW)) :=
  bad (c14nPi_only eW), (ob 1, tx "x", none_), { tape := [ok none_, ok none_, ok (tx ""), ok none_, ok (.at 1 [1])] }

/-- `C14NWriterTarget.pi`: does all of it twice -/
theorem etC14NWriterTarget_pi_wrong4 : Refuted (c14nPi_only eW) (fun a => again (c14nPi eW a)) :=
  bad (c14nPi_only eW), (.int 0, .int 0, ob 0), { tape := [ok (.at 1 [1])] }

end PyLean.TextLibs.Et
