import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `XMLParser.__init__`: has a colon between URI and name -/
theorem etXMLParser___init___wrong1 : Refuted (parserInit_only eW) (parserInit (text' "}" ":" eW)) :=
  bad (parserInit_only eW), (none_, some (tx ""), some (.int 0)), { tape := [ok (.int 0), { raise := some (errV "OSError" 0) }] }

/-- `XMLParser.__init__`: no `except ImportError` -/
theorem etXMLParser___init___wrong2 : Refuted (parserInit_only eW) (parserInit (lose "ImportError" eW)) :=
  bad (parserInit_only eW), (ob 2, none, none), { tape := [{ raise := some (errV "ImportError" 1) }, { raise := some (errV "TypeError" 2) }] }

/-- `XMLParser.__init__`: the opposite of what `hasattr(_, 'start')` says -/
theorem etXMLParser___init___wrong3 : Refuted (parserInit_only eW) (parserInit (deny "hasattr(_, 'start')" eW)) :=
  bad (parserInit_only eW), (.at 1 [1], some (.at 1 [1]), none), { tape := [ok (ob 1), ok (.int 0), ok (ob 2), ok (ob 4), ok (ob 2), ok (ob 1), ok (tx "x"), ok none_, ok (tx "x"), ok (ob 0), ok (.at 1 [1]), ok (.at 1 [1]), yes, { raise := some (errV "OSError" 2) }] }

/-- `XMLParser.__init__`: without `from xml.parsers import expat`, as if it gave None or 0 -/
theorem etXMLParser___init___wrong4 : Refuted (parserInit_only eW) (parserInit (skip "from xml.parsers import expat" eW)) :=
  bad (parserInit_only eW), (.int 0, some (ob 0), some (ob 5)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `handler start`: gives the attributes first -/
theorem ethandler_start_wrong1 : Refuted (onStart_only eW) (fun (t, a, e, p, f) => onStart eW (a, t, e, p, f)) :=
  bad (onStart_only eW), (.int 0, none_, .at 1 [1], .int 0, .int 0), { tape := [ok (.int 0), ok (ob 3)] }

/-- `handler start`: without `_(_, _)`, as if it gave None or 0 -/
theorem ethandler_start_wrong2 : Refuted (onStart_only eW) (onStart (skip "_(_, _)" eW)) :=
  bad (onStart_only eW), (.int 0, none_, .at 1 [1], .int 0, .int 0), { tape := [ok (.int 0), ok (ob 3)] }

/-- `handler start`: does all of it twice -/
theorem ethandler_start_wrong3 : Refuted (onStart_only eW) (fun a => again (onStart eW a)) :=
  bad (onStart_only eW), (.int 0, none_, .at 1 [1], .int 0, .int 0), { tape := [ok (.int 0), ok (ob 3)] }

/-- `handler start`: no exception comes out -/
theorem ethandler_start_wrong4 : Refuted (onStart_only eW) (fun a => mute () (onStart eW a)) :=
  bad (onStart_only eW), (ob 5, .int 0, ob 4, .int 0, tx "x"), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `handler end`: reports the tag, not the element -/
theorem ethandler_end_wrong1 : Refuted (onEnd_only eW) (reportTag eW) :=
  bad (onEnd_only eW), (tx "", none_, .int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `handler end`: without `_(_)`, as if it gave None or 0 -/
theorem ethandler_end_wrong2 : Refuted (onEnd_only eW) (onEnd (skip "_(_)" eW)) :=
  bad (onEnd_only eW), (tx "", none_, .int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `handler end`: does all of it twice -/
theorem ethandler_end_wrong3 : Refuted (onEnd_only eW) (fun a => again (onEnd eW a)) :=
  bad (onEnd_only eW), (tx "", none_, .int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `handler end`: no exception comes out -/
theorem ethandler_end_wrong4 : Refuted (onEnd_only eW) (fun a => mute () (onEnd eW a)) :=
  bad (onEnd_only eW), (ob 1, .int 0, ob 3, none_), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `handler start-ns`: gives the URI first -/
theorem ethandler_start_ns_wrong1 : Refuted (onStartNs_only eW) (fun (t, a, e, p, f) => onStartNs eW (a, t, e, p, f)) :=
  bad (onStartNs_only eW), (tx "", ob 3, ob 2, none_, .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `handler start-ns`: without `_(_, _)`, as if it gave None or 0 -/
theorem ethandler_start_ns_wrong2 : Refuted (onStartNs_only eW) (onStartNs (skip "_(_, _)" eW)) :=
  bad (onStartNs_only eW), (.int 0, .int 0, .int 0, .at 1 [1], ob 1), { tape := [ok (.int 0), ok (tx "x")] }

/-- `handler start-ns`: does all of it twice -/
theorem ethandler_start_ns_wrong3 : Refuted (onStartNs_only eW) (fun a => again (onStartNs eW a)) :=
  bad (onStartNs_only eW), (.int 0, .int 0, .int 0, .at 1 [1], ob 1), { tape := [ok (.int 0), ok (tx "x")] }

/-- `handler start-ns`: no exception comes out -/
theorem ethandler_start_ns_wrong4 : Refuted (onStartNs_only eW) (fun a => mute () (onStartNs eW a)) :=
  bad (onStartNs_only eW), (.int 0, .int 0, ob 5, ob 0, .int 0), { tape := [{ raise := some (errV "KeyError" 1) }] }

/-- `handler start-ns alone`: reports the URI first -/
theorem ethandler_start_ns_alone_wrong1 : Refuted (onStartNs0_only eW) (fun (t, a, e, p) => onStartNs0 eW (a, t, e, p)) :=
  bad (onStartNs0_only eW), (.int 0, .at 1 [1], none_, .int 0), { tape := [ok (.int 0)] }

/-- `handler start-ns alone`: each truth is taken for its opposite -/
theorem ethandler_start_ns_alone_wrong2 : Refuted (onStartNs0_only eW) (onStartNs0 (denyAll eW)) :=
  bad (onStartNs0_only eW), (none_, .int 0, none_, .int 0), { tape := [ok (.int 0)] }

/-- `handler start-ns alone`: without `_(_)`, as if it gave None or 0 -/
theorem ethandler_start_ns_alone_wrong3 : Refuted (onStartNs0_only eW) (onStartNs0 (skip "_(_)" eW)) :=
  bad (onStartNs0_only eW), (none_, .int 0, none_, .int 0), { tape := [ok (.int 0)] }

/-- `handler start-ns alone`: does all of it twice -/
theorem ethandler_start_ns_alone_wrong4 : Refuted (onStartNs0_only eW) (fun a => again (onStartNs0 eW a)) :=
  bad (onStartNs0_only eW), (none_, .int 0, none_, .int 0), { tape := [ok (.int 0)] }

/-- `handler end-ns`: reports the prefix, not what `end_ns` gives -/
theorem ethandler_end_ns_wrong1 : Refuted (onEnd_only eW) (reportTag eW) :=
  bad (onEnd_only eW), (.int 0, .int 0, .int 0, none_), { tape := [ok (.at 1 [1]), ok (.int 0)] }

/-- `handler end-ns`: without `_(_)`, as if it gave None or 0 -/
theorem ethandler_end_ns_wrong2 : Refuted (onEnd_only eW) (onEnd (skip "_(_)" eW)) :=
  bad (onEnd_only eW), (.int 0, .int 0, .int 0, none_), { tape := [ok (.at 1 [1]), ok (.int 0)] }

/-- `handler end-ns`: does all of it twice -/
theorem ethandler_end_ns_wrong3 : Refuted (onEnd_only eW) (fun a => again (onEnd eW a)) :=
  bad (onEnd_only eW), (.int 0, .int 0, .int 0, none_), { tape := [ok (.at 1 [1]), ok (.int 0)] }

/-- `handler end-ns`: no exception comes out -/
theorem ethandler_end_ns_wrong4 : Refuted (onEnd_only eW) (fun a => mute () (onEnd eW a)) :=
  bad (onEnd_only eW), (.int 0, ob 0, tx "", ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `handler end-ns alone`: reports the prefix -/
theorem ethandler_end_ns_alone_wrong1 : Refuted (onEndNs0_only eW) (fun (x, e, p) => report eW p e x) :=
  bad (onEndNs0_only eW), (tx "", .int 0, .int 0), { tape := [ok (.int 0)] }

/-- `handler end-ns alone`: without `_(_)`, as if it gave None or 0 -/
theorem ethandler_end_ns_alone_wrong2 : Refuted (onEndNs0_only eW) (onEndNs0 (skip "_(_)" eW)) :=
  bad (onEndNs0_only eW), (tx "", .int 0, .int 0), { tape := [ok (.int 0)] }

/-- `handler end-ns alone`: does all of it twice -/
theorem ethandler_end_ns_alone_wrong3 : Refuted (onEndNs0_only eW) (fun a => again (onEndNs0 eW a)) :=
  bad (onEndNs0_only eW), (tx "", .int 0, .int 0), { tape := [ok (.int 0)] }

/-- `handler end-ns alone`: no exception comes out -/
theorem ethandler_end_ns_alone_wrong4 : Refuted (onEndNs0_only eW) (fun a => mute () (onEndNs0 eW a)) :=
  bad (onEndNs0_only eW), (.int 0, ob 1, ob 2), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `handler comment`: takes the comment for data -/
theorem ethandler_comment_wrong1 : Refuted (onComment_only eW) (onComment (swap "_.comment(_)" "_.data(_)" eW)) :=
  bad (onComment_only eW), (.int 0, .int 0, .int 0, ob 3), { tape := [ok (.int 0), ok (tx ""), ok (ob 4)] }

/-- `handler comment`: without `_.comment(_)`, as if it gave None or 0 -/
theorem ethandler_comment_wrong2 : Refuted (onComment_only eW) (onComment (skip "_.comment(_)" eW)) :=
  bad (onComment_only eW), (.int 0, .int 0, .int 0, ob 3), { tape := [ok (.int 0), ok (tx ""), ok (ob 4)] }

/-- `handler comment`: does all of it twice -/
theorem ethandler_comment_wrong3 : Refuted (onComment_only eW) (fun a => again (onComment eW a)) :=
  bad (onComment_only eW), (.int 0, .int 0, .int 0, ob 3), { tape := [ok (.int 0), ok (tx ""), ok (ob 4)] }

/-- `handler comment`: another attribute than `target` -/
theorem ethandler_comment_wrong4 : Refuted (onComment_only eW) (onComment (swap "target" "target_" eW)) :=
  bad (onComment_only eW), (.int 0, .int 0, .int 0, ob 3), { tape := [ok (.int 0), ok (tx ""), ok (ob 4)] }

/-- `handler pi`: gives the data first -/
theorem ethandler_pi_wrong1 : Refuted (onPi_only eW) (fun (t, a, e, p, f) => onPi eW (a, t, e, p, f)) :=
  bad (onPi_only eW), (tx "x", .int 0, .at 1 [1], none_, .int 0), { tape := [ok none_, ok (.int 0), ok (.int 0)] }

/-- `handler pi`: without `_.pi(_, _)`, as if it gave None or 0 -/
theorem ethandler_pi_wrong2 : Refuted (onPi_only eW) (onPi (skip "_.pi(_, _)" eW)) :=
  bad (onPi_only eW), (.int 0, .int 0, .int 0, .int 0, .int 0), { tape := [ok (ob 5), ok (ob 2), ok none_] }

/-- `handler pi`: does all of it twice -/
theorem ethandler_pi_wrong3 : Refuted (onPi_only eW) (fun a => again (onPi eW a)) :=
  bad (onPi_only eW), (.int 0, .int 0, .int 0, .int 0, .int 0), { tape := [ok (ob 5), ok (ob 2), ok none_] }

/-- `handler pi`: another attribute than `target` -/
theorem ethandler_pi_wrong4 : Refuted (onPi_only eW) (onPi (swap "target" "target_" eW)) :=
  bad (onPi_only eW), (.int 0, .int 0, .int 0, .int 0, .int 0), { tape := [ok (ob 5), ok (ob 2), ok none_] }

/-- `XMLParser._setevents`: knows `start-ns` only by another name -/
theorem etXMLParser__setevents_wrong1 : Refuted (setEvents_only eW fuel) (setEvents (text' "start-ns" "start_ns" eW) fuel) :=
  bad (setEvents_only eW fuel), (none_, tx "", none_), { tape := [ok (.int 0), ok (.int 0), ok (tx "x"), { stop := false, o := (ob 5) }, no, no, no, no, no, no, ok (tx "")] }

/-- `XMLParser._setevents`: the opposite of what `_ == _` says -/
theorem etXMLParser__setevents_wrong2 : Refuted (setEvents_only eW fuel) (setEvents (deny "_ == _" eW) fuel) :=
  bad (setEvents_only eW fuel), (none_, .int 0, ob 4), { tape := [ok none_, ok (ob 1), ok (.at 1 [1]), { stop := false, o := (ob 0) }, no, yes, ok (tx ""), ok (.int 0), {}] }

/-- `XMLParser._setevents`: without `iter(_)`, as if it gave None or 0 -/
theorem etXMLParser__setevents_wrong3 : Refuted (setEvents_only eW fuel) (setEvents (skip "iter(_)" eW) fuel) :=
  bad (setEvents_only eW fuel), (.int 0, .int 0, .int 0), { tape := [ok (.int 0), ok (ob 3), ok (ob 1), {}] }

/-- `XMLParser._setevents`: does all of it twice -/
theorem etXMLParser__setevents_wrong4 : Refuted (setEvents_only eW fuel) (fun a => again (setEvents eW fuel a)) :=
  bad (setEvents_only eW fuel), (.int 0, .int 0, .int 0), { tape := [ok (.int 0), ok (ob 3), ok (ob 1), {}] }

/-- `XMLParser._raiseerror`: raises a plain SyntaxError -/
theorem etXMLParser__raiseerror_wrong1 : Refuted (raiseError_only eW) (raiseError (swap "ParseError" "SyntaxError" eW)) :=
  bad (raiseError_only eW), (none_, .int 0), { tape := [ok (.int 0), { raise := some (errV "KeyError" 1) }] }

/-- `XMLParser._raiseerror`: without `.code=` -/
theorem etXMLParser__raiseerror_wrong2 : Refuted (raiseError_only eW) (raiseError (skip "code" eW)) :=
  bad (raiseError_only eW), (none_, .int 0), { tape := [ok (.int 0), { raise := some (errV "KeyError" 1) }] }

/-- `XMLParser._raiseerror`: another attribute than `code` -/
theorem etXMLParser__raiseerror_wrong3 : Refuted (raiseError_only eW) (raiseError (swap "code" "code_" eW)) :=
  bad (raiseError_only eW), (none_, .int 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `XMLParser._raiseerror`: no exception comes out -/
theorem etXMLParser__raiseerror_wrong4 : Refuted (raiseError_only eW) (fun a => mute () (raiseError eW a)) :=
  bad (raiseError_only eW), (none_, .int 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `XMLParser._fixname`: leaves out the first brace -/
theorem etXMLParser__fixname_wrong1 : Refuted (fixName_only eW) (fixName (text' "{" "" eW)) :=
  bad (fixName_only eW), (.int 0, .int 0), { tape := [{ raise := some (errV "KeyError" 2) }, yes, ok (ob 5), ok none_, ok (ob 1)] }

/-- `XMLParser._fixname`: no `except KeyError` -/
theorem etXMLParser__fixname_wrong2 : Refuted (fixName_only eW) (fixName (lose "KeyError" eW)) :=
  bad (fixName_only eW), (.int 0, ob 1), { tape := [{ raise := some (errV "KeyError" 1) }, no, ok (ob 4), ok none_] }

/-- `XMLParser._fixname`: the opposite of what `_ in _` says -/
theorem etXMLParser__fixname_wrong3 : Refuted (fixName_only eW) (fixName (deny "_ in _" eW)) :=
  bad (fixName_only eW), (.int 0, ob 1), { tape := [{ raise := some (errV "KeyError" 1) }, no, ok (ob 4), ok none_] }

/-- `XMLParser._fixname`: None in place of its value -/
theorem etXMLParser__fixname_wrong4 : Refuted (fixName_only eW) (fun a => forget (fixName eW a)) :=
  bad (fixName_only eW), (tx "", .int 0), { tape := [ok (.int 0), ok (.int 0)] }

/-- `XMLParser._start_ns`: gives the URI first -/
theorem etXMLParser__start_ns_wrong1 : Refuted (startNs_only eW) (fun (a, p, u) => startNs eW (a, u, p)) :=
  bad (startNs_only eW), (.at 1 [1], .at 1 [1], .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `XMLParser._start_ns`: each truth is taken for its opposite -/
theorem etXMLParser__start_ns_wrong2 : Refuted (startNs_only eW) (startNs (denyAll eW)) :=
  bad (startNs_only eW), (none_, .int 0, .int 0), { tape := [ok (ob 2), ok (.int 0)] }

/-- `XMLParser._start_ns`: None in place of its value -/
theorem etXMLParser__start_ns_wrong3 : Refuted (startNs_only eW) (fun a => forget (startNs eW a)) :=
  bad (startNs_only eW), (none_, .int 0, .int 0), { tape := [ok (ob 2), ok (.int 0)] }

/-- `XMLParser._start_ns`: without `_.start_ns(_, _)`, as if it gave None or 0 -/
theorem etXMLParser__start_ns_wrong4 : Refuted (startNs_only eW) (startNs (skip "_.start_ns(_, _)" eW)) :=
  bad (startNs_only eW), (none_, .int 0, .int 0), { tape := [ok (ob 2), ok (.int 0)] }

/-- `XMLParser._end_ns`: takes `xml` for no prefix -/
theorem etXMLParser__end_ns_wrong1 : Refuted (endNs_only eW) (endNs (text' "" "xml" eW)) :=
  bad (endNs_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `XMLParser._end_ns`: each truth is taken for its opposite -/
theorem etXMLParser__end_ns_wrong2 : Refuted (endNs_only eW) (endNs (denyAll eW)) :=
  bad (endNs_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `XMLParser._end_ns`: None in place of its value -/
theorem etXMLParser__end_ns_wrong3 : Refuted (endNs_only eW) (fun a => forget (endNs eW a)) :=
  bad (endNs_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `XMLParser._end_ns`: without `_.end_ns(_)`, as if it gave None or 0 -/
theorem etXMLParser__end_ns_wrong4 : Refuted (endNs_only eW) (endNs (skip "_.end_ns(_)" eW)) :=
  bad (endNs_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `XMLParser._start`: gives the names of the attributes as expat has them -/
theorem etXMLParser__start_wrong1 : Refuted (parserStart_only eW) (startRaw eW) :=
  bad (parserStart_only eW), (none_, tx "x", .at 1 [1]), { tape := [ok (.int 0), ok (.int 0), ok (.int 0), is 1, ok none_, ok (.at 1 [1]), ok (tx ""), ok (.int 0), ok (tx ""), ok (tx "x")] }

/-- `XMLParser._start`: each truth is taken for its opposite -/
theorem etXMLParser__start_wrong2 : Refuted (parserStart_only eW) (parserStart (denyAll eW)) :=
  bad (parserStart_only eW), (none_, ob 3, .int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2), ok (ob 3), ok (.int 0)] }

/-- `XMLParser._start`: None in place of its value -/
theorem etXMLParser__start_wrong3 : Refuted (parserStart_only eW) (fun a => forget (parserStart eW a)) :=
  bad (parserStart_only eW), (none_, ob 3, .int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2), ok (ob 3), ok (.int 0)] }

/-- `XMLParser._start`: without `_(_)`, as if it gave None or 0 -/
theorem etXMLParser__start_wrong4 : Refuted (parserStart_only eW) (parserStart (skip "_(_)" eW)) :=
  bad (parserStart_only eW), (.int 0, ob 0, ob 4), { tape := [ok (.int 0), { raise := some (errV "OSError" 0) }] }

/-- `XMLParser._end`: gives the tag as expat has it -/
theorem etXMLParser__end_wrong1 : Refuted (parserEnd_only eW) (endRaw eW) :=
  bad (parserEnd_only eW), (.int 0, .int 0), { tape := [ok none_, ok none_, ok (.int 0)] }

/-- `XMLParser._end`: None in place of its value -/
theorem etXMLParser__end_wrong2 : Refuted (parserEnd_only eW) (fun a => forget (parserEnd eW a)) :=
  bad (parserEnd_only eW), (.int 0, .int 0), { tape := [ok none_, ok none_, ok (.int 0)] }

/-- `XMLParser._end`: without `_._fixname(_)`, as if it gave None or 0 -/
theorem etXMLParser__end_wrong3 : Refuted (parserEnd_only eW) (parserEnd (skip "_._fixname(_)" eW)) :=
  bad (parserEnd_only eW), (.int 0, .int 0), { tape := [ok none_, ok none_, ok (.int 0)] }

/-- `XMLParser._end`: does all of it twice -/
theorem etXMLParser__end_wrong4 : Refuted (parserEnd_only eW) (fun a => again (parserEnd eW a)) :=
  bad (parserEnd_only eW), (.int 0, .int 0), { tape := [ok none_, ok none_, ok (.int 0)] }

/-- `XMLParser._default`: an error with the code 0 -/
theorem etXMLParser__default_wrong1 : Refuted (parserDefault_only eW) (parserDefault (int' 11 0 eW)) :=
  bad (parserDefault_only eW), (none_, .int 0), { tape := [ok (ob 5), yes, ok none_, ok (ob 2), ok none_, { raise := some (errV "KeyError" 0) }, ok (ob 2), ok (ob 2), ok (tx ""), ok (ob 1), ok none_, ok (ob 5), ok (errV "SyntaxError" 2), { raise := some (errV "OSError" 1) }] }

/-- `XMLParser._default`: no `except AttributeError` -/
theorem etXMLParser__default_wrong2 : Refuted (parserDefault_only eW) (parserDefault (lose "AttributeError" eW)) :=
  bad (parserDefault_only eW), (none_, .at 1 [1]), { tape := [ok (ob 1), yes, { raise := some (errV "AttributeError" 1) }] }

/-- `XMLParser._default`: the opposite of what `_ == _` says -/
theorem etXMLParser__default_wrong3 : Refuted (parserDefault_only eW) (parserDefault (deny "_ == _" eW)) :=
  bad (parserDefault_only eW), (.int 0, .int 0), { tape := [ok (ob 4), no] }

/-- `XMLParser._default`: without `_[:1]`, as if it gave None or 0 -/
theorem etXMLParser__default_wrong4 : Refuted (parserDefault_only eW) (parserDefault (skip "_[:1]" eW)) :=
  bad (parserDefault_only eW), (.int 0, .int 0), { tape := [ok (ob 4), no] }

/-- `XMLParser._start_doctype`: gives the system id before the public id -/
theorem etXMLParser__start_doctype_wrong1 : Refuted (startDoctype_only eW) (fun (a, n, s, p, i) => startDoctype eW (a, n, p, s, i)) :=
  bad (startDoctype_only eW), (tx "x", tx "x", ob 2, none_, .int 0), { tape := [ok (.int 0), yes, ok (.int 0), ok (.int 0)] }

/-- `XMLParser._start_doctype`: the opposite of what `hasattr(_, 'doctype')` says -/
theorem etXMLParser__start_doctype_wrong2 : Refuted (startDoctype_only eW) (startDoctype (deny "hasattr(_, 'doctype')" eW)) :=
  bad (startDoctype_only eW), (none_, none_, .int 0, ob 1, .int 0), { tape := [ok (.int 0), no, no] }

/-- `XMLParser._start_doctype`: without `_.doctype(_, _, _)`, as if it gave None or 0 -/
theorem etXMLParser__start_doctype_wrong3 : Refuted (startDoctype_only eW) (startDoctype (skip "_.doctype(_, _, _)" eW)) :=
  bad (startDoctype_only eW), (tx "x", tx "x", ob 2, none_, .int 0), { tape := [ok (.int 0), yes, ok (.int 0), ok (.int 0)] }

/-- `XMLParser._start_doctype`: does all of it twice -/
theorem etXMLParser__start_doctype_wrong4 : Refuted (startDoctype_only eW) (fun a => again (startDoctype eW a)) :=
  bad (startDoctype_only eW), (none_, none_, .int 0, ob 1, .int 0), { tape := [ok (.int 0), no, no] }

/-- `XMLParser.feed`: says that this is all -/
theorem etXMLParser_feed_wrong1 : Refuted (parserFeed_only eW) (feedFinal eW) :=
  bad (parserFeed_only eW), (.int 0, tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `XMLParser.feed`: the opposite of what `except _` says -/
theorem etXMLParser_feed_wrong2 : Refuted (parserFeed_only eW) (parserFeed (deny "except _" eW)) :=
  bad (parserFeed_only eW), (tx "", none_), { tape := [{ raise := some (errV "OSError" 1) }, ok (ob 2), no] }

/-- `XMLParser.feed`: without `_.Parse(_, _)`, as if it gave None or 0 -/
theorem etXMLParser_feed_wrong3 : Refuted (parserFeed_only eW) (parserFeed (skip "_.Parse(_, _)" eW)) :=
  bad (parserFeed_only eW), (.int 0, tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `XMLParser.feed`: does all of it twice -/
theorem etXMLParser_feed_wrong4 : Refuted (parserFeed_only eW) (fun a => again (parserFeed eW a)) :=
  bad (parserFeed_only eW), (.int 0, tx ""), { tape := [ok (.int 0), ok (.int 0)] }

/-- `XMLParser.close`: goes on after an error of expat -/
theorem etXMLParser_close_wrong1 : Refuted (parserClose_only eW) (parserClose (skip "_._raiseerror(_)" eW)) :=
  bad (parserClose_only eW), (ob 1), { tape := [ok (ob 5), { raise := some (errV "KeyError" 0) }, ok none_, yes, { raise := some (errV "ValueError" 0) }] }

/-- `XMLParser.close`: no `except AttributeError` -/
theorem etXMLParser_close_wrong2 : Refuted (parserClose_only eW) (parserClose (lose "AttributeError" eW)) :=
  bad (parserClose_only eW), (none_), { tape := [ok (.at 1 [1]), ok (ob 0), { raise := some (errV "AttributeError" 0) }, ok none_, ok none_, ok (ob 2), ok (ob 5)] }

/-- `XMLParser.close`: the opposite of what `except _` says -/
theorem etXMLParser_close_wrong3 : Refuted (parserClose_only eW) (parserClose (deny "except _" eW)) :=
  bad (parserClose_only eW), (none_), { tape := [{ raise := some (errV "KeyError" 2) }, ok (.int 0), no] }

/-- `XMLParser.close`: None in place of its value -/
theorem etXMLParser_close_wrong4 : Refuted (parserClose_only eW) (fun a => forget (parserClose eW a)) :=
  bad (parserClose_only eW), (ob 3), { tape := [ok (.int 0), ok (.int 0), ok none_, ok (.int 0), ok (ob 0), ok (ob 0), ok (ob 0), ok (.int 0), ok (ob 5)] }

/-- `XMLParser.flush`: only sets the switch -/
theorem etXMLParser_flush_wrong1 : Refuted (parserFlush_only eW) (parserFlush (skip "_.Parse(_, _)" eW)) :=
  bad (parserFlush_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 0), ok (ob 1), ok (.int 0), ok (ob 2), ok (ob 4), ok (ob 4)] }

/-- `XMLParser.flush`: the opposite of what `except _` says -/
theorem etXMLParser_flush_wrong2 : Refuted (parserFlush_only eW) (parserFlush (deny "except _" eW)) :=
  bad (parserFlush_only eW), (.at 1 [1]), { tape := [ok (tx ""), ok (ob 1), { raise := some (errV "OSError" 1) }, ok (ob 1), no, ok (ob 3), ok (ob 3)] }

/-- `XMLParser.flush`: without `_.GetReparseDeferralEnabled()`, as if it gave None or 0 -/
theorem etXMLParser_flush_wrong3 : Refuted (parserFlush_only eW) (parserFlush (skip "_.GetReparseDeferralEnabled()" eW)) :=
  bad (parserFlush_only eW), (tx ""), { tape := [ok (.int 0), { raise := some (errV "OSError" 0) }] }

/-- `XMLParser.flush`: does all of it twice -/
theorem etXMLParser_flush_wrong4 : Refuted (parserFlush_only eW) (fun a => again (parserFlush eW a)) :=
  bad (parserFlush_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 0), ok (ob 1), ok (.int 0), ok (ob 2), ok (ob 4), ok (ob 4)] }

end PyLean.TextLibs.Et
