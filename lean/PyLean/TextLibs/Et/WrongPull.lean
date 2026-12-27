import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `iterparse`: opens the file as text -/
theorem etiterparse_wrong1 : Refuted (iterparse_only eW) (iterparse (text' "rb" "r" eW)) :=
  bad (iterparse_only eW), (ob 4, some (ob 2), some (tx "")), { tape := [ok (.at 1 [1]), no, { raise := some (errV "OSError" 1) }] }

/-- `iterparse`: the opposite of what `hasattr(_, 'read')` says -/
theorem etiterparse_wrong2 : Refuted (iterparse_only eW) (iterparse (deny "hasattr(_, 'read')" eW)) :=
  bad (iterparse_only eW), (.int 0, some (ob 0), some (ob 5)), { tape := [ok none_, yes, { raise := some (errV "OSError" 0) }] }

/-- `iterparse`: None in place of its value -/
theorem etiterparse_wrong3 : Refuted (iterparse_only eW) (fun a => forget (iterparse eW a)) :=
  bad (iterparse_only eW), (ob 3, some (.int 0), some (ob 2)), { tape := [ok (.int 0), yes, ok none_, ok none_, ok (ob 1), ok (.int 0), ok (.int 0), ok (.at 1 [1]), ok (ob 2)] }

/-- `iterparse`: without `XMLPullParser(events=_, _parser=_)`, as if it gave None or 0 -/
theorem etiterparse_wrong4 : Refuted (iterparse_only eW) (iterparse (skip "XMLPullParser(events=_, _parser=_)" eW)) :=
  bad (iterparse_only eW), (none_, some (.int 0), some (.int 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `iterparse.iterator`: reads one unit at a time -/
theorem etiterparse_iterator_wrong1 : Refuted (iterparseRun_only eW fuel) (iterparseRun (int' 16384 1 eW) fuel) :=
  bad (iterparseRun_only eW fuel), (none_, ob 3), { tape := [ok (.int 0), ok none_, { raise := some (errV "OSError" 1) }, ok (.int 0)] }

/-- `iterparse.iterator`: each truth is taken for its opposite -/
theorem etiterparse_iterator_wrong2 : Refuted (iterparseRun_only eW fuel) (iterparseRun (denyAll eW) fuel) :=
  bad (iterparseRun_only eW fuel), (none_, .int 0), { tape := [{ raise := some (errV "OSError" 0) }, ok none_] }

/-- `iterparse.iterator`: without `_.read_events()`, as if it gave None or 0 -/
theorem etiterparse_iterator_wrong3 : Refuted (iterparseRun_only eW fuel) (iterparseRun (skip "_.read_events()" eW) fuel) :=
  bad (iterparseRun_only eW fuel), (none_, .int 0), { tape := [{ raise := some (errV "OSError" 0) }, ok none_] }

/-- `iterparse.iterator`: does all of it twice -/
theorem etiterparse_iterator_wrong4 : Refuted (iterparseRun_only eW fuel) (fun a => again (iterparseRun eW fuel a)) :=
  bad (iterparseRun_only eW fuel), (ob 1, none_), { tape := [ok none_, ok (ob 0), ok (.int 0), ok (ob 2), ok (ob 4), ok (.at 1 [1]), ok none_, ok (.int 0)] }

/-- `iterparse.close`: does not note that the source is closed -/
theorem etiterparse_close_wrong1 : Refuted (iterparseClose_only eW) (iterparseClose (skip "close_source = _" eW)) :=
  bad (iterparseClose_only eW), (.int 0, .int 0), { tape := [ok (.at 1 [1]), ok (ob 2), ok none_, ok (ob 4)] }

/-- `iterparse.close`: each truth is taken for its opposite -/
theorem etiterparse_close_wrong2 : Refuted (iterparseClose_only eW) (iterparseClose (denyAll eW)) :=
  bad (iterparseClose_only eW), (.int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `iterparse.close`: without `close_source`, as if it gave None or 0 -/
theorem etiterparse_close_wrong3 : Refuted (iterparseClose_only eW) (iterparseClose (skip "close_source" eW)) :=
  bad (iterparseClose_only eW), (.int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `iterparse.close`: does all of it twice -/
theorem etiterparse_close_wrong4 : Refuted (iterparseClose_only eW) (fun a => again (iterparseClose eW a)) :=
  bad (iterparseClose_only eW), (.int 0, .int 0), { tape := [ok (.int 0), ok (.at 1 [1])] }

/-- `iterparse.__del__`: gives no warning -/
theorem etiterparse___del___wrong1 : Refuted (iterparseDel_only eW) (iterparseDel (skip "_(_, _, stacklevel=_)" eW)) :=
  bad (iterparseDel_only eW), (.int 0, none_), { tape := [ok (.at 1 [1]), ok (.at 1 [1]), { t := cs "" }, ok (.int 0), ok (ob 5)] }

/-- `iterparse.__del__`: each truth is taken for its opposite -/
theorem etiterparse___del___wrong2 : Refuted (iterparseDel_only eW) (iterparseDel (denyAll eW)) :=
  bad (iterparseDel_only eW), (.int 0, .int 0), { tape := [ok none_] }

/-- `iterparse.__del__`: without `close_source`, as if it gave None or 0 -/
theorem etiterparse___del___wrong3 : Refuted (iterparseDel_only eW) (iterparseDel (skip "close_source" eW)) :=
  bad (iterparseDel_only eW), (.int 0, .int 0), { tape := [ok none_] }

/-- `iterparse.__del__`: does all of it twice -/
theorem etiterparse___del___wrong4 : Refuted (iterparseDel_only eW) (fun a => again (iterparseDel eW a)) :=
  bad (iterparseDel_only eW), (.int 0, .int 0), { tape := [ok none_] }

/-- `XMLPullParser.__init__`: reports `start` if no events are given -/
theorem etXMLPullParser___init___wrong1 : Refuted (pullInit_only eW) (pullInit (text' "end" "start" eW)) :=
  bad (pullInit_only eW), (ob 0, some none_, some (.at 1 [1])), { tape := [ok (.int 0), ok (ob 1), ok (.int 0), ok (ob 4), ok (tx ""), ok (ob 2)] }

/-- `XMLPullParser.__init__`: each truth is taken for its opposite -/
theorem etXMLPullParser___init___wrong2 : Refuted (pullInit_only eW) (pullInit (denyAll eW)) :=
  bad (pullInit_only eW), (none_, none, some none_), { tape := [ok none_, ok (ob 5), { raise := some (errV "OSError" 0) }] }

/-- `XMLPullParser.__init__`: without `collections.deque()`, as if it gave None or 0 -/
theorem etXMLPullParser___init___wrong3 : Refuted (pullInit_only eW) (pullInit (skip "collections.deque()" eW)) :=
  bad (pullInit_only eW), (.int 0, some (.at 1 [1]), some (tx "")), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `XMLPullParser.__init__`: does all of it twice -/
theorem etXMLPullParser___init___wrong4 : Refuted (pullInit_only eW) (fun a => again (pullInit eW a)) :=
  bad (pullInit_only eW), (ob 0, some none_, some (.at 1 [1])), { tape := [ok (.int 0), ok (ob 1), ok (.int 0), ok (ob 4), ok (tx ""), ok (ob 2)] }

/-- `XMLPullParser.feed`: raises a ParseError at once -/
theorem etXMLPullParser_feed_wrong1 : Refuted (pullFeed_only eW) (pullFeed (lose "SyntaxError" eW)) :=
  bad (pullFeed_only eW), (.int 0, tx "x"), { tape := [ok (ob 4), { raise := some (errV "ParseError" 1) }, ok (ob 4), ok (tx "")] }

/-- `XMLPullParser.feed`: each truth is taken for its opposite -/
theorem etXMLPullParser_feed_wrong2 : Refuted (pullFeed_only eW) (pullFeed (denyAll eW)) :=
  bad (pullFeed_only eW), (.int 0, .int 0), { tape := [ok (ob 0)] }

/-- `XMLPullParser.feed`: without `_.feed(_)`, as if it gave None or 0 -/
theorem etXMLPullParser_feed_wrong3 : Refuted (pullFeed_only eW) (pullFeed (skip "_.feed(_)" eW)) :=
  bad (pullFeed_only eW), (.int 0, tx "x"), { tape := [ok (ob 3), ok (ob 2), ok (.int 0)] }

/-- `XMLPullParser.feed`: does all of it twice -/
theorem etXMLPullParser_feed_wrong4 : Refuted (pullFeed_only eW) (fun a => again (pullFeed eW a)) :=
  bad (pullFeed_only eW), (.int 0, .int 0), { tape := [ok (ob 0)] }

/-- `XMLPullParser._close_and_return_root`: keeps the parser -/
theorem etXMLPullParser__close_and_return_root_wrong1 : Refuted (pullRoot_only eW) (pullRoot (skip "_parser" eW)) :=
  bad (pullRoot_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `XMLPullParser._close_and_return_root`: None in place of its value -/
theorem etXMLPullParser__close_and_return_root_wrong2 : Refuted (pullRoot_only eW) (fun a => forget (pullRoot eW a)) :=
  bad (pullRoot_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `XMLPullParser._close_and_return_root`: without `_.close()`, as if it gave None or 0 -/
theorem etXMLPullParser__close_and_return_root_wrong3 : Refuted (pullRoot_only eW) (pullRoot (skip "_.close()" eW)) :=
  bad (pullRoot_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `XMLPullParser._close_and_return_root`: does all of it twice -/
theorem etXMLPullParser__close_and_return_root_wrong4 : Refuted (pullRoot_only eW) (fun a => again (pullRoot eW a)) :=
  bad (pullRoot_only eW), (.int 0), { tape := [ok (.int 0), ok (.int 0), ok (ob 2)] }

/-- `XMLPullParser.close`: only flushes -/
theorem etXMLPullParser_close_wrong1 : Refuted (pullClose_only eW) (pullClose (swap "_._close_and_return_root()" "_.flush()" eW)) :=
  bad (pullClose_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `XMLPullParser.close`: without `_._close_and_return_root()`, as if it gave None or 0 -/
theorem etXMLPullParser_close_wrong2 : Refuted (pullClose_only eW) (pullClose (skip "_._close_and_return_root()" eW)) :=
  bad (pullClose_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `XMLPullParser.close`: does all of it twice -/
theorem etXMLPullParser_close_wrong3 : Refuted (pullClose_only eW) (fun a => again (pullClose eW a)) :=
  bad (pullClose_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `XMLPullParser.close`: no exception comes out -/
theorem etXMLPullParser_close_wrong4 : Refuted (pullClose_only eW) (fun a => mute () (pullClose eW a)) :=
  bad (pullClose_only eW), (.int 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `XMLPullParser.read_events`: gives the last event first -/
theorem etXMLPullParser_read_events_wrong1 : Refuted (readEvents_only eW fuel) (readEvents (swap "_.popleft()" "_.pop()" eW) fuel) :=
  bad (readEvents_only eW fuel), (tx ""), { tape := [ok (.at 1 [1]), { raise := some (errV "OSError" 1) }] }

/-- `XMLPullParser.read_events`: the opposite of what `isinstance(_, Exception)` says -/
theorem etXMLPullParser_read_events_wrong2 : Refuted (readEvents_only eW fuel) (readEvents (deny "isinstance(_, Exception)" eW) fuel) :=
  bad (readEvents_only eW fuel), (.int 0), { tape := [ok (ob 1), yes, ok (ob 2), no, ok (tx "x"), no] }

/-- `XMLPullParser.read_events`: without `_.popleft()`, as if it gave None or 0 -/
theorem etXMLPullParser_read_events_wrong3 : Refuted (readEvents_only eW fuel) (readEvents (skip "_.popleft()" eW) fuel) :=
  bad (readEvents_only eW fuel), (tx ""), { tape := [ok (.at 1 [1]), { raise := some (errV "OSError" 1) }] }

/-- `XMLPullParser.read_events`: does all of it twice -/
theorem etXMLPullParser_read_events_wrong4 : Refuted (readEvents_only eW fuel) (fun a => again (readEvents eW fuel a)) :=
  bad (readEvents_only eW fuel), (.int 0), { tape := [ok (.int 0)] }

/-- `XMLPullParser.flush`: closes the parser -/
theorem etXMLPullParser_flush_wrong1 : Refuted (pullFlush_only eW) (pullFlush (swap "_.flush()" "_.close()" eW)) :=
  bad (pullFlush_only eW), (.int 0), { tape := [ok (ob 0), ok none_, ok (.int 0)] }

/-- `XMLPullParser.flush`: without `_.flush()`, as if it gave None or 0 -/
theorem etXMLPullParser_flush_wrong2 : Refuted (pullFlush_only eW) (pullFlush (skip "_.flush()" eW)) :=
  bad (pullFlush_only eW), (.int 0), { tape := [ok (ob 0), ok none_, ok (.int 0)] }

/-- `XMLPullParser.flush`: does all of it twice -/
theorem etXMLPullParser_flush_wrong3 : Refuted (pullFlush_only eW) (fun a => again (pullFlush eW a)) :=
  bad (pullFlush_only eW), (.int 0), { tape := [ok (ob 0), ok none_, ok (.int 0)] }

/-- `XMLPullParser.flush`: another attribute than `_parser` -/
theorem etXMLPullParser_flush_wrong4 : Refuted (pullFlush_only eW) (pullFlush (swap "_parser" "_parser_" eW)) :=
  bad (pullFlush_only eW), (.int 0), { tape := [ok none_] }

/-- `XML`: drops the parser -/
theorem etXML_wrong1 : Refuted (parseText_only eW) (fun (t, _) => parseText eW (t, none)) :=
  bad (parseText_only eW), (.int 0, some (.at 1 [1])), { tape := [ok (.int 0), ok none_] }

/-- `XML`: each truth is taken for its opposite -/
theorem etXML_wrong2 : Refuted (parseText_only eW) (parseText (denyAll eW)) :=
  bad (parseText_only eW), (.int 0, some (.at 1 [1])), { tape := [ok (.int 0), ok none_] }

/-- `XML`: None in place of its value -/
theorem etXML_wrong3 : Refuted (parseText_only eW) (fun a => forget (parseText eW a)) :=
  bad (parseText_only eW), (.int 0, some (.at 1 [1])), { tape := [ok (.int 0), ok (ob 1)] }

/-- `XML`: without `TreeBuilder()`, as if it gave None or 0 -/
theorem etXML_wrong4 : Refuted (parseText_only eW) (parseText (skip "TreeBuilder()" eW)) :=
  bad (parseText_only eW), (.int 0, some (.int 0)), { tape := [{ raise := some (errV "KeyError" 1) }] }

/-- `XMLID`: looks for another attribute -/
theorem etXMLID_wrong1 : Refuted (parseIds_only eW fuel) (parseIds (text' "id" "ID" eW) fuel) :=
  bad (parseIds_only eW fuel), (tx "x", some (tx "x")), { tape := [ok (tx ""), ok none_, ok none_, ok (.at 1 [1]), ok (tx ""), { stop := false, o := (ob 5) }, ok none_, {}] }

/-- `XMLID`: each truth is taken for its opposite -/
theorem etXMLID_wrong2 : Refuted (parseIds_only eW fuel) (parseIds (denyAll eW) fuel) :=
  bad (parseIds_only eW fuel), (tx "", some (.int 0)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `XMLID`: None in place of its value -/
theorem etXMLID_wrong3 : Refuted (parseIds_only eW fuel) (fun a => forget (parseIds eW fuel a)) :=
  bad (parseIds_only eW fuel), (ob 1, some (.at 1 [1])), { tape := [ok none_, ok (.int 0), ok (ob 4), ok none_, ok none_, {}] }

/-- `XMLID`: without `_.feed(_)`, as if it gave None or 0 -/
theorem etXMLID_wrong4 : Refuted (parseIds_only eW fuel) (parseIds (skip "_.feed(_)" eW) fuel) :=
  bad (parseIds_only eW fuel), (.int 0, some (tx "x")), { tape := [{ raise := some (errV "KeyError" 1) }] }

/-- `fromstringlist`: feeds the sequence itself -/
theorem etfromstringlist_wrong1 : Refuted (parseList_only eW fuel) (parseText eW) :=
  bad (parseList_only eW fuel), (.int 0, some (.at 1 [1])), { tape := [ok none_, {}, ok (ob 0)] }

/-- `fromstringlist`: each truth is taken for its opposite -/
theorem etfromstringlist_wrong2 : Refuted (parseList_only eW fuel) (parseList (denyAll eW) fuel) :=
  bad (parseList_only eW fuel), (.int 0, some (.at 1 [1])), { tape := [ok none_, {}, ok (ob 0)] }

/-- `fromstringlist`: None in place of its value -/
theorem etfromstringlist_wrong3 : Refuted (parseList_only eW fuel) (fun a => forget (parseList eW fuel a)) :=
  bad (parseList_only eW fuel), (.int 0, some (.at 1 [1])), { tape := [ok none_, {}, ok (ob 0)] }

/-- `fromstringlist`: without `TreeBuilder()`, as if it gave None or 0 -/
theorem etfromstringlist_wrong4 : Refuted (parseList_only eW fuel) (parseList (skip "TreeBuilder()" eW) fuel) :=
  bad (parseList_only eW fuel), (.int 0, some (.int 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

end PyLean.TextLibs.Et
