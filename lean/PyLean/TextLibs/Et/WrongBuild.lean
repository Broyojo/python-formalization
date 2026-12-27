import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `TreeBuilder.__init__`: takes `insert_comments` for `insert_pis` too -/
theorem etTreeBuilder___init___wrong1 : Refuted (buildInit_only eW) (fun (a, (x : BuildArgs V)) => buildInit eW (a, { x with pis := x.comments })) :=
  bad (buildInit_only eW), (none_, ⟨some (ob 5), some (.int 0), some (.at 1 [1]), some (ob 3), none⟩), { tape := [ok (.int 0), ok (tx ""), ok (.int 0), ok (ob 3), ok (.at 1 [1]), ok (ob 3), ok (ob 1), ok (ob 5), ok (.int 0), ok (ob 5), ok none_, ok none_] }

/-- `TreeBuilder.__init__`: without `[]`, as if it gave None or 0 -/
theorem etTreeBuilder___init___wrong2 : Refuted (buildInit_only eW) (buildInit (skip "[]" eW)) :=
  bad (buildInit_only eW), (.int 0, ⟨none, some none_, some (ob 3), some (.at 1 [1]), some (ob 1)⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `TreeBuilder.__init__`: does all of it twice -/
theorem etTreeBuilder___init___wrong3 : Refuted (buildInit_only eW) (fun a => again (buildInit eW a)) :=
  bad (buildInit_only eW), (ob 5, ⟨some (.int 0), some (ob 5), some (tx "x"), some (.int 0), some (.int 0)⟩), { tape := [ok none_, ok (.at 1 [1]), ok (tx ""), ok (.int 0), ok (ob 0), ok (.int 0), ok (.at 1 [1]), ok (tx ""), ok (tx "x"), ok (.at 1 [1]), ok (ob 4), ok none_] }

/-- `TreeBuilder.__init__`: no exception comes out -/
theorem etTreeBuilder___init___wrong4 : Refuted (buildInit_only eW) (fun a => mute () (buildInit eW a)) :=
  bad (buildInit_only eW), (.int 0, ⟨none, some none_, some (ob 3), some (.at 1 [1]), some (ob 1)⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `TreeBuilder.close`: does not look for open elements -/
theorem etTreeBuilder_close_wrong1 : Refuted (buildClose_only eW) (closeLax eW) :=
  bad (buildClose_only eW), (.int 0), { tape := [ok (.int 0), is 1] }

/-- `TreeBuilder.close`: None in place of its value -/
theorem etTreeBuilder_close_wrong2 : Refuted (buildClose_only eW) (fun a => forget (buildClose eW a)) :=
  bad (buildClose_only eW), (.int 0), { tape := [ok (.int 0), is 0, ok (ob 1), ok (ob 2)] }

/-- `TreeBuilder.close`: without `len(_)`, as if it gave None or 0 -/
theorem etTreeBuilder_close_wrong3 : Refuted (buildClose_only eW) (buildClose (skip "len(_)" eW)) :=
  bad (buildClose_only eW), (.int 0), { tape := [ok (.int 0), is 1] }

/-- `TreeBuilder.close`: does all of it twice -/
theorem etTreeBuilder_close_wrong4 : Refuted (buildClose_only eW) (fun a => again (buildClose eW a)) :=
  bad (buildClose_only eW), (.int 0), { tape := [ok (.int 0), is 0, ok (ob 1), ok (ob 2)] }

/-- `TreeBuilder._flush`: puts a tail into the text -/
theorem etTreeBuilder__flush_wrong1 : Refuted (buildFlush_only eW) (buildFlush (swap "tail" "text" eW)) :=
  bad (buildFlush_only eW), (ob 3), { tape := [ok (.at 1 [1]), ok (ob 4), ok none_, ok (.at 1 [1]), ok (.at 1 [1]), ok none_, ok (ob 4)] }

/-- `TreeBuilder._flush`: each truth is taken for its opposite -/
theorem etTreeBuilder__flush_wrong2 : Refuted (buildFlush_only eW) (buildFlush (denyAll eW)) :=
  bad (buildFlush_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `TreeBuilder._flush`: without `_.join(_)`, as if it gave None or 0 -/
theorem etTreeBuilder__flush_wrong3 : Refuted (buildFlush_only eW) (buildFlush (skip "_.join(_)" eW)) :=
  bad (buildFlush_only eW), (.int 0), { tape := [ok (ob 0), yes, ok (ob 1), ok (tx ""), { raise := some (errV "OSError" 0) }] }

/-- `TreeBuilder._flush`: does all of it twice -/
theorem etTreeBuilder__flush_wrong4 : Refuted (buildFlush_only eW) (fun a => again (buildFlush eW a)) :=
  bad (buildFlush_only eW), (.int 0), { tape := [ok (.int 0)] }

/-- `TreeBuilder.data`: adds the characters one by one -/
theorem etTreeBuilder_data_wrong1 : Refuted (buildData_only eW) (buildData (swap "_.append(_)" "_.extend(_)" eW)) :=
  bad (buildData_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `TreeBuilder.data`: without `_.append(_)`, as if it gave None or 0 -/
theorem etTreeBuilder_data_wrong2 : Refuted (buildData_only eW) (buildData (skip "_.append(_)" eW)) :=
  bad (buildData_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `TreeBuilder.data`: does all of it twice -/
theorem etTreeBuilder_data_wrong3 : Refuted (buildData_only eW) (fun a => again (buildData eW a)) :=
  bad (buildData_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `TreeBuilder.data`: another attribute than `_data` -/
theorem etTreeBuilder_data_wrong4 : Refuted (buildData_only eW) (buildData (swap "_data" "_data_" eW)) :=
  bad (buildData_only eW), (.int 0, .int 0), { tape := [ok none_, ok (.int 0)] }

/-- `TreeBuilder.start`: sets no root -/
theorem etTreeBuilder_start_wrong1 : Refuted (buildStart_only eW) (buildStart (skip "_root" eW)) :=
  bad (buildStart_only eW), (ob 3, tx "", ob 0), { tape := [ok (ob 3), ok (ob 5), ok (.int 0), ok none_, ok none_, ok (.int 0), ok (ob 4), ok (.int 0), ok (ob 3)] }

/-- `TreeBuilder.start`: each truth is taken for its opposite -/
theorem etTreeBuilder_start_wrong2 : Refuted (buildStart_only eW) (buildStart (denyAll eW)) :=
  bad (buildStart_only eW), (ob 2, ob 4, ob 2), { tape := [ok (.int 0), ok (ob 1), ok (.int 0), ok (.int 0), { raise := some (errV "OSError" 0) }] }

/-- `TreeBuilder.start`: None in place of its value -/
theorem etTreeBuilder_start_wrong3 : Refuted (buildStart_only eW) (fun a => forget (buildStart eW a)) :=
  bad (buildStart_only eW), (none_, .int 0, ob 0), { tape := [ok (.at 1 [1]), ok (.int 0), ok none_, ok (.int 0), ok (ob 2), ok (ob 3), ok (tx ""), ok (.int 0)] }

/-- `TreeBuilder.start`: without `_._flush()`, as if it gave None or 0 -/
theorem etTreeBuilder_start_wrong4 : Refuted (buildStart_only eW) (buildStart (skip "_._flush()" eW)) :=
  bad (buildStart_only eW), (ob 5, .int 0, none_), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `TreeBuilder.end`: does not see a wrong end tag -/
theorem etTreeBuilder_end_wrong1 : Refuted (buildEnd_only eW) (buildEnd (sure "_ == _" eW)) :=
  bad (buildEnd_only eW), (ob 2, .int 0), { tape := [ok (ob 0), ok (.int 0), ok (ob 3), ok (tx ""), ok (ob 0), ok (ob 0), no, ok (ob 2), ok (tx "")] }

/-- `TreeBuilder.end`: the opposite of what `_ == _` says -/
theorem etTreeBuilder_end_wrong2 : Refuted (buildEnd_only eW) (buildEnd (deny "_ == _" eW)) :=
  bad (buildEnd_only eW), (.int 0, ob 1), { tape := [ok none_, ok (ob 0), ok (.int 0), ok (tx "x"), ok (.int 0), ok (.int 0), yes, ok (.int 0), ok none_] }

/-- `TreeBuilder.end`: None in place of its value -/
theorem etTreeBuilder_end_wrong3 : Refuted (buildEnd_only eW) (fun a => forget (buildEnd eW a)) :=
  bad (buildEnd_only eW), (ob 3, none_), { tape := [ok none_, ok none_, ok (ob 3), ok (.at 1 [1]), ok (ob 1), ok (.int 0), yes, ok (.int 0), ok (.int 0)] }

/-- `TreeBuilder.end`: without `_._flush()`, as if it gave None or 0 -/
theorem etTreeBuilder_end_wrong4 : Refuted (buildEnd_only eW) (buildEnd (skip "_._flush()" eW)) :=
  bad (buildEnd_only eW), (tx "", .int 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `TreeBuilder.comment`: takes the factory of processing instructions -/
theorem etTreeBuilder_comment_wrong1 : Refuted (buildComment_only eW) (buildComment (swap "_comment_factory" "_pi_factory" eW)) :=
  bad (buildComment_only eW), (.int 0, tx ""), { tape := [ok (ob 0), ok (.int 0), ok (.int 0)] }

/-- `TreeBuilder.comment`: None in place of its value -/
theorem etTreeBuilder_comment_wrong2 : Refuted (buildComment_only eW) (fun a => forget (buildComment eW a)) :=
  bad (buildComment_only eW), (.int 0, tx ""), { tape := [ok (ob 0), ok (.int 0), ok (.int 0)] }

/-- `TreeBuilder.comment`: without `_._handle_single(_, _, _)`, as if it gave None or 0 -/
theorem etTreeBuilder_comment_wrong3 : Refuted (buildComment_only eW) (buildComment (skip "_._handle_single(_, _, _)" eW)) :=
  bad (buildComment_only eW), (.int 0, tx ""), { tape := [ok (ob 0), ok (.int 0), ok (.int 0)] }

/-- `TreeBuilder.comment`: does all of it twice -/
theorem etTreeBuilder_comment_wrong4 : Refuted (buildComment_only eW) (fun a => again (buildComment eW a)) :=
  bad (buildComment_only eW), (.int 0, tx ""), { tape := [ok (ob 0), ok (.int 0), ok (.int 0)] }

/-- `TreeBuilder.pi`: drops the text -/
theorem etTreeBuilder_pi_wrong1 : Refuted (buildPi_only eW) (fun (a, t, _) => buildPi eW (a, t, none)) :=
  bad (buildPi_only eW), (.int 0, ob 3, some (.int 0)), { tape := [ok (.int 0), ok (ob 4), ok (ob 3)] }

/-- `TreeBuilder.pi`: None in place of its value -/
theorem etTreeBuilder_pi_wrong2 : Refuted (buildPi_only eW) (fun a => forget (buildPi eW a)) :=
  bad (buildPi_only eW), (.int 0, ob 3, some (.int 0)), { tape := [ok (.int 0), ok (ob 4), ok (ob 3)] }

/-- `TreeBuilder.pi`: without `_._handle_single(_, _, _, _)`, as if it gave None or 0 -/
theorem etTreeBuilder_pi_wrong3 : Refuted (buildPi_only eW) (buildPi (skip "_._handle_single(_, _, _, _)" eW)) :=
  bad (buildPi_only eW), (.int 0, ob 3, some (.int 0)), { tape := [ok (.int 0), ok (ob 4), ok (ob 3)] }

/-- `TreeBuilder.pi`: does all of it twice -/
theorem etTreeBuilder_pi_wrong4 : Refuted (buildPi_only eW) (fun a => again (buildPi eW a)) :=
  bad (buildPi_only eW), (.int 0, ob 3, some (.int 0)), { tape := [ok (.int 0), ok (ob 4), ok (ob 3)] }

/-- `TreeBuilder._handle_single`: puts the node into the tree in each case -/
theorem etTreeBuilder__handle_single_wrong1 : Refuted (handleSingle_only eW) (handleSingle (allTrue eW)) :=
  bad (handleSingle_only eW), (none_, .int 0, .int 0, .int 0), { tape := [ok (ob 2)] }

/-- `TreeBuilder._handle_single`: each truth is taken for its opposite -/
theorem etTreeBuilder__handle_single_wrong2 : Refuted (handleSingle_only eW) (handleSingle (denyAll eW)) :=
  bad (handleSingle_only eW), (none_, .int 0, .int 0, .int 0), { tape := [ok (ob 2)] }

/-- `TreeBuilder._handle_single`: None in place of its value -/
theorem etTreeBuilder__handle_single_wrong3 : Refuted (handleSingle_only eW) (fun a => forget (handleSingle eW a)) :=
  bad (handleSingle_only eW), (none_, .int 0, .int 0, .int 0), { tape := [ok (ob 2)] }

/-- `TreeBuilder._handle_single`: without `_(*_)`, as if it gave None or 0 -/
theorem etTreeBuilder__handle_single_wrong4 : Refuted (handleSingle_only eW) (handleSingle (skip "_(*_)" eW)) :=
  bad (handleSingle_only eW), (none_, .int 0, .int 0, .int 0), { tape := [ok (ob 2)] }

end PyLean.TextLibs.Et
