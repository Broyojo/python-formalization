import PyLean.TextLibs.Tb.FramesSpec
import PyLean.TextLibs.Tb.CallsWrong

/-! Functions that the statements of FramesSpec.lean refute, in the world of Tape.lean. -/

namespace PyLean.TextLibs.Tb.Tp

open PyLean PyLean.CoreLibs.Cli

def yl (v : V) : M St Unit := do let _ ← op "yield" [v]
/-- An item with this object. -/
def ao (o : V) : Item := { o := o, stop := false }
def no : Item := { o := [0], stop := false }
def fa : FrameArgs V := { filename := ob 1, lineno := ob 2, name := ob 3 }

/-- `end_lineno` left None; the line not looked up; `line` not kept; locals ignored. -/
theorem frameInit_wrong : ¬Only (FrameInitSteps tW 9) (fun x => frameInit tW 9 x.1 { x.2 with endLineno := some (x.2.endLineno.getD [2, 0]) }) ∧
    ¬Only (FrameInitSteps tW 9) (fun x => frameInit tW 9 x.1 { x.2 with lookupLine := some [1, 0] }) ∧ ¬Only (FrameInitSteps tW 9) (fun x => frameInit tW 9 x.1 { x.2 with line := none }) ∧
    ¬Only (FrameInitSteps tW 9) (fun x => frameInit tW 9 x.1 { x.2 with locals := none }) :=
  ⟨wrong frameInit_only tW 9, (ob 0, fa), [], wrong frameInit_only tW 9, (ob 0, fa), [], wrong frameInit_only tW 9, (ob 0, { fa with line := some (ob 4) }), [], wrong frameInit_only tW 9, (ob 0, { fa with locals := some (ob 4) }), []⟩
/-- The locals are not compared; False for another type; a tuple is not compared. -/
theorem frameEq_wrong : ¬Only (FrameEqSteps tW) (fun x => do if (← tW.test "isinstance(_, FrameSummary)" [x.2]) = true then
        andX tW (eqAttr tW "filename" x.1 x.2) (andX tW (eqAttr tW "lineno" x.1 x.2) (eqAttr tW "name" x.1 x.2)) else frameEq tW x.1 x.2) ∧
    ¬Only (FrameEqSteps tW) (fun x => do let r ← frameEq tW x.1 x.2; return if r = [9, 4] then [1, 0] else r) ∧ ¬Only (FrameEqSteps tW) (fun x => do if (← tW.test "isinstance(_, FrameSummary)" [x.2]) = true then frameEq tW x.1 x.2 else return [9, 4]) :=
  ⟨wrong frameEq_only tW, (ob 1, ob 2), [it 1, it 2, it 3, it 4, it 5, it 6, it 7, it 8, it 9, it 1, it 2, it 3, it 4], wrong frameEq_only tW, (ob 1, ob 2), [], wrong frameEq_only tW, (ob 1, ob 2), [{}, it 1]⟩
def f5 : List Item := [it 1, it 2, it 3, it 4, it 5]
/-- A list in the place of the tuple; another order; without the line. -/
theorem frameGetitem_wrong : ¬Only (FrameGetitemSteps tW) (fun x => do tW.call "_[_]" [← fields tW tW.lst x.1, x.2]) ∧ ¬Only (FrameGetitemSteps tW) (fun x => do tW.call "_[_]" [tW.tup [← tW.attr "name" x.1, ← tW.attr "lineno" x.1, ← tW.attr "filename" x.1, ← tW.attr "line" x.1], x.2]) ∧
    ¬Only (FrameGetitemSteps tW) (fun x => do tW.call "_[_]" [tW.tup [← tW.attr "filename" x.1, ← tW.attr "lineno" x.1, ← tW.attr "name" x.1], x.2]) :=
  ⟨wrong frameGetitem_only tW, (ob 1, ob 7), f5, wrong frameGetitem_only tW, (ob 1, [2, 0]), f5, wrong frameGetitem_only tW, (ob 1, [2, 3]), f5⟩
theorem frameIter_wrong : ¬Only (FrameIterSteps tW) (fun x => do tW.call "iter(_)" [← fields tW tW.tup x]) ∧ ¬Only (FrameIterSteps tW) (fun x => do tW.call "iter(_)" [tW.lst [← tW.attr "filename" x, ← tW.attr "lineno" x, ← tW.attr "name" x]]) ∧ ¬Only (FrameIterSteps tW) (fun x => do tW.call "iter(_)" [x]) :=
  ⟨wrong frameIter_only tW, ob 1, f5, wrong frameIter_only tW, ob 1, f5, wrong frameIter_only tW, ob 1, f5⟩
/-- The texts in another order; without the name; nothing read. -/
theorem frameRepr_wrong : ¬Only (FrameReprSteps tW) (fun x => do return cs "<FrameSummary file " ++ (← tW.text (← tW.attr "filename" x)) ++ cs ", line " ++ (← tW.text (← tW.attr "lineno" x)) ++ cs " in " ++ (← tW.text (← tW.attr "name" x)) ++ cs ">") ∧
    ¬Only (FrameReprSteps tW) (fun x => do let _ ← frameRepr tW x; return cs "<FrameSummary>") ∧ ¬Only (FrameReprSteps tW) (fun _ => pure []) :=
  ⟨wrong frameRepr_only tW, ob 1, f5, wrong frameRepr_only tW, ob 1, f5, wrong frameRepr_only tW, ob 1, f5⟩
/-- `_lines` that are there are made again; only the first line; the code is never asked. -/
theorem setLines_wrong : ¬Only (SetLinesSteps tW 9) (fun x => do let _ ← tW.attr "lineno" x) ∧ ¬Only (SetLinesSteps tW 9) (fun x => do if (← linesMissing tW x) = true then tW.setattr "_lines" x (str [10])) ∧
    ¬Only (SetLinesSteps tW 9) (fun x => setLines tW 1 x) :=
  ⟨wrong setLines_only tW 9, ob 1, [it 1], wrong setLines_only tW 9, ob 1, [no, it 2, it 3, it 4, it 5, it 6, it 7, it 8, it 9], wrong setLines_only tW 9, ob 1, [no, it 2, it 3, it 4, it 5, it 6, it 7, it 8, it 9]⟩
/-- The lines are not looked up; the attribute of the dedented ones; the lines are read first. -/
theorem original_wrong : ¬Only (OriginalSteps tW) (fun x => tW.attr "_lines" x) ∧ ¬Only (OriginalSteps tW) (fun x => dedentedLines tW x) ∧ ¬Only (OriginalSteps tW) (fun x => do let l ← tW.attr "_lines" x; let _ ← tW.call "_._set_lines()" [x]; return l) :=
  ⟨wrong original_only tW, ob 1, f5, wrong original_only tW, ob 1, f5, wrong original_only tW, ob 1, f5⟩
/-- Dedented each time; not kept; as they are. -/
theorem dedented_wrong : ¬Only (DedentedSteps tW) (fun x => do let _ ← tW.call "_._set_lines()" [x]; tW.call "textwrap.dedent(_)" [← tW.attr "_lines" x]) ∧
    ¬Only (DedentedSteps tW) (fun x => do let _ ← tW.call "_._set_lines()" [x]; if (← attrNone tW "_lines_dedented" x) = true then tW.call "textwrap.dedent(_)" [← tW.attr "_lines" x] else tW.attr "_lines_dedented" x) ∧
    ¬Only (DedentedSteps tW) (fun x => originalLines tW x) :=
  ⟨wrong dedented_only tW, ob 1, f5, wrong dedented_only tW, ob 1, [it 1, no, it 3, it 4, it 5, it 6, it 7], wrong dedented_only tW, ob 1, f5⟩
/-- All the lines; not stripped; the empty text for no lines. -/
theorem line_wrong : ¬Only (LineSteps tW) (fun x => originalLines tW x) ∧ ¬Only (LineSteps tW) (fun x => do let _ ← tW.call "_._set_lines()" [x]; if (← attrNone tW "_lines" x) = true then return tW.none else item tW (← tW.call "_.partition(_)" [← tW.attr "_lines" x, tW.str [10]]) 0) ∧
    ¬Only (LineSteps tW) (fun x => do let r ← frameLine tW x; return if r = [0] then str [] else r) :=
  ⟨wrong line_only tW, ob 1, f5, wrong line_only tW, ob 1, f5, wrong line_only tW, ob 1, [it 1, no]⟩

/-- The first frame left out; the frame alone; the next frame is read before the generator stops at this one. -/
theorem walkStack_wrong : ¬Only (WalkStackSteps tW yl 9) (fun f => do walkStackGen tW 9 yl (← tW.attr "f_back" f)) ∧
    ¬Only (WalkStackSteps tW yl 9) (walkStackGen tW 9 fun v => yl (v.take 3)) ∧
    ¬Only (WalkStackSteps tW yl 9) (whileX (fun f => do if tW.isNone f = true then return .inr () else let l ← tW.attr "f_lineno" f; let b ← tW.attr "f_back" f; yl (tW.tup [f, l]); return .inl b) 9) :=
  ⟨wrong walkStack_only tW yl 9, ob 1, [it 1, it 2, no], wrong walkStack_only tW yl 9, ob 1, [it 1, it 2, no], wrong walkStack_only tW yl 9, ob 1, [it 1, it 2, no]⟩
theorem walkTb_wrong : ¬Only (WalkTbSteps tW yl 9) (walkStackGen tW 9 yl) ∧ ¬Only (WalkTbSteps tW yl 9) (walkTb tW 9 fun v => yl (v.take 3)) ∧ ¬Only (WalkTbSteps tW yl 9) (fun _ => pure ()) :=
  ⟨wrong walkTb_only tW yl 9, ob 1, [it 1, it 2, it 3, no], wrong walkTb_only tW yl 9, ob 1, [it 1, it 2, it 3, no], wrong walkTb_only tW yl 9, ob 1, []⟩
def pos4 (a : V) : Item := ao (seq 5 [a, [2, 2], [2, 3], [2, 4]])
/-- `tb_lineno` never used; always used; only line numbers. -/
theorem walkFull_wrong : ¬Only (WalkFullSteps tW yl 9) (whileX (fun tb => do if tW.isNone tb = true then return .inr () else
        let p ← tW.call "_get_code_position(_, _)" [← tW.attr "f_code" (← tW.attr "tb_frame" tb), ← tW.attr "tb_lasti" tb]; let _ ← item tW p 0; yl (tW.tup [← tW.attr "tb_frame" tb, p]); return .inl (← tW.attr "tb_next" tb)) 9) ∧
    ¬Only (WalkFullSteps tW yl 9) (walkFull tW 9 fun v => yl (v.take 3)) ∧ ¬Only (WalkFullSteps tW yl 9) (walkTb tW 9 yl) :=
  ⟨wrong walkFull_only tW yl 9, ob 1, [it 1, it 2, it 3, pos4 [0], it 5, it 6, it 7, no], wrong walkFull_only tW yl 9, ob 1, [it 1, it 2, it 3, pos4 [2, 1], it 5, it 6, no], wrong walkFull_only tW yl 9, ob 1, [it 1, it 2, it 3, pos4 [0], it 5, it 6, it 7, no]⟩
/-- No test for a negative index; the index itself; None for a negative one. -/
theorem position_wrong : ¬Only (PositionSteps tW) (fun x => do let g ← tW.call "_.co_positions()" [x.1]; tW.call "next(_)" [← tW.call "itertools.islice(_, _, _)" [g, ← tW.call "_ // _" [x.2, [2, 2]], [0]]]) ∧
    ¬Only (PositionSteps tW) (fun x => do if (← tW.test "_ < _" [x.2, [2, 0]]) = true then return seq 5 [[0], [0], [0], [0]] else let g ← tW.call "_.co_positions()" [x.1]; tW.call "next(_)" [← tW.call "itertools.islice(_, _, _)" [g, x.2, [0]]]) ∧
    ¬Only (PositionSteps tW) (fun x => do let r ← codePosition tW x.1 x.2; return if r = seq 5 [[0], [0], [0], [0]] then [0] else r) :=
  ⟨wrong position_only tW, (ob 1, ob 2), [it 1], wrong position_only tW, (ob 1, ob 2), [{}, it 1, it 2], wrong position_only tW, (ob 1, ob 2), [it 1]⟩

def ea : ExtractArgs V := { klass := ob 1, gen := ob 2 }
/-- `limit`, `capture_locals` not passed on; the lines not looked up by default. -/
theorem extract_wrong : ¬Only (ExtractSteps tW) (fun a => extract tW a.klass a.gen none a.lookup a.capture) ∧ ¬Only (ExtractSteps tW) (fun a => extract tW a.klass a.gen a.limit a.lookup none) ∧
    ¬Only (ExtractSteps tW) (fun a => extract tW a.klass a.gen a.limit (some (a.lookup.getD [1, 0])) a.capture) :=
  ⟨wrong extract_only tW, { ea with limit := some (ob 3) }, [], wrong extract_only tW, { ea with capture := some (ob 3) }, [], wrong extract_only tW, ea, []⟩
/-- A limit of `sys.tracebacklimit` for every limit; the file names not checked; the lines always looked up; the locals always taken. -/
theorem extractExt_wrong : ¬Only (ExtractExtSteps tW 9) (fun a => extractExt tW 9 a.klass a.gen none a.lookup a.capture) ∧
    ¬Only (ExtractExtSteps tW 9) (fun a => do let g ← cut tW false (← limitOf tW (a.limit.getD [0])) a.gen; let r ← tW.call "_()" [a.klass]; let i ← tW.call "iter(_)" [g]; forX tW (fun _ x => oneFrame tW [1, 0] r (ob 51) x) i 9 (); return r) ∧
    ¬Only (ExtractExtSteps tW 9) (fun a => extractExt tW 9 a.klass a.gen a.limit none a.capture) ∧ ¬Only (ExtractExtSteps tW 9) (fun a => extractExt tW 9 a.klass a.gen a.limit a.lookup (some [1, 1])) :=
  ⟨wrong extractExt_only tW 9, { ea with limit := some [2, 1] }, [], wrong extractExt_only tW 9, ea, [], wrong extractExt_only tW 9, { ea with lookup := some [1, 0] }, [],
    wrong extractExt_only tW 9, ea, [no, it 1, it 2, ao (seq 5 [ob 3, seq 5 [[2, 1], [0], [0], [0]]]), it 4, it 5, it 6, it 7, it 8, it 9, it 1, it 2]⟩
theorem extended_wrong : ¬Only (ExtendedSteps tW yl 9) (extendedGen tW 9 fun v => yl (v.take 3)) ∧ ¬Only (ExtendedSteps tW yl 9) (fun g => do let i ← tW.call "iter(_)" [g]; forX tW (fun _ x => yl x) i 9 ()) ∧ ¬Only (ExtendedSteps tW yl 9) (fun _ => pure ()) :=
  ⟨wrong extended_only tW yl 9, ob 1, [it 1, ao (seq 5 [ob 3, [2, 1]])], wrong extended_only tW yl 9, ob 1, [it 1, ao (seq 5 [ob 3, [2, 1]])], wrong extended_only tW yl 9, ob 1, []⟩
/-- All items kept as they are; only the first; the line of a tuple not kept. -/
theorem fromList_wrong : ¬Only (FromListSteps tW 9) (fun l => do let r ← tW.call "StackSummary()" []; let i ← tW.call "iter(_)" [l]; forX tW (fun _ x => do let _ ← tW.call "_.append(_)" [r, x]) i 9 (); return r) ∧ ¬Only (FromListSteps tW 9) (fromList tW 1) ∧
    ¬Only (FromListSteps tW 9) (fun l => do let r ← tW.call "StackSummary()" []; let i ← tW.call "iter(_)" [l]; forX tW (fun _ x => do let q ← tW.quad x; let _ ← tW.call "_.append(_)" [r, ← tW.call "FrameSummary(_, _, _, line=_)" [q.1, q.2.1, q.2.2.1, tW.none]]) i 9 (); return r) :=
  ⟨wrong fromList_only tW 9, ob 1, [it 1, it 2, ao (seq 5 [ob 3, ob 4, ob 5, ob 6])], wrong fromList_only tW 9, ob 1, [it 1, it 2, it 3, it 4, it 5], wrong fromList_only tW 9, ob 1, [it 1, it 2, ao (seq 5 [ob 3, ob 4, ob 5, ob 6]), {}]⟩
/-- Five times the same frame: 4 texts are written; none is left out; the text of a frame that is None is written. -/
def five : List Item := it 0 :: (it 1 :: it 1 :: [it 5, it 6, it 7]) ++ (List.replicate 4 [it 1, it 1, ({ o := ob 5 } : Item), { o := ob 6 }, { o := ob 7 }, { o := ob 7 }, { o := ob 7 }]).flatten
theorem stackFormat_wrong : ¬Only (StackFormatSteps tW 9) (fun a => do let i ← tW.call "iter(_)" [a.1]; let b ← forX tW (formatStep tW a.1 (a.2.getD [1, 0])) i 9 ⟨[], [0], [0], [0], 0⟩; return tW.lst b.out) ∧
    ¬Only (StackFormatSteps tW 9) (fun a => stackFormat tW 9 a.1 none) ∧ ¬Only (StackFormatSteps tW 9) (fun a => stackFormat tW 1 a.1 a.2) :=
  ⟨wrong stackFormat_only tW 9, (ob 1, none), it 0 :: (it 1 :: it 1 :: [it 5, it 6, it 7]) ++ (List.replicate 4 [it 1, it 1, it 5, { o := ob 0 }, it 6, { o := ob 0 }, it 7, { o := ob 0 }]).flatten,
    wrong stackFormat_only tW 9, (ob 1, some [1, 1]), [it 1, it 2], wrong stackFormat_only tW 9, (ob 1, none), [it 1, it 2]⟩

theorem ctxInit_wrong : ¬Only (CtxInitSteps tW) (fun _ => pure ()) ∧ ¬Only (CtxInitSteps tW) (fun x => do tW.setattr "seen" x (ob 51); tW.setattr "exception_group_depth" x [2, 1]; tW.setattr "need_close" x [1, 0]) ∧
    ¬Only (CtxInitSteps tW) (fun x => do tW.setattr "seen" x (ob 51); tW.setattr "exception_group_depth" x [2, 0]; tW.setattr "need_close" x [1, 1]) :=
  ⟨wrong ctxInit_only tW, ob 1, [], wrong ctxInit_only tW, ob 1, [], wrong ctxInit_only tW, ob 1, []⟩
/-- One space for each level; four; none. -/
theorem ctxIndent_wrong : ¬Only (CtxIndentSteps tW) (fun x => do tW.call "_ * _" [str [32], ← tW.attr "exception_group_depth" x]) ∧ ¬Only (CtxIndentSteps tW) (fun x => do tW.call "_ * _" [str [32], ← tW.call "_ * _" [[2, 4], ← tW.attr "exception_group_depth" x]]) ∧ ¬Only (CtxIndentSteps tW) (fun _ => pure (str [])) :=
  ⟨wrong ctxIndent_only tW, ob 1, [ao [2, 3]], wrong ctxIndent_only tW, ob 1, [ao [2, 3]], wrong ctxIndent_only tW, ob 1, [ao [2, 3]]⟩
/-- The margin given is ignored; no margin; nothing. -/
theorem emit_wrong : ¬Only (EmitSteps tW 9 yl) (fun a => ctxEmit tW 9 yl a.1 a.2.1 none) ∧ ¬Only (EmitSteps tW 9 yl) (fun a => ctxEmit tW 9 yl a.1 a.2.1 (some (str []))) ∧ ¬Only (EmitSteps tW 9 yl) (fun _ => pure ()) :=
  ⟨wrong emit_only tW 9 yl, (ob 1, ob 2, some (str [43])), [ao (str [32]), ao [2, 1], it 1, it 2], wrong emit_only tW 9 yl, (ob 1, ob 2, none), [ao (str [32]), ao [2, 1], it 1, it 2], wrong emit_only tW 9 yl, (ob 1, ob 2, none), []⟩
/-- Without the newline; only the first line; the indent only. -/
theorem note_wrong : ¬Only (NoteSteps tW 9 yl) (fun a => formatNote tW 9 (fun v => yl v.dropLast) a.1 a.2.1 a.2.2) ∧ ¬Only (NoteSteps tW 9 yl) (fun a => formatNote tW 1 yl a.1 a.2.1 a.2.2) ∧ ¬Only (NoteSteps tW 9 yl) (fun a => formatNote tW 9 yl a.1 (str []) a.2.2) :=
  ⟨wrong note_only tW 9 yl, (ob 1, str [32], ob 2), [it 1, it 2, it 3, it 4], wrong note_only tW 9 yl, (ob 1, str [32], ob 2), [it 1, it 2, it 3, it 4], wrong note_only tW 9 yl, (ob 1, str [32], ob 2), [it 1, it 2, it 3, it 4]⟩
/-- No warning; the text of the type; the warning points at this function. -/
theorem excType_wrong : ¬Only (ExcTypeSteps tW) (fun x => tW.attr "_exc_type" x) ∧ ¬Only (ExcTypeSteps tW) (fun x => excTypeStr tW x) ∧
    ¬Only (ExcTypeSteps tW) (fun x => do let _ ← tW.call "warnings.warn(_, DeprecationWarning, stacklevel=_)" [str (cs "Deprecated in 3.13. Use exc_type_str instead."), [2, 1]]; tW.attr "_exc_type" x) :=
  ⟨wrong excType_only tW, ob 1, [], wrong excType_only tW, ob 1, [], wrong excType_only tW, ob 1, []⟩
/-- Always with the module; never; the module that is no text is kept. -/
theorem excTypeStr_wrong : ¬Only (ExcTypeStrSteps tW) (fun x => do if (← tW.truth (← tW.attr "_have_exc_type" x)) = false then return [0] else tW.attr "exc_type_qualname" x) ∧ ¬Only (ExcTypeStrSteps tW) (fun x => tW.attr "exc_type_qualname" x) ∧
    ¬Only (ExcTypeStrSteps tW) (fun x => do if (← tW.truth (← tW.attr "_have_exc_type" x)) = false then return [0] else let q ← tW.attr "exc_type_qualname" x; let m ← tW.attr "exc_type_module" x; add tW (← add tW m (str [46])) q) :=
  ⟨wrong excTypeStr_only tW, ob 1, [ao [1, 1]], wrong excTypeStr_only tW, ob 1, [], wrong excTypeStr_only tW, ob 1, [ao [1, 1], ao (str [97]), ao (str [98])]⟩
theorem loadLines_wrong : ¬Only (LoadLinesSteps tW 9) (fun _ => pure ()) ∧ ¬Only (LoadLinesSteps tW 9) (loadLines tW 1) ∧ ¬Only (LoadLinesSteps tW 9) (fun x => do let _ ← tW.call "iter(_)" [← tW.attr "stack" x]) :=
  ⟨wrong loadLines_only tW 9, ob 1, [], wrong loadLines_only tW 9, ob 1, [it 1, it 2, it 3], wrong loadLines_only tW 9, ob 1, [it 1]⟩
/-- False for another type; identity; the texts compared. -/
theorem teEq_wrong : ¬Only (TeEqSteps tW) (fun x => do if (← tW.test "isinstance(_, TracebackException)" [x.2]) = true then eqAttr tW "__dict__" x.1 x.2 else return [1, 0]) ∧ ¬Only (TeEqSteps tW) (fun x => pure (tW.bool (tW.same x.1 x.2))) ∧
    ¬Only (TeEqSteps tW) (fun x => do if (← tW.test "isinstance(_, TracebackException)" [x.2]) = true then eqAttr tW "_str" x.1 x.2 else return [9, 4]) :=
  ⟨wrong teEq_only tW, (ob 1, ob 2), [], wrong teEq_only tW, (ob 1, ob 2), [], wrong teEq_only tW, (ob 1, ob 2), [it 1]⟩
theorem teStr_wrong : ¬Only (TeStrSteps tW) (fun _ => pure (str [])) ∧ ¬Only (TeStrSteps tW) (excTypeStr tW) ∧ ¬Only (TeStrSteps tW) (fun x => do return str (← tW.text (← tW.attr "_str" x))) :=
  ⟨wrong teStr_only tW, ob 1, [], wrong teStr_only tW, ob 1, [], wrong teStr_only tW, ob 1, [it 1]⟩
end PyLean.TextLibs.Tb.Tp
