import PyLean.TextLibs.Tb.CallsSpec
import PyLean.TextLibs.Tb.Tape

/-! Functions that the statements of CallsSpec.lean refute, in the world of Tape.lean: another order, another argument, another default, a step left out. -/

namespace PyLean.TextLibs.Tb.Tp

open PyLean PyLean.CoreLibs.Cli

/-- `f` is refuted by what it does with `a` on the tape `l`. -/
macro "wrong" h:term "," a:term "," l:term : term => `(Only.wrong $h $a (St.mk $l [] []) (by decide +kernel))

def imp : Item := { raise := some (.named "ImportError" "x") }
def val : Item := { raise := some (.valueError "x") }
def rt : Item := { raise := some (.named "RuntimeError" "x") }
def it (n : Int) : Item := { o := ob n, stop := false, b := true, t := [97] }

/-- ImportError goes out; every exception is taken; `force_color` and `force_no_color` exchanged. -/
theorem getTheme_wrong : ¬Only (GetThemeSteps tW (ob 9)) (fun a => tW.call "_colorize.get_theme(force_color=_, force_no_color=_)" [a.1.getD (tW.bool false), a.2.getD (tW.bool false)]) ∧
    ¬Only (GetThemeSteps tW (ob 9)) (fun a => tryX (tW.call "_colorize.get_theme(force_color=_, force_no_color=_)" [a.1.getD (tW.bool false), a.2.getD (tW.bool false)]) fun _ => some (pure (ob 9))) ∧
    ¬Only (GetThemeSteps tW (ob 9)) (fun a => safeGetTheme tW (ob 9) a.2 a.1) :=
  ⟨wrong getTheme_only tW (ob 9), (none, none), [imp], wrong getTheme_only tW (ob 9), (none, none), [val], wrong getTheme_only tW (ob 9), (some (ob 1), none), []⟩
/-- True for a missing `_colorize`; every exception taken; `file` left out. -/
theorem canColorize_wrong : ¬Only (CanColorizeSteps tW) (fun f => tryX (tW.call "_colorize.can_colorize(file=_)" [f.getD tW.none]) fun e => if tW.isExc "ImportError" e = true then some (pure (tW.bool true)) else none) ∧
    ¬Only (CanColorizeSteps tW) (fun f => tryX (tW.call "_colorize.can_colorize(file=_)" [f.getD tW.none]) fun _ => some (pure (tW.bool false))) ∧
    ¬Only (CanColorizeSteps tW) (fun _ => safeCanColorize tW none) :=
  ⟨wrong canColorize_only tW, none, [imp], wrong canColorize_only tW, none, [val], wrong canColorize_only tW, some (ob 1), []⟩
/-- `sys.stderr` always; nothing printed; all items asked for but only the first printed. -/
theorem printList_wrong : ¬Only (PrintListSteps tW 9) (fun a => printList tW 9 a.1 none) ∧
    ¬Only (PrintListSteps tW 9) (fun a => do let x ← tW.call "StackSummary.from_list(_)" [a.1]; let _ ← tW.call "_.format()" [x]) ∧
    ¬Only (PrintListSteps tW 9) (fun a => do let f ← (if tW.isNone (a.2.getD tW.none) = true then tW.call "sys.stderr" [] else pure (a.2.getD tW.none) : M St V); let x ← tW.call "StackSummary.from_list(_)" [a.1]; let x ← tW.call "_.format()" [x]; printAll tW 1 x f) :=
  ⟨wrong printList_only tW 9, (ob 1, some (ob 2)), [], wrong printList_only tW 9, (ob 1, some (ob 2)), [], wrong printList_only tW 9, (ob 1, none), [it 1, it 2, it 3, it 4, it 5, it 6, it 7]⟩
/-- The items themselves; the list that was made and not its lines; the argument asked for its lines. -/
theorem formatList_wrong : ¬Only (FormatListSteps tW) (fun l => pure l) ∧ ¬Only (FormatListSteps tW) (fun l => tW.call "StackSummary.from_list(_)" [l]) ∧ ¬Only (FormatListSteps tW) (fun l => tW.call "_.format()" [l]) :=
  ⟨wrong formatList_only tW, ob 1, [], wrong formatList_only tW, ob 1, [], wrong formatList_only tW, ob 1, []⟩
/-- `limit` or `file` left out; nothing printed. -/
theorem printTb_wrong : ¬Only (PrintTbSteps tW) (fun a => printTb tW a.1 none a.2.2) ∧ ¬Only (PrintTbSteps tW) (fun a => printTb tW a.1 a.2.1 none) ∧
    ¬Only (PrintTbSteps tW) (fun a => do let _ ← tW.call "extract_tb(_, limit=_)" [a.1, a.2.1.getD tW.none]) :=
  ⟨wrong printTb_only tW, (ob 1, some (ob 2), some (ob 3)), [], wrong printTb_only tW, (ob 1, some (ob 2), some (ob 3)), [], wrong printTb_only tW, (ob 1, some (ob 2), some (ob 3)), []⟩
theorem formatTb_wrong : ¬Only (FormatTbSteps tW) (fun a => formatTb tW a.1 none) ∧ ¬Only (FormatTbSteps tW) (fun a => tW.call "extract_tb(_, limit=_)" [a.1, a.2.getD tW.none]) ∧ ¬Only (FormatTbSteps tW) (fun a => formatList tW a.1) :=
  ⟨wrong formatTb_only tW, (ob 1, some (ob 2)), [], wrong formatTb_only tW, (ob 1, some (ob 2)), [], wrong formatTb_only tW, (ob 1, some (ob 2)), []⟩
theorem extractTb_wrong : ¬Only (ExtractTbSteps tW) (fun a => extractTb tW a.1 none) ∧ ¬Only (ExtractTbSteps tW) (fun a => tW.call "StackSummary._extract_from_extended_frame_gen(_, limit=_)" [a.1, a.2.getD tW.none]) ∧
    ¬Only (ExtractTbSteps tW) (fun a => tW.call "_walk_tb_with_full_positions(_)" [a.1]) :=
  ⟨wrong extractTb_only tW, (ob 1, some (ob 2)), [], wrong extractTb_only tW, (ob 1, some (ob 2)), [], wrong extractTb_only tW, (ob 1, some (ob 2)), []⟩
/-- No refusal of one without the other; None is no exception; the traceback left out. -/
theorem parse_wrong : ¬Only (ParseSteps tW) (fun a => pure (a.2.1, a.2.2)) ∧ ¬Only (ParseSteps tW) (fun a => if tW.isNone a.1 = true then raise (.typeError "Exception expected for value, NoneType found") else parseValueTb tW a.1 a.2.1 a.2.2) ∧
    ¬Only (ParseSteps tW) (fun a => do let p ← parseValueTb tW a.1 a.2.1 a.2.2; pure (p.1, tW.none)) :=
  ⟨wrong parse_only tW, (ob 1, ob 2, [9, 3]), [], wrong parse_only tW, ([0], [9, 3], [9, 3]), [], wrong parse_only tW, (ob 1, ob 2, ob 3), []⟩
def pairI : Item := { o := seq 5 [ob 1, ob 2] }
/-- `chain` is not passed on; `limit` is not passed on; the exception itself in the place of `value`. -/
theorem printException_wrong : ¬Only (PrintExceptionSteps tW) (fun a => printException tW a.exc a.value a.tb a.limit a.file none a.colorize) ∧
    ¬Only (PrintExceptionSteps tW) (fun a => printException tW a.exc a.value a.tb none a.file a.chain a.colorize) ∧ ¬Only (PrintExceptionSteps tW) (fun a => printException tW a.exc (some a.exc) a.tb a.limit a.file a.chain a.colorize) :=
  ⟨wrong printException_only tW, { exc := ob 1, chain := some (ob 5) }, [pairI], wrong printException_only tW, { exc := ob 1, limit := some (ob 5) }, [pairI], wrong printException_only tW, { exc := ob 1 }, []⟩
theorem formatException_wrong : ¬Only (FormatExceptionSteps tW) (fun a => formatException tW a.exc a.value a.tb a.limit none a.colorize) ∧
    ¬Only (FormatExceptionSteps tW) (fun a => formatException tW a.exc a.value a.tb none a.chain a.colorize) ∧ ¬Only (FormatExceptionSteps tW) (fun a => formatException tW a.exc a.value a.tb a.limit a.chain (some (tW.bool true))) :=
  ⟨wrong formatException_only tW, { exc := ob 1, chain := some (ob 5) }, [pairI], wrong formatException_only tW, { exc := ob 1, limit := some (ob 5) }, [pairI], wrong formatException_only tW, { exc := ob 1 }, [pairI]⟩
/-- `sys.stderr` even if it is None; no limit; no colors. -/
theorem bltin_wrong : ¬Only (BltinSteps tW) (fun a => do let f ← tW.call "sys.stderr" []; let c ← tW.call "_safe_can_colorize(file=_)" [f]; tW.call "print_exception(_, limit=_, file=_, colorize=_)" [a.1, tW.builtinLimit, f, c]) ∧
    ¬Only (BltinSteps tW) (fun a => do let c ← tW.call "_safe_can_colorize(file=_)" [a.2.getD tW.none]; tW.call "print_exception(_, limit=_, file=_, colorize=_)" [a.1, tW.none, a.2.getD tW.none, c]) ∧
    ¬Only (BltinSteps tW) (fun a => tW.call "print_exception(_, limit=_, file=_, colorize=_)" [a.1, tW.builtinLimit, a.2.getD tW.none, tW.bool false]) :=
  ⟨wrong bltin_only tW, (ob 1, none), [], wrong bltin_only tW, (ob 1, some (ob 2)), [], wrong bltin_only tW, (ob 1, some (ob 2)), []⟩
/-- `value` is not looked at; `show_group` is not passed on; it is True if it is not given. -/
theorem formatOnly_wrong : ¬Only (FormatOnlySteps tW) (fun a => formatExceptionOnly tW a.1 none a.2.2.1 a.2.2.2) ∧ ¬Only (FormatOnlySteps tW) (fun a => formatExceptionOnly tW a.1 a.2.1 none a.2.2.2) ∧
    ¬Only (FormatOnlySteps tW) (fun a => formatExceptionOnly tW a.1 a.2.1 (some (a.2.2.1.getD (tW.bool true))) a.2.2.2) :=
  ⟨wrong formatOnly_only tW, (ob 1, some (ob 2), none, none), [], wrong formatOnly_only tW, (ob 1, none, some (ob 2), none), [], wrong formatOnly_only tW, (ob 1, none, none, none), []⟩
/-- `str` always; the exception goes out; the text without `what`. -/
theorem safeString_wrong : ¬Only (SafeStringSteps tW [9, 1]) (fun a => safeString tW [9, 1] a.1 a.2.1 none) ∧ ¬Only (SafeStringSteps tW [9, 1]) (fun a => tW.call "_(_)" [a.2.2.getD [9, 1], a.1]) ∧
    ¬Only (SafeStringSteps tW [9, 1]) (fun a => safeString tW [9, 1] a.1 [] a.2.2) :=
  ⟨wrong safeString_only tW [9, 1], (ob 1, [97], some (ob 2)), [], wrong safeString_only tW [9, 1], (ob 1, [97], none), [val], wrong safeString_only tW [9, 1], (ob 1, [97], none), [val]⟩
def th : List Item := [{ o := str [98] }, it 2, it 3, { o := str [1] }, { o := str [2] }, { o := str [3] }, { o := str [4] }, { o := str [5] }]
/-- Without the newline; the message also if it is empty; colors always. -/
theorem finalLine_wrong : ¬Only (FinalLineSteps tW) (fun a => formatFinalExcLine tW a.1 a.2.1 (some (tW.bool false)) a.2.2.2) ∧ ¬Only (FinalLineSteps tW) (fun a => formatFinalExcLine tW a.1 (ob 1) a.2.2.1 a.2.2.2) ∧
    ¬Only (FinalLineSteps tW) (fun a => formatFinalExcLine tW a.1 a.2.1 a.2.2.1 (some (tW.bool true))) :=
  ⟨wrong finalLine_only tW, (str [97], ob 1, none, none), th, wrong finalLine_only tW, (str [97], [0], none, none), th, wrong finalLine_only tW, (str [97], ob 1, none, none), th⟩
theorem printExc_wrong : ¬Only (PrintExcSteps tW) (fun a => printExc tW none a.2.1 a.2.2.1 a.2.2.2) ∧ ¬Only (PrintExcSteps tW) (fun a => printExc tW a.1 none a.2.2.1 a.2.2.2) ∧ ¬Only (PrintExcSteps tW) (fun a => printExc tW a.1 a.2.1 a.2.2.1 (ob 0)) :=
  ⟨wrong printExc_only tW, (some (ob 1), some (ob 2), none, ob 3), [], wrong printExc_only tW, (some (ob 1), some (ob 2), none, ob 3), [], wrong printExc_only tW, (some (ob 1), some (ob 2), none, ob 3), []⟩
theorem formatExc_wrong : ¬Only (FormatExcSteps tW) (fun a => formatExc tW none a.2) ∧ ¬Only (FormatExcSteps tW) (fun a => formatExc tW a.1 none) ∧
    ¬Only (FormatExcSteps tW) (fun a => do let e ← tW.call "sys.exception()" []; tW.call "format_exception(_, limit=_, chain=_)" [e, a.1.getD tW.none, a.2.getD (tW.bool true)]) :=
  ⟨wrong formatExc_only tW, (some (ob 1), some (ob 2)), [], wrong formatExc_only tW, (some (ob 1), some (ob 2)), [], wrong formatExc_only tW, (none, none), [it 1, { o := seq 6 [str [97], str [98]] }]⟩
/-- Only `last_exc` is known; the older names first; no refusal. -/
theorem printLast_wrong : ¬Only (PrintLastSteps tW) (fun a => do let e ← tW.call "sys.last_exc" []; let _ ← tW.call "print_exception(_, limit=_, file=_, chain=_)" [e, a.1.getD tW.none, a.2.1.getD tW.none, a.2.2.getD (tW.bool true)]) ∧
    ¬Only (PrintLastSteps tW) (fun a => printLast tW a.1 a.2.1 none) ∧ ¬Only (PrintLastSteps tW) (fun _ => pure ()) :=
  ⟨wrong printLast_only tW, (none, none, none), [], wrong printLast_only tW, (none, none, some (ob 1)), [it 1, it 2], wrong printLast_only tW, (none, none, none), []⟩
/-- The frame of `print_stack` itself; `limit`, `file` left out. -/
theorem printStack_wrong : ¬Only (PrintStackSteps tW) (fun a => do let f ← tW.call "sys._getframe()" []; printStack tW (some f) a.2.1 a.2.2) ∧ ¬Only (PrintStackSteps tW) (fun a => printStack tW a.1 none a.2.2) ∧ ¬Only (PrintStackSteps tW) (fun a => printStack tW a.1 a.2.1 none) :=
  ⟨wrong printStack_only tW, (none, none, none), [it 1, it 2], wrong printStack_only tW, (some (ob 1), some (ob 2), some (ob 3)), [], wrong printStack_only tW, (some (ob 1), some (ob 2), some (ob 3)), []⟩
theorem formatStack_wrong : ¬Only (FormatStackSteps tW) (fun a => do let f ← tW.call "sys._getframe()" []; formatStack tW (some f) a.2) ∧ ¬Only (FormatStackSteps tW) (fun a => formatStack tW a.1 none) ∧
    ¬Only (FormatStackSteps tW) (fun a => extractStack tW a.1 a.2) :=
  ⟨wrong formatStack_only tW, (none, none), [it 1, it 2], wrong formatStack_only tW, (some (ob 1), some (ob 2)), [], wrong formatStack_only tW, (some (ob 1), some (ob 2)), []⟩
/-- Not turned round; `limit` left out; the frame of `extract_stack` itself. -/
theorem extractStack_wrong : ¬Only (ExtractStackSteps tW) (fun a => do let g ← tW.call "walk_stack(_)" [a.1.getD tW.none]; tW.call "StackSummary.extract(_, limit=_)" [g, a.2.getD tW.none]) ∧
    ¬Only (ExtractStackSteps tW) (fun a => extractStack tW a.1 none) ∧ ¬Only (ExtractStackSteps tW) (fun a => do let f ← tW.call "sys._getframe()" []; extractStack tW (some f) a.2) :=
  ⟨wrong extractStack_only tW, (some (ob 1), none), [], wrong extractStack_only tW, (some (ob 1), some (ob 2)), [], wrong extractStack_only tW, (none, none), [it 1, it 2]⟩
/-- The RuntimeError goes out; only the first entry; the loop ends at the first RuntimeError. -/
theorem clear_wrong : ¬Only (ClearSteps tW 9) (whileX (fun tb => do
      if tW.isNone tb = true then return .inr () else let _ ← tW.call "_.clear()" [← tW.attr "tb_frame" tb]; return .inl (← tW.attr "tb_next" tb)) 9) ∧
    ¬Only (ClearSteps tW 9) (fun tb => do let _ ← tW.call "_.clear()" [← tW.attr "tb_frame" tb]) ∧
    ¬Only (ClearSteps tW 9) (fun tb => tryX (clearFrames tW 9 tb) fun e => if tW.isExc "ValueError" e = true then some (pure ()) else none) :=
  ⟨wrong clear_only tW 9, ob 1, [it 1, rt], wrong clear_only tW 9, ob 1, [], wrong clear_only tW 9, ob 1, [it 1, val]⟩
theorem fromException_wrong : ¬Only (FromExceptionSteps tW) (fun a => fromException tW a.1 a.2.1 [] a.2.2.2) ∧ ¬Only (FromExceptionSteps tW) (fun a => fromException tW a.1 a.2.1 a.2.2.1 (ob 0)) ∧
    ¬Only (FromExceptionSteps tW) (fun a => tW.call "_(_, _, _, *_, **_)" ([a.1, tW.typ a.2.1, a.2.1, tW.none] ++ a.2.2.1 ++ [a.2.2.2])) :=
  ⟨wrong fromException_only tW, (ob 1, ob 2, [ob 3], ob 4), [], wrong fromException_only tW, (ob 1, ob 2, [ob 3], ob 4), [], wrong fromException_only tW, (ob 1, ob 2, [ob 3], ob 4), []⟩
theorem tePrint_wrong : ¬Only (TePrintSteps tW 9) (fun a => tePrint tW 9 a.1 none a.2.2.1 a.2.2.2) ∧ ¬Only (TePrintSteps tW 9) (fun a => tePrint tW 9 a.1 a.2.1 none a.2.2.2) ∧ ¬Only (TePrintSteps tW 9) (fun a => tePrint tW 9 a.1 a.2.1 a.2.2.1 none) :=
  ⟨wrong tePrint_only tW 9, (ob 1, some (ob 2), some (ob 3), some (ob 4)), [], wrong tePrint_only tW 9, (ob 1, some (ob 2), some (ob 3), some (ob 4)), [], wrong tePrint_only tW 9, (ob 1, some (ob 2), some (ob 3), some (ob 4)), []⟩
end PyLean.TextLibs.Tb.Tp
