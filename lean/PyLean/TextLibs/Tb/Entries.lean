import PyLean.Registry
import PyLean.TextLibs.Tb.CallsWrong
import PyLean.TextLibs.Tb.Lev
import PyLean.TextLibs.Tb.FramesLaw
import PyLean.TextLibs.Tb.FramesWrong
import PyLean.TextLibs.Tb.SuggestLaw
import PyLean.TextLibs.Tb.SuggestWrong
import PyLean.TextLibs.Tb.Syntax
import PyLean.TextLibs.Tb.FormatWrong
import PyLean.TextLibs.Tb.ChainLaw

/-! Registry entries of Lib/traceback.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli
namespace Tb

def Consts : Prop := (∀ (O : Type) (o : O), standGetattr o = Stand.self ∧ standGetitem o = Stand.text [] ∧ standFormat o = Stand.text [] ∧ (standStr : Stand O) = Stand.text [] ∧
  standAdd o = Stand.other o) ∧ sentinelRepr = cs "<implicit>"
theorem consts_proven : Consts := ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
def ThemeCalls : Prop := ∀ (U O : Type) (W : World U O), (∀ stand, Only (GetThemeSteps W stand) fun a => safeGetTheme W stand a.1 a.2) ∧ Only (CanColorizeSteps W) (safeCanColorize W)
theorem themeCalls_proven : ThemeCalls := fun _ _ W => ⟨getTheme_only W, canColorize_only W⟩
def Lists : Prop := ∀ (U O : Type) (W : World U O), (∀ n, Only (PrintListSteps W n) fun a => printList W n a.1 a.2) ∧ Only (FormatListSteps W) (formatList W) ∧
  (Only (PrintTbSteps W) fun a => printTb W a.1 a.2.1 a.2.2) ∧ (Only (FormatTbSteps W) fun a => formatTb W a.1 a.2) ∧ Only (ExtractTbSteps W) fun a => extractTb W a.1 a.2
theorem lists_proven : Lists := fun _ _ W => ⟨printList_only W, formatList_only W, printTb_only W, formatTb_only W, extractTb_only W⟩
def ExcCalls : Prop := ∀ (U O : Type) (W : World U O), (Only (ParseSteps W) fun a => parseValueTb W a.1 a.2.1 a.2.2) ∧
  (Only (PrintExceptionSteps W) fun a => printException W a.exc a.value a.tb a.limit a.file a.chain a.colorize) ∧ (Only (BltinSteps W) fun a => printExceptionBltin W a.1 a.2) ∧
  (Only (FormatExceptionSteps W) fun a => formatException W a.exc a.value a.tb a.limit a.chain a.colorize) ∧
  (Only (FormatOnlySteps W) fun a => formatExceptionOnly W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (Only (FromExceptionSteps W) fun a => fromException W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
  ∀ n, Only (TePrintSteps W n) fun a => tePrint W n a.1 a.2.1 a.2.2.1 a.2.2.2
theorem excCalls_proven : ExcCalls := fun _ _ W => ⟨parse_only W, printException_only W, bltin_only W, formatException_only W, formatOnly_only W, fromException_only W, tePrint_only W⟩
def LastCalls : Prop := ∀ (U O : Type) (W : World U O), (Only (PrintExcSteps W) fun a => printExc W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (Only (FormatExcSteps W) fun a => formatExc W a.1 a.2) ∧
  Only (PrintLastSteps W) fun a => printLast W a.1 a.2.1 a.2.2
theorem lastCalls_proven : LastCalls := fun _ _ W => ⟨printExc_only W, formatExc_only W, printLast_only W⟩
def FinalLine : Prop := ∀ (U O : Type) (W : World U O), (∀ str, Only (SafeStringSteps W str) fun a => safeString W str a.1 a.2.1 a.2.2) ∧
  Only (FinalLineSteps W) fun a => formatFinalExcLine W a.1 a.2.1 a.2.2.1 a.2.2.2
theorem finalLine_proven : FinalLine := fun _ _ W => ⟨safeString_only W, finalLine_only W⟩
def Stacks : Prop := ∀ (U O : Type) (W : World U O), (Only (PrintStackSteps W) fun a => printStack W a.1 a.2.1 a.2.2) ∧ (Only (FormatStackSteps W) fun a => formatStack W a.1 a.2) ∧
  (Only (ExtractStackSteps W) fun a => extractStack W a.1 a.2) ∧ ∀ n, Only (ClearSteps W n) (clearFrames W n)
theorem stacks_proven : Stacks := fun _ _ W => ⟨printStack_only W, formatStack_only W, extractStack_only W, clear_only W⟩
def FrameBodies : Prop := ∀ (U O : Type) (W : World U O), (∀ n, Only (FrameInitSteps W n) fun x => frameInit W n x.1 x.2) ∧ (Only (FrameEqSteps W) fun x => frameEq W x.1 x.2) ∧
  (Only (FrameGetitemSteps W) fun x => frameGetitem W x.1 x.2) ∧ Only (FrameIterSteps W) (frameIter W) ∧ Only (FrameReprSteps W) (frameRepr W) ∧ ∀ o : O, frameLen o = 4
theorem frameBodies_proven : FrameBodies := fun _ _ W => ⟨frameInit_only W, frameEq_only W, frameGetitem_only W, frameIter_only W, frameRepr_only W, fun _ => rfl⟩
def FrameLines : Prop := ∀ (U O : Type) (W : World U O), (∀ n, Only (SetLinesSteps W n) (setLines W n)) ∧ Only (OriginalSteps W) (originalLines W) ∧ Only (DedentedSteps W) (dedentedLines W) ∧
  Only (LineSteps W) (frameLine W)
theorem frameLines_proven : FrameLines := fun _ _ W => ⟨setLines_only W, original_only W, dedented_only W, line_only W⟩
def Walkers : Prop := ∀ (U O : Type) (W : World U O), (∀ f s R, FrameThen W (some f) s R (Ret R) ↔ R = walkStack W f s) ∧ (∀ yld n, Only (WalkStackSteps W yld n) (walkStackGen W n yld)) ∧
  (∀ yld n, Only (WalkTbSteps W yld n) (walkTb W n yld)) ∧ (∀ yld n, Only (WalkFullSteps W yld n) (walkFull W n yld)) ∧ Only (PositionSteps W) fun x => codePosition W x.1 x.2
theorem walkers_proven : Walkers := fun _ _ W => ⟨fun f s R => by rw [then_run]; unfold FrameThen walkStack frameOr; steps [Option.getD_some]; rfl, walkStack_only W, walkTb_only W, walkFull_only W, position_only W⟩
def Summaries : Prop := ∀ (U O : Type) (W : World U O), (Only (ExtractSteps W) fun a => extract W a.klass a.gen a.limit a.lookup a.capture) ∧ (∀ yld n, Only (ExtendedSteps W yld n) (extendedGen W n yld)) ∧
  (∀ n, Only (ExtractExtSteps W n) fun a => extractExt W n a.klass a.gen a.limit a.lookup a.capture) ∧ (∀ n, Only (FromListSteps W n) (fromList W n)) ∧
  ∀ n, Only (StackFormatSteps W n) fun a => stackFormat W n a.1 a.2
theorem summaries_proven : Summaries := fun _ _ W => ⟨extract_only W, extended_only W, extractExt_only W, fromList_only W, stackFormat_only W⟩
def Context : Prop := ∀ (U O : Type) (W : World U O), Only (CtxInitSteps W) (ctxInit W) ∧ Only (CtxIndentSteps W) (ctxIndent W) ∧ (∀ n yld, Only (EmitSteps W n yld) fun a => ctxEmit W n yld a.1 a.2.1 a.2.2) ∧
  ∀ n yld, Only (NoteSteps W n yld) fun a => formatNote W n yld a.1 a.2.1 a.2.2
theorem context_proven : Context := fun _ _ W => ⟨ctxInit_only W, ctxIndent_only W, emit_only W, note_only W⟩
def SmallMethods : Prop := ∀ (U O : Type) (W : World U O), Only (ExcTypeSteps W) (excType W) ∧ Only (ExcTypeStrSteps W) (excTypeStr W) ∧ (∀ n, Only (LoadLinesSteps W n) (loadLines W n)) ∧
  (Only (TeEqSteps W) fun x => teEq W x.1 x.2) ∧ Only (TeStrSteps W) (teStr W)
theorem smallMethods_proven : SmallMethods := fun _ _ W => ⟨excType_only W, excTypeStr_only W, loadLines_only W, teEq_only W, teStr_only W⟩
def Suggestions : Prop := ∀ (U O : Type) (W : World U O), (Only (LazySteps W) fun x => isLazy W x.1 x.2) ∧ (∀ n, Only (CheckNestedSteps W n) fun x => checkNested W n x.1 x.2.1 x.2.2) ∧
  (Only (CrossHintSteps W) fun x => crossHint W x.1 x.2) ∧ (∀ n, Only (SafeDirSteps W n) (safeDir W n)) ∧ (∀ n, Only (ComputeSteps W n) fun x => computeSuggestion W n x.1 x.2.1 x.2.2) ∧
  (∀ n, (Only (AttrNamesSteps W n) fun x => attrNames W n x.1 x.2.1 x.2.2) ∧ Only (ModuleNamesSteps W n) (moduleNames W n) ∧ (Only (ImportNamesSteps W n) fun x => importNames W n x.1 x.2) ∧
    Only (NameNamesSteps W n) fun x => nameNames W n x.1 x.2.1 x.2.2) ∧ ∀ n, Only (FindSteps W n) (findIncompatible W n)
theorem suggestions_proven : Suggestions := fun _ _ W => ⟨lazy_only W, checkNested_only W, crossHint_only W, safeDir_only W, compute_only W,
  fun n => ⟨attrNames_only W n, moduleNames_only W n, importNames_only W n, nameNames_only W n⟩, find_only W⟩
def Widths : Prop := ByteSpec byteOffset ∧ StrWidthSpec strWidth ∧ WlenSpec wlen ∧ WidthLaw displayWidth ∧ ZipLaw zipWidth
theorem widths_proven : Widths := ⟨byteLaw_proven, strWidth_spec, wlen_bare, widthLaw_proven, zipLaw_proven⟩
def SyntaxLines : Prop := SyntaxSpec formatSyntax
theorem syntaxLines_proven : SyntaxLines := syntaxSpec_proven
def Formats : Prop := ∀ (U O : Type) (W : World U O) (n : Nat) (yld : O → M U Unit), Only (OnlySteps W n yld) (fun a => formatOnlyGen W n yld a.stk a.group a.colorize a.depth) ∧
  Only (FormatSteps W n yld) fun a => formatGen W n yld a.stk a.chain a.ctx a.colorize
theorem formats_proven : Formats := fun _ _ W n yld => ⟨only_only W n yld, format_only W n yld⟩
def Inits : Prop := ∀ (U O : Type) (W : World U O) (repr : O) (n : Nat), Only (InitSteps W repr n) (teInit W repr n)
theorem inits_proven : Inits := fun _ _ W repr n => init_only W repr n
end Tb

def tbScope : String := "TextLibs/Tb/World.lean, Calls.lean, CallsSpec.lean. Everything outside a body is any world: each attribute, call, operator, truth value and text of an object is a step that can give any object, raise any exception and change everything, and need not do the same the next time. A step is named by the text of the call and has its arguments in order, so another function of the module that is called, also in a changed module, is such a step; what it does is in its own entry. Only says that the body fulfils the statement and that no function with another outcome does. If a step raises, that is the outcome, and nothing follows, unless the statement says more. An argument that is not given is told apart from every object, and the default is in the statement; the binding of arguments to parameters is not modelled. Limits: MemoryError and RecursionError in the body itself, __context__ of what is raised, signals. Each loop has a bound on its passes, beyond which the statement says nothing. CallsWrong.lean refutes at least three other functions for each. Difftest difftest/textlibs_traceback.py runs the real body with fakes that write each step to a log. "

def tbEntries : List Entry := [
  { id := "tb-constants", pyFile := "Lib/traceback.py", pyFns := ["_ShutdownTheme.__getattr__", "_ShutdownTheme.__getitem__", "_ShutdownTheme.__format__", "_ShutdownTheme.__str__", "_ShutdownTheme.__add__", "_Sentinel.__repr__"]
    statement := "The stand-in for a theme: every attribute that it does not have is itself; t[x], format(t, x) and str(t) are the empty text; t + x and x + t are x. repr(_sentinel) is <implicit>. No argument is looked at, and nothing else happens."
    source := "Lib/traceback.py:38-43, 140-141", status := .proven
    prop := ``Tb.Consts, thm := some ``Tb.consts_proven
    notes := "Calls.lean. The bodies are constant: each returns self, a literal or its argument. __radd__ is __add__. An attribute that every object has, such as __class__, does not come to __getattr__. Difftest tb.stand." },
  { id := "tb-theme", pyFile := "Lib/traceback.py", pyFns := ["_safe_get_theme", "_safe_can_colorize"]
    statement := "_safe_get_theme(force_color=False, force_no_color=False) is what _colorize.get_theme gives for the same two arguments, and _safe_can_colorize(file=None) what _colorize.can_colorize gives for file. If the call raises ImportError or a subclass of it, the answer is the stand-in _shutdown_theme, or False; any other exception goes out."
    source := "Lib/traceback.py:49-62", status := .proven
    prop := ``Tb.ThemeCalls, thm := some ``Tb.themeCalls_proven
    notes := tbScope ++ "_colorize is imported lazily (:21), so that the ImportError comes from its first use." },
  { id := "tb-lists", pyFile := "Lib/traceback.py", pyFns := ["print_list", "format_list", "print_tb", "format_tb", "extract_tb"]
    statement := "format_list(l) is StackSummary.from_list(l).format(). print_list(l, file=None) prints each item of that to file, or to what sys.stderr is at the start if file is None, without a newline of its own, each before the next is asked for. extract_tb(tb, limit=None) is _extract_from_extended_frame_gen of _walk_tb_with_full_positions(tb) with this limit; format_tb formats it, and print_tb(tb, limit=None, file=None) gives it to print_list with file."
    source := "Lib/traceback.py:70-124", status := .proven
    prop := ``Tb.Lists, thm := some ``Tb.lists_proven
    notes := tbScope },
  { id := "tb-exceptions", pyFile := "Lib/traceback.py", pyFns := ["_parse_value_tb", "print_exception", "_print_exception_bltin", "format_exception", "format_exception_only", "TracebackException.from_exception", "TracebackException.print"]
    statement := "_parse_value_tb(exc, value, tb): ValueError if exactly one of value and tb is the sentinel; (value, tb) if neither; if both are, (exc, exc.__traceback__) for an exception, (None, None) for None, and else TypeError with the name of its type. print_exception and format_exception make TracebackException(type(value), value, tb, limit=limit, compact=True) from this pair and print it, or give the list of format(), with chain (True) and colorize (False). format_exception_only takes value, or exc if there is none, with None for the traceback, and passes show_group (False) and colorize on. _print_exception_bltin takes sys.stderr if file is None, and sys.__stderr__ if that is None too, asks whether it can have colors, and prints with the limit for the interpreter. from_exception(cls, exc, ...) is cls(type(exc), exc, exc.__traceback__, ...). print(file=None, chain=True, colorize=False) prints each text of format() to file, or sys.stderr if it is None."
    source := "Lib/traceback.py:145-223, 1322-1324, 1719-1725", status := .proven
    prop := ``Tb.ExcCalls, thm := some ``Tb.excCalls_proven
    notes := tbScope ++ "Of the other keywords only colorize is looked at; the rest are ignored by the body and are not in the model. type(x) runs no code." },
  { id := "tb-current", pyFile := "Lib/traceback.py", pyFns := ["print_exc", "format_exc", "print_last"]
    statement := "print_exc(limit=None, file=None, chain=True, **kw) calls print_exception with sys.exception() and all of these. format_exc(limit=None, chain=True) joins what format_exception gives for sys.exception(). print_last prints sys.last_exc if there is one; else sys.last_type, last_value and last_traceback if there is a last_type; else it is ValueError: no last exception."
    source := "Lib/traceback.py:250-267", status := .proven
    prop := ``Tb.LastCalls, thm := some ``Tb.lastCalls_proven
    notes := tbScope },
  { id := "tb-final-line", pyFile := "Lib/traceback.py", pyFns := ["_format_final_exc_line", "_safe_string"]
    statement := "_safe_string(value, what, func=str) is func(value), or <what name() failed> if that raises anything, KeyboardInterrupt and SystemExit included, where name is func.__name__. _format_final_exc_line(etype, value) is the type, then a colon, a space and the text of value by _safe_string, and a newline unless insert_final_newline is false; the type alone if value is None or the text is empty. The colors for type and message are around them, from the theme with colors if colorize is true and else from the one without."
    source := "Lib/traceback.py:228-246", status := .proven
    prop := ``Tb.FinalLine, thm := some ``Tb.finalLine_proven
    notes := tbScope ++ "what is a text, as in every use. The text of an object in an f-string is a step (World.text)." },
  { id := "tb-stacks", pyFile := "Lib/traceback.py", pyFns := ["print_stack", "format_stack", "extract_stack", "clear_frames"]
    statement := "extract_stack(f=None, limit=None) is StackSummary.extract(walk_stack(f), limit=limit), reversed in place, where f is the frame of the caller if it is None. format_stack is format_list of that, print_stack is print_list of it with file. clear_frames(tb) calls tb_frame.clear() for each entry of the chain tb, tb.tb_next, ... until None; a RuntimeError is passed over, any other exception ends it."
    source := "Lib/traceback.py:274-316", status := .proven
    prop := ``Tb.Stacks, thm := some ``Tb.stacks_proven
    notes := tbScope ++ "The frame of the caller is sys._getframe().f_back." },
  { id := "tb-levenshtein", pyFile := "Lib/traceback.py", pyFns := ["_substitution_cost", "_levenshtein_distance"]
    statement := "_substitution_cost is 0 for the same character, 1 for two with the same lower(), else 2. _levenshtein_distance(a, b, max_cost) is the least cost of making b from a by putting characters in or taking them out, at 2 each, and replacing them at that cost, if this is at most max_cost, and some number over max_cost if it is not. The exception: if, without what they have in common at the start and the end, neither is empty and one has more than 40 characters, it is max_cost + 1 whatever the distance is."
    source := "Lib/traceback.py:1790-1795, 2003-2061", status := .proven
    prop := ``Tb.LevLaw, thm := some ``Tb.levLaw_proven
    notes := "Lev.lean. The cost of a way to make b from a is defined by itself (Edit), and Dist is the least. lower is any function from characters to texts. max_cost is any int. The body has the first item of each row start from the cost of the row before, not of this row; the proof shows that this changes nothing, as a replacement costs at most 2. levAlways_refuted: without the exception for 40 characters the law is false. sub_wrong and lev_wrong refute three other functions each. Difftest tb.lev, also against the distance by its definition." },
  { id := "tb-frame-summary", pyFile := "Lib/traceback.py", pyFns := ["FrameSummary.__init__", "FrameSummary.__eq__", "FrameSummary.__getitem__", "FrameSummary.__iter__", "FrameSummary.__repr__", "FrameSummary.__len__"]
    statement := "FrameSummary(filename, lineno, name, lookup_line=True, locals=None, line=None, end_lineno=None, colno=None, end_colno=None, _code=None) stores the arguments in a fixed order, lineno for an end_lineno that is None, and line as _lines; then it looks the line up if lookup_line is true; then locals is None if the argument is false, and else a dict with _safe_string(v, 'local', func=repr) for each v. == with another FrameSummary compares filename, lineno, name and locals, up to the first that is not equal; with a tuple it compares (filename, lineno, name, line); with anything else it is NotImplemented. x[i] and iter(x) are those of the four; len(x) is 4; repr(x) is <FrameSummary file F, line L in N>, for which all three are read before one is written."
    source := "Lib/traceback.py:342-389", status := .proven
    prop := ``Tb.FrameBodies, thm := some ``Tb.frameBodies_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean. self is any object: storing and reading its attributes are steps, which covers subclasses. The body of __len__ is constant. FramesWrong.lean refutes at least three other functions for each of the rest. The dict is made item by item by a step that gives the dict with one more item, so that a key can be of any kind. Of **kwargs only _code is looked at." },
  { id := "tb-frame-lines", pyFile := "Lib/traceback.py", pyFns := ["FrameSummary._set_lines", "FrameSummary._original_lines", "FrameSummary._dedented_lines", "FrameSummary.line"]
    statement := "_set_lines() does nothing if _lines is not None, or lineno or end_lineno is None. Else it asks linecache.getline(filename, i) for each i of range(lineno, end_lineno + 1), without the white space at the end; if this is empty, _code is not None and filename starts with <, linecache._getline_from_code(_code, i) in its place; _lines is then these lines joined by newlines, and one more at the end. The three properties call it first. _original_lines is _lines; _dedented_lines is textwrap.dedent of it, which is made once; line is None if _lines is None and else what is before the first newline, stripped."
    source := "Lib/traceback.py:391-426", status := .proven
    prop := ``Tb.FrameLines, thm := some ``Tb.frameLines_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean, FramesWrong.lean. The methods of str are steps too, since a loader can give any object for a line." },
  { id := "tb-walkers", pyFile := "Lib/traceback.py", pyFns := ["walk_stack", "walk_tb", "_walk_tb_with_full_positions", "_get_code_position"]
    statement := "walk_stack(f) takes the frame of its caller at once if f is None, and gives a generator of (frame, frame.f_lineno) for the frame, frame.f_back and so on until None. walk_tb(tb) gives (tb.tb_frame, tb.tb_lineno) for tb, tb.tb_next and so on. _walk_tb_with_full_positions(tb) gives (tb.tb_frame, positions), where positions is that of the instruction tb_lasti, with tb_lineno for a first part that is None. _get_code_position(code, i) is item i // 2 of code.co_positions(), or four times None if i < 0. The next frame or entry is read only when the generator is asked to go on."
    source := "Lib/traceback.py:429-475", status := .proven
    prop := ``Tb.Walkers, thm := some ``Tb.walkers_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean, FramesWrong.lean. A generator is its body with any program for yield: what the one who runs it does before asking for the next value, or the exception that is thrown in or closes it. If co_positions() has no such item, next raises StopIteration, which goes out of the function, and becomes a RuntimeError in the generator that calls it; that change is not in the model." },
  { id := "tb-stack-summary", pyFile := "Lib/traceback.py", pyFns := ["StackSummary.extract", "StackSummary._extract_from_extended_frame_gen", "StackSummary.from_list", "StackSummary.format"]
    statement := "extract(gen, limit=None, lookup_lines=True, capture_locals=False) gives each (f, n) as (f, (n, None, None, None)) to _extract_from_extended_frame_gen. That one takes sys.tracebacklimit for a limit that is None or the one of the interpreter, 0 if it is negative, and cuts the frames: all for None, tuple(frames)[len - limit:] for the interpreter, the first limit for limit >= 0 and else the last -limit. It makes klass(), and for each frame it notes the file, calls linecache.lazycache, and appends a FrameSummary without looking its line up, with f_locals if capture_locals; then it calls checkcache for each file, and only then reads line of each summary, if lookup_lines. from_list(l) has each FrameSummary of l itself, and one made from the four parts of any other item. format(colorize=False) gives the texts of format_frame_summary, without those that are None; a frame with the filename, lineno and name of the last one is counted, and only the first three of such a run are written; [Previous line repeated k more times] follows, before the next other frame or at the end, with time for k = 1."
    source := "Lib/traceback.py:485-573, 792-838", status := .proven
    prop := ``Tb.Summaries, thm := some ``Tb.summaries_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean, FramesWrong.lean. The generator inside extract is a body of its own, extendedGen, as in tb-walkers. The set of the files is an object, and its order that of the step iter." },
  { id := "tb-repeated-lines", pyFile := "Lib/traceback.py", pyFns := ["StackSummary.format"]
    statement := "Cut the frames of a StackSummary into runs with the same filename, lineno and name, which can be done for every list. Then format() gives, for each run, the texts of its first three frames and, if it has n > 3, one line that says that it was repeated n - 3 more times. So the omitted frames are exactly those after the third of a run, and their number is written."
    source := "Lib/traceback.py:800-802", status := .proven
    prop := ``Tb.RepeatLaw, thm := some ``Tb.repeatLaw_proven
    notes := "FramesLaw.lean. Runs says what the runs are without regard to the loop, and runs_exist that there are some. For frames that hold still (Still): the attributes and the texts do not change while they are read, none of them is None, and != tells different values apart. A frame whose filename, lineno or name is None is never taken for a repetition (tb-stack-summary). Difftest tb.repeat, with the real StackSummary." },
  { id := "tb-limit", pyFile := "Lib/traceback.py", pyFns := ["StackSummary._extract_from_extended_frame_gen"]
    statement := "Of the frames f1, ..., fn those that are kept: for an int limit >= 0 the first limit; for limit < 0 the last -limit; for None the first sys.tracebacklimit, none if that is negative, and all if it is not there or None."
    source := "Doc/library/traceback.rst:53-57", status := .proven
    prop := ``Tb.LimitLaw, thm := some ``Tb.limitLaw_proven
    notes := "FramesLaw.lean: the steps of the body for the limit and the cut (tb-stack-summary), run on ints and lists. Difftest tb.limit, with the real function." },
  { id := "tb-limit-uncaught", pyFile := "Lib/traceback.py", pyFns := ["StackSummary._extract_from_extended_frame_gen"]
    statement := "For an exception that nobody caught, the interpreter shows the last sys.tracebacklimit of the frames, or all if there are not more than that."
    source := "Doc/library/sys.rst:2304-2305", status := .refuted
    prop := ``Tb.BuiltinLimit, thm := some ``Tb.builtinLimit_refuted
    bug := some "textlibs-traceback-limit-few-frames"
    notes := "FramesLaw.lean. builtin_is says what is shown: for n frames and a limit t with n < t < 2 n only the last t - n. bugs/textlibs-traceback-limit-few-frames.yaml: 4 frames and the limit 5 give one frame." },
  { id := "tb-print-context", pyFile := "Lib/traceback.py", pyFns := ["_ExceptionPrintContext.__init__", "_ExceptionPrintContext.indent", "_ExceptionPrintContext.emit", "_format_note"]
    statement := "A new context has an empty set seen, exception_group_depth 0 and need_close False. indent() is ' ' * (2 * exception_group_depth). emit(text, margin_char=None) gives the text, or each text of an iterable, with indent() before every line, empty ones included, and, if the depth is not 0, the margin (| for None) and a space behind it. _format_note(note, indent, theme) gives, for each part of note.split('\\n'), the indent, the color for notes, the part, the end of the color and a newline."
    source := "Lib/traceback.py:1065-1090", status := .proven
    prop := ``Tb.Context, thm := some ``Tb.context_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean, FramesWrong.lean. The two generators are bodies as in tb-walkers." },
  { id := "tb-exception-methods", pyFile := "Lib/traceback.py", pyFns := ["TracebackException.exc_type", "TracebackException.exc_type_str", "TracebackException._load_lines", "TracebackException.__eq__", "TracebackException.__str__"]
    statement := "exc_type gives a DeprecationWarning for the caller and then _exc_type. exc_type_str is None if _have_exc_type is false; else exc_type_qualname, with exc_type_module and a dot before it unless that is __main__ or builtins, and <unknown> for a module that is no str. _load_lines() reads line of each frame of stack. == with a TracebackException compares the two __dict__, and is NotImplemented for anything else. str() is _str."
    source := "Lib/traceback.py:1327-1355", status := .proven
    prop := ``Tb.SmallMethods, thm := some ``Tb.smallMethods_proven
    notes := tbScope ++ "Frames.lean, FramesSpec.lean, FramesWrong.lean. str() of the interpreter also refuses a _str that is no str." },
  { id := "tb-suggestions", pyFile := "Lib/traceback.py", pyFns := ["_is_lazy_import", "_check_for_nested_attribute", "_get_cross_language_hint", "_get_safe___dir__", "_compute_suggestion_error", "_find_incompatible_extension_module"]
    statement := "_compute_suggestion_error(exc, tb, wrong) is None for a wrong that is no str; it takes the NFKC form of a name that is not ASCII. The names are: for an AttributeError those of exc.obj, without the ones with an underscore at the start unless wrong has one or the last frame of tb has obj as its self; for a ModuleNotFoundError those that the finders of sys.meta_path discover in the parent package; for another ImportError those of the module exc.name; for a NameError the local, global and builtin names of the last frame, where self.wrong is the answer if self has that attribute. Any Exception on the way means None. If the normalized name is there, that is the answer; else what the module _suggestions gives; else None for more than 750 names or a wrong name of more than 40 characters; else the closest name (tb-closest-name); else, for an AttributeError, name.wrong for the first of 20 public attributes that has an attribute wrong, found without running a descriptor or a lazy import. _get_safe___dir__(obj) is the sorted list of the strs in obj.__dir__(), or in type(obj).__dir__(obj) after a TypeError, that are no lazy imports. _get_cross_language_hint(obj, name) is the hint of the table for the first type of which obj is an instance. _find_incompatible_extension_module(name) is the name of the first file in the parent package, or in the directories of sys.path, that begins with the last part and a dot and ends with the last extension suffix."
    source := "Lib/traceback.py:1749-1787, 1798-2000, 2064-2090", status := .proven
    prop := ``Tb.Suggestions, thm := some ``Tb.suggestions_proven
    notes := tbScope ++ "Suggest.lean, SuggestSpec.lean. SuggestWrong.lean refutes at least three other functions for each. The table of the hints is written out in Suggest.lean, with the name as text. The imports of inspect, unicodedata and importlib inside the functions are steps for the statement, and take place without a step in the difftest; the import of _suggestions is a step in both. The distance is a step here, and tb-levenshtein says what it is." },
  { id := "tb-closest-name", pyFile := "Lib/traceback.py", pyFns := ["_compute_suggestion_error"]
    statement := "Of the names other than the wrong one, whose distance from it is at most (the characters of both + 3) / 3 and less than the number of its characters, the search finds one with the least distance, and the first of those that are equally close; None if there is no such name."
    source := "Lib/traceback.py:1967-1991", status := .proven
    prop := ``Tb.ClosestLaw, thm := some ``Tb.closestLaw_proven
    notes := "SuggestLaw.lean. For names that hold still (Plain): == is true for the same name only, no name is empty, and the distance function gives the distance if that is not above the limit and something above the limit if it is, which tb-levenshtein proves for the names whose middle parts have at most 40 characters. An other character counts 2 in the distance, another case 1." },
  { id := "tb-widths", pyFile := "Lib/traceback.py", pyFns := ["_byte_offset_to_character_offset", "_str_width", "_wlen", "_display_width", "_zip_display_width"]
    statement := "_byte_offset_to_character_offset(text, k) is the number of characters of the text that begin before the byte k of its UTF-8 form, so a character counts as soon as one of its bytes does; k < 0 counts from the end, None is the whole text, and a text with a surrogate is a UnicodeEncodeError. _str_width(c) is 1 for ASCII, 0 for a combining character or a format character (Cf) other than the soft hyphen, 1 for the East Asian widths N, Na, H and A, else 2. _wlen(text) is the sum of the columns of its characters, where those of an escape sequence ESC [ ... letter have none and Ctrl-Z has two; _display_width(line, k=None) is that of line[:k]. _zip_display_width(line, carets) gives each grapheme with the carets of its columns, and for a line of ASCII without Ctrl-Z each character with one caret, the empty text when they are used up."
    source := "Lib/traceback.py:841-843, 1006-1062", status := .proven
    prop := ``Tb.Widths, thm := some ``Tb.widths_proven
    notes := "Width.lean, where at least three other functions are refuted for each. A text is a list of code points; the UTF-8 codec is that of PyLean.UnicodeObj, with its strict and replace handlers. unicodedata.combining, category, east_asian_width and iter_graphemes are parameters, and the graphemes put together are the line. The functions are given a str; _str_width, whose results are cached, one character. The carets are a list, whose items are taken when the generator runs. Difftest tb.byte and tb.width, with the real functions." },
  { id := "tb-syntax-error", pyFile := "Lib/traceback.py", pyFns := ["TracebackException._format_syntax_error"]
    statement := "The generator gives: the line File \"F\", line N if lineno is not None, with <string> for a filename that is None or false; then the lines for the source; then stype: msg, with <no detail available> for a msg that is false, and with (F) after it if there is a filename and no lineno. For the source, if text is a str, the search for a misspelled keyword runs first, and an Exception of it is dropped. The text is shown without the white space at its start and the newlines at its end; that alone if offset is None, nothing if it is no int. Else there are carets under the columns from offset to before end_offset: as many as the characters in between are wide, after as many spaces as those before are wide, so that they are under these characters also if some are wide. The end is that of the line if end_lineno is another line; it is one after the start if it is missing, 0 or not after the start; a column behind the text is the one after its last character. No carets if the first column is in the white space that is not shown. In color the marked text and the carets are between the two colors."
    source := "Lib/traceback.py:1521-1616", status := .proven
    prop := ``Tb.SyntaxLines, thm := some ``Tb.syntaxLines_proven
    notes := "Syntax.lean. Does says which list of lines, attributes and exception there is in each case, by the inductive statements Place, Marks, Source and Detail, which are no loops or branches of the body; does_one shows that they leave no choice. filename and msg are any objects, whose truth and text can raise. lineno and end_lineno are strs or None, as __init__ stores them, text a str or not, the offsets ints, None or other. The search (_find_keyword_typos) is a parameter that changes the attributes and can raise. The colors are the texts of a theme, and the call for the theme is not in the statement. If the search leaves no str as text, the AttributeError has the text of whatever object there is, which the model does not say. formatSyntax_wrong refutes seven other functions. Difftest tb.syntax." },
  { id := "tb-format", pyFile := "Lib/traceback.py", pyFns := ["TracebackException.format", "TracebackException.format_exception_only"]
    statement := "format(chain=True, _ctx=None, colorize=False): with a true chain, the exceptions from self on, each followed by its __cause__ if that is not None, else by its __context__ if that is not None and __suppress_context__ is false, until one that is false; the last is written first, and before each other one the message that it is the direct cause, or that the next happened during its handling. Without chain, self alone. Everything goes through _ctx.emit, with a new _ExceptionPrintContext if there is none. An exception whose exceptions is None: the line Traceback (most recent call last): and stack.format() if the stack is true, then format_exception_only(). A group when the depth is above self.max_group_depth: the line ... (max_group_depth is N). Another group: one step deeper if the depth is 0, the head Exception Group Traceback with the margin + in that case, the stack, the message; then one place for each exception, or max_group_width + 1 places if there are more than max_group_width: a line with the number of the place and the output of its format(), one step deeper, or in the last place a line with dots and the text and R more exceptions, with R the number left out and no s for one. After the last place the closing line, unless need_close has been made false by a nested group; at the end the depth must be 1 at the top (else AssertionError) and is set to 0. format_exception_only(show_group=False, _depth=0, colorize=False): without a type the final line alone, after 3 * _depth spaces; else the final line, below depth 0 each of its lines with the spaces and a newline, or for a SyntaxError the lines of _format_syntax_error with the spaces; then each note, if __notes__ is a Sequence and no str or bytes, else __notes__ itself with repr unless it is None; then, if exceptions and show_group are true, the same for each exception of the group, one deeper. Each attribute is read anew at each use, in the order that the statement gives."
    source := "Lib/traceback.py:130-136, 1357-1414, 1618-1716", status := .proven
    prop := ``Tb.Formats, thm := some ``Tb.formats_proven
    notes := tbScope ++ "Format.lean, FormatSpec.lean; FormatWrong.lean refutes five other functions for format_exception_only and four for format. A generator is its body with any program for yield; what close() and throw() do to an inner iterator of a yield from is not modelled. The generators of the nested exceptions are objects that a step gives. Limits: max_group_width, max_group_depth and exception_group_depth are ints, so max_group_width=None (a TypeError at the first comparison) is not covered; _depth is a natural number; keyword arguments other than colorize are ignored by the functions and not modelled. Difftest tb.onlyGen and tb.formatGen." },
  { id := "tb-init", pyFile := "Lib/traceback.py", pyFns := ["TracebackException.__init__"]
    statement := "TracebackException(exc_type, exc_value, exc_traceback, *, limit=None, lookup_lines=True, capture_locals=False, compact=False, max_group_width=15, max_group_depth=10, save_exc_type=True, _seen=None) puts the id of the exception in _seen, a new set if it is None; stores the limits, the stack for the traceback and the options, the type (None if save_exc_type is false), the text of _safe_string, __notes__ (or a list with the text Ignored error getting __notes__: ... after an Exception), and __qualname__ and __module__ of the type, None without one. The first kind that fits adds more: SyntaxError: filename, lineno and end_lineno as texts unless None, text, offset, end_offset, msg, _metadata; ImportError with name_from: . Did you mean: 'S'? for the suggestion S, with the ASCII form behind it if S is not ASCII; ModuleNotFoundError: for a name of the standard library the message of the table or Standard library module N was not found in the place of the text, else the hint about site if sys.flags.no_site, else the one about an extension for another Python version, else the suggestion; AttributeError with name: the hint for the type of obj, else . Did you mean '.S' instead of '.N'?; NameError with name: the suggestion, and the hint to import a standard library module of that name. Then _load_lines() if lookup_lines is true, and __suppress_context__. Only if _seen was None: for self and then for each new object, the last one first, it makes the objects for __cause__ and __context__, each if it is not None and its id is not in _seen, the context with compact only if there is no object for the cause and it is not suppressed, and for all members of a BaseExceptionGroup without a look at _seen, each with the same options and _seen; stores them, and puts them in the queue."
    source := "Lib/traceback.py:1133-1319", status := .proven
    prop := ``Tb.Inits, thm := some ``Tb.inits_proven
    notes := tbScope ++ "Init.lean, InitSpec.lean; FormatWrong.lean refutes five other functions. The objects for causes, contexts and members are made by a step that gets _seen; that step is this function again. type(x) runs nothing. Difftest tb.init, where the attribute __cause__ and the like may give another object at each read." },
  { id := "tb-chain-once", pyFile := "Lib/traceback.py", pyFns := ["TracebackException.__init__"]
    statement := "For any __cause__ and __context__ among finitely many exceptions that are no groups, circles and shared ones included, the loop at the end of __init__ comes to an end, and then each exception that can be reached from the first by causes and contexts has exactly one TracebackException, and no other exception has one."
    source := "Lib/traceback.py:1255-1319", status := .proven
    prop := ``Tb.ChainLaw, thm := some ``Tb.chainLaw_proven
    notes := "ChainLaw.lean. The law refers to the exceptions and not to the loop: Reach is the closure under both links. It is about linkAll, the loop of the body of tb-init, in a world where the attributes are what they are and making an object puts the id of its exception in _seen, which the first statement of __init__ does. Without compact, whose rule leaves contexts out on purpose. Members of groups are outside the law: the loop makes an object for each of them also if it has one, so there an exception can have two." }
]
end PyLean.TextLibs
