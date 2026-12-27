import PyLean.Registry
import PyLean.TextLibs.Tb.CallsWrong
import PyLean.TextLibs.Tb.Lev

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
    notes := "Lev.lean. The cost of a way to make b from a is defined by itself (Edit), and Dist is the least. lower is any function from characters to texts. max_cost is any int. The body has the first item of each row start from the cost of the row before, not of this row; the proof shows that this changes nothing, as a replacement costs at most 2. levAlways_refuted: without the exception for 40 characters the law is false. sub_wrong and lev_wrong refute three other functions each. Difftest tb.lev, also against the distance by its definition." }
]
end PyLean.TextLibs
