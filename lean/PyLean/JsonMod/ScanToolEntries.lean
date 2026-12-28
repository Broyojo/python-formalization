import PyLean.JsonMod.ToolCmd
import PyLean.Registry
import PyLean.JsonMod.ScanToolWrong
import PyLean.JsonMod.ToolLaw

/-! Registry entries of Lib/json/scanner.py and Lib/json/tool.py: the bodies over any objects and streams. -/

namespace PyLean.JsonMod

open PyLean.Registry PyLean.JsonMod.Any

namespace Any

def MakeScannerBody : Prop := MakeScannerIs pyMakeScanner
theorem makeScannerBody_proven : MakeScannerBody := makeScanner_is
def ColorizeBody : Prop := ColorizeIs colorizeP
theorem colorizeBody_proven : ColorizeBody := colorize_is
def MainBody : Prop := MainIs mainP
theorem mainBody_proven : MainBody := main_is

end Any

def anyScope : String := "Every object is a value of any type, and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (AnyProg.lean). The statement leaves one function (the _unique theorem). Difftest difftest/json_any_diff.py: scripted objects and streams that log and raise."

def scanToolEntries : List Entry := [
  { id := "json-py-scanner-any", pyFile := "Lib/json/scanner.py", pyFns := ["py_make_scanner"]
    statement := "py_make_scanner(context) reads eleven attributes of the context, each once and in this order, and gives a scan_once(string, idx) that uses what was read then. scan_once: string[idx], an IndexError being StopIteration(idx); by the character there a call of parse_string(string, idx + 1, strict), of parse_object((string, idx + 1), strict, _scan_once, object_hook, object_pairs_hook, memo) or of parse_array((string, idx + 1), _scan_once, array_hook), whose value or exception is the outcome; null, true, false with the index after them; a number as its text to parse_float or parse_int, with the end of the match; NaN, Infinity, -Infinity through parse_constant; else StopIteration(idx). memo.clear() runs once after every outcome, exceptions included, and its own exception takes their place."
    source := "Lib/json/scanner.py:15-72", status := .proven
    prop := ``Any.MakeScannerBody, thm := some ``Any.makeScannerBody_proven
    notes := "ScanObj.lean, ScanToolWrong.lean. " ++ anyScope ++ " _scan_once is passed on as an object, so parsers that scan again are inside. Limits: the binding of the two arguments of scan_once, the recursion limit (DecRec.lean) and __context__. Wrong functions refuted: memo.clear() only after a value, numbers always to parse_int, the hooks exchanged, the attributes read at each scan, StopIteration without the index." },
  { id := "json-py-scanner-text", pyFile := "Lib/json/scanner.py", pyFns := ["py_make_scanner"]
    statement := "For a str t and any int index i, negative and past the end included, with any parsers, hooks and memo: which of the outcomes of _scan_once it is, by the character t[i], the words t[i:i+n] and the match of NUMBER_RE at i, with the exact index or StopIteration(i)."
    source := "Lib/json/scanner.py:29-64; Doc/library/json.rst, parse_float, parse_int, parse_constant", status := .proven
    prop := ``Any.ScanOnceLaw, thm := some ``Any.scanOnceLaw_proven
    notes := "ScanLaw.lean. StrOps, the hypothesis on the world, says that the operations of the body on a str, an int and a bool are those of the built-in types; the calls of the parsers stay any functions." },
  { id := "json-tool-colorize-any", pyFile := "Lib/json/tool.py", pyFns := ["_colorize_json"]
    statement := "_colorize_json(s, theme) goes from left to right: where a span starts (a string that ends, a key if ':' follows at once; NaN, Infinity, -Infinity or the longest run of 0-9 - + . E e; true, false; null) it gives f'{theme[color]}', the text of the span and f'{theme.reset}', both looked up and formatted again for each span, and goes on after the span; any other character is copied. color is definition for a key, string, number, and keyword for the words. An exception of the theme goes out."
    source := "Lib/json/tool.py:17-41", status := .proven
    prop := ``Any.ColorizeBody, thm := some ``Any.colorizeBody_proven
    notes := "ToolObj.lean, ScanToolWrong.lean; colorMatch_iff proves the match of the regular expression equal to the declarative Span. " ++ anyScope ++ " Wrong functions refuted: the theme read once, no reset, keys with the colour of strings, the text unchanged." },
  { id := "json-tool-main-any", pyFile := "Lib/json/tool.py", pyFns := ["main"]
    statement := "main after the options are read, for every option, input, theme and stream. '-' is sys.stdin and is not closed; any other infile is opened, and closed whatever happened while it was read. Without --json-lines the document is decoded before outfile is opened; with it each line is decoded only after the documents before it were written. outfile, or sys.stdout, is entered and always exited. With colours each document is one write of _colorize_json(json.dumps(obj), theme); without, one write for each chunk of json.dump, before an exception of the encoder; then a write of a newline. A ValueError of any step, those of the streams included, is SystemExit with that exception as its argument; every other exception goes out as it is."
    source := "Lib/json/tool.py:76-116", status := .proven
    prop := ``Any.MainBody, thm := some ``Any.mainBody_proven
    notes := "ToolMain.lean, ScanToolWrong.lean. " ++ anyScope ++ " argparse is out of scope: the options are its result. Limits: read() and readlines() give str values, as text files do; __exit__ gives a false value, as files do; sys.stdin and sys.stdout are not replaced during the call; a document nested past the recursion limit, whose RecursionError is no ValueError. json.loads, dumps and dump are the models of Api.lean, tested in difftest/json_diff.py; a float comes back through any function fl. Wrong functions refuted: every exception as SystemExit, sys.stdin closed, outfile '-' as sys.stdout, outfile not exited, nothing done." },
  { id := "json-tool-main-text", pyFile := "Lib/json/tool.py", pyFns := ["main", "_colorize_json"]
    statement := "When the input can be read, there is no outfile, the theme is one of strings and write appends its text or raises: the text written and the way main ends are those of the closed form toolMain, for every option, input text, theme and write."
    source := "Lib/json/tool.py:76-116", status := .proven
    prop := ``Any.MainQuiet, thm := some ``Any.mainQuiet_proven
    notes := "ToolLaw.lean. It connects json-tool-main-any with Tool.lean, so json-tool-invalid and json-tool-lines are about the same body." },
  { id := "json-tool-main-cmd", pyFile := "Lib/json/tool.py", pyFns := ["main"]
    statement := "main(), the whole body, for any sys.argv, input, terminal and output: the parser reads sys.argv[1:]; a line that it refuses prints the usage and 'prog: error: ' with the message and exits with 2, -h or --help prints the help and exits with 0; else the body of json-tool-main-any follows with the options read. No other function has these outcomes. The options: without arguments the input is '-', there is no outfile, keys are not sorted, characters outside ASCII are escaped, one document is read, the indent is 4 and --compact is off. The first word is infile, the second outfile, a third is refused as 'unrecognized arguments: ' and the word. --sort-keys, --no-ensure-ascii, --json-lines, --tab, --no-indent and --compact each change their one option, before or after the file. --indent N and --indent=N set int(N), or are refused with 'argument --indent: invalid int value: ' and the repr of N. --indent, --tab, --no-indent and --compact exclude each other: 'argument B: not allowed with argument A'."
    source := "Lib/json/tool.py:44-116; Lib/argparse.py:2148-2504", status := .proven
    prop := ``ToolArgs.ToolCmdLaw, thm := some ``ToolArgs.toolCmdLaw_proven
    notes := "ToolArgs.lean, ToolCmd.lean. parse_args is the mirror of CoreLibs/ArgMod (argparse-parse, argparse-methods) on the parser of :45-74, so abbreviations, '--', an option twice and any mixture are in the first part of the statement; the second part spells the common lines out. Limits: the layout of the usage and the help, and what ArgumentParser() reads for the program name, are operations of the outside; gettext gives the English messages; a word with the text '==SUPPRESS==' is taken for argparse.SUPPRESS; an indent whose spaces do not fit in memory (--indent=9999999999999999999999999 is an OverflowError or MemoryError) is not modelled. Those of json-tool-main-any too. Difftest difftest/json_any_diff.py (any.cmd) runs main on the real argparse." },
  { id := "json-tool-main-cmd-wrong", pyFile := "Lib/json/tool.py", pyFns := ["main"]
    statement := "Not main(): an indent of 2 by default, infile 'in' by default, --json-lines that means --compact, indent options that do not exclude each other, a second file refused, the arguments not read."
    source := "Lib/json/tool.py:45-74", status := .proven
    prop := ``ToolArgs.ToolCmdWrong, thm := some ``ToolArgs.toolCmdWrong_proven
    notes := "Each is refuted on one command line." }
]

end PyLean.JsonMod
