import PyLean.Registry
import PyLean.CoreLibs.TraceMod.SourceWrong
import PyLean.CoreLibs.TraceMod.WriteLaw

/-! Lib/trace.py, CPython 3.15.2: the entries for names, constructors, hooks and files. -/

namespace PyLean.CoreLibs.TraceMod
open PyLean.Registry

def NamesAll : Prop := ModnameLaw modname ∧ FullLaw fullmodname ∧ InitLaw ignoreInit
theorem namesAll_proven : NamesAll := ⟨modname_law, full_law, init_law⟩
def NamesWrong : Prop := ¬ModnameLaw wMo1 ∧ ¬ModnameLaw wMo2 ∧ ¬ModnameLaw wMo3 ∧ ¬ModnameLaw wMo4 ∧ ¬FullLaw wFu1 ∧ ¬FullLaw wFu2 ∧ ¬FullLaw wFu3 ∧ ¬FullLaw wFu4 ∧
  ¬InitLaw wIn1 ∧ ¬InitLaw wIn2 ∧ ¬InitLaw wIn3 ∧ ¬InitLaw wIn4 ∧ ¬InitLaw wIn5
theorem namesWrong_proven : NamesWrong := ⟨wMo1_no, wMo2_no, wMo3_no, wMo4_no, wFu1_no, wFu2_no, wFu3_no, wFu4_no, wIn1_no, wIn2_no, wIn3_no, wIn4_no, wIn5_no⟩
def CovAll : Prop := CovLaw @covInit ∧ ResultsLaw @results
theorem covAll_proven : CovAll := ⟨cov_law, results_law⟩
def CovWrong : Prop := ¬CovLaw @wCv1 ∧ ¬CovLaw @wCv2 ∧ ¬CovLaw @wCv3 ∧ ¬CovLaw @wCv4 ∧ ¬CovLaw @wCv5 ∧ ¬CovLaw @wCv6 ∧ ¬CovLaw @wCv7 ∧ ¬ResultsLaw @wRs1 ∧ ¬ResultsLaw @wRs2 ∧ ¬ResultsLaw @wRs3
theorem covWrong_proven : CovWrong := ⟨wCv1_no, wCv2_no, wCv3_no, wCv4_no, wCv5_no, wCv6_no, wCv7_no, wRs1_no, wRs2_no, wRs3_no⟩
def TracerAll : Prop := TraceInitLaw @traceInit ∧ DefaultLaw @traceInit
theorem tracerAll_proven : TracerAll := ⟨traceInit_law, default_law⟩
def TracerWrong : Prop := ¬TraceInitLaw @wTi1 ∧ ¬TraceInitLaw @wTi2 ∧ ¬TraceInitLaw @wTi3 ∧ ¬TraceInitLaw @wTi4 ∧ ¬TraceInitLaw @wTi5
theorem tracerWrong_proven : TracerWrong := ⟨wTi1_no, wTi2_no, wTi3_no, wTi4_no, wTi5_no⟩
def FunctionAll : Prop := FunctionLaw @functionOf ∧ TrackLaw @trackcallers ∧ CountsLaw @countfuncs
theorem functionAll_proven : FunctionAll := ⟨function_law, track_law, counts_law⟩
def FunctionWrong : Prop := ¬FunctionLaw @wFo1 ∧ ¬FunctionLaw @wFo2 ∧ ¬FunctionLaw @wFo3 ∧ ¬FunctionLaw @wFo4 ∧ ¬FunctionLaw @wFo5 ∧ ¬TrackLaw @wTr1 ∧ ¬TrackLaw @wTr2 ∧ ¬TrackLaw @wTr3 ∧ ¬TrackLaw @wTr4 ∧
  ¬CountsLaw @wCf1 ∧ ¬CountsLaw @wCf2 ∧ ¬CountsLaw @wCf3
theorem functionWrong_proven : FunctionWrong := ⟨wFo1_no, wFo2_no, wFo3_no, wFo4_no, wFo5_no, wTr1_no, wTr2_no, wTr3_no, wTr4_no, wCf1_no, wCf2_no, wCf3_no⟩
def HooksAll : Prop := LtLaw @globalLt ∧ LocalLaw false @localTrace ∧ LocalLaw true @localTraceCount
theorem hooksAll_proven : HooksAll := ⟨lt_law, local_law, localCount_law⟩
def HooksWrong : Prop := ¬LtLaw @wLt1 ∧ ¬LtLaw @wLt2 ∧ ¬LtLaw @wLt3 ∧ ¬LtLaw @wLt4 ∧ ¬LocalLaw false @wLo1 ∧ ¬LocalLaw false @wLo2 ∧ ¬LocalLaw false @wLo3 ∧ ¬LocalLaw false @localTraceCount ∧
  ¬LocalLaw true @wLc1 ∧ ¬LocalLaw true @wLc2 ∧ ¬LocalLaw true @localTrace
theorem hooksWrong_proven : HooksWrong := ⟨wLt1_no, wLt2_no, wLt3_no, wLt4_no, wLo1_no, wLo2_no, wLo3_no, wLo4_no, wLc1_no, wLc2_no, wLc3_no⟩
def SourceAll : Prop := StringsLaw @findStrings ∧ ExecLaw @executable ∧ FileLaw @writeFile
theorem sourceAll_proven : SourceAll := ⟨strings_law, exec_law, file_law⟩
def SourceWrong : Prop := ¬StringsLaw @wSt1 ∧ ¬StringsLaw @wSt2 ∧ ¬StringsLaw @wSt3 ∧ ¬StringsLaw @wSt4 ∧ ¬ExecLaw @wEx1 ∧ ¬ExecLaw @wEx2 ∧ ¬ExecLaw @wEx3 ∧ ¬ExecLaw @wEx4 ∧
  ¬FileLaw @wWf1 ∧ ¬FileLaw @wWf2 ∧ ¬FileLaw @wWf3 ∧ ¬FileLaw @wWf4 ∧ ¬FileLaw @wWf5 ∧ ¬FileLaw @wWf6
theorem sourceWrong_proven : SourceWrong := ⟨wSt1_no, wSt2_no, wSt3_no, wSt4_no, wEx1_no, wEx2_no, wEx3_no, wEx4_no, wWf1_no, wWf2_no, wWf3_no, wWf4_no, wWf5_no, wWf6_no⟩
def WriteAll : Prop := WriteLaw @writeResults
theorem writeAll_proven : WriteAll := write_law
def WriteWrong : Prop := ¬WriteLaw @wWr1 ∧ ¬WriteLaw @wWr2 ∧ ¬WriteLaw @wWr3 ∧ ¬WriteLaw @wWr4 ∧ ¬WriteLaw @wWr5 ∧ ¬WriteLaw @wWr6 ∧ ¬WriteLaw @wWr7 ∧ ¬WriteLaw @wWr8 ∧ ¬WriteLaw @wWr9
theorem writeWrong_proven : WriteWrong := ⟨wWr1_no, wWr2_no, wWr3_no, wWr4_no, wWr5_no, wWr6_no, wWr7_no, wWr8_no, wWr9_no⟩

def test : String := "Direct test: difftest/corelibs_trace_files.py --cases 20000, seeds 1 to 4: the real functions, with the outside scripted; the answer or the exception, the objects afterwards and the log of calls in order compared."

def moreEntries : List PyLean.Registry.Entry := [
  { id := "trace-names", pyFile := "Lib/trace.py", pyFns := ["_modname", "_fullmodname", "_Ignore.__init__"]
    statement := "_modname(path): the exception of os.fspath, or the last component of the path without its extension (its last dot and what follows, if something other than a dot stands before it), a str or bytes as the path is. _fullmodname(path): the first entry of sys.path that fails decides: one that is no path raises, bytes give a TypeError of startswith, and an entry that is the path itself gives an IndexError 'string index out of range'. Else the longest entry that stands before the path with a slash behind it is cut off with that slash (none: nothing is cut); the answer is what is left with dots for the slashes, without its extension and without the dots at its front. _Ignore(modules, dirs): None or a false argument is empty; the modules are read first, then the directories, and the first exception goes out; the object has the modules as a set, the directories normalized in their order, and knows that '<string>' is ignored."
    source := "Lib/trace.py:117-122, :124-150, :68-72", status := .proven, prop := ``NamesAll, thm := some ``namesAll_proven
    notes := s!"Limits: POSIX (normcase changes nothing, there are no drives and no altsep). _fullmodname: the path is a text. __init__: modules and directories that are bytes are not considered; for another item its exception is given; bool() of an argument has no other effect. {test}" },
  { id := "trace-names-wrong", pyFile := "Lib/trace.py", pyFns := ["_modname", "_fullmodname", "_Ignore.__init__"]
    statement := "Thirteen wrong functions do not have the laws of trace-names. _modname: the extension left; the directory left; cut at the first dot; a path object refused. _fullmodname: the first entry in place of the longest; the slash behind the entry not asked for; the dots at the front left; no IndexError. __init__: the directories read first; not normalized; bool() of the modules not asked; '<string>' not known; a module twice."
    source := "Lib/trace.py:117-122, :124-150, :68-72", status := .proven, prop := ``NamesWrong, thm := some ``namesWrong_proven
    notes := "Names.lean." },
  { id := "trace-results", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.__init__", "Trace.results"]
    statement := "CoverageResults(counts, calledfuncs, infile, callers, outfile): None for a dict is a new empty one; self.counts is the very dict that was given, the functions and callers are copies, counter is a copy of the counts as they were. If infile is true it is opened once, pickle.load runs once, and the file is closed in any case; three items, each a dict or None, are merged as update does (into counts too, so into the argument). An OSError, EOFError or ValueError of that, another number of items among them, is told on stderr as 'Skipping counts file %r: %s' and an end of line, and nothing is merged; any other exception goes out, as does one of repr(), str() or stderr. Trace.results(): this constructor with the counts, functions, callers, infile and outfile of the tracer. The counts of the tracer are those of the result afterwards, so a file is merged into them; nothing else of the tracer changes, and nothing if it raises."
    source := "Lib/trace.py:153-177, :598-602", status := .proven, prop := ``CovAll, thm := some ``covAll_proven
    notes := s!"Limits: the arguments are dicts with int values or None; what is loaded is three dicts with int values (or None), another number of items, or an object that cannot be unpacked; the outside functions are any functions of the world. That each call of results() with an infile adds the file once more follows from the last sentence. {test}" },
  { id := "trace-results-wrong", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.__init__", "Trace.results"]
    statement := "Ten wrong functions do not have the laws of trace-results. __init__: counter with the file merged; the dicts of the file taken in place of the merged ones; every exception skipped; a ValueError not skipped; infile not read; an exception of closing lost after one of pickle.load; counts a copy. results: the tracer's counts left; infile left out; callers left out."
    source := "Lib/trace.py:153-177, :598-602", status := .proven, prop := ``CovWrong, thm := some ``covWrong_proven
    notes := "Init.lean." },
  { id := "trace-init", pyFile := "Lib/trace.py", pyFns := ["Trace.__init__"]
    statement := "Trace(count=1, trace=1, countfuncs=0, countcallers=0, ignoremods=(), ignoredirs=(), infile=None, outfile=None, timing=False): first the _Ignore object, whose exception goes out before anything else; then timing is asked and, if true, the clock read once for start_time, else that is None. Then the handlers, in this order of questions, each with bool() and an exception going out: countcallers gives globaltrace_trackcallers; countfuncs gives globaltrace_countfuncs; both without a localtrace; trace and count give globaltrace_lt with localtrace_trace_and_count; trace alone localtrace_trace; count alone localtrace_count; trace and count are asked again where the source does it. If all are false there is no handler and donothing is 1, else it is 0. All dicts are new and empty, infile, outfile and trace are the arguments. Trace() traces and counts without a clock."
    source := "Lib/trace.py:392-439", status := .proven, prop := ``TracerAll, thm := some ``tracerAll_proven
    notes := s!"Limits: those of _Ignore.__init__ in trace-names; None, ints, texts and other objects, whose bool() may raise and change, are considered as arguments. That pathtobasename and _caller_cache are empty dicts is asserted by the test alone. {test}" },
  { id := "trace-init-wrong", pyFile := "Lib/trace.py", pyFns := ["Trace.__init__"]
    statement := "Five wrong functions do not have the law of trace-init: count and trace exchanged; countcallers and countfuncs exchanged; donothing always 0; trace asked only once; the clock always read."
    source := "Lib/trace.py:392-439", status := .proven, prop := ``TracerWrong, thm := some ``tracerWrong_proven
    notes := "Init.lean." },
  { id := "trace-functions", pyFile := "Lib/trace.py", pyFns := ["Trace.file_module_function_of", "Trace.globaltrace_trackcallers", "Trace.globaltrace_countfuncs"]
    statement := "file_module_function_of(frame): the file name; None for an empty one, else its last component without extension; and the function name, with the class and a dot before it if a class is known. For a code object in _caller_cache what is kept there is used and nothing outside is asked. Else None is kept first; then: exactly one function among gc.get_referrers(code), exactly one dict among those of the function, exactly one object with a __bases__ among those of the dict, each of them asked in order; its __name__ is the class, and is kept. If one step does not find exactly one, there is no class. An exception goes out, with None kept. globaltrace_trackcallers: for 'call' this is asked for the frame, then for its f_back, and the pair (parent, this) gets the value 1, as the last key if it is new; an exception goes out with no pair added, and without an f_back it is an AttributeError. globaltrace_countfuncs: the same for the frame alone. For another event nothing happens. Both answer None."
    source := "Lib/trace.py:470-509, :511-520, :522-529", status := .proven, prop := ``FunctionAll, thm := some ``functionAll_proven
    notes := s!"Limits: names are texts; equal code objects have one number; get_referrers, __bases__ and __name__ are any functions of the world, __name__ is a text. {test}" },
  { id := "trace-functions-wrong", pyFile := "Lib/trace.py", pyFns := ["Trace.file_module_function_of", "Trace.globaltrace_trackcallers", "Trace.globaltrace_countfuncs"]
    statement := "Twelve wrong functions do not have the laws of trace-functions. file_module_function_of: a kept None looked up again; the first of several functions taken; None not kept; '' for None as module; one key for all code. trackcallers: caller and called exchanged; every event; the pairs counted; no exception without f_back. countfuncs: the calls counted; every event; the cache not used."
    source := "Lib/trace.py:470-509, :511-520, :522-529", status := .proven, prop := ``FunctionWrong, thm := some ``functionWrong_proven
    notes := "Hooks.lean." },
  { id := "trace-hooks", pyFile := "Lib/trace.py", pyFns := ["Trace.globaltrace_lt", "Trace.localtrace_trace", "Trace.localtrace_trace_and_count"]
    statement := "globaltrace_lt: None, with nothing done, for an event other than 'call' and if __file__ of the globals is missing, None, '' or 0; a TypeError if it is another int. Else _Ignore.names is asked with the file and its module name, and what it learns is kept; None if it is ignored; else ' --- modulename: %s, funcname: %s' and an end of line are printed if self.trace is true, and the answer is self.localtrace, or an AttributeError if there is none. localtrace_trace: for 'line', if start_time is not None and not 0, the clock is read and the difference is printed with two digits and a space; then linecache.getline is asked; then 'name(line)' with the last component of the file name, and ': ', a space and the line, or an end of line if the line is empty. localtrace_trace_and_count: the same, and before it the count of (file, line) is one more than it was, 1 if there was none, also if printing raises. For another event nothing happens. The answer is self.localtrace. The first exception of the clock, the line, a write, a line number of more than 4300 digits or a time that is no float goes out."
    source := "Lib/trace.py:531-552, :573-588, :554-571", status := .proven, prop := ``HooksAll, thm := some ``hooksAll_proven
    notes := s!"Limits: names are texts, line numbers ints, the times ints or floats, __file__ None, a text or an int. The laws use that of _Ignore.names (trace-ignore). {test}" },
  { id := "trace-hooks-wrong", pyFile := "Lib/trace.py", pyFns := ["Trace.globaltrace_lt", "Trace.localtrace_trace", "Trace.localtrace_trace_and_count"]
    statement := "Eleven wrong functions do not have the laws of trace-hooks. globaltrace_lt: localtrace for ignored modules; always printed; the answer of names not kept; None without a localtrace. localtrace_trace: every event; no time; a line that is missing written as an empty one; the count changed too. localtrace_trace_and_count: not counted if printing raises; no time; not counted at all."
    source := "Lib/trace.py:531-552, :573-588, :554-571", status := .proven, prop := ``HooksWrong, thm := some ``hooksWrong_proven
    notes := "Hooks.lean." },
  { id := "trace-sources", pyFile := "Lib/trace.py", pyFns := ["_find_strings", "_find_executable_linenos", "CoverageResults.write_results_file"]
    statement := "_find_strings(filename, encoding=None): the lines, each once with the value 1, of the string tokens that are the first token or come right after an INDENT; the file is closed in any case, an exception of that wins, then one of the tokenizer. _find_executable_linenos(filename): the source is read through tokenize.open and closed; an OSError of that is told on stderr as 'Not printing coverage data for %r: %s', and the answer is {}; else it is compiled, and the answer is the lines of the code (_find_lines) without those that _find_strings gives for the encoding of the source; every other exception goes out. write_results_file(path, lines, lnotab, lines_hit, encoding=None): an OSError of opening is told on stderr as 'trace: Could not open %r for writing: %s - skipping', and the answer is (0, 0). Else for each line, numbered from 1: its count to 5 places, a colon and a space if it is in lines_hit; '>>>>>> ' if it is in lnotab and has no '#pragma NO COVER'; else seven spaces; and then the line with its tabs expanded to 8. The answer is the number of the first kind, and of the first two. The file is closed in any case; a count of more than 4300 digits and an exception of a write go out after what was written."
    source := "Lib/trace.py:353-374, :376-388, :299-329", status := .proven, prop := ``SourceAll, thm := some ``sourceAll_proven
    notes := s!"Limits: the files, the tokenizer, compile and stderr are any functions of the world; the tokens come as one list with the exception that ends them, so the reads of the tokenizer are not told apart; a code object is given as in trace-lines; the counts are ints, the lines texts. {test}" },
  { id := "trace-sources-wrong", pyFile := "Lib/trace.py", pyFns := ["_find_strings", "_find_executable_linenos", "CoverageResults.write_results_file"]
    statement := "Fourteen wrong functions do not have the laws of trace-sources. _find_strings: every string; its first line only; the first token not taken; the file not closed after an exception. _find_executable_linenos: the strings left in; every exception told; none told; the encoding not passed on. write_results_file: a line with the pragma left out; numbered from 0; a tab as one space; an OSError going out; the two numbers exchanged; the file not closed after an exception."
    source := "Lib/trace.py:353-374, :376-388, :299-329", status := .proven, prop := ``SourceWrong, thm := some ``sourceWrong_proven
    notes := "SourceWrong.lean." },
  { id := "trace-write", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.write_results"]
    statement := "write_results(show_missing=True, summary=False, coverdir=None, *, ignore_missing_files=False). If there are called functions: an empty line, 'functions called:', and one line for each, sorted. If there are callers: an empty line, 'calling relationships:', and the sorted pairs, in blocks of one calling file with an empty line and '*** file ***' at the head, '  -->' and the file where the called file is not the calling one and not that of the arrow before in the block. Then for each file of the counts, in the order of the dict, with its lines and counts: a name in '<' and '>' is passed over; '.pyc' becomes '.py'; with ignore_missing_files a file that is not there is passed over; the directory and module are those of the file, or coverdir, which is made, and the full module name; the executable lines are looked for if show_missing is true, else there are none; the source is read, its encoding found, the file closed in any case; write_results_file gets the path 'module.cover' in the directory, the source, these lines, the counts of this file and the encoding. With summary and a file that has lines: a heading and for each module, sorted, the lines, the percentage to one digit, module and file. At last, if outfile is true, the three dicts are pickled into it, protocol 1, and it is closed; an OSError of that is told on stderr as \"Can't save counts files because %s\". The first other exception, of any step, ends it there. The answer is None."
    source := "Lib/trace.py:203-297", status := .proven, prop := ``WriteAll, thm := some ``writeAll_proven
    notes := s!"Limits: POSIX; coverdir is None or a text; the dicts are such as Trace makes them: names are texts and a module is None exactly if its file name is empty; os.path.isfile, abspath, makedirs, linecache, detect_encoding, pickle.dump, _find_executable_linenos and write_results_file (trace-sources) are any functions of the world, and what the last returns are ints. That the dicts are pickled themselves with protocol 1 is asserted by the test. {test}" },
  { id := "trace-write-wrong", pyFile := "Lib/trace.py", pyFns := ["CoverageResults.write_results"]
    statement := "Nine wrong functions do not have the law of trace-write: the functions not sorted; the arrow left out; '.pyc' kept; missing files always passed over; coverdir not made; an exception of closing the source lost; the heading of the summary without a module; an OSError at the end going out; the counts of all files given for each."
    source := "Lib/trace.py:203-297", status := .proven, prop := ``WriteWrong, thm := some ``writeWrong_proven
    notes := "WriteLaw.lean." }]
end PyLean.CoreLibs.TraceMod
