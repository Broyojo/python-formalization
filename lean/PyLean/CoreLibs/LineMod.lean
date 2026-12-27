import PyLean.Registry
import PyLean.CoreLibs.LineMod.Rows

/-! Registry for Lib/linecache.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.LineMod

open PyLean.Registry

private def scope : String :=
  "Exact, and no other function has this outcome. os.stat, sys.path, sys.path_importer_cache, tokenize.open, the file, decode_source, warnings.warn, the loaders, specs and their attributes are any functions of the state: they may change both caches and raise. Scope limits: file names that are keys are str; the imports of os, sys and tokenize do not fail; module_globals and sys.path do not change during the call; an object that is no dict has no method get; entries have the two forms that the module makes; a list of lines is a value, though the cache shares it with the caller; a loader gives None or a str; the number of parents in _read_from_archive is bounded by a parameter. difftest/corelibs_linecache_diff.py runs scripted ones, which log every call."

def entries : List Registry.Entry := [
  { id := "linecache-source-unavailable", pyFile := "Lib/linecache.py"
    pyFns := ["_source_unavailable"]
    statement := "True for the empty name, and for a name that begins with '<' and ends with '>' but does not begin with '<frozen '; else False. Three wrong functions are refuted (frozen names too; the empty name available; the '>' not needed)."
    source := "Lib/linecache.py:64-71", status := .proven
    prop := ``UnavailableRow, thm := some ``unavailableRow_proven, notes := "The truth of the result is stated; for '' or a str the value is a bool." },
  { id := "linecache-bless-my-loader", pyFile := "Lib/linecache.py"
    pyFns := ["_bless_my_loader"]
    statement := "For a dict: None if __loader__ is missing or None and there is no __spec__. __loader__ if __spec__ is missing or None and __name__ == '__main__'. Else, for the loader attribute of the spec, None if it has none: if that is None, a DeprecationWarning 'Module globals is missing a __spec__.loader', and __loader__; if __loader__ is not None and != it, a DeprecationWarning 'Module globals; __loader__ != __spec__.loader', and __loader__; else the loader of the spec. Exceptions pass, also those of the warnings. Four wrong functions are refuted (only the spec; no warning; the spec's loader after the warning; __main__ not known)."
    source := "Lib/linecache.py:296-324", status := .proven
    prop := ``BlessRow, thm := some ``blessRow_proven, notes := scope },
  { id := "linecache-make-lazycache-entry", pyFile := "Lib/linecache.py"
    pyFns := ["_make_lazycache_entry"]
    statement := "None for an empty name and for any '<...>', frozen or not. Then TypeError 'module_globals must be a dict, not <type>' for an object that is neither None nor a dict; None for None and for a dict without __name__. The name is the name attribute of __spec__ if it is true, else __name__; then the loader of _bless_my_loader, then its get_source; None if one of the three is None; the attributes are asked in this order. Else the entry that calls get_source(name). Exceptions pass. Four wrong functions are refuted (__name__ always; the spec's name always; no TypeError; frozen names accepted)."
    source := "Lib/linecache.py:270-294", status := .proven
    prop := ``MakeLazyRow, thm := some ``makeLazyRow_proven, notes := "The entry is given as get_source and the name; that its function calls get_source(name) is the model of `source` in linecache-updatecache. " ++ scope },
  { id := "linecache-lazycache", pyFile := "Lib/linecache.py"
    pyFns := ["lazycache"]
    statement := "If the cache has an entry for the name: True for a lazy one, False for another, nothing changes. Else the entry of _make_lazycache_entry is put there, and True; or False if that is None. Exceptions pass. Three wrong functions are refuted (an entry replaced; True for each entry; nothing stored)."
    source := "Lib/linecache.py:246-267", status := .proven
    prop := ``LazycacheRow, thm := some ``lazycacheRow_proven, notes := scope },
  { id := "linecache-read-from-archive", pyFile := "Lib/linecache.py"
    pyFns := ["_read_from_archive"]
    statement := "None if sys.path_importer_cache is None. Else from parent to parent of the name, not the name itself, up to the root, which gives None: a finder without get_data, and one whose get_data(name) raises ImportError or OSError, is passed over; the first data are decoded and are the result, or None for a UnicodeDecodeError or SyntaxError. Other exceptions pass. Four wrong functions are refuted (the name itself asked; only the nearest finder; a SyntaxError that passes; no check for None)."
    source := "Lib/linecache.py:210-243", status := .proven
    prop := ``ArchiveRow, thm := some ``archiveRow_proven, notes := "The number of parents is bounded by a parameter. " ++ scope },
  { id := "linecache-updatecache", pyFile := "Lib/linecache.py"
    pyFns := ["updatecache"]
    statement := "The entry is taken out of the cache first and does not come back. [] for a name without a source, and for '<frozen ' names whose globals have no __file__, or None; their file is __file__. If os.stat finds the file, it is read. For a ValueError of it, []. For an OSError: the lazy entry that was in the cache, else a new one, is asked; if it gives None, []; if it gives a text, that is taken; if there is none, or it raises ImportError or OSError, the archive; if that has nothing, [] for an absolute name, else the first of sys.path under which os.stat finds the name, TypeError and AttributeError of the join and OSError and ValueError of os.stat being passed over; that file is read, or []. A text gives an entry without a time, its lines each with a newline. A file that is read gives the entry with size and time of os.stat; its last line gets a newline if it has none, and an empty file has one line; OSError, UnicodeDecodeError and SyntaxError give [] and no entry; the file is closed. Other exceptions pass, also those raised while an OSError is handled. Six wrong functions are refuted (the old entry kept; the lazy entry not used; a ValueError that passes; no archive; an empty file without lines; sys.path for absolute names)."
    source := "Lib/linecache.py:106-207", status := .proven
    prop := ``UpdateRow, thm := some ``updateRow_proven, notes := scope },
  { id := "linecache-getlines", pyFile := "Lib/linecache.py"
    pyFns := ["getlines"]
    statement := "The lines of an entry that is not lazy, without any call. Else the outcome of updatecache; after a MemoryError the cache is emptied and the result is []. Four wrong functions are refuted (always read again; the cache kept after a MemoryError; every exception caught; an entry without lines read again)."
    source := "Lib/linecache.py:32-44", status := .proven
    prop := ``GetlinesRow, thm := some ``getlinesRow_proven, notes := scope },
  { id := "linecache-getline", pyFile := "Lib/linecache.py"
    pyFns := ["getline"]
    statement := "getlines first, whose exceptions pass; then line lineno, counted from 1, or '' if there is none. Three wrong functions are refuted (counted from 0; from the end for negative numbers; nothing read below 1)."
    source := "Lib/linecache.py:22-29", status := .proven
    prop := ``GetlineRow, thm := some ``getlineRow_proven, notes := "lineno is an int. " ++ scope },
  { id := "linecache-again-law", pyFile := "Lib/linecache.py"
    pyFns := ["getlines", "updatecache"]
    statement := "For every file, all globals and whatever the calls do: if getlines gave lines, then in the state that it left getlines gives the same lines again, for any globals, without a call and without a change."
    source := "Lib/linecache.py:32-44,106-207", status := .proven
    prop := ``AgainLaw, thm := some ``againLaw_proven, notes := "[] is kept only for an empty text of a loader or of an archive; else the next call looks again." },
  { id := "linecache-quiet-law", pyFile := "Lib/linecache.py"
    pyFns := ["getline"]
    statement := "If each call raises only a MemoryError or what the source names at its place (os.stat: OSError, ValueError; loaders and get_data: ImportError, OSError; decode_source: UnicodeDecodeError, SyntaxError; the join: TypeError, AttributeError; opening, reading and closing: OSError, UnicodeDecodeError, SyntaxError; all others nothing else), then getline gives a str, for every name, number and state of the caches, and module_globals None or a dict."
    source := "Lib/linecache.py:22-44,106-243,270-324", status := .proven
    prop := ``QuietLaw, thm := some ``quietLaw_proven, notes := "Or the bound on the number of parents is reached, which stands for a path whose parents never end." },
  { id := "linecache-never-law", pyFile := "Lib/linecache.py"
    pyFns := []
    statement := "The docs: getline \"will never raise an exception\". So also if the opening or the reading of the file raises anything else. False: a LookupError of tokenize.open, as for a file that begins with `# coding: hex`, passes."
    source := "Lib/linecache.py:196-200", status := .refuted, bug := some "corelibs-linecache-getline-raises"
    prop := ``NeverLaw, thm := some ``neverLaw_refuted, notes := "bugs/corelibs-linecache-getline-raises.yaml" },
  { id := "linecache-checkcache", pyFile := "Lib/linecache.py"
    pyFns := ["checkcache"]
    statement := "For the name, or without one for every name that is in the cache at the beginning, in order, the entry being the one at its turn: nothing if there is none, if it is lazy, or if it has no time. Else os.stat of its file: the entry is dropped for an OSError or ValueError, and if the size or the time is another one. Other exceptions pass and end it. Five wrong functions are refuted (always all; the time not compared; an OSError keeps the entry; a ValueError passes; only the first name)."
    source := "Lib/linecache.py:74-103", status := .proven
    prop := ``CheckcacheRow, thm := some ``checkcacheRow_proven, notes := scope },
  { id := "linecache-stale-law", pyFile := "Lib/linecache.py"
    pyFns := ["checkcache"]
    statement := "For files that hold still while it runs, and os.stat raising nothing but OSError and ValueError: checkcache() leaves exactly the entries that are lazy, that have no time, or whose file has the size and the time of the entry, in their order, and changes nothing else."
    source := "Lib/linecache.py:74-103", status := .proven
    prop := ``StaleLaw, thm := some ``staleLaw_proven, notes := "The names in the cache are different, as the keys of a dict are." },
  { id := "linecache-clearcache", pyFile := "Lib/linecache.py"
    pyFns := ["clearcache"]
    statement := "The cache is empty afterwards; the interactive cache and all else stay. None. Exact. Three wrong functions are refuted (both caches; checkcache(); lazy entries kept)."
    source := "Lib/linecache.py:17-19", status := .proven
    prop := ``ClearRow, thm := some ``clearRow_proven, notes := scope },
  { id := "linecache-getlines-from-code", pyFile := "Lib/linecache.py"
    pyFns := ["_getlines_from_code", "_make_key"]
    statement := "The lines of the entry of the interactive cache for file name, qualified name and first line of the code object; [] without an entry. Nothing changes. Four wrong functions are refuted: three keys of only two of the three parts, and the cache of the files."
    source := "Lib/linecache.py:53-61", status := .proven
    prop := ``CodeLinesRow, thm := some ``codeLinesRow_proven, notes := "A code object is anything with these three attributes; they are a str, a str and an int. " ++ scope },
  { id := "linecache-getline-from-code", pyFile := "Lib/linecache.py"
    pyFns := ["_getline_from_code"]
    statement := "Line lineno of the lines of _getlines_from_code, counted from 1, not from the first line of the code; '' if there is none. Three wrong functions are refuted (counted from 0; counted from the first line; the cache of the files)."
    source := "Lib/linecache.py:47-51", status := .proven
    prop := ``CodeLineRow, thm := some ``codeLineRow_proven, notes := scope },
  { id := "linecache-register-code", pyFile := "Lib/linecache.py"
    pyFns := ["_register_code"]
    statement := "The entry has the length of the text, no time, its lines each with a newline, and the name. It is put into the interactive cache for the code object and then for those among its constants and theirs, the last constant first, in place of an older entry. Four wrong functions are refuted (the code object alone; lines without newlines; one level of constants; an older entry kept)."
    source := "Lib/linecache.py:327-339", status := .proven
    prop := ``RegisterRow, thm := some ``registerRow_proven, notes := "The number of code objects is bounded by a parameter. co_consts and the test for code objects are functions without effects. " ++ scope },
  { id := "linecache-register-law", pyFile := "Lib/linecache.py"
    pyFns := ["_register_code", "_make_key", "_getlines_from_code"]
    statement := "After _register_code, _getlines_from_code gives the lines of the text for a code object if its file name, qualified name and first line are those of the code, or of a code object that is reached from it through constants, at any depth; for every other code object it gives what it gave before."
    source := "Lib/linecache.py:53-61,327-339", status := .proven
    prop := ``RegisterLaw, thm := some ``registerLaw_proven, notes := "Reached is stated by an inductive relation, not by the loop." }]
end PyLean.CoreLibs.LineMod
