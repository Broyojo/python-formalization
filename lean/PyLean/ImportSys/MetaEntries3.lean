import PyLean.Registry
import PyLean.ImportSys.MetaMsgProps
import PyLean.ImportSys.MetaDist2Props2

/-!
Registry entries for the last `importlib.metadata` rows: `_adapters` (`RawPolicy.fold`, `Message`),
`_text.FoldedCase.lower/split`, `Distribution._assemble_message/_normalized_name/files/
_read_files_egginfo_installed`, `Context.__init__`, `PathDistribution.__init__/_normalized_name`,
`entry_points`, `packages_distributions`, `_top_level_inferred` and `diagnose`.
-/

namespace PyLean.ImportSys.Meta

open PyLean.Registry PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

def MessageAll : Prop := ∀ (S O : Type), RawFoldRules (S := S) (O := O) ∧ MessageRules (S := S) (O := O) ∧
  MessageCallRules (S := S) (O := O) ∧ AsStringRules (S := S) (O := O) ∧ AssembleRules (S := S) (O := O)
theorem messageAll_proven : MessageAll := fun _ _ =>
  ⟨rawFoldRules_proven, messageRules_proven, messageCallRules_proven, asStringRules_proven, assembleRules_proven⟩

def FoldedCaseAll : Prop := ∀ (S O : Type), FcLowerRules (S := S) (O := O) ∧ FcSplitRules (S := S) (O := O)
theorem foldedCaseAll_proven : FoldedCaseAll := fun _ _ => ⟨fcLowerRules_proven, fcSplitRules_proven⟩

def DistRestAll : Prop := ∀ (S O : Type), CtxPdRules (S := S) (O := O) ∧ NormNameRules (S := S) (O := O)
theorem distRestAll_proven : DistRestAll := fun _ _ => ⟨ctxPdRules_proven, normNameRules_proven⟩

def FilesAll : Prop := ∀ (S O : Type), FilesRules (S := S) (O := O)
theorem filesAll_proven : FilesAll := fun _ _ => filesRules_proven

def PkgAll : Prop := ∀ (S O : Type), EntryPointsFnRules (S := S) (O := O) ∧ PkgDistRules (S := S) (O := O)
theorem pkgAll_proven : PkgAll := fun _ _ => ⟨entryPointsFnRules_proven, pkgDistRules_proven⟩

def DiagnoseAll : Prop := ∀ (S O : Type), DiagnoseRules (S := S) (O := O)
theorem diagnoseAll_proven : DiagnoseAll := fun _ _ => diagnoseRules_proven

def metaEntries3 : List Entry := [
  { id := "importsys-meta-message-repair", pyFile := "Lib/importlib/metadata/_adapters.py"
    pyFns := ["RawPolicy.fold", "Message.__new__", "Message.__init__", "Message._repair_headers",
      "Message.as_string", "Distribution._assemble_message"]
    statement := "RawPolicy.fold(name, value): self.linesep read (raising propagates); for str linesep and value the result is name + ': ' + linesep.join(textwrap.indent(value, 8 spaces).lstrip().splitlines()) + linesep (read again): continuation lines keep the 8-space indent, the first loses its leading whitespace; a non-str linesep's join, a non-str value's splitlines, and the second linesep read raising propagate in that order. Message(orig): object.__new__(cls) and vars(orig) raising propagate; the new instance's dictionary is orig's copied in, then __init__ replaces _headers (in place, orig never written) by _repair_headers(): KeyError('_headers') when absent, iter() raising propagates, every (key, value) pair kept in order with value redented (an empty or unindented str unchanged, an indented one textwrap.dedent(8 spaces + value); a non-str value returned when false or without a newline-plus-8-spaces, its truth/in/+ raising propagating), a non-2-tuple the unpacking ValueError; then self._payload raising propagates, a false one returns the pairs, a true one appends ('Description', self.get_payload()) and calls set_payload(''), each raising propagating. as_string(): RawPolicy() raising propagates; else email.message.Message.as_string with that policy. Distribution._assemble_message(text): the _adapters import, then email.message_from_string(text) raising propagate; else Message(parsed)."
    source := "Lib/importlib/metadata/_adapters.py:10-17, 78-120; Lib/importlib/metadata/__init__.py:545-550; Lib/textwrap.py (indent, dedent)"
    status := .proven, prop := ``MessageAll, thm := some ``messageAll_proven
    notes := "MetaMsg.lean (model; textwrap.indent/dedent on str mirrored locally, email parsing/rendering external), MetaMsgProps.RawFoldRules 1-5, MessageRules 1-21, MessageCallRules, AsStringRules 1-2, AssembleRules 1-3, dedent_example. Difftest md2_fold (rawFold itself: linesep \\n, \\r\\n, empty or X\\n; values over spaces, tabs, \\n, \\r, \\x0b, \\x1c, \\x85, \\u2028, \\u3000 and 8-space continuations; against RawPolicy().clone(linesep=...).fold) and md2_repair (msgCall itself: an email.message.Message whose _headers are random pairs, some of 1 or 3 items, and _payload empty or not; against Message(orig)._headers and _payload). Smoke on 3.15.2: RawPolicy().fold('X', 'a\\nb') == 'X: a\\n        b\\n', fold('X', '\\n  b') == 'X: b\\n', fold('X', '') == 'X: \\n'; the docstring message repairs to [('Name','Foo'), ('License','blah\\nde-blah'), ('Description','Desc\\n')] with payload '' and as_string 'Name: Foo\\nLicense: blah\\n        de-blah\\nDescription: Desc\\n\\n'. Scope: email.message.Message internals (as_string's generator, get_payload, set_payload) external. Wrong-function test: a fold without lstrip, or indenting the first line, fails RawFoldRules 2; reading linesep once fails 5; a __new__ sharing orig's dictionary (not copying) fails MessageCallRules (orig never written); a _repair_headers that drops the payload or does not reset it fails MessageRules 18; dedenting without the 8-space prefix fails 5; a repair that reorders pairs fails 14; as_string with the default policy fails AsStringRules 2. Message.__iter__ is excluded (the override returns super().__iter__(), identical to inheriting)." },
  { id := "importsys-meta-folded-case", pyFile := "Lib/importlib/metadata/_text.py"
    pyFns := ["FoldedCase.lower", "FoldedCase.split"]
    statement := "FoldedCase.lower() is method_cache'd: from an empty or consistent per-instance cache it returns str.lower(self) and a second call returns the same object without calling str.lower again. FoldedCase.split(splitter=' ', maxsplit=0): re.escape(splitter) on an int (any non-str, non-bytes-like) is TypeError('decoding to str: need a bytes-like object, int found'); maxsplit converted next (a non-int TypeError, past Py_ssize_t OverflowError); a bytes-like splitter then 'cannot use a bytes pattern on a string-like object'; else re.compile(escaped, IGNORECASE).split(self, maxsplit): a negative maxsplit no split, maxsplit 0 every match, empty matches splitting between every character, matching case-insensitively (FoldedCase('hello world').split('O') == ['hell', ' w', 'rld'])."
    source := "Lib/importlib/metadata/_text.py:90-99; Lib/importlib/metadata/_functools.py:8-87; Lib/re/__init__.py (escape, split); Modules/_sre/sre.c (pattern_split)"
    status := .proven, prop := ``FoldedCaseAll, thm := some ``foldedCaseAll_proven
    notes := "MetaMsg.fcLower (method_cache over lruCall), fcSplit/reSplit (a literal pattern under a case-insensitive character test ci; ASCII folding in the examples); MetaMsgProps.FcLowerRules 1-2, FcSplitRules 1-8 (examples by decide, checked on 3.15.2). Difftest md2_split (fcSplit itself: texts over aAbBxXoO .-_ and uncased non-ASCII, splitters str, bytes, int or None, maxsplit 0, small, negative, the Py_ssize_t edges, bools, None, a float) and md2_lower (fcLower twice; in CPython the second call returns the same object). Scope: the case-insensitive test is a parameter (sre's IGNORECASE on non-ASCII is not modelled; the instance is a str without user overrides). Wrong-function test: a case-sensitive split fails FcSplitRules 8; ignoring maxsplit fails 8 ('aXbxc'.split('x', 1)); a lower returning the instance unchanged fails FcLowerRules 1; a lower without the per-instance cache fails 2." },
  { id := "importsys-meta-dist-names", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["DistributionFinder.Context.__init__", "PathDistribution.__init__", "Distribution._normalized_name",
      "PathDistribution._normalized_name"]
    statement := "Context(**kwargs) updates the instance dictionary with the keywords (an existing name replaced in place); on a fresh context Context.path is then the path keyword, or sys.path without one. PathDistribution(path) stores _path, so read_text(filename) reads path.joinpath(filename); without _path that read is AttributeError. Distribution._normalized_name: self.name raising propagates; a str name gives Prepared.normalize(name). PathDistribution._normalized_name: self._path and str() of it raising propagate; a basename naming a .dist-info/.egg-info directory with a non-empty normalized name gives that, self.name never read; otherwise it falls back to Distribution._normalized_name."
    source := "Lib/importlib/metadata/__init__.py:563-566, 779-780, 1013-1047"
    status := .proven, prop := ``DistRestAll, thm := some ``distRestAll_proven
    notes := "MetaDist2.ctxInit/pdInit/pdReadTextSelf/distNormName/pdNormName; MetaDist2Props.CtxPdRules 1-5, NormNameRules 1-6 (2 through condense_eq: the model's fuel bound is the lowered length + 2). Difftest md2_pdnorm (pdNormName itself: a PathDistribution subclass whose name property is a random str, over str(Path(...)) paths with .dist-info, .egg-info and other suffixes, so the stem branch and the fallback both run). Context.__init__ and PathDistribution.__init__ are not difftested (stores only). Wrong-function test: an __init__ that does not store fails CtxPdRules 2-4; a PathDistribution._normalized_name that always reads the metadata fails NormNameRules 5; one never falling back fails 6; a Distribution._normalized_name without the normalization fails 2." },
  { id := "importsys-meta-files", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution.files", "Distribution._read_files_egginfo_installed"]
    statement := "Distribution.files: _read_files_distinfo() or _read_files_egginfo_installed() or _read_files_egginfo_sources(), each called only when the previous result is false; a None result is None with csv never imported; otherwise list(starmap(make_file, csv.reader(lines))) filtered by locate().exists(): csv.reader pulling lines lazily (a non-str line csv.Error), make_file's binding TypeError for 0 or more than 3 fields, PackagePath(name) with hash None for '' and FileHash(value) otherwise, size None for '' and int(size) otherwise, dist = self; a file whose locate().exists() is false skipped; list() ending at StopIteration and propagating anything else. An empty SOURCES.txt ('') gives []. _read_files_egginfo_installed: read_text('installed-files.txt') then getattr(self, '_path', None) (both raising propagate), None unless both are true; else a lazy map of '\"' + (subdir / name).resolve().relative_to(self.locate_file('').resolve(), walk_up=True).as_posix() + '\"' over text.splitlines(), any step raising propagating (StopIteration as RuntimeError)."
    source := "Lib/importlib/metadata/__init__.py:583-659; Modules/_csv.c (reader)"
    status := .proven, prop := ``FilesAll, thm := some ``filesAll_proven
    notes := "MetaDist2.distFiles/filesDrain/filesStep/csvRow/makeFile/egginfoInstalled/srcPull; MetaDist2Props.FilesRules 1-24 (one clause per branch). Not difftested: csv.reader is abstract (CsvM) and the three readers are other rows' models. Scope: csv.reader's dialect parsing is the abstract CsvM (start/feed/eof/notStr); pathlib, int() and FileHash external. Wrong-function test: an or-chain that calls all three readers fails 8 (stops at RECORD); one returning [] for None fails 11; a make_file that pads missing fields fails 17; keeping files whose locate().exists() is false fails 20; an egg-info reader that tests _path before reading the text fails 2 (order); quoting without '\"' fails 6. Possible weak finding, noted only: a blank line in RECORD gives a [] csv row and make_file() raises TypeError (missing 'name')." },
  { id := "importsys-meta-entry-points-pkgs", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["entry_points", "packages_distributions", "_top_level_inferred"]
    statement := "entry_points(**params): the globals _unique and distributions read in order, distributions() called, _unique(...) and iter() of it, each raising propagating; then every distribution's entry_points drained lazily into one EntryPoints and .select(**params) of it: the source's end or StopIteration ends, its other exceptions propagate, dist.entry_points raising propagates (StopIteration as RuntimeError), items appended in order, a distribution's StopIteration moving to the next. _top_level_inferred(dist): dist.files raising propagates; None files give nothing; else the set of _get_toplevel_name over the files, filtered to names without '.', a StopIteration ending the fill, other exceptions propagating, duplicates added once. packages_distributions(): for each distribution, _top_level_declared if non-empty else _top_level_inferred; per package the key inserted (at the end, with []) before dist.metadata['Name'] is read and appended (raising propagating); the loop's end returns the mapping."
    source := "Lib/importlib/metadata/__init__.py:1113-1125, 1147-1161, 1200-1206"
    status := .proven, prop := ``PkgAll, thm := some ``pkgAll_proven
    notes := "MetaDist2.entryPoints/epDrain, topLevelInferred/tliFill, packagesDistributions/pkgLoop/pdAppend; MetaDist2Props2.EntryPointsFnRules 1-13, PkgDistRules 1-14. Not difftested (module globals and the declared/inferred readers external). Scope: set iteration order is X.setOrder (abstract; the order of the empty set is empty). Wrong-function test: skipping _unique fails EntryPointsFnRules 4/6; returning the unselected entry points fails 6; stopping at the first distribution fails 12; keeping dotted names fails PkgDistRules 3; using both declared and inferred fails 9; appending to a new key's list without inserting it first (a KeyError on a plain dict) fails 11." },
  { id := "importsys-meta-diagnose", pyFile := "Lib/importlib/metadata/diagnose.py"
    pyFns := ["inspect", "run"]
    statement := "inspect(path): print('Inspecting', path) first, then Distribution.discover(path=[path]) drained, each raising propagating; nothing found prints nothing more; otherwise print('Found', n, 'packages:', end=' ') and then print(', '.join(dist.name for dist in dists)) with every name read first. run(): sys.path read and iterated (raising propagates), each path inspected in order, an exception stopping the loop."
    source := "Lib/importlib/metadata/diagnose.py:6-17"
    status := .proven, prop := ``DiagnoseAll, thm := some ``diagnoseAll_proven
    notes := "MetaDist2.mdInspect/mdRun/runLoop; MetaDist2Props2.DiagnoseRules 1-10. Not difftested (print, discover and sys.path external). Scope: print and sys.path external. Wrong-function test: printing the count without end=' ' or before draining fails 5; a run that skips failing paths fails 10." }
]

end PyLean.ImportSys.Meta
