import PyLean.Registry
import PyLean.ImportSys.MetaRest

/-!
Registry entries for `importlib.metadata` (`Lib/importlib/metadata/{__init__,_text,_adapters,
_collections,_context,_functools,_itertools}.py`, CPython 3.15.2). Model: `ImportSys/MetaText.lean`
(the string parsers), `MetaEp.lean` (`EntryPoint`, `EntryPoints`), `MetaDist.lean`
(`Distribution`, `discover`, `Prepared`, `Lookup`, `PathDistribution`), `MetaHelpers.lean` (the
helper modules), all over the `Rsrc` dispatcher, so every attribute read, call, truth test,
`==`, `repr` and `hash` may raise or run user code. Properties: `MetaTextProps*.lean`,
`MetaProps*.lean`. Difftest: `md_*` in `difftest/importsys_meta.py` (the parsers, `Pair`,
`Sectioned`, the requirement conversion, `EntryPoints` from text, `Lookup`, `quoted_marker`).
Second-round properties: `MetaFix.lean`, `MetaFix2.lean`; third round: `MetaFix3.lean`. Scope: re-entrancy of user callbacks
into the same object is not modelled beyond the state they thread (the `discover` chain object
included); `email` parsing (`_assemble_message`, `Message.__new__`) is an external.
-/

namespace PyLean.ImportSys.Meta

open PyLean.Registry

def SectionRulesAll : Prop := ∀ (S O : Type), SectionRules (S := S) (O := O) ∧ FileHashPairRules ∧
  SectionRules2 (S := S) (O := O) ∧ EpsRules2 (S := S) (O := O)
theorem sectionRulesAll_proven : SectionRulesAll :=
  fun _ _ => ⟨sectionRules_proven, fileHashPairRules_proven, sectionRules2_proven, epsRules2_proven⟩

def EntryPointRulesAll : Prop := ∀ (S O : Type), EntryPointRules (S := S) (O := O) ∧ EpParseRules ∧
  EpInitRules (S := S) (O := O) ∧ EpAccessRules (S := S) (O := O) ∧ EpLoadRules (S := S) (O := O) ∧
  EpMatchRules (S := S) (O := O) ∧ EpReprHashRules (S := S) (O := O) ∧ MatchesStopRules (S := S) (O := O) ∧
  EpForRules (S := S) (O := O) ∧ EpParseTrailRules ∧ EpGrammarRules
theorem entryPointRulesAll_proven : EntryPointRulesAll := fun _ _ => ⟨entryPointRules_proven, epParseRules_proven,
  epInitRules_proven, epAccessRules_proven, epLoadRules_proven, epMatchRules_proven, epReprHashRules_proven,
  matchesStopRules_proven, epForRules_proven, epParseTrailRules_proven, epGrammarRules_proven⟩

def EntryPointsRulesAll : Prop := ∀ (S O : Type), EntryPointsRules (S := S) (O := O) ∧ EpsRules2 (S := S) (O := O) ∧
  PnfStrRules (S := S) (O := O)
theorem entryPointsRulesAll_proven : EntryPointsRulesAll :=
  fun _ _ => ⟨entryPointsRules_proven, epsRules2_proven, pnfStrRules_proven⟩

def DistRulesAll : Prop := ∀ (S O : Type), DistRules (S := S) (O := O) ∧ QuotedMarkerRules ∧ DistRules2 (S := S) (O := O)
theorem distRulesAll_proven : DistRulesAll := fun _ _ => ⟨distRules_proven, quotedMarkerRules_proven, distRules2_proven⟩

def DiscoverRulesAll : Prop := ∀ (S O : Type), DiscoverRules (S := S) (O := O) ∧ DiscoverRules2 (S := S) (O := O) ∧
  ModRules (S := S) (O := O) ∧ EvalOrderRules (S := S) (O := O)
theorem discoverRulesAll_proven : DiscoverRulesAll :=
  fun _ _ => ⟨discoverRules_proven, discoverRules2_proven, modRules_proven, evalOrderRules_proven⟩

def PreparedLookupRulesAll : Prop := ∀ (S O : Type), PreparedLookupRules (S := S) (O := O) ∧ NormalizeRules ∧
  PathDistRules2 (S := S) (O := O)
theorem preparedLookupRulesAll_proven : PreparedLookupRulesAll :=
  fun _ _ => ⟨preparedLookupRules_proven, normalizeRules_proven, pathDistRules2_proven⟩

def PathDistRulesAll : Prop := ∀ (S O : Type), PathDistRules (S := S) (O := O) ∧ NameFromStemRules ∧
  PathDistRules2 (S := S) (O := O) ∧ EvalOrderRules (S := S) (O := O) ∧ ReadTextGroupRules (S := S) (O := O) ∧
  NameFromStemDotRules ∧ TopLevelFinalRules (S := S) (O := O)
theorem pathDistRulesAll_proven : PathDistRulesAll :=
  fun _ _ => ⟨pathDistRules_proven, nameFromStemRules_proven, pathDistRules2_proven, evalOrderRules_proven,
    readTextGroupRules_proven, nameFromStemDotRules_proven, topLevelFinalRules_proven⟩

def HelperRulesAll : Prop := ∀ (S O : Type), HelperRules (S := S) (O := O) ∧ ItertoolsRules (S := S) (O := O) ∧
  ContextRules (S := S) (O := O) ∧ EtExitRules (S := S) (O := O) ∧ WrapsRules (S := S) (O := O) ∧
  UeStopRules (S := S) (O := O) ∧ UeGenRules (S := S) (O := O)
theorem helperRulesAll_proven : HelperRulesAll := fun _ _ => ⟨helperRules_proven, itertoolsRules_proven,
  contextRules_proven, etExitRules_proven, wrapsRules_proven, ueStopRules_proven, ueGenRules_proven⟩

def LoadJsonAll : Prop := ∀ (S O : Type), LoadJsonRules (S := S) (O := O)
theorem loadJsonAll_proven : LoadJsonAll := fun _ _ => loadJsonRules_proven

def TextAdapterRulesAll : Prop := ∀ (S O : Type), TextAdapterRules (S := S) (O := O) ∧ FoldedCaseRules (S := S) (O := O) ∧
  FcIndexAbsentRules (S := S) (O := O)
theorem textAdapterRulesAll_proven : TextAdapterRulesAll :=
  fun _ _ => ⟨textAdapterRules_proven, foldedCaseRules_proven, fcIndexAbsentRules_proven⟩

def DistFnAll : Prop := ∀ (S O : Type), DistFnRules (S := S) (O := O)
theorem distFnAll_proven : DistFnAll := fun _ _ => distFnRules_proven

def TopNameAll : Prop := ∀ (S O : Type), TopNameRules (S := S) (O := O)
theorem topNameAll_proven : TopNameAll := fun _ _ => topNameRules_proven

def EtStateAll : Prop := ∀ (S O : Type), EtStateRules (S := S) (O := O)
theorem etStateAll_proven : EtStateAll := fun _ _ => etStateRules_proven

def metaEntries : List Entry := [
  { id := "importsys-meta-sectioned", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Sectioned.read", "Sectioned.valid", "Sectioned.section_pairs", "FileHash.__init__",
      "FileHash.__repr__"]
    statement := "Sectioned.read strips each line, calls filter_ (any callable; StopIteration from it ends the generator, other exceptions propagate), skips rejected lines, turns a kept [name] line into the current section and yields Pair(section, line) for the others; filter_=None keeps the non-empty lines; valid is the empty line itself, False for '#...', True otherwise; section_pairs drops lines before the first section and the first Pair.parse failure propagates. FileHash(spec) splits at the first '=' (no '=' gives value ''), repr '<FileHash mode: M value: V>'. Pair.parse and extras' findall(r'\\w+') are pinned too. Second round (SectionRules2, EpsRules2 11-14): read(filter_=None) names a section on a non-empty [x] line and yields Pair(name, line) for other non-empty lines; a filter result whose truth test raises StopIteration ends the loop, anything else propagates; section_pairs is read(filter_=valid)'s named pairs parsed in order ('[g]' then 'k = v' gives [(g, k, v)]), valid rejecting blank and '#' lines."
    source := "Lib/importlib/metadata/__init__.py:116-137, 392-396; Lib/importlib/metadata/_collections.py:32-34"
    status := .proven, prop := ``SectionRulesAll, thm := some ``sectionRulesAll_proven
    notes := "Wrong-function test: a read that yields section headers, keeps rejected lines or swallows a filter exception fails clauses 3-6; a valid returning True for '#x' fails 9; FileHash splitting at the last '=' fails clause 1 on 'a=b=c'. Smoke on 3.15.2: FileHash('sha256') repr '<FileHash mode: sha256 value: >', Pair.parse('x') TypeError 'Pair.__new__() missing 1 required positional argument: 'value''. Difftest md_read, md_pair, md_fh, md_sp. Second round: a section_pairs that never sets the section fails SectionRules2 6; a read(filter_=None) dropping non-empty lines fails SectionRules2 1-2; one treating a raising __bool__ as false fails 4. Smoke on 3.15.2: _from_text_for('x\\n[g]\\n# c\\nn = m:a\\n\\n[h]\\nk=v') gives (n, m:a, g), (k, v, h)." },
  { id := "importsys-meta-pair", pyFile := "Lib/importlib/metadata/_collections.py"
    pyFns := ["Pair.parse"]
    statement := "Pair.parse(text): with an '=', Pair(name.strip(), value.strip()) of the parts before and after the first '='; without one, the namedtuple's TypeError (missing 'value')."
    source := "Lib/importlib/metadata/_collections.py:32-34"
    status := .proven, prop := ``SectionRulesAll, thm := some ``sectionRulesAll_proven
    notes := "Clauses 4-5 of FileHashPairRules. Wrong-function test: splitting at the last '=' or not stripping fails clause 4; returning (text, '') without '=' fails clause 5. Difftest md_pair." },
  { id := "importsys-meta-entrypoint", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["EntryPoint.__init__", "EntryPoint._match",
      "EntryPoint.extras", "EntryPoint.load", "EntryPoint._for", "EntryPoint.matches",
      "EntryPoint._disallow_dist", "EntryPoint.__lt__", "EntryPoint.__eq__",
      "EntryPoint.__setattr__", "EntryPoint.__repr__", "EntryPoint.__hash__"]
    statement := "EntryPoint(name, value, group) matches the pattern (?P<module>[\\w.]+)\\s*(:\\s*(?P<attr>[\\w.]+)\\s*)?((?P<extras>\\[.*\\])\\s*)?$ as sre does: epParse s = some (module, attr, extras) exactly when s is module, whitespace, optional ':' ws attr ws, optional '[' text-without-newline ']' ws, and nothing else (EpGrammarRules, so 'm:a!' and 'm [x]y' are no match), a non-matching str is ValueError(msg, value), other values as below; module/attr/extras read the groups; load imports the module (exception propagates) then getattr per non-empty dotted part (first exception propagates); matches raises ValueError for dist= before reading attributes, compares each parameter with ==, stops at the first false truth, StopIteration from getattr becomes RuntimeError; __eq__/__lt__ call other._key() (exception propagates) and compare tuples; __setattr__ always raises AttributeError('EntryPoint objects are immutable.'); __repr__ reprs name, value, group in order; __hash__ is tuple_hash of the three hashes (xxHash lanes). Second round (EpInitRules, EpAccessRules, EpLoadRules, EpMatchRules, EpReprHashRules): re's getstring is mirrored: an exact str or str subclass is matched on its code points (the subclass object stored), an object with no buffer is TypeError(\"expected string or bytes-like object, got '<tp_name>'\"), a buffer is TypeError('cannot use a string pattern on a bytes-like object'), a NULL buffer ValueError('Buffer is NULL'); 'm : a' and 'm:a [x]' parse; module/attr/extras/_key of a constructed entry point are its match groups, a new list of extras words (findall fully pinned) and (name, value, group); load is getattr(getattr(module, 'a'), 'b') for attr 'a.b'; _for replaces only dist; matches without dist is the parameter loop over this class's getattr, a raising truth test propagating; __repr__/__hash__ propagate repr/hash of value and group."
    source := "Lib/importlib/metadata/__init__.py:144-314; Objects/tupleobject.c (tuple_hash)"
    status := .proven, prop := ``EntryPointRulesAll, thm := some ``entryPointRulesAll_proven
    notes := "Wrong-function test: a parse taking extras up to the first ']' fails EpParseRules 4 ('m [x] [y]'); a matches that does not stop at the first false (or lets dist through) fails 10/13; an __eq__ ignoring other._key's exception fails 17; a repr with value/group swapped fails 22; a hash ignoring item order fails 24. Smoke on 3.15.2: 'mod:a [x] [y]' extras ['x','y'], 'mod[x\\n]' ValueError, bytes value TypeError 'cannot use a string pattern on a bytes-like object', int value \"expected string or bytes-like object, got 'int'\", matches(dist=1) ValueError, matches(foo=1) AttributeError, ep < 5 AttributeError '_key', setattr AttributeError. Difftest md_ep (100k+ cases over Unicode \\w/\\s). Second round: an __init__ rejecting str subclasses fails EpInitRules 3; a findall keeping only the first word fails EpAccessRules 7; a load returning the module for 'a.b' fails EpLoadRules 7; an _for clearing module fails EpMatchRules 1; a matches returning True without dist fails EpMatchRules 4; a repr swallowing repr(value) fails EpReprHashRules 2. Smoke on 3.15.2: EntryPoint('n', S('m:a'), 'g').attr 'a' for a str subclass S, bytes/bytearray TypeError 'cannot use a string pattern on a bytes-like object', None \"got 'NoneType'\", extras is a list (matches(extras=['a','b']) True, tuple False), 'm : a' attr 'a'. Third round (MetaFix3): matches: an __eq__ raising StopIteration ends map and all() returns True (MatchesStopRules 1; smoke on 3.15.2: ep.matches(name=E(), group='zzz') is True), a __bool__ raising StopIteration propagates (3); _for on the heap returns the same object and mutates it, others untouched (EpForRules; a fresh-copy _for fails 1-2; smoke: ep._for(d) is ep); the $ anchor: 'm x', 'm ]', 'm:a x', 'm:a :' are no match, 'm  ' and 'm \n' match (EpParseTrailRules; smoke on 3.15.2 agrees). module/attr/_key are excluded as trivial (one cached-field read / one field tuple), not claimed here. Fourth round (MetaFix4.EpGrammarRules): epParse s = some r iff epLang s r, the whole grammar (soundness and completeness), so the $ anchor is pinned at every position; a parse returning ('m','a',None) for 'm:a!' or ('m',None,'[x]') for 'm [x]y' fails 1/3, one missing a match fails 1 completeness. Smoke on 3.15.2: re.match of EntryPoint.pattern equals the brute-force grammar on 28000 random strings over m . : [ ] ! é x space tab newline (lengths 0-6), always one parse or none." },
  { id := "importsys-meta-entrypoints", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["EntryPoints.select", "EntryPoints.__getitem__", "EntryPoints.names", "EntryPoints.groups",
      "EntryPoints.__repr__", "EntryPoints._from_text_for", "EntryPoints._from_text",
      "PackageNotFoundError.name", "PackageNotFoundError.__str__"]
    statement := "select keeps, in order, the elements whose matches(**params) is true (its exception propagates, StopIteration as RuntimeError); [name] is the first selected or KeyError(name); names/groups add getattr(ep, attr) per element (exception propagates); repr is EntryPoints(()), EntryPoints((r,)) or EntryPoints((r1, r2, ...)), stopping at a raising repr; _from_text_for(text, dist) is no entry point for a false text and otherwise EntryPoint(line's name, value, section)._for(dist) per valid named section line, the first Pair.parse or EntryPoint failure propagating. PackageNotFoundError.name unpacks the single argument (ValueError 'not enough/too many values to unpack' otherwise); __str__ is 'No package metadata was found for <name>'. Second round (EpsRules2, PnfStrRules): repr is self.__class__.__name__ with every element's repr in order joined by ', ' (a raising repr anywhere propagates); select propagates a raising truth test; names reads 'name' and groups 'group' of each element (getattr or set insertion raising propagates); _from_text_for/_from_text on a true str are the named-section lines of read(filter_=valid) turned into entry points bound to dist; __str__ propagates the unpacking ValueError and format's exception."
    source := "Lib/importlib/metadata/__init__.py:59-68, 317-370"
    status := .proven, prop := ``EntryPointsRulesAll, thm := some ``entryPointsRulesAll_proven
    notes := "Wrong-function test: a select keeping all or the last match fails 2-3; __getitem__ returning None for no match fails 5; a repr without the 1-tuple comma fails 10; a _from_text_for that skips bad lines fails 15-16. Smoke on 3.15.2: EntryPoints(())['zz'] KeyError, repr formats, PackageNotFoundError().name ValueError 'not enough values to unpack (expected 1, got 0)'. Difftest md_eps. Second round: a repr dropping a third element or swallowing the second's exception fails EpsRules2 1-3; names reading 'group' fails 5; _from_text ignoring its text fails 10-13; __str__ swallowing format's exception fails PnfStrRules 3. Smoke on 3.15.2: repr(Sub([])) 'Sub(())', names {'a','b'}, groups {'g','h'}, str(PackageNotFoundError()) ValueError." },
  { id := "importsys-meta-distribution", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution.metadata", "Distribution._ensure_metadata_present", "Distribution.name",
      "Distribution.version", "Distribution.entry_points", "Distribution.requires",
      "Distribution._read_dist_info_reqs", "Distribution._read_egg_info_reqs",
      "Distribution._deps_from_requires_text", "Distribution._convert_egg_info_reqs_to_simple_reqs",
      "Distribution._read_files_distinfo", "Distribution._read_files_egginfo_sources"]
    statement := "metadata reads METADATA, then PKG-INFO, then '' (truth of each tested, exceptions propagate), None is MetadataNotFound('No package metadata was found.'); name/version are metadata[key]; entry_points is _from_text_for(read_text('entry_points.txt'), self); requires is the drained get_all('Requires-Dist') when true, else requires.txt (None gives None) parsed by Sectioned.read and converted: each requirement plus ' ' when it holds '@', then '; extra == \"x\"', '; m' or '; (m) and extra == \"x\"' by its section; RECORD's lines; SOURCES.txt lines quoted. Second round (DistRules2): every read_text, truth test and _assemble_message exception in metadata propagates; name is metadata['Name'], version metadata['Version']; _read_dist_info_reqs propagates metadata/get_all; _read_egg_info_reqs is None for a missing requires.txt, else its converted lines; requires returns a false reqs itself (not None) and propagates every call's exception; _read_files_distinfo/_sources return a false text itself ('' for an empty file) and propagate read_text; quoted_marker(':') is ''."
    source := "Lib/importlib/metadata/__init__.py:522-581, 626-631, 661-726"
    status := .proven, prop := ``DistRulesAll, thm := some ``distRulesAll_proven
    notes := "_assemble_message (email parsing) is the external M.assemble. Wrong-function test: a metadata skipping PKG-INFO fails 3; an ensure that accepts None fails 5; requires taking the egg-info path for a true dist-info result fails 10; a marker '; m and extra == \"x\"' (no parentheses) fails QuotedMarkerRules 5. Smoke on 3.15.2: the conversion gives ['a','b; extra == \"x\"','c@u ; m','d; (z) and extra == \"y\"','e']. Difftest md_reqs, md_qm. Second round: _read_files_distinfo returning None for '' fails DistRules 15/DistRules2 20; requires returning None for a false dist-info result fails DistRules 11; a name reading 'Version' fails DistRules2 6. Smoke on 3.15.2: empty RECORD gives '', missing None, empty SOURCES.txt '', requires.txt '' gives [], a get_all result true then false is returned itself, [:] section gives 'a'." },
  { id := "importsys-meta-discover", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution.from_name", "Distribution.discover", "Distribution._discover_resolvers",
      "DistributionFinder.Context.path", "metadata", "version", "files", "requires"]
    statement := "from_name raises ValueError('A distribution name is required.') for a false name, turns a StopIteration from anywhere in next(iter(_prefer_valid(discover(name=name)))) into PackageNotFoundError(name), propagates other exceptions and returns the first item; discover raises ValueError('cannot accept context and kwargs') for a true context with kwargs, else chains finder(context) over _discover_resolvers() lazily (nothing called before next; a resolver raising StopIteration is RuntimeError; iter of its result raising propagates); _discover_resolvers skips finders without a true find_distributions; Context.path is the path keyword or sys.path; metadata/version/files/requires(name) are from_name(name) then the attribute, its errors propagating. Second round (DiscoverRules2, ModRules): from_name propagates discover/_prefer_valid/iter/next exceptions other than StopIteration; the discover chain keeps a raising active iterator, clears its source when the resolvers' next, a resolver call or iter() of its result raises (later next() is the end), and moves on after a StopIteration; _discover_resolvers ends with sys.meta_path and propagates next()/truth-test exceptions; metadata/version/files/requires(name) read 'metadata'/'version'/'files'/'requires' of from_name(name)."
    source := "Lib/importlib/metadata/__init__.py:452-487, 514-519, 779-791, 1084-1144"
    status := .proven, prop := ``DiscoverRulesAll, thm := some ``discoverRulesAll_proven
    notes := "Wrong-function test: a from_name that lets StopIteration through fails 2-3; one that converts every exception fails 4; a discover that calls resolvers eagerly fails 9 (state), one that accepts both fails 6. Smoke on 3.15.2: from_name('') ValueError, missing name PackageNotFoundError, discover(context=1, x=2) ValueError. Second round: a chain swallowing a finder iterator's exception fails DiscoverRules2 6; one not clearing its source after a resolver raised fails DiscoverRules 13; version() reading 'metadata' fails ModRules 2. Smoke on 3.15.2: a find_distributions raising OSError: first next() OSError, second StopIteration. Third round: the callee attribute is looked up first: cls._prefer_valid raising leaves before discover runs (EvalOrderRules 1, 3; DiscoverRules2 0; smoke on 3.15.2: a _prefer_valid descriptor raising KeyError('pv') wins and discover is never called)." },
  { id := "importsys-meta-prepared-lookup", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Prepared.__init__", "Prepared.normalize", "Prepared.legacy_normalize", "Prepared.__bool__",
      "Lookup.__init__", "Lookup.search"]
    statement := "normalize lower-cases, maps '-' and '.' to '_' and the while-'__' loop merges every run of '_' (no '__', '-', '.' remain); legacy_normalize lower-cases and maps '-' to '_' only; Prepared(None) keeps None, Prepared(name) both normalizations; bool is bool(name). Lookup files a .dist-info/.egg-info child (any case) under normalize(stem before first '-') and an egg-info child of a .egg root under legacy_normalize; joinpath raising propagates; search with a true query reads the two keyed lists (missing is empty), with a false one every list, infos first. Second round (PathDistRules2 20-23): Lookup(path) keys eggs by the lower-cased basename of path.root, propagates children() and joinpath exceptions, and ends with the two dictionaries built."
    source := "Lib/importlib/metadata/__init__.py:881-924, 950-980"
    status := .proven, prop := ``PreparedLookupRulesAll, thm := some ``preparedLookupRulesAll_proven
    notes := "Wrong-function test: a single replace('__','_') pass fails NormalizeRules 1 on 'a___b'; filing eggs under normalize fails 6; a search returning eggs first fails 10. Smoke on 3.15.2: normalize('A--B..c___d') = 'a_b_c_d'. Difftest md_norm, md_lookup. Second round: a Lookup not lower-casing the root's basename fails PathDistRules2 20." },
  { id := "importsys-meta-pathdist", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["PathDistribution.read_text", "PathDistribution.locate_file", "PathDistribution._name_from_stem",
      "PackagePath.locate", "PackagePath.read_text", "PackagePath.read_binary",
      "MetadataPathFinder.find_distributions", "_top_level_declared"]
    statement := "PathDistribution.read_text is joinpath(filename).read_text(encoding='utf-8') under suppress(FileNotFoundError, IsADirectoryError, KeyError, NotADirectoryError, PermissionError): those give None, others propagate; locate_file is parent / path; _name_from_stem gives the stem's name before the first '-' for exactly '.dist-info'/'.egg-info' extensions (splitext rules: a leading dot is not an extension) and None otherwise; PackagePath.locate is dist.locate_file(self), read_text/read_binary read it; MetadataPathFinder.find_distributions reads context.name, then context.path, then iterates _search_paths; _top_level_declared splits top_level.txt on whitespace ([] for a false text). Second round (PathDistRules2): PackagePath.locate/read_text/read_binary propagate dist/locate errors; PathDistribution.read_text gives None when the inner read_text raises a suppressed class and propagates others; locate_file propagates parent's exception; find_distributions propagates context.name/path, _search_paths and iter() errors and returns map(PathDistribution, found), whose next is PathDistribution(item); _name_from_stem('.foo.dist-info') is '.foo'; _top_level_declared propagates read_text and its truth test, str.split() fully pinned."
    source := "Lib/importlib/metadata/__init__.py:380-388, 985-997, 1020-1064, 1164-1165"
    status := .proven, prop := ``PathDistRulesAll, thm := some ``pathDistRulesAll_proven
    notes := "Wrong-function test: a read_text suppressing every OSError fails 3; _name_from_stem accepting '.DIST-INFO' fails NameFromStemRules 6, one splitting at the last '-' fails 1. Smoke on 3.15.2: _name_from_stem('.dist-info') None, ('a-b-c.dist-info') 'a'. Difftest md_stem, md_split. Second round: find_distributions without the map fails PathDistRules 8/PathDistRules2 11; a read_text propagating FileNotFoundError from the inner read fails PathDistRules2 4; _name_from_stem returning None for '.foo.dist-info' fails 14. Smoke on 3.15.2: find_distributions() returns a map yielding PathDistribution, _name_from_stem('.foo.dist-info') '.foo'. Third round (MetaFix3): find_distributions looks up cls._search_paths before context.name (EvalOrderRules 2, 4; smoke: _search_paths' KeyError wins over name's IndexError); read_text on an exception group splits it: rest None gives None, a rest is raised, the split raising propagates (ReadTextGroupRules; smoke: ExceptionGroup('', [FileNotFoundError()]) gives None, with a ValueError leaf the rest is raised); _name_from_stem('.foo.egg-info') is '.foo', '..dist-info' None (NameFromStemDotRules); _top_level_declared('foo') is ['foo'] (TopLevelFinalRules)." },
  { id := "importsys-meta-itertools", pyFile := "Lib/importlib/metadata/_itertools.py"
    pyFns := ["unique_everseen", "always_iterable"]
    statement := "unique_everseen(iterable, key) is a lazy generator whose state (ready/running/finished, the iterator and seen) lives in the interpreter state: creating it runs nothing; the first next() calls iter(iterable) (TypeError for None then), each next() reads the source only up to the first item whose key (or, without a key, the item) is not yet seen, adds it and yields it; a running generator's next() is ValueError('generator already executing'), a finished one ends; exceptions (key, hash/eq of the set, the source) finish it and propagate, StopIteration as RuntimeError (PEP 479), a StopIteration from the source or filterfalse's membership test ends the loop; always_iterable: None is empty, an instance of base_type (when not None) is one item, else iter(obj), its TypeError giving one item."
    source := "Lib/importlib/metadata/_itertools.py:5-74"
    status := .proven, prop := ``HelperRulesAll, thm := some ``helperRulesAll_proven
    notes := "Clauses 5-16 of HelperRules; seen-set membership and insertion are the externals M.setHas/M.setAdd (hash/eq of the keys may raise). Wrong-function test: keeping duplicates fails 7, keeping the item but not adding its key fails 8, treating a str as iterable fails 12, swallowing a non-TypeError from iter fails 15. Second round: a unique_everseen returning [] after iter() fails ItertoolsRules 1/5; an always_iterable propagating iter(1)'s TypeError fails 14. Smoke on 3.15.2: always_iterable(1) [1], ('ab') ['ab'], unique_everseen('ABbA', str.lower) ['A','B']. Third round (UeStopRules): without a key a StopIteration from the source or seen.__contains__ ends the loop with the items so far, from seen.add it is RuntimeError; with a key StopIteration from key(), the membership test or seen.add is RuntimeError('generator raised StopIteration') (smoke on 3.15.2: key raising StopIteration gives that RuntimeError; an item whose __hash__ raises StopIteration ends list(unique_everseen([1, H(), 2])) as [1]). Fourth round: the model is the lazy generator ueNext/ueRun (state at a lens), replacing the drained-list ueLoop; MetaFix4.UeGenRules: an eager unique_everseen consuming the iterable at the first next() fails 5/6 (the state after exactly one source next), a guardless one fails 2 and 7 (key re-entering gives ValueError('generator already executing') and finishes the generator). Smoke on 3.15.2: next(unique_everseen(count())) is 0 after one source next, unique_everseen(None) created without error (TypeError at first next), key=lambda x: next(g) gives ValueError then list(g) == [], __iter__ raising StopIteration gives RuntimeError." },
  { id := "importsys-meta-functools", pyFile := "Lib/importlib/metadata/_functools.py"
    pyFns := ["pass_none", "passthrough"]
    statement := "pass_none(func)'s wrapper returns None for a None first argument without calling func, and otherwise func(param, *args, **kwargs) with its outcome (value or exception); passthrough(func)'s wrapper calls func(first, *args, **kwargs), propagates its exception and returns first."
    source := "Lib/importlib/metadata/_functools.py:91-106, 122-136"
    status := .proven, prop := ``HelperRulesAll, thm := some ``helperRulesAll_proven
    notes := "Clauses 1-4 of HelperRules. Wrong-function test: calling func on None fails 1, returning the call's result in passthrough fails 4, swallowing its exception fails 3." },
  { id := "importsys-meta-context", pyFile := "Lib/importlib/metadata/_context.py"
    pyFns := ["ExceptionTrap.__exit__", "ExceptionTrap.type", "ExceptionTrap.value", "ExceptionTrap.tb",
      "ExceptionTrap.raises", "ExceptionTrap.passes"]
    statement := "ExceptionTrap.__exit__(*exc_info): no arguments is IndexError; a false type returns that type and keeps exc_info; a true one returns issubclass(type, self.exceptions) (its exception propagating) and stores exc_info exactly when it holds; type/value/tb are exc_info[0..2] (IndexError past the end); raises(func)'s wrapper gives True for a trapped exception, propagates an untrapped one and gives False on return; passes is the same with the results negated. Second round (ContextRules): type/value/tb are exc_info[0]/[1]/[2]; __exit__ propagates issubclass's and the truth test's exceptions; raises (_test=bool) gives True/False/propagates; passes (_test=operator.not_) False/True/propagates."
    source := "Lib/importlib/metadata/_context.py:44-118"
    status := .proven, prop := ``HelperRulesAll, thm := some ``helperRulesAll_proven
    notes := "Clauses 17-23 of HelperRules; exceptions is a tuple of classes tested by isA (a non-class element is out of scope). Wrong-function test: storing exc_info on a mismatch fails 18, a raises that traps every exception fails 22, passes not negating fails 21/23. Second round: a value reading exc_info[0] fails ContextRules 3; a passes without the negation fails 11-12; an __exit__ swallowing issubclass's TypeError fails 6. Smoke on 3.15.2: ExceptionTrap(ValueError).__exit__(5, None, None) TypeError 'issubclass() arg 1 must be a class'. Third round (MetaFix3): __exit__ with a false type tests its truth twice: a second true test stores exc_info (EtExitRules 1; smoke on 3.15.2: a __bool__ false then true gives exc_info stored and type returned), a second raising propagates (3); raises/passes run functools.wraps: WRAPPER_ASSIGNMENTS in order, AttributeError skips a name, other exceptions and the setters' TypeErrors propagate, __dict__ updated, __wrapped__ set last (WrapsRules; an unwrapped wrapper fails 16; smoke: w.__name__ == 'f', w.__wrapped__ is f, a __name__ of 3 gives TypeError '__name__ must be set to a string object')." },
  { id := "importsys-meta-collections", pyFile := "Lib/importlib/metadata/_collections.py"
    pyFns := ["FreezableDefaultDict.__missing__", "FreezableDefaultDict.freeze"]
    statement := "FreezableDefaultDict.__missing__(key): before freeze, defaultdict's __missing__ (KeyError(key) for a None factory, else the factory's value stored under key; the factory raising propagates); after freeze(), the factory's value returned without storing it (TypeError for a None factory). Second round (ContextRules 1): before freeze, the setitem raising propagates."
    source := "Lib/importlib/metadata/_collections.py:21-25"
    status := .proven, prop := ``HelperRulesAll, thm := some ``helperRulesAll_proven
    notes := "Clauses 24-28 of HelperRules. Wrong-function test: a frozen __missing__ that stores fails 27, a freeze that is a no-op fails 27, a KeyError after freeze fails 28. Second round: a __missing__ swallowing the setitem's exception fails ContextRules 1." },
  { id := "importsys-meta-foldedcase", pyFile := "Lib/importlib/metadata/_text.py"
    pyFns := ["FoldedCase.__lt__", "FoldedCase.__gt__", "FoldedCase.__eq__", "FoldedCase.__ne__",
      "FoldedCase.__hash__", "FoldedCase.__contains__", "FoldedCase.in_", "FoldedCase.index"]
    statement := "FoldedCase comparisons call other.lower() (its exception propagates) and compare self.lower() with the result by the operator (any object returned as it is); __hash__ hashes self.lower(); __contains__ is a substring test of other.lower() in self.lower() (a non-str result TypeError); in_ is self.lower() in str(other).lower() (str raising propagates); index is the first position of sub.lower() in self.lower(), ValueError('substring not found') when absent. Second round (FoldedCaseRules): __gt__ compares with '>', __ne__ with '!=', __lt__ '<', __eq__ '=='; __contains__ and index accept a str subclass from other.lower()/sub.lower() (its code points), index's other TypeError is 'index() argument 1 must be str, not <tp_name>' ('None' for None), sub.lower() raising propagates."
    source := "Lib/importlib/metadata/_text.py:67-95"
    status := .proven, prop := ``TextAdapterRulesAll, thm := some ``textAdapterRulesAll_proven
    notes := "Clauses 1-12 of TextAdapterRules; self is a str (FoldedCase subclasses str), lower() of self is str.lower (FoldedCase.lower is the same through method_cache). Wrong-function test: comparing without lowering self fails 2-3, a __contains__ returning False for a non-str fails 8, an index returning -1 fails 12. Second round: a __gt__ using '<=' fails FoldedCaseRules 1; an index rejecting a str subclass fails 9. Smoke on 3.15.2: FoldedCase('Hello').index(L(S('ll'))) 2, index of 5 \"index() argument 1 must be str, not int\", of None '... not None', __contains__ of 5 \"'in <string>' requires string as left operand, not int\". Third round (FcIndexAbsentRules): an absent str-subclass (or str) substring is ValueError('substring not found'), not -1 (smoke on 3.15.2: FoldedCase('abc').index of a lower() returning SS('zz') raises it)." },
  { id := "importsys-meta-loadjson", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution._load_json", "Distribution.origin", "Distribution.at"]
    statement := "_load_json(filename): the deferred import json and the read of json.loads raising propagate first; then pass_none(json.loads) runs functools.wraps (update_wrapper: getattr/setattr of WRAPPER_ASSIGNMENTS, a non-str __name__/__qualname__ TypeError, the __dict__ update, __wrapped__), its exception propagating before read_text; read_text raising propagates; a None text is None without calling json.loads; any other text ('' included) is json.loads(text, object_hook=...) with its value or exception; origin looks up self._load_json (its exception propagating) and, for the class's own method, reads exactly 'direct_url.json'; at(path) is PathDistribution(pathlib.Path(path)), Path's exception propagating."
    source := "Lib/importlib/metadata/__init__.py:505-511, 729-739; Lib/importlib/metadata/_functools.py:101-104"
    status := .proven, prop := ``LoadJsonAll, thm := some ``loadJsonAll_proven
    notes := "MetaFix3.LoadJsonRules; the json import is a parameter, json.loads read off it through the dispatcher, pathlib.Path the external Ext.pathOf. Wrong-function test: a _load_json that parses None (or skips '') fails 2/3; an origin reading 'direct_url' or 'METADATA' fails 5; an at returning PathDistribution(path) without the Path conversion fails 7, one ignoring Path's TypeError fails 6. Smoke on 3.15.2: origin None after reading ['direct_url.json'], a JSON object gives a SimpleNamespace, '' gives JSONDecodeError, a read_text KeyError propagates, at('some/dir')._path is PosixPath('some/dir'), at(3) TypeError. Fourth round: functools.wraps inside pass_none(json.loads) is modelled with the shared updateWrapper (MetaHelpers), before read_text; a _load_json skipping it fails LoadJsonRules 3/4 (smoke on 3.15.2: a loads with class attribute __name__ = 3 gives TypeError __name__ must be set to a string object and read_text is not called; __qualname__ 5 the __qualname__ message)." },
  { id := "importsys-meta-message", pyFile := "Lib/importlib/metadata/_adapters.py"
    pyFns := ["Message.__getitem__", "Message.json"]
    statement := "Message.__getitem__(item) propagates the email lookup's exception, raises KeyError(item) for a None result and returns any other value; Message.json reads get_all(key) for a multiple-use key (case-insensitive, 'Keywords' aside), self[key] otherwise, and stores it under key.lower() with '-' as '_', a later equal key replacing the value in place. Second round (FoldedCaseRules 12-15): json ends with the dict built, propagates get_all and re's refusal of a Keywords value, splits Keywords into a new list, and a repeated key replaces its value in place."
    source := "Lib/importlib/metadata/_adapters.py:90-103, 122-136"
    status := .proven, prop := ``TextAdapterRulesAll, thm := some ``textAdapterRulesAll_proven
    notes := "Clauses 13-18 of TextAdapterRules; the email.message.Message lookups are parameters. Wrong-function test: returning None from __getitem__ fails 14, a json keeping '-' or reading self[key] for Requires-Dist fails 16-17. Second round: a json returning {} fails FoldedCaseRules 12. Smoke on 3.15.2: json of 'Name: x / Keywords: a  b / Requires-Dist: p, q' is {'name': 'x', 'keywords': ['a', 'b'], 'requires_dist': ['p', 'q']} with a list for keywords." },
  { id := "importsys-meta-distfn", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["distribution", "distributions"]
    statement := "distribution(name) is Distribution.from_name(name): a false name is ValueError('A distribution name is required.') before any search, the truth test raising propagates, the search's StopIteration is PackageNotFoundError(name) and its other exceptions propagate; distributions(**kwargs) is Distribution.discover(**kwargs): a context keyword binds discover's context, a true context with any other keyword is ValueError('cannot accept context and kwargs') before _discover_resolvers, otherwise Context(**rest) (or the context) then _discover_resolvers() and iter(), nothing read."
    source := "Lib/importlib/metadata/__init__.py:470-487, 1067-1081"
    status := .proven, prop := ``DistFnAll, thm := some ``distFnAll_proven
    notes := "MetaRest.DistFnRules, unfolding from_name (fromName/fromNameBody) and discover. Wrong-function test: a distribution returning None for a missing name fails 3; one searching a false name fails 1; a distributions passing context into Context(**kwargs) fails 5/6. Smoke on 3.15.2: distribution('') and distribution(None) ValueError, distribution('zzz-no-such') PackageNotFoundError, distributions(context=Context(), name='x') ValueError cannot accept context and kwargs, distributions(name='x') an itertools.chain." },
  { id := "importsys-meta-etstate", pyFile := "Lib/importlib/metadata/_context.py"
    pyFns := ["ExceptionTrap.__init__", "ExceptionTrap.__bool__"]
    statement := "ExceptionTrap(exceptions=(Exception,)) binds exceptions positionally or by keyword (CPython's TypeErrors for a repeated or surplus argument) and stores it, exc_info staying the class default (None, None, None); bool(trap) is the truth of exc_info[0] (IndexError for an empty exc_info, the truth test's exception propagating): False by default, True after __exit__ stored a matching exception."
    source := "Lib/importlib/metadata/_context.py:42-70"
    status := .proven, prop := ``EtStateAll, thm := some ``etStateAll_proven
    notes := "MetaRest.EtStateRules; binding is the shared bindArgs (initialize_locals). Wrong-function test: an __init__ ignoring the keyword fails 3; a __bool__ testing exc_info against the default fails 8; one reading exc_info[1] fails 7. Smoke on 3.15.2: ExceptionTrap().exceptions == (Exception,), ExceptionTrap(1, exceptions=2) and ExceptionTrap(1, 2) give the stated TypeErrors, bool(ExceptionTrap()) False and True after with t: raise ValueError, a type whose __bool__ raises KeyError propagates it, exc_info = () IndexError. ExceptionTrap.__enter__ (return self) is excluded as trivial." },
  { id := "importsys-meta-topname", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["_topmost", "_get_toplevel_name"]
    statement := "_get_toplevel_name(name): the deferred import inspect, then _topmost(name) or inspect.getmodulename(name) or str(name): _topmost unpacks name.parts (empty parts is ValueError('not enough values to unpack (expected at least 1, got 0)')) and gives the first part when there are more, else None; getmodulename takes basename(str(name)) and the first of all_suffixes() sorted longest first that it ends with, giving the stem (possibly ''); a false result falls through to str(name)."
    source := "Lib/importlib/metadata/__init__.py:1168-1197; Lib/inspect.py:877-887"
    status := .proven, prop := ``TopNameAll, thm := some ``topNameAll_proven
    notes := "MetaRest.TopNameRules; PackagePath's parts/str are pathlib's (outside this module), the suffix list the platform's (a parameter; linuxSfx is 3.15.2's). Wrong-function test: suffixes in all_suffixes() order fail 6 ('foo.abi3.so' -> 'foo.abi3'); an or keeping '' fails 7 ('.py'); _topmost returning the only part fails 4. Smoke on 3.15.2 and difftest md_top (CPython's parts, str and all_suffixes as input, _get_toplevel_name and _topmost compared)." }
]

end PyLean.ImportSys.Meta
