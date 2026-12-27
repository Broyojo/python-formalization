import PyLean.Registry
import PyLean.TextLibs.Gp.Wrong
import PyLean.TextLibs.Gp.Prefix

/-! Registry entries of Lib/genericpath.py. -/

namespace PyLean.TextLibs

open PyLean.Registry PyLean.TextLibs.Gp

namespace Gp

def ExistsBody : Prop := Exact (ExistsSteps "os.stat") (existsP "os.stat") ∧ Exact (ExistsSteps "os.lstat") (existsP "os.lstat")
theorem existsBody_proven : ExistsBody := ⟨exists_exact _, exists_exact _⟩
def ModeBody : Prop := Exact (ModeSteps "os.stat" "stat.S_ISREG" osOrValue) (modeP "os.stat" "stat.S_ISREG" osOrValue) ∧
  Exact (ModeSteps "os.stat" "stat.S_ISDIR" osOrValue) (modeP "os.stat" "stat.S_ISDIR" osOrValue) ∧
  Exact (ModeSteps "os.lstat" "stat.S_ISLNK" osValueAttr) (modeP "os.lstat" "stat.S_ISLNK" osValueAttr)
theorem modeBody_proven : ModeBody := ⟨mode_exact _ _ _, mode_exact _ _ _, mode_exact _ _ _⟩
def NeverBody : Prop := Exact NeverSteps neverP
theorem neverBody_proven : NeverBody := never_exact
def StatBody : Prop := Exact (StatSteps "st_size") (statP "st_size") ∧ Exact (StatSteps "st_mtime") (statP "st_mtime") ∧
  Exact (StatSteps "st_atime") (statP "st_atime") ∧ Exact (StatSteps "st_ctime") (statP "st_ctime")
theorem statBody_proven : StatBody := ⟨stat_exact _, stat_exact _, stat_exact _, stat_exact _⟩
def SamestatBody : Prop := Exact SamestatSteps samestatP
theorem samestatBody_proven : SamestatBody := samestat_fixes.exact
def SamefileBody : Prop := Exact (SamefileSteps "os.stat") (samefileP "os.stat") ∧ Exact (SamefileSteps "os.fstat") (samefileP "os.fstat")
theorem samefileBody_proven : SamefileBody := ⟨samefile_exact _, samefile_exact _⟩
def CommonprefixBody : Prop := ∀ n, Exact (CommonprefixSteps n) (commonprefixP n)
theorem commonprefixBody_proven : CommonprefixBody := fun n => commonprefix_exact n
def CprefixBody : Prop := ∀ n, Exact (CprefixSteps n) (cprefixP n)
theorem cprefixBody_proven : CprefixBody := fun n => (cprefix_fixes n).exact
def SplitextBody : Prop := ∀ n, Exact (SplitextSteps n) (splitextP n)
theorem splitextBody_proven : SplitextBody := fun n => splitext_exact n
def CheckBody : Prop := Exact CheckSteps checkP
theorem checkBody_proven : CheckBody := check_exact
def ReduceBody : Prop := Exact ReduceSteps reduceP
theorem reduceBody_proven : ReduceBody := reduce_exact

end Gp

def gpScope : String := "TextLibs/Gp/Path.lean. Every object is a value of any type, and every call and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. Limits: the globals of the module are those it was imported with; the import of warnings inside commonprefix finds the module; an iterator that does not end is left open; the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_genericpath.py: scripted objects and globals that log and raise. "

def gpEntries : List Entry := [
  { id := "genericpath-exists-any", pyFile := "Lib/genericpath.py", pyFns := ["exists", "lexists"]
    statement := "exists(path) calls os.stat(path), lexists(path) os.lstat(path), once: True if it gives anything, whatever that is; False if it raises an OSError or a ValueError; any other exception goes out. No other outcome."
    source := "Lib/genericpath.py:17-33", status := .proven
    prop := ``Gp.ExistsBody, thm := some ``Gp.existsBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: only OSError caught; every exception caught; the truth of the result; another call." },
  { id := "genericpath-mode-any", pyFile := "Lib/genericpath.py", pyFns := ["isfile", "isdir", "islink"]
    statement := "isfile(path) and isdir(path) call os.stat(path), islink(path) os.lstat(path), once in the try: False if it raises an OSError or a ValueError, for islink also an AttributeError; another exception goes out. Then st.st_mode is read and the result is what stat.S_ISREG, S_ISDIR or S_ISLNK gives for it, as it is; an exception of the attribute or of the test goes out, also an OSError."
    source := "Lib/genericpath.py:37-67", status := .proven
    prop := ``Gp.ModeBody, thm := some ``Gp.modeBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: the test inside the try; a bool of its result; true for whatever is there; the other set of exceptions; another test." },
  { id := "genericpath-never-any", pyFile := "Lib/genericpath.py", pyFns := ["isjunction", "isdevdrive"]
    statement := "isjunction(path) and isdevdrive(path) call os.fspath(path) once: its exception goes out, of any class; else False, whatever it gives."
    source := "Lib/genericpath.py:71-82", status := .proven
    prop := ``Gp.NeverBody, thm := some ``Gp.neverBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: no call; the exception caught; the truth of the path." },
  { id := "genericpath-stat-any", pyFile := "Lib/genericpath.py", pyFns := ["getsize", "getmtime", "getatime", "getctime"]
    statement := "getsize, getmtime, getatime and getctime call os.stat(filename) and give its attribute st_size, st_mtime, st_atime and st_ctime; every exception goes out."
    source := "Lib/genericpath.py:85-102", status := .proven
    prop := ``Gp.StatBody, thm := some ``Gp.statBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: os.lstat; 0 for a file that is not there; each of the other three attributes." },
  { id := "genericpath-samestat-any", pyFile := "Lib/genericpath.py", pyFns := ["samestat"]
    statement := "samestat(s1, s2) compares s1.st_ino == s2.st_ino; if the result is false it is the result itself and no st_dev is read; else the result is that of s1.st_dev == s2.st_dev, as it is. Every exception goes out."
    source := "Lib/genericpath.py:133-136", status := .proven
    prop := ``Gp.SamestatBody, thm := some ``Gp.samestatBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: the device first; only the inode; a bool of the result." },
  { id := "genericpath-samefile-any", pyFile := "Lib/genericpath.py", pyFns := ["samefile", "sameopenfile"]
    statement := "samefile(f1, f2) calls os.stat(f1) and then os.stat(f2), sameopenfile(fp1, fp2) os.fstat of each; then the result is that of samestat of the two results, with all its steps. Every exception goes out."
    source := "Lib/genericpath.py:140-157", status := .proven
    prop := ``Gp.SamefileBody, thm := some ``Gp.samefileBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: the other call; equal arguments the same without a call; an error is False; the arguments the other way round." },
  { id := "genericpath-commonprefix-any", pyFile := "Lib/genericpath.py", pyFns := ["commonprefix"]
    statement := "commonprefix(m) calls warnings.warn(\"os.path.commonprefix() is deprecated. Use os.path.commonpath() for longest path prefix.\", category=DeprecationWarning, stacklevel=2) first, whatever m is; its exception goes out; then the result is that of _commonprefix(m), with all its steps."
    source := "Lib/genericpath.py:106-113", status := .proven
    prop := ``Gp.CommonprefixBody, thm := some ``Gp.commonprefixBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: no warning; the warning after the result; a warning only for something true." },
  { id := "genericpath-cprefix-any", pyFile := "Lib/genericpath.py", pyFns := ["_commonprefix"]
    statement := "_commonprefix(m): '' for a false m. Else, unless m[0] is a list or a tuple, m is replaced by tuple(map(os.fspath, m)); s1 = min(m), s2 = max(m); the items c of s1 are met in turn with their index i, and at the first with c != s2[i] true the result is s1[:i], at the end of s1 it is s1 itself. Every exception goes out, that of s2[i] included."
    source := "Lib/genericpath.py:115-129", status := .proven
    prop := ``Gp.CprefixBody, thm := some ``Gp.cprefixBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: os.fspath also for parts; one more item in the slice; None for a false m; min and max called on another object." },
  { id := "genericpath-splitext-any", pyFile := "Lib/genericpath.py", pyFns := ["_splitext"]
    statement := "_splitext(p, sep, altsep, extsep): sepIndex = p.rfind(sep), and max(sepIndex, p.rfind(altsep)) if altsep is true; then dotIndex = p.rfind(extsep). If dotIndex > sepIndex, the indices i from sepIndex + 1 on, below dotIndex, are met in turn, and at the first with p[i:i+1] != extsep the result is (p[:dotIndex], p[dotIndex:]). In every other case it is (p, p[:0]). Every exception goes out."
    source := "Lib/genericpath.py:167-188", status := .proven
    prop := ``Gp.SplitextBody, thm := some ``Gp.splitextBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: a leading dot starts an extension; altsep not used; the extension without its dot; the extension empty and of type str." },
  { id := "genericpath-check-any", pyFile := "Lib/genericpath.py", pyFns := ["_check_arg_types"]
    statement := "_check_arg_types(funcname, *args) meets the arguments in turn: isinstance(x, str) first, isinstance(x, bytes) only if it is false; at the first that is neither, TypeError(\"{funcname}() argument must be str, bytes, or os.PathLike object, not {x.__class__.__name__!r}\") goes out, whatever comes after it, with funcname formatted before the class is read; after the last one TypeError(\"Can't mix strings and bytes in path components\") if both kinds were there, else None."
    source := "Lib/genericpath.py:190-201", status := .proven
    prop := ``Gp.CheckBody, thm := some ``Gp.checkBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: the mixing is found first; only the first argument looked at; the name without quotes; no exception." },
  { id := "genericpath-reduce-any", pyFile := "Lib/genericpath.py", pyFns := ["ALL_BUT_LAST.__reduce__", "ALLOW_MISSING.__reduce__"]
    statement := "__reduce__ of the class of ALL_BUT_LAST and of the class of ALLOW_MISSING, the same text in both: self.__class__.__name__, one attribute after the other, as it is; an exception goes out."
    source := "Lib/genericpath.py:211-212, 219-220", status := .proven
    prop := ``Gp.ReduceBody, thm := some ``Gp.reduceBody_proven
    notes := gpScope ++ "Wrong functions refuted in Gp/Wrong.lean: self.__name__; __qualname__; the class itself." },
  { id := "genericpath-tests-law", pyFile := "Lib/genericpath.py", pyFns := ["exists", "lexists", "isfile", "isdir", "islink", "samefile"]
    statement := "When os.stat and os.lstat are functions of the path whose errors are OSErrors or ValueErrors: exists(p) is true exactly if os.stat(p) gives something, lexists(p) if os.lstat(p) does; isfile(p) and isdir(p) are never both true, and either only if exists(p); islink(p) only if lexists(p); for p and q that exist samefile(p, q) is true exactly if inode and device are equal, it is samefile(q, p), and samefile(p, p) is true."
    source := "law, independent of the text; docs of os.path; Lib/stat.py:50-72", status := .proven
    prop := ``Gp.TestsFit, thm := some ``Gp.testsFit_proven
    notes := "Files says what the world does: the calls are functions of the path that change nothing, the tests of stat look at the type bits of the mode, and numbers and booleans are those of Python." },
  { id := "genericpath-commonprefix-law", pyFile := "Lib/genericpath.py", pyFns := ["_commonprefix"]
    statement := "For a list or a tuple of str, of bytes, or of lists or tuples of str: '' if it is empty; else a value of the kind of the items that is a prefix of each of them and of which every common prefix of them is a prefix."
    source := "Doc/library/os.path.rst:112-114: 'Return the longest string prefix (taken character-by-character) that is a prefix of all strings in list. If list is empty, return the empty string'", status := .proven
    prop := ``Gp.LongestPrefix, thm := some ``Gp.longestPrefix_proven
    notes := "The items are exact built-in values, no longer than PY_SSIZE_T_MAX, an invariant. min, max, map, tuple and os.fspath are the built-in ones on them (the world real, Gp/Tape.lean, which the difftest runs against the module as it is). bytes parts of paths are left out." },
  { id := "genericpath-splitext-law", pyFile := "Lib/genericpath.py", pyFns := ["_splitext"]
    statement := "For every str or bytes p, a separator of one character, perhaps a second one, and '.', all of one kind: _splitext(p, sep, altsep, '.') is a pair (root, ext) of that kind with root + ext == p. With T what follows the last separator, ext is the part of T from its last dot on if something other than a dot is before that in T; else it is empty: leading dots do not count."
    source := "docstring and comment at Lib/genericpath.py:160-172; docs of os.path.splitext", status := .proven
    prop := ``Gp.SplitextLaw, thm := some ``Gp.splitextLaw_proven
    notes := "The callers posixpath.splitext and ntpath.splitext pass such separators. ExtOf (PathPxExt.lean) fixes ext, and so root." },
  { id := "genericpath-check-law", pyFile := "Lib/genericpath.py", pyFns := ["_check_arg_types"]
    statement := "When isinstance is a function of the object: None exactly if all arguments are str or all are bytes, also without any; if one is neither, the TypeError names the first such one, whatever the others are; else both kinds are there and the TypeError is that about mixing."
    source := "law, independent of the loop; Lib/genericpath.py:190-201", status := .proven
    prop := ``Gp.CheckLaw, thm := some ``Gp.checkLaw_proven
    notes := "A metaclass or a __class__ that answers differently the next time is in genericpath-check-any only." }
]

end PyLean.TextLibs
