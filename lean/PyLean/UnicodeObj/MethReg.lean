import PyLean.Registry
import PyLean.UnicodeObj.MethCase
import PyLean.UnicodeObj.MethStripProps
import PyLean.UnicodeObj.MethPadProps
import PyLean.UnicodeObj.MethTailProps
import PyLean.UnicodeObj.MethSliceProps
import PyLean.UnicodeObj.MethPartition
import PyLean.UnicodeObj.MethCutWrong

/-! Registry entries of the `str` method slice. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def methEntries : List Entry := [
  { id := "unicodeobj-meth-case-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["do_capitalize", "do_swapcase", "do_title", "case_operation", "unicode_title_impl",
      "unicode_capitalize_impl", "unicode_casefold_impl", "unicode_lower_impl", "unicode_upper_impl",
      "unicode_swapcase_impl", "do_upper", "do_lower", "do_upper_or_lower", "do_casefold",
      "lower_ucs4", "handle_capital_sigma", "ascii_upper_or_lower"]
    statement := "For every string, upper, lower, casefold, title, capitalize and swapcase equal the per-position reading of the docs (full Unicode mappings, Final_Sigma by final_sigma, title after a non-cased character), through the ASCII shortcuts, the loops and the kind-narrowing copy of case_operation; the only error is OverflowError above PY_SSIZE_T_MAX // 12 characters."
    source := "str.upper/lower/casefold docs (Unicode 3.13), str.title/capitalize/swapcase docs; invariant: case_operation's copy loses no bits"
    status := .proven, prop := ``CaseDocSpec, thm := some ``caseDocSpec_proven },
  { id := "unicodeobj-meth-findchar-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FindChar", "findchar"]
    statement := "For every string, Py_UCS4, start, end and direction, PyUnicode_FindChar returns the first (last) position of the character in unicode[start:end], or -1; the casts to the unit type never report a character the string lacks."
    source := "C API docs of PyUnicode_FindChar"
    status := .proven, prop := ``FindCharDoc, thm := some ``findCharDoc_proven },
  { id := "unicodeobj-meth-strip-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_XStrip", "do_strip", "do_argstrip", "unicode_strip_impl",
      "unicode_lstrip_impl", "unicode_rstrip_impl", "PyUnicode_Substring", "PyUnicode_FindChar",
      "findchar"]
    statement := "For every string, strip/lstrip/rstrip with a str remove exactly the leading/trailing characters in it, with None exactly the leading/trailing str.isspace characters (ASCII table and general branch alike), and raise TypeError naming the method for any other argument."
    source := "str.strip/lstrip/rstrip docs"
    status := .proven, prop := ``StripDoc, thm := some ``stripDoc_proven },
  { id := "unicodeobj-meth-new-size", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_New"]
    statement := "For every positive size and code point maxchar, PyUnicode_New's check passes exactly when struct_size + (size + 1) * char_size fits in Py_ssize_t, char_size is the width of the kind chosen, and the only refusal is MemoryError."
    source := "invariant: the allocation size neither overflows nor refuses a representable size"
    status := .proven, prop := ``NewSizeExact, thm := some ``newSizeExact_proven
    notes := "A failure of PyObject_Malloc below the limit is not modelled." },
  { id := "unicodeobj-meth-pad-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["pad", "unicode_center_impl", "unicode_ljust_impl", "unicode_rjust_impl",
      "unicode_zfill_impl", "PyUnicode_New"]
    statement := "For every string, Py_ssize_t width and fill character, ljust/rjust/center/zfill return the string when width <= len, else the documented string of exactly width characters (center's odd character on the left exactly when margin and width are odd; zfill's zeros after a leading sign); the only error is PyUnicode_New's MemoryError, pad's OverflowError being unreachable."
    source := "str.ljust/rjust/center/zfill docs"
    status := .proven, prop := ``PadDoc, thm := some ``padDoc_proven
    notes := "A failure of PyObject_Malloc below PyUnicode_New's limit is not modelled." },
  { id := "unicodeobj-meth-pad-args", pyFile := "Objects/unicodeobject.c"
    pyFns := ["convert_uc", "unicode_center_impl", "unicode_ljust_impl", "unicode_rjust_impl",
      "unicode_zfill_impl"]
    statement := "For every argument objects, center/ljust/rjust/zfill convert the width first (its __index__ errors, TypeError(\"'%.200s' object cannot be interpreted as an integer\") for an object without __index__, and OverflowError win), then require the fill character to be a str of exactly one character (TypeError('The fill character must be exactly one character long'), or 'The fill character must be a unicode character, not %.100s' for a non-str), then pad; %.Ns of a type name is (the longest prefix of whole characters whose UTF-8 fits in N bytes: unicode_fromformat_write_utf8 drops a sequence cut at byte N)."
    source := "str.center/ljust/rjust docs: 'fillchar'; clinic converters; Objects/abstract.c:1420-1422; unicodeobject.c:10915-10917"
    status := .proven, prop := ``PadArgs, thm := some ``padArgs_proven
    notes := "Wrong functions rejected in CutWrong (padArgs_rejects, padArgs_firstReading_false): the type name uncut (what this entry said before 2026-12-22), the first 200 code points, and 200 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 199 + 'é' + 'B' * 10, whose message shows 199 characters on 3.15.2. Difftest slice meth: classes named 'L' * 250 and with a 2-, 3- or 4-byte character straddling or ending at byte 200, 100 and 50, as index, width, fill, startswith/removeprefix argument and tuple element, with __index__ answering inside and outside Py_ssize_t. Seeds 27, 28, 29 x 17000: 100% each; a full run of every slice: 100%." },
  { id := "unicodeobj-meth-substring-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Substring"]
    statement := "For every string and pair of Py_ssize_t, PyUnicode_Substring raises IndexError for a negative index and otherwise returns the Python slice str[start:end], through its shortcuts for the whole string, an empty result and the ASCII and kind copies."
    source := "C API docs of PyUnicode_Substring"
    status := .proven, prop := ``SubstringDoc, thm := some ``substringDoc_proven },
  { id := "unicodeobj-meth-tailmatch-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["tailmatch"]
    statement := "For all strings, start, end and directions, tailmatch answers whether sub is a prefix (suffix) of s[start:end], nothing matching when the adjusted start plus len(sub) passes the clipped end, through the memcmp for one kind and the first/last/middle comparison for two."
    source := "str.startswith/endswith docs; invariant: kind paths agree"
    status := .proven, prop := ``TailmatchDoc, thm := some ``tailmatchDoc_proven },
  { id := "unicodeobj-meth-tailmatch-api", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Tailmatch", "tailmatch"]
    statement := "For all arguments, PyUnicode_Tailmatch raises TypeError('must be str, not T') for a str or substr that is not a str (str checked first), T the fully qualified name that %T prints (module.qualname, no module for builtins and __main__, uncut), and otherwise returns 1 or 0 as the documented tail match."
    source := "C API docs of PyUnicode_Tailmatch; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``TailmatchApi, thm := some ``tailmatchApi_proven
    notes := "%T is PyType_GetFullyQualifiedName (Objects/typeobject.c:1693-1724, unicodeobject.c:3049-3073): __qualname__, after __module__ and a dot unless the module is builtins or __main__, uncut; Arg's classes carry __name__ (tp_name), __module__ and __qualname__ (TpN). Wrong namings rejected in TpWrong (tailmatch_rejects, tailmatchApi_firstReading_false): tp_name (what this entry said before 2026-12-22, review b746cf18), the module always printed, and __name__ in place of __qualname__; witnesses a class MeMod in module pf_mod.sub (3.15.2 says 'pf_mod.sub.MeMod') and a class MeIn with qualname Outer.MeIn in __main__ (3.15.2 says 'Outer.MeIn'). Difftest slices meth and scc: ME_MODN classes (a module, nested qualnames, builtins, long names cut in tp_name and not in %T) as separator, tailmatch argument and find/count argument. Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." },
  { id := "unicodeobj-meth-startsends-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_startswith_impl", "unicode_endswith_impl", "tailmatch"]
    statement := "For every string and Py_ssize_t start and end, startswith/endswith answer the tail match for a str, any() over a tuple of str, raise TypeError at the first non-str tuple element only when no earlier element matched, and TypeError for any other argument."
    source := "str.startswith/endswith docs; unicodeobject.c:13390-13393, :13408-13410, :13447-13450, :13464-13466"
    status := .proven, prop := ``StartsEndsDoc, thm := some ``startsEndsDoc_proven
    notes := "The TypeErrors name the type with %.100s (the longest prefix of whole characters whose UTF-8 fits in 100 bytes: unicode_fromformat_write_utf8 drops a sequence cut at byte 100). Wrong functions rejected in CutWrong (startsEnds_rejects, startsEndsDoc_firstReading_false): the type name uncut (what this entry said before 2026-12-22), the first 100 code points, and 100 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 99 + 'é' + 'B' * 10, whose message shows 99 characters on 3.15.2. Difftest slice meth: classes named 'L' * 250 and with a 2-, 3- or 4-byte character straddling or ending at byte 200, 100 and 50, as index, width, fill, startswith/removeprefix argument and tuple element, with __index__ answering inside and outside Py_ssize_t. Seeds 27, 28, 29 x 17000: 100% each; a full run of every slice: 100%." },
  { id := "unicodeobj-meth-removeaffix-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_removeprefix_impl", "unicode_removesuffix_impl", "tailmatch",
      "PyUnicode_Substring"]
    statement := "For every string, removeprefix returns string[len(prefix):] when it starts with the prefix and the string otherwise; removesuffix returns string[:-len(suffix)] when it ends with a non-empty suffix and the string otherwise; a non-str argument raises TypeError('removeprefix() argument must be str, not %.50s'), 'None' for None."
    source := "str.removeprefix/removesuffix docs; Python/getargs.c:662-670 (_PyArg_BadArgument)"
    status := .proven, prop := ``RemoveAffixDoc, thm := some ``removeAffixDoc_proven
    notes := "%.50s (the longest prefix of whole characters whose UTF-8 fits in 50 bytes: unicode_fromformat_write_utf8 drops a sequence cut at byte 50). Wrong functions rejected in CutWrong (removeAffix_rejects, removeAffixDoc_firstReading_false): the type name uncut (what this entry said before 2026-12-22), the first 50 code points, and 50 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 49 + 'é' + 'B' * 10, whose message shows 49 characters on 3.15.2. Difftest slice meth: classes named 'L' * 250 and with a 2-, 3- or 4-byte character straddling or ending at byte 200, 100 and 50, as index, width, fill, startswith/removeprefix argument and tuple element, with __index__ answering inside and outside Py_ssize_t. Seeds 27, 28, 29 x 17000: 100% each; a full run of every slice: 100%." },
  { id := "unicodeobj-meth-slice-twin", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_BinarySlice", "unicode_subscript", "PyUnicode_Substring"]
    statement := "For every string and every pair of bound objects (any ints, None, objects whose __index__ answers or raises, objects without __index__), the 3.15 fast path _PyUnicode_BinarySlice behind s[a:b] gives what unicode_subscript gives for s[slice(a, b)], result or exception; for int bounds both are Python's slice."
    source := "invariant: fast path vs general path (BINARY_SLICE vs BINARY_SUBSCR); sequence slicing docs"
    status := .proven, prop := ``SliceTwin, thm := some ``sliceTwin_proven },
  { id := "unicodeobj-meth-index-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_subscript", "unicode_getitem"]
    statement := "For every string and object i, s[i] is the character at i (from the end when negative) for an index in [-len, len), IndexError('string index out of range') for any other int in Py_ssize_t, IndexError(\"cannot fit '%.200s' into an index-sized integer\") beyond it, the __index__ exception when it raises, and TypeError(\"string indices must be integers, not '%.200s'\") for an object without __index__, where %.200s of the type name is (the longest prefix of whole characters whose UTF-8 fits in 200 bytes: unicode_fromformat_write_utf8 drops a sequence cut at byte 200)."
    source := "sequence indexing docs; Objects/abstract.c:1507-1509; unicodeobject.c:13867-13869, :2623-2661"
    status := .proven, prop := ``IndexDoc, thm := some ``indexDoc_proven
    notes := "Hypothesis: len(s) <= PY_SSIZE_T_MAX (type invariant). Wrong functions rejected in CutWrong (indexDoc_rejects, indexDoc_firstReading_false): the type name uncut (what this entry said before 2026-12-22), the first 200 code points, and 200 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 199 + 'é' + 'B' * 10, whose message shows 199 characters on 3.15.2. Difftest slice meth: classes named 'L' * 250 and with a 2-, 3- or 4-byte character straddling or ending at byte 200, 100 and 50, as index, width, fill, startswith/removeprefix argument and tuple element, with __index__ answering inside and outside Py_ssize_t. Seeds 27, 28, 29 x 17000: 100% each; a full run of every slice: 100%." },
  { id := "unicodeobj-meth-partition-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Partition", "PyUnicode_RPartition", "unicode_partition",
      "unicode_rpartition", "stringlib_partition", "stringlib_rpartition"]
    statement := "For every string and separator object, partition/rpartition split at the first/last occurrence or return the string with two empty strings, raise ValueError for an empty separator and TypeError('must be str, not T') for a non-str, T the fully qualified name that %T prints (module.qualname, no module for builtins and __main__, uncut); the shortcut for a separator of a wider kind or greater length (the length test new in 3.15) agrees with the general path."
    source := "str.partition/rpartition docs; invariant: shortcut vs general path; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``PartitionDoc, thm := some ``partitionDoc_proven
    notes := "FASTSEARCH is modelled by its result (StrSearch.findL/rfindL), the first/last occurrence. %T is PyType_GetFullyQualifiedName (Objects/typeobject.c:1693-1724, unicodeobject.c:3049-3073): __qualname__, after __module__ and a dot unless the module is builtins or __main__, uncut; Arg's classes carry __name__ (tp_name), __module__ and __qualname__ (TpN). Wrong namings rejected in TpWrong (partition_rejects, partitionDoc_firstReading_false): tp_name (what this entry said before 2026-12-22, review b746cf18), the module always printed, and __name__ in place of __qualname__; witnesses a class MeMod in module pf_mod.sub (3.15.2 says 'pf_mod.sub.MeMod') and a class MeIn with qualname Outer.MeIn in __main__ (3.15.2 says 'Outer.MeIn'). Difftest slices meth and scc: ME_MODN classes (a module, nested qualnames, builtins, long names cut in tp_name and not in %T) as separator, tailmatch argument and find/count argument. Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." }
]

end PyLean.UnicodeObj
