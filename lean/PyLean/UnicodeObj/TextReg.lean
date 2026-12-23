import PyLean.Registry
import PyLean.UnicodeObj.TextProps2
import PyLean.UnicodeObj.TextCtypeAnchors
import PyLean.UnicodeObj.TextCtypeFlags
import PyLean.UnicodeObj.TextTranslateX
import PyLean.UnicodeObj.DedentTextwrap

/-! Registry entries of the text slice. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def textEntries : List Entry := [
  { id := "unicodeobj-text-ctype-ascii", pyFile := "Objects/unicodectype.c"
    pyFns := []
    statement := "On all of ASCII, the predicates and case maps of unicodectype.c are the ASCII rules."
    source := "implementation against an independent definition: the ranges of the ASCII table"
    status := .proven, prop := ``CtypeAscii, thm := some ``ctypeAscii_proven },
  { id := "unicodeobj-ctype-isalpha", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsAlpha"]
    statement := "_PyUnicode_IsAlpha (the ALPHA flag of gettyperecord) on every code point: titlecase letters are letters; letters are printable, not spaces, with no decimal or digit value; on all of Latin-1 exactly the letters of the Unicode charts; false above U+10FFFF; it is neither the CASED nor the XID_Start flag (U+4E00, U+2170, U+2160, U+0E33); str.isalpha is non-empty and all letters."
    source := "comment at unicodectype.c:279-280 and str.isalpha docs (categories Lm Lt Lu Ll Lo); makeunicodedata.py"
    status := .proven, prop := ``IsAlphaFlag, thm := some ``isAlphaFlag_proven
    notes := "Every concrete instance and the Latin-1 set checked on 3.15.2 (isalpha equals the L* categories on all 0x110000 code points). Wrong bodies rejected: the CASED mask (U+4E00, U+2170), XID_START (U+2160, U+0E33), PRINTABLE (U+0020 in Latin-1), the negated test and a constant. Difftest text_sweep compares isalpha on every code point." },
  { id := "unicodeobj-ctype-isprintable", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsPrintable"]
    statement := "_PyUnicode_IsPrintable (the PRINTABLE flag) on every code point: letters, numbers and cased characters are printable; a whitespace character is printable exactly when it is U+0020; no line break is; on all of Latin-1 exactly U+0020-U+007E and U+00A1-U+00FF but U+00AD; surrogates and U+E000-U+F8FF are not, nor anything above U+10FFFF; str.isprintable is every character printable."
    source := "str.isprintable docs (not in Separator or Other, except the ASCII space); makeunicodedata.py"
    status := .proven, prop := ``IsPrintableFlag, thm := some ``isPrintableFlag_proven
    notes := "Checked on 3.15.2: isprintable equals 'not C*/Z*, or U+0020' on all code points, and every conjunct. Wrong bodies rejected: the ALPHA mask (digits, U+0020), the negated test, always true (line breaks), an ASCII-only test (U+00A0, U+00AD, U+00E9). Difftest text_sweep compares isprintable on every code point." },
  { id := "unicodeobj-ctype-iscaseignorable", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsCaseIgnorable"]
    statement := "_PyUnicode_IsCaseIgnorable (the CASE_IGNORABLE flag) on every code point: uppercase, titlecase and numeric characters are not case-ignorable; on all of Latin-1 exactly ' . : ^ ` U+00A8 U+00AD U+00AF U+00B4 U+00B7 U+00B8; U+02B0 is case-ignorable and cased, U+0300 case-ignorable; false above U+10FFFF; through lower_ucs4, 'A'+c+'Σ' gets final ς exactly when c is case-ignorable or cased, and 'AΣ'+c exactly when c is case-ignorable or not cased."
    source := "Case_Ignorable, DerivedCoreProperties.txt; Final_Sigma, The Unicode Standard Table 3-17"
    status := .proven, prop := ``IsCaseIgnorableFlag, thm := some ``isCaseIgnorableFlag_proven
    notes := "Checked on 3.15.2 through str.lower (the sweep's reading of the flag), Latin-1 set and every instance. Wrong bodies rejected: the CASED mask (U+0027, U+0041), ALPHA (U+0027), the negated test, a constant. Difftest text_sweep compares the flag, read through the Final_Sigma context of str.lower, on every code point." },
  { id := "unicodeobj-text-case-ascii-fast-path", pyFile := "Objects/unicodeobject.c"
    pyFns := ["ascii_upper_or_lower", "do_upper", "do_lower", "do_upper_or_lower", "do_casefold"]
    statement := "For every ASCII string, ascii_upper_or_lower gives what the general do_upper, do_lower and do_casefold give."
    source := "invariant: fast path vs general path"
    status := .proven, prop := ``CaseAsciiFastPath, thm := some ``caseAsciiFastPath_proven },
  { id := "unicodeobj-text-case-output-bound", pyFile := "Objects/unicodeobject.c"
    pyFns := ["do_upper", "do_lower", "do_casefold", "lower_ucs4"]
    statement := "For every valid string, every do_* writes at most 3*len code points, all valid, and reports their maximum in maxchar, so case_operation's buffer cannot overflow and PyUnicode_New picks the canonical kind."
    source := "invariant: no buffer overflow (Py_UCS4 tmp[3*length], mapped[3]); canonical kind"
    status := .proven, prop := ``CaseOutputBound, thm := some ``caseOutputBound_proven },
  { id := "unicodeobj-text-final-sigma-regex", pyFile := "Objects/unicodeobject.c"
    pyFns := ["handle_capital_sigma"]
    statement := "handle_capital_sigma returns U+03C2 exactly in the context \\p{cased}\\p{case-ignorable}*U+03A3!(\\p{case-ignorable}*\\p{cased}) of its own comment and of Unicode's Final_Sigma."
    source := "comment at unicodeobject.c:9812-9817; The Unicode Standard, Table 3-17"
    status := .refuted, prop := ``FinalSigmaRegex, thm := some ``finalSigmaRegex_refuted
    bug := some "unicodeobj-text-final-sigma-cased-ignorable"
    notes := "Differs only for characters that are both Cased and Case_Ignorable (267 code points, e.g. U+02B0)." },
  { id := "unicodeobj-text-final-sigma-no-overlap", pyFile := "Objects/unicodeobject.c"
    pyFns := ["handle_capital_sigma", "lower_ucs4"]
    statement := "With no character around the sigma that is both cased and case-ignorable, handle_capital_sigma implements the Final_Sigma context exactly."
    source := "narrowing of unicodeobj-text-final-sigma-regex"
    status := .proven, prop := ``FinalSigmaNoOverlap, thm := some ``finalSigmaNoOverlap_proven },
  { id := "unicodeobj-text-is-predicates", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isdecimal_impl", "unicode_isdigit_impl", "unicode_isnumeric_impl", "_PyUnicode_ToDecimalDigit", "_PyUnicode_IsDecimalDigit", "_PyUnicode_ToDigit", "_PyUnicode_IsDigit", "_PyUnicode_IsNumeric"]
    statement := "isspace, isalpha, isalnum, isdecimal, isdigit and isnumeric hold exactly for non-empty strings of such characters (shortcut and loop agree); isalnum is the documented disjunction; decimal strings are digit strings and digit strings numeric."
    source := "docstrings; invariant: shortcut vs loop; stdtypes.rst"
    status := .proven, prop := ``IsPredicates, thm := some ``isPredicates_proven },
  { id := "unicodeobj-text-is-case-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_islower_impl", "unicode_isupper_impl", "_PyUnicode_IsLowercase", "_PyUnicode_IsUppercase", "_PyUnicode_IsTitlecase"]
    statement := "islower and isupper match their docstrings for every string, which also makes their one-character shortcuts agree with their loops; istitle's shortcut agrees with its loop."
    source := "docstrings of str.islower, str.isupper, str.istitle"
    status := .proven, prop := ``IsCaseDoc, thm := some ``isCaseDoc_proven },
  { id := "unicodeobj-text-isidentifier", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_ScanIdentifier", "PyUnicode_IsIdentifier", "unicode_isidentifier_impl"]
    statement := "s.isidentifier() holds exactly for a string starting with an XID_Start character or '_' and continuing with XID_Continue characters."
    source := "PEP 3131, comment at unicodeobject.c:12172-12179"
    status := .proven, prop := ``IsIdentifierSpec, thm := some ``isIdentifierSpec_proven },
  { id := "unicodeobj-text-repr-two-passes", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "For every string, the size computed by unicode_repr's first pass is the length its second pass writes, and no written character exceeds maxch."
    source := "invariant: no buffer overflow or truncation (first pass sizes the allocation)"
    status := .proven, prop := ``ReprTwoPasses, thm := some ``reprTwoPasses_proven
    notes := "The OverflowError branch needs about PY_SSIZE_T_MAX/10 characters and is not modelled." },
  { id := "unicodeobj-text-isprintable-repr", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isprintable_impl"]
    statement := "For a string without ' and \\, s.isprintable() holds exactly when repr copies every character unchanged."
    source := "docstring: 'A character is printable if repr() may use it in its output.'"
    status := .proven, prop := ``IsPrintableRepr, thm := some ``isPrintableRepr_proven },
  { id := "unicodeobj-text-translate-fast-slow", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "For every pure table and every string, str.translate equals the per-character reading, whichever of the ASCII fast path, the handover from it, or the general loop runs."
    source := "invariant: fast path vs general path; str.translate docstring"
    status := .proven, prop := ``TranslateFastSlow, thm := some ``translateFastSlow_proven
    notes := "Pure tables only: the fast path caches one lookup per ASCII character, so a stateful __getitem__ is called fewer times." },
  { id := "unicodeobj-text-translate-pure-fast-slow", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fast_translate", "unicode_fast_translate_lookup", "_PyUnicode_TranslateCharmap", "unicode_translate"]
    statement := "For a table with no state, the ASCII fast path and the general loop give the same result, success or failure, for every string."
    source := "invariant: fast path vs general path"
    status := .proven, prop := ``TranslatePureFastSlow, thm := some ``translatePureFastSlow_proven },
  { id := "unicodeobj-text-translate-stateful-table", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fast_translate"]
    statement := "For any table, including one with state, the ASCII fast path gives what the general loop gives."
    source := "invariant: fast path vs general path"
    status := .refuted, prop := ``TranslateStatefulFastSlow, thm := some ``translateStatefulFastSlow_refuted
    bug := some "unicodeobj-text-translate-stateful-table" },
  { id := "unicodeobj-text-translate-one-lookup", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fast_translate", "unicode_fast_translate_lookup"]
    statement := "If the fast path finishes, it asked the table about each distinct character of the string exactly once, for every table."
    source := "invariant: what ascii_table is for"
    status := .proven, prop := ``FastPathOneLookupPerChar, thm := some ``fastPathOneLookupPerChar_proven },
  { id := "unicodeobj-text-translate-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["charmaptranslate_lookup", "charmaptranslate_output", "unicode_translate"]
    statement := "With allowed answers, str.translate leaves a character on a missing key or a LookupError or any subclass (KeyError, IndexError, a user subclass, a class with LookupError among its bases; PyErr_ExceptionMatches) raised by __getitem__, deletes it on None, and replaces it with an ordinal or a string, for every table with no state."
    source := "str.translate docs"
    status := .proven, prop := ``TranslateDocReading, thm := some ``translateDocReading_proven
    notes := "Restated 2026-12-22: a raised LookupError (by MRO) is now an allowed answer (ItemOk), kept like a missing key; the reading before (every raise disallowed) was weaker, not false. LookupError rule (charmaptranslate_lookup :9196-9203, excMatchesLookup). Wrong rules rejected in LookupWrong (doc_rejects, translateDocReadingL_iff): every exception propagates (lkNever), only LookupError itself (lkExact), only KeyError (lkKeyOnly); witness __getitem__ raising IndexError, for which 3.15.2 keeps the character ('ab'.translate(m) is 'ab'). Difftest slices text and cmtr: LK_EXC. Seeds 35, 36, 37 x 17000 of slices codec, l1cm, cmtr, text, format and scc: 100% each; a full run of every slice (seed 38): 100%." },
  { id := "unicodeobj-text-translate-bad-item", pyFile := "Objects/unicodeobject.c"
    pyFns := ["charmaptranslate_lookup", "charmaptranslate_output"]
    statement := "The first answer that is not allowed decides the result: an ordinal out of range, an object of the wrong type, or an exception from __getitem__ other than a LookupError or any subclass (KeyError, IndexError, a user subclass, a class with LookupError among its bases; PyErr_ExceptionMatches)."
    source := "str.translate docs; invariant: exact errors"
    status := .proven, prop := ``TranslateBadItem, thm := some ``translateBadItem_proven
    notes := "LookupError rule (charmaptranslate_lookup :9196-9203, excMatchesLookup). Wrong rules rejected in LookupWrong (badItem_rejects, translateBadItem_lookup_firstReading_false, translateBadItemL_iff): every exception propagates (lkNever, what this entry said before 2026-12-22, review 64d9009b), only LookupError itself (lkExact), only KeyError (lkKeyOnly); witness __getitem__ raising IndexError, for which 3.15.2 keeps the character. Difftest slices text and cmtr: LK_EXC. Seeds 35, 36, 37 x 17000 of slices codec, l1cm, cmtr, text, format and scc: 100% each; a full run of every slice (seed 38): 100%." },
  { id := "unicodeobj-text-translate-callback-position", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "A translate handler's position lands inside the string, and a negative one counts from the end."
    source := "invariant: no out-of-bounds read"
    status := .proven, prop := ``TranslateCallbackPosition, thm := some ``translateCallbackPosition_proven },
  { id := "unicodeobj-text-translate-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "PyUnicode_Translate(s, table, NULL) agrees with the per-character reading whenever no character maps to None."
    source := "invariant: strict mode vs ignore mode"
    status := .proven, prop := ``TranslateStrict, thm := some ``translateStrict_proven },
  { id := "unicodeobj-text-maketrans-translate", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_maketrans_impl"]
    statement := "str.maketrans(x, y, z) followed by translate deletes characters of z and maps x[i] to y[i], last occurrence winning, for all equal-length x, y and every s."
    source := "str.maketrans docstring"
    status := .proven, prop := ``MaketransTranslate, thm := some ``maketransTranslate_proven },
  { id := "unicodeobj-text-bytes-str-twin", pyFile := "Objects/stringlib/ctype.h"
    pyFns := []
    statement := "On ASCII data, bytes and str agree on lower, upper, swapcase, title, capitalize, islower, isupper, istitle, isalpha, isdigit, isalnum, and on isspace away from \\x1c-\\x1f."
    source := "invariant: str vs bytes"
    status := .proven, prop := ``BytesStrTwin, thm := some ``bytesStrTwin_proven
    notes := "Precondition: at most PY_SSIZE_T_MAX//12 characters, the limit of case_operation." },
  { id := "unicodeobj-text-transform-decimal", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "The result is ASCII for every string, and a string of ASCII below 0x7F, whitespace and decimal digits keeps its length."
    source := "invariant: callers (int, float, complex) parse the result as ASCII"
    status := .proven, prop := ``TransformDecimal, thm := some ``transformDecimal_proven },
  { id := "unicodeobj-text-bloom-superset", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Every character of a string passes BLOOM on make_bloom_mask of that string."
    source := "invariant: no false negatives"
    status := .proven, prop := ``BloomSuperset, thm := some ``bloomSuperset_proven },
  { id := "unicodeobj-text-dedent-defined", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Dedent", "search_longest_common_leading_whitespace"]
    statement := "_PyUnicode_Dedent never reaches memcpy with a negative length."
    source := "assert(new_line_len >= 0), unicodeobject.c:13708"
    status := .refuted, prop := ``DedentDefined, thm := some ``dedentDefined_refuted
    bug := some "unicodeobj-text-dedent-negative-memcpy" },
  { id := "unicodeobj-text-dedent-textwrap", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Dedent", "search_longest_common_leading_whitespace"]
    statement := "_PyUnicode_Dedent against textwrap.dedent on input ending in a newline, as the 3.15.2 comment states their difference: where the input has no str.isspace character but space, tab and newline, they agree whenever the C margin is positive, and at margin 0 the C function returns the input untouched while textwrap.dedent empties every line of only spaces and tabs (the only difference); a form-feed line is blank to textwrap.dedent but not to the C code (w1: no dedent at all; w2: the form feed kept); a blank line at margin 0 is not normalised (w3)."
    source := "comment at unicodeobject.c:13645-13649 (3.15.2: 'Unlike textwrap.dedent, this only supports spaces and tabs and doesn't normalize empty lines'); Lib/textwrap.py:416-444"
    status := .proven, prop := ``DedentTextwrap.DedentVsTextwrap, thm := some ``DedentTextwrap.dedentVsTextwrap_proven
    notes := "Restated for 3.15.2 (the 3.14.7 entry read the old comment 'exact match of textwrap.dedent'; that reading is dedentMatchesTextwrap_firstReading_false in TextProps2.lean, unregistered, and its bug record is gone in 3.15). Units are code points: pyUnicodeDedent runs the C loops on them, while the C code walks UTF-8 bytes; it compares only with newline, space and tab, which no byte of a multi-byte character equals (byte-level model: DedentObj.pyDedent). Checked on 3.15.2 with python -c: w1 fails with IndentationError (not dedented) where textwrap.dedent's text prints [10, 10]; w2 prints [10, 12, 10] (textwrap: [10, 10]); w3 prints [10, 32, 32, 10] (textwrap: [10, 10]); 1500 random commands of spaces, tabs, letters and non-ASCII characters: margin > 0 behaves as textwrap.dedent's text, margin 0 as the command unchanged with textwrap.dedent equal to blank-line normalisation, 0 mismatches. Wrong bodies rejected: the C function equal to textwrap.dedent (w1, w3), the identity (agreement at a positive margin), blank lines normalised at margin 0 (second clause, w3), a form feed counted as indentation or blank (w1, w2). Difftest text_dedent_c and misc_dedent." },
  { id := "unicodeobj-text-case-tables", pyFile := "Objects/unicodectype.c"
    pyFns := ["gettyperecord", "_PyUnicode_ToTitlecase", "_PyUnicode_ToUppercase", "_PyUnicode_ToLowercase", "_PyUnicode_ToLowerFull", "_PyUnicode_ToTitleFull", "_PyUnicode_ToUpperFull", "_PyUnicode_ToFoldedFull", "_PyUnicode_IsCased", "_PyUnicode_IsXidStart", "_PyUnicode_IsXidContinue"]
    statement := "For all 0x110000 code points, the full mappings have 1 to 3 valid code points, the simple mappings are their first element, and the flags relate as documented."
    source := "invariant: mapped[3] in the callers; kernel evaluation of the two-stage tables"
    status := .proven, prop := ``CaseTables, thm := some ``caseTables_proven }
]

end PyLean.UnicodeObj
