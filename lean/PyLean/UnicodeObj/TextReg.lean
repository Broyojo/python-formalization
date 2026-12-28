import PyLean.Registry
import PyLean.UnicodeObj.TextProps2
import PyLean.UnicodeObj.TextCtypeAnchors
import PyLean.UnicodeObj.TextCtypeFlags
import PyLean.UnicodeObj.TextTranslateX
import PyLean.UnicodeObj.DedentTwin
import PyLean.UnicodeObj.CleanDoc
import PyLean.UnicodeObj.CtypeWrong
import PyLean.UnicodeObj.MendCase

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
    statement := "_PyUnicode_Dedent (the whole function, DedentObj.pyDedent, PyUnicode_AsUTF8AndSize included) against textwrap.dedent, as the 3.15.2 comment states their difference, for a str of at most 2^56 characters: on input without lone surrogates, ending in a newline and with no str.isspace character but space, tab and newline, at a positive margin (malloc succeeding) it returns a new str equal to textwrap.dedent's, and at margin 0 the argument itself while textwrap.dedent empties every line of only spaces and tabs (the only difference); with a lone surrogate anywhere it raises UnicodeEncodeError('utf-8', s, i, j, 'surrogates not allowed') for the first run, where textwrap.dedent returns a str ('  a\\udc80\\n': the error at position 3, textwrap 'a\\udc80\\n'); a form-feed line is blank to textwrap.dedent but not to the C code (w1: no dedent; w2: the form feed kept); a blank line at margin 0 is not normalised (w3)."
    source := "comment at unicodeobject.c:13645-13649 (3.15.2: 'Unlike textwrap.dedent, this only supports spaces and tabs and doesn't normalize empty lines'); implementation :13651-13721; Lib/textwrap.py:416-444"
    status := .proven, prop := ``DedentTextwrap.DedentVsTextwrap, thm := some ``DedentTextwrap.dedentVsTextwrap_proven
    notes := "Restated after review 3ec23429 (the agreement was over pyUnicodeDedent, which skips PyUnicode_AsUTF8AndSize, so it was false for '  a\\udc80\\n'). Now over DedentObj.pyDedent; DedentTwin.pyDedent_cp proves that on a str without surrogates pyDedent is pyUnicodeDedent (the C loops on code points) up to UTF-8 encoding and the decoder (margin, copy and PyUnicode_FromStringAndSize commute with encoding: the loops compare only with newline, space and tab, no byte of a multi-byte sequence is below 0x80). The 3.14.7 reading 'exact match of textwrap.dedent' is dedentMatchesTextwrap_firstReading_false in TextProps2.lean, unregistered. Checked on 3.15.2 with python -c: '  print(1) #\\xff' prints 'Unable to decode the command' and UnicodeEncodeError ... '\\udcff' in position 12 (textwrap.dedent of the decoded command succeeds); w1 fails with IndentationError (not dedented) where textwrap.dedent's text prints [10, 10]; w2 prints [10, 12, 10] (textwrap: [10, 10]); w3 prints [10, 32, 32, 10] (textwrap: [10, 10]). Wrong bodies rejected: the loops without the encoder (wsur, surrogate clause), the C function equal to textwrap.dedent (w1, w3, surrogates), the identity (agreement at a positive margin), blank lines normalised at margin 0 (second clause, w3), a form feed counted as indentation or blank (w1, w2), the error at the byte offset or only when the input is indented (wsur position 3, surrogate clause at margin 0). Difftest text_dedent_c and misc_dedent (with surrogate runs anywhere)." },
  { id := "unicodeobj-docstring-surrogate-compile", pyFile := "Python/compile.c"
    pyFns := []
    statement := "The head of _PyCompile_CleanDoc (doc.expandtabs(), then PyUnicode_AsUTF8AndSize), which the compiler runs on every docstring, hands every str docstring to the cleaning passes when allocation succeeds. False: the docstring '\\udc80' makes PyUnicode_AsUTF8AndSize raise UnicodeEncodeError, so compile() fails on a valid program (3.13+, 3.12 compiled it)."
    source := "language reference, escape sequences (any \\uxxxx in a str literal); Python/compile.c:1564 ('C implementation of inspect.cleandoc()'), :1569-1581; Python/codegen.c:948-951, :1389-1392"
    status := .refuted, prop := ``CleanDoc.DocstringCompiles, thm := some ``CleanDoc.docstringCompiles_refuted
    bug := some "unicodeobj-docstring-surrogate-compile"
    notes := "pyFns empty: only the head of _PyCompile_CleanDoc (Python/compile.c) is modelled, with the margin passes as a parameter, so the entry credits no row. Found checking whether _PyUnicode_Dedent's encoder failure is reachable from compiled code: it is not (its only caller is pymain_run_command, Modules/main.c:260, whose next step PyUnicode_AsUTF8String would raise the same), but the compiler's own docstring dedent has the same encode step. Checked: compile('\"\\\\udc80\"', 's', 'exec') and the function and class forms raise UnicodeEncodeError on 3.15.2, main, 3.14.4 and 3.13.13; 3.12.13 compiles; -OO compiles; x = '\\udc80' compiles." },
  { id := "unicodeobj-text-case-tables", pyFile := "Objects/unicodectype.c"
    pyFns := ["gettyperecord", "_PyUnicode_ToTitlecase", "_PyUnicode_ToUppercase", "_PyUnicode_ToLowercase", "_PyUnicode_ToLowerFull", "_PyUnicode_ToTitleFull", "_PyUnicode_ToUpperFull", "_PyUnicode_ToFoldedFull", "_PyUnicode_IsCased", "_PyUnicode_IsXidStart", "_PyUnicode_IsXidContinue"]
    statement := "For all 0x110000 code points, the full mappings have 1 to 3 valid code points, the simple mappings are their first element, and the flags relate as documented."
    source := "invariant: mapped[3] in the callers; kernel evaluation of the two-stage tables"
    status := .proven, prop := ``CaseTables, thm := some ``caseTables_proven },
  { id := "unicodeobj-ctype-todecimaldigit", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToDecimalDigit"]
    statement := "_PyUnicode_ToDecimalDigit on every Py_UCS4: the value 0 to 9 of a decimal digit, by an explicit list of the 77 runs of them, and -1 for every other character. In Latin-1 only 0-9; U+0660-0669, U+FF10-FF19 and U+1D7EC-1D7F5 give 0 to 9; U+00B2, U+00BD, U+2160 and U+4E00 give -1; so does everything from 0x110000 on."
    source := "unicodectype.c:105-110 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToDecimalDigitExact, thm := some ``Cty.toDecimalDigitExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: the DIGIT mask and field, -1 above ASCII, 0 for every digit above ASCII, no flag test, -1 above the BMP." },
  { id := "unicodeobj-ctype-isdecimaldigit", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsDecimalDigit"]
    statement := "_PyUnicode_IsDecimalDigit on every Py_UCS4: true exactly on the runs of decimal digits; in Latin-1 exactly 0-9; true for U+0660 and U+1D7FF, false for U+00B2, U+2160 and from 0x110000 on."
    source := "unicodectype.c:112-117 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.IsDecimalDigitExact, thm := some ``Cty.isDecimalDigitExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: false above ASCII, true for U+00B2, a test > 0, a constant false, IsDigit." },
  { id := "unicodeobj-ctype-todigit", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToDigit"]
    statement := "_PyUnicode_ToDigit on every Py_UCS4: the value of a decimal digit or of a character of the list of other digits, and -1 for every other character. In Latin-1 0-9 and U+00B2, U+00B3, U+00B9 with 2, 3, 1; U+0660-0669 give 0 to 9, U+2460 1, U+1F10A 9; U+00BD, U+2160 and U+4E00 give -1; so does everything from 0x110000 on."
    source := "unicodectype.c:122-127 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToDigitExact, thm := some ``Cty.toDigitExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: ToDecimalDigit, -1 above ASCII, one wrong value for all digits that are no decimals, the NUMERIC mask." },
  { id := "unicodeobj-ctype-isdigit", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsDigit"]
    statement := "_PyUnicode_IsDigit on every Py_UCS4: true exactly where there is a digit value; in Latin-1 exactly 0-9, U+00B2, U+00B3 and U+00B9; false for the numbers U+00BD and U+2160 and from 0x110000 on."
    source := "unicodectype.c:129-134 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.IsDigitExact, thm := some ``Cty.isDigitExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: IsDecimalDigit, IsNumeric, false above ASCII." },
  { id := "unicodeobj-ctype-isnumeric", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsNumeric"]
    statement := "_PyUnicode_IsNumeric on every Py_UCS4: true exactly for the characters with a digit value and those of an explicit list of 170 runs (fractions, Roman numerals, ideographs and others); in Latin-1 the digits and U+00BC-00BE; true for U+2160, U+4E00 and U+10107, false for U+4E02, U+10400 and from 0x110000 on."
    source := "unicodectype.c:139-144 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.IsNumericExact, thm := some ``Cty.isNumericExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: a constant true, IsDigit, IsDigit or U+4E00, false above the BMP." },
  { id := "unicodeobj-ctype-isxidstart", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsXidStart"]
    statement := "_PyUnicode_IsXidStart on every Py_UCS4: the letters but for those of an explicit list, and the characters of a second list (letter numbers and four others). In Latin-1 exactly the letters, not the underscore; true for U+03B1, U+4E00, U+2160, U+2118, U+10400 and U+20000; false for U+0E33, U+037A, U+0300, digits and from 0x110000 on."
    source := "unicodectype.c:85-90 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.IsXidStartExact, thm := some ``Cty.isXidStartExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: ASCII letters and U+2160 only, IsAlpha, a constant false, the XID_Continue mask." },
  { id := "unicodeobj-ctype-isxidcontinue", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsXidContinue"]
    statement := "_PyUnicode_IsXidContinue on every Py_UCS4: XID_Start, the decimal digits, and the characters of an explicit list (marks, connectors and a few others). In Latin-1 the letters, digits, the underscore and U+00B7; true for U+0300, U+0660, U+0E33, U+203F, U+1D7CE and U+E0100; false for U+037A, U+00B2, U+2460, U+1F600 and from 0x110000 on."
    source := "unicodectype.c:95-100 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.IsXidContinueExact, thm := some ``Cty.isXidContinueExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: XID_Start or an ASCII digit or the underscore, a constant true, XID_Start, letter or decimal digit or the underscore." },
  { id := "unicodeobj-ctype-tolowerfull", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToLowerFull"]
    statement := "_PyUnicode_ToLowerFull on every Py_UCS4: U+0130 gives U+0069 U+0307, every other character the one of _PyUnicode_ToLowercase; in Latin-1 c + 32 for a capital and c else; U+1E9E gives U+00DF, U+13A0 U+AB70, U+10400 U+10428; from 0x110000 on the character itself."
    source := "unicodectype.c:202-216 against explicit lists read from 3.15.2 through the str methods (SpecialCasing.txt and CaseFolding.txt of Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToLowerFullExact, thm := some ``Cty.toLowerFullExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: only the first code point (two ways), the count read at bit 20, the identity above ASCII, ToFoldedFull." },
  { id := "unicodeobj-ctype-toupperfull", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToUpperFull"]
    statement := "_PyUnicode_ToUpperFull on every Py_UCS4: the 102 mappings of more than one character with all their characters, and for every other character the one of _PyUnicode_ToUppercase. Latin-1 by definition; U+00DF gives SS, U+FB03 FFI, U+0390 U+0399 U+0308 U+0301, U+1F80 U+1F08 U+0399; U+1E9E and U+0130 themselves; from 0x110000 on the character itself."
    source := "unicodectype.c:234-248 against explicit lists read from 3.15.2 through the str methods (SpecialCasing.txt and CaseFolding.txt of Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToUpperFullExact, thm := some ``Cty.toUpperFullExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: ToTitleFull, only the first code point, only the first two, another second code point." },
  { id := "unicodeobj-ctype-totitlefull", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToTitleFull"]
    statement := "_PyUnicode_ToTitleFull on every Py_UCS4: the 48 mappings of more than one character with all their characters, and for every other character the one of _PyUnicode_ToTitlecase. It is not the uppercase mapping: U+00DF gives Ss, U+FB03 Ffi, U+1F80 U+1F88, U+01C4 U+01C5, U+10D0 itself (uppercase U+1C90). Latin-1 by definition; from 0x110000 on the character itself."
    source := "unicodectype.c:218-232 against explicit lists read from 3.15.2 through the str methods (SpecialCasing.txt and CaseFolding.txt of Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToTitleFullExact, thm := some ``Cty.toTitleFullExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: ToUpperFull, ToUpperFull where the first characters agree, only the first code point, only the first two." },
  { id := "unicodeobj-ctype-tofoldedfull", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_ToFoldedFull"]
    statement := "_PyUnicode_ToFoldedFull on every Py_UCS4: the 104 foldings of more than one character with all their characters, the foldings to one character that is not the lowercase one, and for every other character, extended records included, the one of _PyUnicode_ToLowercase. U+00DF and U+1E9E give ss, U+FB03 ffi, U+0390 U+03B9 U+0308 U+0301, U+0130 U+0069 U+0307, U+03C2 U+03C3, U+13A0 itself; from 0x110000 on the character itself."
    source := "unicodectype.c:250-263 against explicit lists read from 3.15.2 through the str methods (SpecialCasing.txt and CaseFolding.txt of Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.ToFoldedFullExact, thm := some ``Cty.toFoldedFullExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: ToLowerFull (wrong at U+00DF, U+03C2, U+13A0 and U+1E9E), the identity above ASCII, the place without lower >> 24, the count lower >> 24, no fall-through to ToLowerFull." },
  { id := "unicodeobj-ctype-gettyperecord", pyFile := "Objects/unicodectype.c"
    pyFns := ["gettyperecord"]
    statement := "gettyperecord on every Py_UCS4: record 0, every field 0, from 0x110000 on; on Latin-1 every flag that unicodectype.c reads, the digit fields and (but for the extended records of U+00B5 and U+00DF, given whole) the case fields, against an independent definition; on every code point the DECIMAL, DIGIT, NUMERIC, XID_Start and XID_Continue flags and the digit fields by the explicit lists; and whole records at U+0661, U+2160, U+4E00, U+FFFF, U+10000, U+10400, U+1D7FF, U+1E943, U+20001, U+E0100 and U+10FFFF."
    source := "unicodectype.c:44-58 against explicit lists read from 3.15.2 through str and unicodedata (Unicode 17.0.0), and an independent definition on Latin-1"
    status := .proven, prop := ``Cty.RecordExact, thm := some ``Cty.recordExact_proven
    notes := "Tables: generated from Objects/unicodetype_db.h, so data here (the difftest text_sweep checks them on every code point). The lists are in CtypeRuns.lean, compared once more with the C functions of 3.15.2 and the str methods on every code point. Refuted in CtypeWrong.lean: record 0 always, record 0 above the BMP, no low bits of the code point, a record other than 0 from 0x110000 on, a wrong digit field above ASCII, case fields 0 above Latin-1." },
  { id := "unicodeobj-text-ctype-case", pyFile := "Objects/unicodectype.c"
    pyFns := ["_PyUnicode_IsLowercase", "_PyUnicode_IsUppercase"]
    statement := "For every code point: lowercase is bit 0x08 and uppercase bit 0x80 of the type record; each implies cased, and no code point is two of lowercase, uppercase and titlecase; on Latin-1 exactly the letters of the charts (U+00AA, U+00B5 and U+00BA are lowercase); false above U+10FFFF."
    source := "unicodectype.c:161-166, :171-176", status := .proven
    prop := ``Mend.Case, thm := some ``Mend.case_proven
    notes := "UnicodeObj/MendCase.lean. Wrong functions refuted there: the titlecase flag, the cased flag, the two exchanged, ASCII only. Difftest: text_sweep of unicodeobj_diff.py runs every code point." }
]

end PyLean.UnicodeObj
